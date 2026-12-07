import Submission.Obl.Root.WeakL2Convergence
import Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.GaussianDensity

/-! Nonlinear weak chain rules from quadratic Taylor remainders. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakL2Derivative

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

/-- Directional Gaussian weak differentiation, with compact C1 tests. -/
def HasWeakDeriv (f g : E → ℝ) (v : E) : Prop :=
  ∀ z : E → ℝ, ContDiff ℝ 1 z → HasCompactSupport z →
    (∫ x, g x*z x ∂γ) = ∫ x, f x*(inner ℝ x v*z x-fderiv ℝ z x v) ∂γ

lemma integrable_of_quadratic_bound {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {d : ι → α → ℝ} {e : α → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hd : ∀ i, MemLp (d i) 2 μ) (he : AEStronglyMeasurable e μ)
    (hb : ∀ᵐ x ∂μ, |e x| ≤ a*∑ i, (d i x)^2) :
    Integrable e μ ∧ (∫ x, |e x| ∂μ) ≤ a*∑ i, ∫ x, (d i x)^2 ∂μ := by
  have hi : Integrable (fun x => a*∑ i, (d i x)^2) μ :=
    (integrable_finsetSum _ (fun i _ => (hd i).integrable_sq)).const_mul a
  have hei : Integrable e μ := hi.mono' he (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨hei, ?_⟩
  calc
    _ ≤ ∫ x, a*∑ i, (d i x)^2 ∂μ := integral_mono_ae hei.norm hi (by
      filter_upwards [hb] with x hx
      exact hx)
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hd i).integrable_sq)]

lemma quotient_remainder_bound {ι : Type*} [Fintype ι]
    (b t R : ℝ) (a d : ι → ℝ) (ht : t ≠ 0)
    (hb : |b-∑ i, a i*d i| ≤ R*∑ i, (d i)^2) :
    |b/t-∑ i, a i*(d i/t)| ≤ R*|t| *∑ i, (d i/t)^2 := by
  have he : b/t-∑ i, a i*(d i/t) = (b-∑ i, a i*d i)/t := by
    rw [sub_div, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,abs_div]
  apply (div_le_iff₀ (abs_pos.mpr ht)).mpr
  have hs : (∑ i, (d i/t)^2)*t^2 = ∑ i, (d i)^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  have he' : R*|t| *(∑ i, (d i/t)^2)*|t| = R*∑ i, (d i)^2 := by
    calc
      _ = R*((∑ i, (d i/t)^2)*|t|^2) := by ring
      _ = _ := by rw [sq_abs,hs]
  rwa [he']

/-- The scalar chain rule only needs an L1-small linearization error. The
quadratic Taylor estimate below provides that error for nonlinear matrix fields. -/
theorem chain_rule_of_quadratic_remainder {ι : Type*} [Fintype ι]
    {f G a : ι → E → ℝ} {g : E → ℝ} (v : E)
    (hf : ∀ i, LocallyIntegrable (f i) volume) (hg : LocallyIntegrable g volume)
    (hG : ∀ i, MemLp (G i) 2 γ) (ha : ∀ i, MemLp (a i) ⊤ γ)
    (hweak : ∀ i, HasWeakDeriv (f i) (G i) v)
    {C : ι → ℝ} (hC : ∀ i, 0 ≤ C i)
    (hL : ∀ i (t : ℝ), t ≠ 0 → MemLp (fun x => (f i (x+t • v)-f i x)/t) 2 γ)
    (hbound : ∀ i (t : ℝ), t ≠ 0 →
      (∫ x, ((f i (x+t • v)-f i x)/t)^2 ∂γ) ≤ C i)
    {R : ℝ} (hR : 0 ≤ R)
    (hTaylor : ∀ t : ℝ, t ≠ 0 → ∀ᵐ x ∂γ,
      |g (x+t • v)-g x-∑ i, a i x*(f i (x+t • v)-f i x)| ≤
        R*∑ i, (f i (x+t • v)-f i x)^2) :
    MemLp (fun x => ∑ i, a i x*G i x) 2 γ ∧
      HasWeakDeriv g (fun x => ∑ i, a i x*G i x) v := by
  have hsum : MemLp (fun x => ∑ i, a i x*G i x) 2 γ := by
    apply memLp_finsetSum
    intro i _
    exact (hG i).mul (r := 2) (ha i)
  refine ⟨hsum, ?_⟩
  intro z hz hzK
  have hz2 : MemLp z 2 γ := hz.continuous.memLp_of_hasCompactSupport hzK
  have haz2 (i : ι) : MemLp (fun x => a i x*z x) 2 γ := hz2.mul (r := 2) (ha i)
  obtain ⟨B,hB⟩ := hzK.exists_bound_of_continuous hz.continuous
  have hB0 : 0 ≤ B := (norm_nonneg (z 0)).trans (hB 0)
  have hzb (x : E) : |z x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
  let d (t : ℝ) (i : ι) (x : E) := (f i (x+t • v)-f i x)/t
  let q (t : ℝ) (x : E) := (g (x+t • v)-g x)/t
  let e (t : ℝ) (x : E) := q t x-∑ i, a i x*d t i x
  have hac : γ ≪ volume :=
    Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussian_absolutelyContinuous_volume
  have hem (t : ℝ) (ht : t ≠ 0) : AEStronglyMeasurable (e t) γ := by
    have hgsh := (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume (t • v)).quasiMeasurePreserving).mono_ac hac
    have hqm : AEStronglyMeasurable (q t) γ := by
      simpa only [q,div_eq_mul_inv,Function.comp_def,Pi.sub_apply] using
        (hgsh.sub (hg.aestronglyMeasurable.mono_ac hac)).mul_const t⁻¹
    exact hqm.sub (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (ha i).aestronglyMeasurable.mul (hL i t ht).aestronglyMeasurable)
  have heb (t : ℝ) (ht : t ≠ 0) : ∀ᵐ x ∂γ,
      |e t x| ≤ R*|t| *∑ i, (d t i x)^2 := by
    filter_upwards [hTaylor t ht] with x hx
    exact quotient_remainder_bound (g (x+t • v)-g x) t R (fun i => a i x)
      (fun i => f i (x+t • v)-f i x) ht hx
  have hei (t : ℝ) (ht : t ≠ 0) : Integrable (e t) γ ∧
      (∫ x, |e t x| ∂γ) ≤ R*|t| *∑ i, C i := by
    obtain ⟨hi,hb⟩ := integrable_of_quadratic_bound (mul_nonneg hR (abs_nonneg t))
      (fun i => hL i t ht) (hem t ht) (heb t ht)
    exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => hbound i t ht) (mul_nonneg hR (abs_nonneg t)))⟩
  have hez (t : ℝ) (ht : t ≠ 0) : Integrable (fun x => e t x*z x) γ :=
    (hei t ht).1.mul_bdd hz.continuous.aestronglyMeasurable (Eventually.of_forall hzb)
  have her (t : ℝ) (ht : t ≠ 0) : |∫ x, e t x*z x ∂γ| ≤ B*(R*|t| *∑ i, C i) := by
    calc
      _ ≤ ∫ x, |e t x*z x| ∂γ := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun x => e t x*z x) (μ := γ))
      _ ≤ ∫ x, |e t x| *B ∂γ := integral_mono (hez t ht).norm ((hei t ht).1.norm.mul_const B)
        (fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hzb x) (abs_nonneg _))
      _ = B*(∫ x, |e t x| ∂γ) := by rw [integral_mul_const,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hei t ht).2 hB0
  have hert : Tendsto (fun t : ℝ => ∫ x, e t x*z x ∂γ) (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t : ℝ => B*(R*|t| *∑ i, C i)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa only [Real.norm_eq_abs] using her t ht
    · simpa using (((continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds).const_mul R).mul_const (∑ i, C i) |>.const_mul B
  have hlin : Tendsto (fun t : ℝ => ∑ i, ∫ x, d t i x*(a i x*z x) ∂γ) (𝓝[≠] 0)
      (𝓝 (∑ i, ∫ x, G i x*(a i x*z x) ∂γ)) := by
    apply tendsto_finsetSum
    intro i _
    exact difference_pairing_tendsto (hf i) (hG i) v (hC i) (hL i) (hbound i)
      (hweak i) (haz2 i)
  have htotal : Tendsto (fun t : ℝ => ∫ x, q t x*z x ∂γ) (𝓝[≠] 0)
      (𝓝 (∫ x, (∑ i, a i x*G i x)*z x ∂γ)) := by
    have hh := hert.add hlin
    have hval : (∑ i, ∫ x, G i x*(a i x*z x) ∂γ) =
        ∫ x, (∑ i, a i x*G i x)*z x ∂γ := by
      erw [← integral_finsetSum _ (fun i _ => (hG i).integrable_mul (haz2 i))]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; rw [Finset.sum_mul]; congr 1; ext i; ring
    rw [zero_add,hval] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hi (i : ι) : Integrable (fun x => d t i x*(a i x*z x)) γ :=
      (hL i t ht).integrable_mul (haz2 i)
    erw [← integral_finsetSum _ (fun i _ => hi i), ← integral_add (hez t ht)
      (integrable_finsetSum _ (fun i _ => hi i))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only [e, Pi.mul_apply]
      rw [sub_mul,Finset.sum_mul]
      have heq : (∑ i, a i x*d t i x*z x) = ∑ i, d t i x*(a i x*z x) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [heq]
      ring
  exact tendsto_nhds_unique htotal (DifferenceTest.gaussian_pairing_tendsto hg hz hzK v)

end Submission.Obl.Root.WeakL2Derivative
