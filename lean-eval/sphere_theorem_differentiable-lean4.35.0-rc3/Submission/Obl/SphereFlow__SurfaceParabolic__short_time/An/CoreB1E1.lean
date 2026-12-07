import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1L2b

/-!
# Energy inequality, part 1: chart representations and the commutator identity (worker CoreB1)
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time
namespace B1

theorem one_add_Sd_sq_le (m : ℕ) (g : R2 → ℝ) (z : R2) :
    (1 + Sd m g z) ^ 2 ≤ 2 * (m + 1) * 2 ^ m * (1 + ∑ j ∈ Finset.range (m + 1), hs2 j g z) := by
  have h1 : Sd m g z ^ 2 ≤ (m + 1) * ∑ j ∈ Finset.range (m + 1), nD j g z ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range (m + 1)) (f := fun j => nD j g z)
    simpa [Sd] using this
  have h2 : ∀ j ∈ Finset.range (m + 1), nD j g z ^ 2 ≤ 2 ^ m * hs2 j g z := by
    intro j hj
    have hj' : j ≤ m := by simp at hj; omega
    refine (norm_sq_le_hs2 j g z).trans ?_
    have : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj'
    exact mul_le_mul_of_nonneg_right this (hs2_nonneg _ _ _)
  have h3 : ∑ j ∈ Finset.range (m + 1), nD j g z ^ 2 ≤
      2 ^ m * ∑ j ∈ Finset.range (m + 1), hs2 j g z := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum h2
  have hS : 0 ≤ ∑ j ∈ Finset.range (m + 1), hs2 j g z :=
    Finset.sum_nonneg fun j _ => hs2_nonneg _ _ _
  have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hm : (0 : ℝ) ≤ m := by positivity
  have h4 : (1 + Sd m g z) ^ 2 ≤ 2 + 2 * Sd m g z ^ 2 := by
    nlinarith [sq_nonneg (1 - Sd m g z)]
  have h5 : Sd m g z ^ 2 ≤ (m + 1) * (2 ^ m * ∑ j ∈ Finset.range (m + 1), hs2 j g z) :=
    h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h6 : (2 : ℝ) ≤ 2 * ((m : ℝ) + 1) * 2 ^ m := by nlinarith
  nlinarith

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

theorem wt_eq' {i : A.ι} {z : R2} (hz : z ∈ (A.ch i).target) :
    A.wt i z = sh A i z ^ 2 * A.dens i z := by
  rw [wt_eq_wgt, wgt_eq A _ hz]

theorem wt_zero_of_not_target {i : A.ι} {z : R2} (hz : z ∉ (A.ch i).target) : A.wt i z = 0 := by
  rw [wt_eq_wgt]; simp [wgt, Set.indicator_of_notMem hz]

/-- KEY lemma applied to products of localized derivatives. -/
theorem integral_dpart_mul {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) (i : A.ι) {j : ℕ}
    (wd : Fin j → Fin 2) :
    A.integral (fun x => A.dpart i wd f x * A.dpart i wd g x) =
      ∫ z, A.wt i z * (dw wd (A.hat i f) z * dw wd (A.hat i g) z) := by
  have hc : Continuous (fun x => A.dpart i wd f x * A.dpart i wd g x) :=
    (dpart_cont A hf i wd).mul (dpart_cont A hg i wd)
  have hs : tsupport (fun x => A.dpart i wd f x * A.dpart i wd g x) ⊆ (A.ch i).source :=
    (tsupport_mul_subset_left.trans (tsupport_dpart A i wd f)).trans (A.σ_supp i)
  rw [integral_eq_chart A i _ hc hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (A.ch i).target
  · simp only [Atlas.ext0, Set.indicator_of_mem hz]
    rw [dpart_hat A wd f hz, dpart_hat A wd g hz, wt_eq' A hz]
    ring
  · simp only [Atlas.ext0, Set.indicator_of_notMem hz, wt_zero_of_not_target A hz, zero_mul]

/-- KEY lemma applied to `c * dpart g`. -/
theorem integral_c_dpart {c g : M → ℝ} (hc : Continuous c) (hg : A.Smooth g) (i : A.ι) {j : ℕ}
    (wd : Fin j → Fin 2) :
    A.integral (fun x => c x * A.dpart i wd g x) =
      ∫ z, (A.ch i).target.indicator
        (fun z => c ((A.ch i).symm z) * sh A i z * A.dens i z) z * dw wd (A.hat i g) z := by
  have hcc : Continuous (fun x => c x * A.dpart i wd g x) := hc.mul (dpart_cont A hg i wd)
  have hs : tsupport (fun x => c x * A.dpart i wd g x) ⊆ (A.ch i).source :=
    (tsupport_mul_subset_right.trans (tsupport_dpart A i wd g)).trans (A.σ_supp i)
  rw [integral_eq_chart A i _ hcc hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ (A.ch i).target
  · simp only [Atlas.ext0, Set.indicator_of_mem hz]
    rw [dpart_hat A wd g hz]
    ring
  · simp only [Atlas.ext0, Set.indicator_of_notMem hz, zero_mul]

theorem wt_dw_integrable {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) (i : A.ι) {j : ℕ}
    (wd : Fin j → Fin 2) :
    Integrable (fun z => A.wt i z * (dw wd (A.hat i f) z * dw wd (A.hat i g) z)) := by
  apply integrable_of_on (A.ch i).open_target (Kc_compact A i) (Kc_sub A i)
  · exact (wt_cont A i).continuousOn.mul
      ((dw_contDiffOn (A.ch i).open_target (hf i) wd).continuousOn.mul
        (dw_contDiffOn (A.ch i).open_target (hg i) wd).continuousOn)
  · intro z hz; rw [wt_zero' A i hz, zero_mul]

/-- The derivative of the energy as a sum over charts, orders and words. -/
theorem denergy_split (n : ℕ) {f g : M → ℝ} (hf : A.Smooth f) (hg : A.Smooth g) :
    (∑ i, ∫ z, A.wt i z * ∑ j ∈ Finset.range (n + 1),
      2 * ∑ wd : Fin j → Fin 2, dw wd (A.hat i f) z * dw wd (A.hat i g) z) =
    ∑ i, ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin 2,
      2 * A.integral (fun x => A.dpart i wd f x * A.dpart i wd g x) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun z => A.wt i z * ∑ j ∈ Finset.range (n + 1),
      2 * ∑ wd : Fin j → Fin 2, dw wd (A.hat i f) z * dw wd (A.hat i g) z) =
      fun z => ∑ j ∈ Finset.range (n + 1), ∑ wd : Fin j → Fin 2,
        2 * (A.wt i z * (dw wd (A.hat i f) z * dw wd (A.hat i g) z)) := by
    funext z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun wd _ => ?_
    ring
  rw [e, integral_finset_sum _ fun j _ => integrable_finset_sum _ fun wd _ =>
    (wt_dw_integrable A hf hg i wd).const_mul 2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun wd _ => (wt_dw_integrable A hf hg i wd).const_mul 2]
  refine Finset.sum_congr rfl fun wd _ => ?_
  rw [integral_const_mul, integral_dpart_mul A hf hg i wd]

/-- The commutator identity: moving `J` from one factor to the other. -/
theorem jcomm_identity {ε : ℝ} (hε : 0 < ε) {f h : M → ℝ} (hf : A.Smooth f) (hh : A.Smooth h)
    (i : A.ι) {j : ℕ} (wd : Fin j → Fin 2) :
    A.integral (fun x => A.dpart i wd f x * A.dpart i wd (A.J ε h) x) =
      A.integral (fun x => A.dpart i wd (A.J ε f) x * A.dpart i wd h x) -
      A.integral (fun x => (A.dpart i wd (A.J ε f) x - A.J ε (A.dpart i wd f) x) *
        A.dpart i wd h x) +
      A.integral (fun x => A.dpart i wd f x *
        (A.dpart i wd (A.J ε h) x - A.J ε (A.dpart i wd h) x)) := by
  have hfc := smooth_cont A hf
  have hhc := smooth_cont A hh
  have hJf := J_smooth A hε f hfc
  have hJh := J_smooth A hε h hhc
  have ca := dpart_cont A hf i wd
  have cb := dpart_cont A hh i wd
  have cu := dpart_cont A hJf i wd
  have cg := dpart_cont A hJh i wd
  have cJa := J_continuous A hε _ ca
  have cJb := J_continuous A hε _ cb
  -- ∫ a g' = ∫ a Jb + ∫ a (g' - Jb)
  have e1 : A.integral (fun x => A.dpart i wd f x * A.dpart i wd (A.J ε h) x) =
      A.integral (fun x => A.dpart i wd f x * A.J ε (A.dpart i wd h) x) +
      A.integral (fun x => A.dpart i wd f x *
        (A.dpart i wd (A.J ε h) x - A.J ε (A.dpart i wd h) x)) := by
    have := int_add' A (fun x => A.dpart i wd f x * A.J ε (A.dpart i wd h) x)
      (fun x => A.dpart i wd f x * (A.dpart i wd (A.J ε h) x - A.J ε (A.dpart i wd h) x))
      (ca.mul cJb) (ca.mul (cg.sub cJb))
    rw [← this]
    congr 1; funext x; ring
  -- ∫ a Jb = ∫ Ja b
  have e2 : A.integral (fun x => A.dpart i wd f x * A.J ε (A.dpart i wd h) x) =
      A.integral (fun x => A.J ε (A.dpart i wd f) x * A.dpart i wd h x) :=
    (J_symm A hε _ _ ca cb).symm
  -- ∫ Ja b = ∫ u' b - ∫ (u' - Ja) b
  have e3 : A.integral (fun x => A.J ε (A.dpart i wd f) x * A.dpart i wd h x) =
      A.integral (fun x => A.dpart i wd (A.J ε f) x * A.dpart i wd h x) -
      A.integral (fun x => (A.dpart i wd (A.J ε f) x - A.J ε (A.dpart i wd f) x) *
        A.dpart i wd h x) := by
    have := int_sub' A (fun x => A.dpart i wd (A.J ε f) x * A.dpart i wd h x)
      (fun x => (A.dpart i wd (A.J ε f) x - A.J ε (A.dpart i wd f) x) * A.dpart i wd h x)
      (cu.mul cb) ((cu.sub cJa).mul cb)
    rw [← this]
    congr 1; funext x; ring
  rw [e1, e2, e3]

theorem wt_hs2_integrable {w : M → ℝ} (hw : A.Smooth w) (i : A.ι) (k : ℕ) :
    Integrable (fun z => A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i w) z) := by
  apply integrable_of_on (A.ch i).open_target (Kc_compact A i) (Kc_sub A i)
  · exact (wt_cont A i).continuousOn.mul (continuousOn_finsetSum _ fun j _ =>
      hs2_continuousOn (A.ch i).open_target (hw i) j)
  · intro z hz; rw [wt_zero' A i hz, zero_mul]

/-- A pointwise linear comparison of the integrands gives a comparison of energies. -/
theorem energy_le_lin {h w : M → ℝ} (hw : A.Smooth w) {k k' : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hpt : ∀ i, ∀ z ∈ Kc A i, ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i h) z ≤
      D * (1 + ∑ j ∈ Finset.range (k' + 1), hs2 j (A.hat i w) z)) :
    A.energy k h ≤ D * ((∑ i, ∫ z, A.wt i z) + A.energy k' w) := by
  unfold Atlas.energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have i1 := wt_integrable A i
  have i2 := wt_hs2_integrable A hw i k'
  have e : D * ((∫ z, A.wt i z) + ∫ z, A.wt i z * ∑ j ∈ Finset.range (k' + 1),
      hs2 j (A.hat i w) z) = ∫ z, D * (A.wt i z + A.wt i z * ∑ j ∈ Finset.range (k' + 1),
      hs2 j (A.hat i w) z) := by
    rw [integral_const_mul, MeasureTheory.integral_add i1 i2]
  rw [e]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_)
    ((i1.add i2).const_mul D) (Filter.Eventually.of_forall fun z => ?_)
  · exact mul_nonneg (wt_nonneg' A i z) (Finset.sum_nonneg fun j _ => hs2_nonneg _ _ _)
  · show A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i h) z ≤
      D * (A.wt i z + A.wt i z * ∑ j ∈ Finset.range (k' + 1), hs2 j (A.hat i w) z)
    by_cases hz : z ∈ Kc A i
    · have := mul_le_mul_of_nonneg_left (hpt i z hz) (wt_nonneg' A i z)
      calc A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i h) z
          ≤ A.wt i z * (D * (1 + ∑ j ∈ Finset.range (k' + 1), hs2 j (A.hat i w) z)) := this
        _ = D * (A.wt i z + A.wt i z * ∑ j ∈ Finset.range (k' + 1), hs2 j (A.hat i w) z) := by
            ring
    · simp [wt_zero' A i hz]

/-- The tame energy bound for the nonlinearity. -/
theorem F_energy_tame (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k : ℝ)
    (n s₀ m₀ : ℕ) (hs : s₀ + 2 ≤ m₀) (hn : n + 1 ≤ 2 * s₀) (hs₂ : 2 ≤ s₀) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ w : M → ℝ, A.Smooth w → A.energy m₀ w ≤ R →
      A.energy (n - 1) (Fx A P K k w) ≤ C * (1 + A.energy (n + 1) w) := by
  obtain ⟨L, hL0, hL⟩ := low_bound A s₀ m₀ hs R
  obtain ⟨B, hB0, hB⟩ := coef_bound A P hK n
  obtain ⟨CF, hCF, hF⟩ := F_bound s₀ hL0 hB0 k (n - 1) (by omega)
  set CF' := CF * (1 + (s₀ + 1) * L) with hCF'
  have hCF'0 : 0 ≤ CF' := by positivity
  set D := ((n : ℝ) + 1) * (2 ^ n * (CF' ^ 2 * (2 * ((n : ℝ) + 1 + 1) * 2 ^ (n + 1)))) with hD
  have hD0 : 0 ≤ D := by positivity
  set W := ∑ i, ∫ z, A.wt i z with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ =>
    MeasureTheory.integral_nonneg fun z => wt_nonneg' A i z
  refine ⟨D * (W + 1), by positivity, ?_⟩
  intro w hw hR
  have key := energy_le_lin A hw (h := Fx A P K k w) (k := n - 1) (k' := n + 1) hD0 ?_
  · have hE := energy_nonneg A (n + 1) w
    calc A.energy (n - 1) (Fx A P K k w) ≤ D * (W + A.energy (n + 1) w) := key
      _ ≤ D * (W + 1) * (1 + A.energy (n + 1) w) := by
          have : W + A.energy (n + 1) w ≤ (W + 1) * (1 + A.energy (n + 1) w) := by nlinarith
          calc D * (W + A.energy (n + 1) w) ≤ D * ((W + 1) * (1 + A.energy (n + 1) w)) :=
                mul_le_mul_of_nonneg_left this hD0
            _ = _ := by ring
  intro i z hz
  have hzT := Kc_sub A i hz
  have e : A.hat i (Fx A P K k w) =ᶠ[𝓝 z] Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w) := by
    filter_upwards [(A.ch i).open_target.mem_nhds hzT] with y hy
    exact Fx_chart A P hP K k hw i hy
  have hlow := hL w hw hR i z hz
  have hS := one_add_Sd_sq_le (n + 1) (A.hat i w) z
  set Q := 1 + ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (A.hat i w) z with hQ
  have hQ0 : 0 ≤ Q := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (n + 1 + 1)) =>
      hs2_nonneg j (A.hat i w) z
    linarith
  have hj : ∀ j ∈ Finset.range (n - 1 + 1), hs2 j (A.hat i (Fx A P K k w)) z ≤
      2 ^ n * (CF' ^ 2 * (2 * ((n : ℝ) + 1 + 1) * 2 ^ (n + 1))) * Q := by
    intro j hj
    have hj' : j ≤ n - 1 := by simp at hj; omega
    rw [hs2_congr e]
    have h1 := hF _ (A.ch i).open_target _ _ _ (coef_ok A P hK i) _ (hw i) z hzT
      (fun i' hi' => hB i z hz i' (by omega)) hlow j hj'
    have hSn := Sd_nonneg (n + 1) (A.hat i w) z
    have h2 : Sd (j + 2) (A.hat i w) z ≤ (s₀ + 1) * L + Sd (n + 1) (A.hat i w) z := by
      rcases Nat.lt_or_ge (n + 1) (j + 2) with hjn | hjn
      · have : Sd (j + 2) (A.hat i w) z ≤ (s₀ + 1) * L :=
          Sd_le_of_low (by omega) (A.hat i w) z hlow
        linarith
      · have := Sd_mono hjn (A.hat i w) z
        have : 0 ≤ ((s₀ : ℝ) + 1) * L := by positivity
        linarith
    have h3 : nD j (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w)) z ≤
        CF' * (1 + Sd (n + 1) (A.hat i w) z) := by
      refine h1.trans ?_
      show CF * (1 + Sd (j + 2) (A.hat i w) z) ≤
        CF * (1 + (s₀ + 1) * L) * (1 + Sd (n + 1) (A.hat i w) z)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCF
      have : 0 ≤ ((s₀ : ℝ) + 1) * L := by positivity
      nlinarith
    have h4 := hs2_le_norm j (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w)) z
    have h5 : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have h6 : nD j (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w)) z ^ 2 ≤
        CF' ^ 2 * (1 + Sd (n + 1) (A.hat i w) z) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (nD_nonneg _ _ _) h3 2
    have h7 : CF' ^ 2 * (1 + Sd (n + 1) (A.hat i w) z) ^ 2 ≤
        CF' ^ 2 * (2 * ((n : ℝ) + 1 + 1) * 2 ^ (n + 1) * Q) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have e2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [e2] at hS
      exact hS
    calc hs2 j (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w)) z
        ≤ 2 ^ j * ‖iteratedFDeriv ℝ j (Ff k (ca A P i) (cb A P i) (A.hat i K)
          (A.hat i w)) z‖ ^ 2 := h4
      _ ≤ 2 ^ n * (CF' ^ 2 * (2 * ((n : ℝ) + 1 + 1) * 2 ^ (n + 1) * Q)) := by
          apply mul_le_mul h5 (h6.trans h7) (sq_nonneg _) (by positivity)
      _ = 2 ^ n * (CF' ^ 2 * (2 * ((n : ℝ) + 1 + 1) * 2 ^ (n + 1))) * Q := by ring
  calc ∑ j ∈ Finset.range (n - 1 + 1), hs2 j (A.hat i (Fx A P K k w)) z
      ≤ ∑ _j ∈ Finset.range (n - 1 + 1),
          2 ^ n * (CF' ^ 2 * (2 * ((n : ℝ) + 1 + 1) * 2 ^ (n + 1))) * Q :=
        Finset.sum_le_sum hj
    _ = ((n - 1 + 1 : ℕ) : ℝ) * (2 ^ n * (CF' ^ 2 * (2 * ((n : ℝ) + 1 + 1) * 2 ^ (n + 1))) * Q) := by
        simp
    _ ≤ ((n : ℝ) + 1) * (2 ^ n * (CF' ^ 2 * (2 * ((n : ℝ) + 1 + 1) * 2 ^ (n + 1))) * Q) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : n - 1 + 1 ≤ n + 1 := by omega
        exact_mod_cast this
    _ = D * Q := by rw [hD]; ring

end B1
end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
