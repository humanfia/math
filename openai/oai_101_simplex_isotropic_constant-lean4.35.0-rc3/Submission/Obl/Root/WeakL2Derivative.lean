import Submission.Obl.Root.WeakHilbertLimit
import Submission.Obl.Root.DifferenceTest
import Submission.Obl.Entropy__linear_transport_limit.L2Limit

/-! Gaussian weak L2 derivatives from finite-difference energy bounds. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.WeakL2Derivative

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

/-- The norm of an L2 equivalence class is the scalar square integral. -/
lemma norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x, (f x)^2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    Submission.Obl.Entropy__linear_transport_limit.toLp_norm_sq hf

/-- Inner products of scalar L2 classes are ordinary integral pairings. -/
lemma inner_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f z : α → ℝ} (hf : MemLp f 2 μ) (hz : MemLp z 2 μ) :
    inner ℝ (hf.toLp f) (hz.toLp z) = ∫ x, f x*z x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hz.coeFn_toLp] with x hx hz
  simp [hx,hz,mul_comm]

/-- A uniformly bounded family of directional difference quotients has a
Gaussian weak L2 derivative with the same square-integral bound. -/
theorem exists_of_difference_quotients {f : E → ℝ}
    (hf : LocallyIntegrable f volume) (v : E) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ t : ℝ, t ≠ 0 → MemLp (fun x => (f (x+t • v)-f x)/t) 2 γ)
    (hbound : ∀ t : ℝ, t ≠ 0 →
      (∫ x, ((f (x+t • v)-f x)/t)^2 ∂γ) ≤ C) :
    ∃ g : E → ℝ, MemLp g 2 γ ∧ (∫ x, (g x)^2 ∂γ) ≤ C ∧
      ∀ z : E → ℝ, ContDiff ℝ 1 z → HasCompactSupport z →
        (∫ x, g x*z x ∂γ) =
          ∫ x, f x*(inner ℝ x v*z x-fderiv ℝ z x v) ∂γ := by
  let τ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hτ (n : ℕ) : τ n ≠ 0 := by dsimp [τ]; positivity
  let d (n : ℕ) (x : E) : ℝ := (f (x+τ n • v)-f x)/τ n
  have hd (n : ℕ) : MemLp (d n) 2 γ := hL (τ n) (hτ n)
  let u (n : ℕ) : Lp ℝ 2 γ := (hd n).toLp (d n)
  have hu (n : ℕ) : ‖u n‖ ≤ Real.sqrt C := by
    apply (Real.le_sqrt (norm_nonneg _) hC).mpr
    rw [norm_toLp_sq (hd n)]
    exact hbound (τ n) (hτ n)
  let T := {z : E → ℝ // ContDiff ℝ 1 z ∧ HasCompactSupport z}
  have hz (z : T) : MemLp z.1 2 γ :=
    z.2.1.continuous.memLp_of_hasCompactSupport z.2.2
  let Z (z : T) : Lp ℝ 2 γ := (hz z).toLp z.1
  let L (z : T) : ℝ := ∫ x, f x*(inner ℝ x v*z.1 x-fderiv ℝ z.1 x v) ∂γ
  have ht : Tendsto τ atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hτ⟩
  have hp (z : T) : Tendsto (fun n => inner ℝ (u n) (Z z)) atTop (𝓝 (L z)) := by
    have hh := (DifferenceTest.gaussian_pairing_tendsto hf z.2.1 z.2.2 v).comp ht
    simpa only [u,Z,inner_toLp,Function.comp_def,d,L] using hh
  obtain ⟨g,hg,hpair⟩ := WeakHilbertLimit.exists_representative hu hp
  refine ⟨g, Lp.memLp g, ?_, ?_⟩
  · have hnorm : ‖g‖^2 ≤ C := (Real.le_sqrt (norm_nonneg _) hC).mp hg
    have he : ‖g‖^2 = ∫ x, (g x)^2 ∂γ := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        Submission.Obl.Entropy__linear_transport_limit.L2_norm_sq g
    rwa [he] at hnorm
  · intro z hzs hzK
    have hh := hpair (⟨z,hzs,hzK⟩ : T)
    rw [L2.inner_def] at hh
    convert! hh using 1
    apply integral_congr_ae
    filter_upwards [(hz (⟨z,hzs,hzK⟩ : T)).coeFn_toLp] with x hx
    change g x*z x = inner ℝ (g x) ((Z (⟨z,hzs,hzK⟩ : T)) x)
    rw [hx]
    simp [mul_comm]

/-- A quadratic finite-difference bound supplies the quotient hypotheses. -/
theorem exists_of_difference_energy {f : E → ℝ}
    (hf : LocallyIntegrable f volume) (v : E) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ t : ℝ, MemLp (fun x => f (x+t • v)-f x) 2 γ)
    (hbound : ∀ t : ℝ,
      (∫ x, (f (x+t • v)-f x)^2 ∂γ) ≤ C*t^2) :
    ∃ g : E → ℝ, MemLp g 2 γ ∧ (∫ x, (g x)^2 ∂γ) ≤ C ∧
      ∀ z : E → ℝ, ContDiff ℝ 1 z → HasCompactSupport z →
        (∫ x, g x*z x ∂γ) =
          ∫ x, f x*(inner ℝ x v*z x-fderiv ℝ z x v) ∂γ := by
  apply exists_of_difference_quotients hf v hC
  · intro t _
    simpa only [div_eq_mul_inv,mul_comm] using (hL t).const_mul t⁻¹
  · intro t ht
    simp_rw [div_pow]
    rw [integral_div]
    exact (div_le_iff₀ (sq_pos_of_ne_zero ht)).mpr (hbound t)

end Submission.Obl.Root.WeakL2Derivative
