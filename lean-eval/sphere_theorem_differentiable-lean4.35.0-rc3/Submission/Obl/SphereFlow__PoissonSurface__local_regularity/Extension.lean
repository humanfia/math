import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.Ellipticity

open Set
open scoped Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplying a locally smooth function by a globally smooth function whose
closed support stays in the smooth domain gives a globally smooth function. -/
theorem contDiff_cutoff_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set E} (hU : IsOpen U) {f : E → V} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχU : tsupport χ ⊆ U) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => χ y • f y) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hχU hx)))
  · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

/-- Extending a coefficient field by a constant outside a cutoff preserves
smoothness and uniform ellipticity wherever the cutoff is supported. -/
theorem elliptic_cutoff_extension
    {U : Set E} (hU : IsOpen U)
    {A : E → (E →L[ℝ] ℝ) →L[ℝ] E} (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    {B : (E →L[ℝ] ℝ) →L[ℝ] E} {c : ℝ}
    (hB : ∀ ℓ : E →L[ℝ] ℝ, c * ‖ℓ‖ ^ 2 ≤ ℓ (B ℓ))
    {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχU : tsupport χ ⊆ U)
    (hχrange : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (hell : ∀ y ∈ tsupport χ, ∀ ℓ : E →L[ℝ] ℝ,
      c * ‖ℓ‖ ^ 2 ≤ ℓ (A y ℓ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => χ y • A y + (1 - χ y) • B) ∧
      (∀ y (ℓ : E →L[ℝ] ℝ),
        c * ‖ℓ‖ ^ 2 ≤ ℓ ((χ y • A y + (1 - χ y) • B) ℓ)) ∧
      (∀ y, χ y = 1 → χ y • A y + (1 - χ y) • B = A y) := by
  let : IsBoundedSMul ℝ ((E →L[ℝ] ℝ) →L[ℝ] E) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := (E →L[ℝ] ℝ) →L[ℝ] E)
  have hconst : ContDiff ℝ (⊤ : ℕ∞) (fun y : E => (1 - χ y) • B) := by
    exact (contDiff_const.sub hχ).smul contDiff_const
  refine ⟨(contDiff_cutoff_smul hU hA hχ hχU).add hconst, ?_, ?_⟩
  · intro y ℓ
    by_cases hy : y ∈ tsupport χ
    · have h₁ := mul_le_mul_of_nonneg_left (hell y hy ℓ) (hχrange y).1
      have h₂ := mul_le_mul_of_nonneg_left (hB ℓ) (sub_nonneg.mpr (hχrange y).2)
      simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
      nlinarith
    · simpa [image_eq_zero_of_notMem_tsupport hy] using hB ℓ
  · intro y hy
    simp [hy]

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
