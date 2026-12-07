import Mathlib

namespace Submission.Lib.GaugePatching

open Set

/-- In finite dimension the distance to the kernel of a linear map is controlled
by the norm of its value, uniformly over the domain. -/
private theorem close_to_ker {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : E →ₗ[ℝ] F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : E,
      ∃ b : E, D b = 0 ∧ ‖a - b‖ ≤ C * ‖D a‖ := by
  obtain ⟨S, hS⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let T : D.range →L[ℝ] E := S.toContinuousLinearMap
  refine ⟨‖T‖, T.opNorm_nonneg, fun a ↦ ?_⟩
  let y := D.rangeRestrict a
  have hright : D (S y) = D a := congrArg Subtype.val (DFunLike.congr_fun hS y)
  refine ⟨a - S y, by rw [map_sub, hright, sub_self], ?_⟩
  simpa [T, y] using (T.le_opNorm (D.rangeRestrict a))

/-- Adjust the constants of local primitives on a finite cover. Each patch has
an active set of potential functions. Their pairwise differences oscillate by
at most L from prescribed constants on that patch. The adjusted constants make
the differences agree exactly across patches and increase the bound by a fixed factor. -/
theorem correct_patch_constants {M ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : κ → Set M) (active : κ → Set ι) :
    ∃ C > (0 : ℝ), ∀ (g : ι → M → ℝ) (a : κ → ι → ℝ) (L : ℝ), 0 ≤ L →
      (∀ k x, x ∈ U k → ∀ i ∈ active k, ∀ j ∈ active k,
        |(g i x - g j x) - (a k i - a k j)| ≤ L) →
      ∃ b : κ → ι → ℝ,
        (∀ k l, (U k ∩ U l).Nonempty → ∀ i ∈ active k ∩ active l,
          ∀ j ∈ active k ∩ active l, b k i - b k j = b l i - b l j) ∧
        ∀ k x, x ∈ U k → ∀ i ∈ active k, ∀ j ∈ active k,
          |(g i x - g j x) - (b k i - b k j)| ≤ C*L := by
  classical
  let T := {t : (κ × κ) × (ι × ι) // (U t.1.1 ∩ U t.1.2).Nonempty ∧
    t.2.1 ∈ active t.1.1 ∩ active t.1.2 ∧ t.2.2 ∈ active t.1.1 ∩ active t.1.2}
  let D : (κ → ι → ℝ) →ₗ[ℝ] (T → ℝ) := {
    toFun := fun a t ↦ (a t.1.1.1 t.1.2.1 - a t.1.1.1 t.1.2.2) -
      (a t.1.1.2 t.1.2.1 - a t.1.1.2 t.1.2.2)
    map_add' := fun a b ↦ by ext t; simp; ring
    map_smul' := fun c a ↦ by ext t; simp; ring }
  obtain ⟨C, hC, hker⟩ := close_to_ker D
  refine ⟨1+4*C, by positivity, ?_⟩
  intro g a L hL h
  have hDa : ‖D a‖ ≤ 2*L := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro ⟨⟨⟨k,l⟩,⟨i,j⟩⟩, ⟨x,hxk,hxl⟩, hi, hj⟩
    change |(a k i - a k j) - (a l i - a l j)| ≤ 2*L
    have hk := abs_le.mp (h k x hxk i hi.1 j hj.1)
    have hl := abs_le.mp (h l x hxl i hi.2 j hj.2)
    rw [abs_le]; constructor <;> linarith
  obtain ⟨b, hb, hbound⟩ := hker a
  have hpt (k : κ) (i : ι) : |a k i-b k i| ≤ C*(2*L) := by
    change ‖(a-b) k i‖ ≤ _
    exact (norm_le_pi_norm ((a-b) k) i).trans ((norm_le_pi_norm (a-b) k).trans
      (hbound.trans (mul_le_mul_of_nonneg_left hDa hC)))
  refine ⟨b, ?_, ?_⟩
  · intro k l hkl i hi j hj
    exact sub_eq_zero.mp (congrFun hb (⟨((k,l),(i,j)), hkl, hi, hj⟩ : T))
  · intro k x hx i hi j hj
    have h1 := abs_le.mp (h k x hx i hi j hj)
    have h2 := abs_le.mp (hpt k i)
    have h3 := abs_le.mp (hpt k j)
    rw [abs_le]
    constructor <;> linarith

end Submission.Lib.GaugePatching
