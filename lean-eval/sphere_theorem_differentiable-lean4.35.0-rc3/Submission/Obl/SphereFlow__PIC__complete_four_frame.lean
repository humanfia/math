import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC.complete_four_frame`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC__complete_four_frame`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC__complete_four_frame/`
belong to this obligation.
-/

theorem Submission.SphereFlow.PIC.complete_four_frame : ∀ (n : ℕ) (hn : 4 ≤ n) (e : Fin 4 → Fin n → ℝ), (∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) → ∃ u : Fin n → Fin n → ℝ, (∀ c : Fin 4, u (Fin.castLE hn c) = e c) ∧ (∀ i j, ∑ a, u i a * u j a = if i = j then 1 else 0) ∧ (∀ a b, ∑ i, u i a * u i b = if a = b then 1 else 0) := by
  classical
  intro n hn e he
  -- Keep the prescribed vectors at the first four indices when extending the family.
  let s : Set (Fin n) := {i | i.val < 4}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i =>
    if h : i.val < 4 then WithLp.toLp 2 (e ⟨i.val, h⟩) else 0
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val.val < 4 := i.property
    have hj : j.val.val < 4 := j.property
    change inner ℝ (v i.val) (v j.val) = _
    simp only [v, dite_eq_left hi, dite_eq_left hj]
    rw [EuclideanSpace.inner_toLp_toLp]
    simpa [dotProduct, mul_comm, Fin.ext_iff, Subtype.ext_iff] using
      he ⟨i.val.val, hi⟩ ⟨j.val.val, hj⟩
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n))
  refine ⟨fun i => (b i).ofLp, ?_, ?_, ?_⟩
  · intro c
    have hc : Fin.castLE hn c ∈ s := c.isLt
    have hbc := hb (Fin.castLE hn c) hc
    simpa [v, Fin.castLE, c.isLt] using congrArg WithLp.ofLp hbc
  · intro i j
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using b.inner_eq_ite i j
  · intro a c
    -- Apply the orthonormal basis identity to two standard coordinate vectors.
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply, eq_comm] using
      b.sum_inner_mul_inner (EuclideanSpace.single a 1) (EuclideanSpace.single c 1)
