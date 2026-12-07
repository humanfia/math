import Mathlib

namespace Submission.Obl.SphereFlow__PIC__adapted_frame_model

open scoped BigOperators

/-- Extend a coordinate orthonormal four-frame to a square orthogonal matrix. -/
theorem extend_frame {n : ℕ} (hn : 4 ≤ n) (e : Fin 4 → Fin n → ℝ)
    (he : ∀ c d, ∑ i, e c i * e d i = if c = d then 1 else 0) :
    ∃ u : Fin n → Fin n → ℝ,
      (∀ c : Fin 4, u (Fin.castLE hn c) = e c) ∧
      (∀ i j, ∑ a, u i a * u j a = if i = j then 1 else 0) ∧
      (∀ a b, ∑ i, u i a * u i b = if a = b then 1 else 0) := by
  classical
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i =>
    if hi : i.val < 4 then WithLp.toLp 2 (e ⟨i.val, hi⟩) else 0
  let s : Set (Fin n) := {i | i.val < 4}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ (v i.val) (v j.val) = _
    have hi : i.val.val < 4 := i.property
    have hj : j.val.val < 4 := j.property
    simp only [v, hi, hj, dite_true, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    rw [show (∑ x, e ⟨j.val.val, j.property⟩ x * e ⟨i.val.val, i.property⟩ x) =
      if (⟨j.val.val, j.property⟩ : Fin 4) = ⟨i.val.val, i.property⟩ then 1 else 0
      from he _ _]
    congr 1
    simp only [Fin.ext_iff, Subtype.ext_iff]
    exact propext eq_comm
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n))
  refine ⟨fun i => b i, ?_, ?_, ?_⟩
  · intro c
    have h := hb (Fin.castLE hn c) c.isLt
    simpa [v, c.isLt] using congrArg (fun x : EuclideanSpace ℝ (Fin n) => ⇑x) h
  · intro i j
    have h := b.orthonormal
    rw [orthonormal_iff_ite] at h
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h i j
  · intro a c
    have h := b.sum_inner_mul_inner
      (EuclideanSpace.single a 1) (EuclideanSpace.single c 1)
    simpa [PiLp.inner_apply, RCLike.inner_apply, PiLp.single_apply,
      mul_comm, eq_comm] using h

end Submission.Obl.SphereFlow__PIC__adapted_frame_model
