import Mathlib

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

/-- Extend two prescribed orthonormal vectors to a full orthonormal basis. -/
theorem extend_orthonormal_pair
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = Module.finrank ℝ V) (i j : ι) (hij : i ≠ j)
    (u v : V) (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
    ∃ b : OrthonormalBasis ι ℝ V, b i = u ∧ b j = v := by
  classical
  let e : ι → V := fun k => if k = i then u else if k = j then v else 0
  have hei : e i = u := by simp [e]
  have hej : e j = v := by simp [e, hij.symm]
  have he : Orthonormal ℝ (({i, j} : Set ι).domRestrict e) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.1 = i ∨ a.1 = j := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using a.2
    have hb : b.1 = i ∨ b.1 = j := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using b.2
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have hab : a = b := Subtype.ext (ha.trans hb.symm)
      rw [ite_eq_left hab]
      change inner ℝ (e a.1) (e b.1) = 1
      rw [ha, hb, hei]
      exact hu
    · have hab : a ≠ b := fun hab => hij (ha.symm.trans ((congrArg Subtype.val hab).trans hb))
      rw [ite_eq_right hab]
      change inner ℝ (e a.1) (e b.1) = 0
      rw [ha, hb, hei, hej]
      exact huv
    · have hab : a ≠ b := fun hab => hij.symm (ha.symm.trans ((congrArg Subtype.val hab).trans hb))
      rw [ite_eq_right hab]
      change inner ℝ (e a.1) (e b.1) = 0
      rw [ha, hb, hei, hej]
      exact (real_inner_comm u v).trans huv
    · have hab : a = b := Subtype.ext (ha.trans hb.symm)
      rw [ite_eq_left hab]
      change inner ℝ (e a.1) (e b.1) = 1
      rw [ha, hb, hej]
      exact hv
  obtain ⟨b, hb⟩ := he.exists_orthonormalBasis_extension_of_card_eq hcard.symm
  exact ⟨b, (hb i (by simp)).trans hei, (hb j (by simp)).trans hej⟩

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
