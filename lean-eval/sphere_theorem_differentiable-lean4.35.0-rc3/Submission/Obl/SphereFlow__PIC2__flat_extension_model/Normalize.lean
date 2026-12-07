import Mathlib

namespace Submission.Obl.SphereFlow__PIC2__flat_extension_model

/-- Complete an orthogonal tuple, including zero entries, to a scaled orthonormal tuple. -/
theorem orthogonal_four_normalize {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hn : 4 ≤ Module.finrank ℝ E) (v : Fin 4 → E)
    (hv : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = 0) :
    ∃ e : Fin 4 → E, Orthonormal ℝ e ∧ ∀ i, v i = ‖v i‖ • e i := by
  classical
  let m := Module.finrank ℝ E
  let f : Fin m → E := fun i =>
    if hi : i.val < 4 then ‖v ⟨i.val, hi⟩‖⁻¹ • v ⟨i.val, hi⟩ else 0
  have hfn (i : Fin m) (hi : f i ≠ 0) : ‖f i‖ = 1 := by
    dsimp [f] at hi ⊢
    split_ifs at hi ⊢ with hi4
    · have hz : v ⟨i.val, hi4⟩ ≠ 0 := by intro hz; simp [hz] at hi
      simp [norm_smul, norm_ne_zero_iff.mpr hz]
    · exact (hi rfl).elim
  have hfo (i j : Fin m) (hij : i ≠ j) : inner ℝ (f i) (f j) = 0 := by
    dsimp [f]
    split_ifs with hi hj hj
    · have hij' : (⟨i.val, hi⟩ : Fin 4) ≠ ⟨j.val, hj⟩ :=
        fun h => hij (Fin.ext (congrArg (fun k : Fin 4 => k.val) h))
      simp [inner_smul_left, inner_smul_right, hv _ _ hij']
    all_goals simp
  let s : Set (Fin m) := {i | f i ≠ 0}
  have hs : Orthonormal ℝ (s.domRestrict f) := by
    exact ⟨fun i => hfn i i.property, fun i j hij =>
      hfo i j (fun h => hij (Subtype.ext h))⟩
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp [m])
  refine ⟨fun i => b (i.castLE hn), b.orthonormal.comp _ (Fin.castLE_injective hn), ?_⟩
  intro i
  by_cases hi : v i = 0
  · simp [hi]
  have hfi : f (i.castLE hn) = ‖v i‖⁻¹ • v i := by simp [f]
  have hf0 : f (i.castLE hn) ≠ 0 := by
    rw [hfi]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hi)) hi
  change v i = ‖v i‖ • b (i.castLE hn)
  rw [hb _ hf0, hfi, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hi), one_smul]

end Submission.Obl.SphereFlow__PIC2__flat_extension_model
