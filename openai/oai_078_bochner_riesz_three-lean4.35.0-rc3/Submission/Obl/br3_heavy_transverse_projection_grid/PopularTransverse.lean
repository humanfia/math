import Submission.Obl.br3_heavy_transverse_projection_grid.Family

namespace Submission.Obl.br3_heavy_transverse_projection_grid

/-- Two uses of the intersection-energy estimate choose transverse anchors and a
large family of large common intersections. `bad a` encodes the indices that
are too close to the first anchor. -/
theorem popular_transverse_triples {I X : Type*} [DecidableEq I] [DecidableEq X]
    (S : Finset I) (P : Finset X) (F : I → Finset X) (bad : I → Finset I)
    {q : ℝ} (hq : 0 < q) (hS : S.Nonempty) (hP : P.Nonempty)
    (hsub : ∀ i ∈ S, F i ⊆ P)
    (hsize : ∀ i ∈ S, q * (P.card : ℝ) ≤ ((F i).card : ℝ))
    (hbad : ∀ i ∈ S, ((S ∩ bad i).card : ℝ) ≤ (q ^ 2 / 4) * S.card) :
    ∃ a ∈ S, ∃ b ∈ S, b ∉ bad a ∧
      ∃ U ⊆ S, U.Nonempty ∧
        (q ^ 6 / 32) * (S.card : ℝ) ≤ (U.card : ℝ) ∧
        ∀ i ∈ U, (q ^ 4 / 8) * (P.card : ℝ) ≤ ((F a ∩ F b ∩ F i).card : ℝ) := by
  classical
  letI : Nonempty ↥S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  obtain ⟨a, T, hT, hTsize, hTinter⟩ := SP.popular_family_intersections
    (fun i : S => F i) P hq hP (fun i => hsub i i.2) (fun i => hsize i i.2)
  let T' := T.image (fun i : S => (i : I))
  have hT'card : T'.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hT'S : T' ⊆ S := by
    rintro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact j.2
  have hT'large : (q ^ 2 / 2) * (S.card : ℝ) ≤ (T'.card : ℝ) := by
    simpa only [Fintype.card_coe, hT'card] using hTsize
  have hT'good (i : I) (hi : i ∈ T') :
      (q ^ 2 / 2) * (P.card : ℝ) ≤ ((F a ∩ F i).card : ℝ) := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hTinter j hj
  let V := T' \ bad a
  have hVsub : V ⊆ S := (Finset.sdiff_subset).trans hT'S
  have hVlarge : (q ^ 2 / 4) * (S.card : ℝ) ≤ (V.card : ℝ) := by
    have hcover : T' ⊆ V ∪ (S ∩ bad a) := by
      intro i hi
      by_cases hb : i ∈ bad a
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hT'S hi, hb⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hb⟩)
    have hc : (T'.card : ℝ) ≤ (V.card : ℝ) + ((S ∩ bad a).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have hb := hbad a a.2
    linarith
  have hScard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hV : V.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (mul_pos (by positivity : 0 < q ^ 2 / 4) hScard).trans_le hVlarge
  letI : Nonempty ↥V := ⟨⟨hV.choose, hV.choose_spec⟩⟩
  obtain ⟨b, W, hW, hWsize, hWinter⟩ := SP.popular_family_intersections
    (fun i : V => F a ∩ F i) P (by positivity : 0 < q ^ 2 / 2) hP
    (fun i => Finset.inter_subset_left.trans (hsub a a.2))
    (fun i => hT'good i (Finset.mem_sdiff.mp i.2).1)
  let U := W.image (fun i : V => (i : I))
  have hUcard : U.card = W.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hUsub : U ⊆ S := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hVsub j.2
  refine ⟨a, a.2, b, hVsub b.2, (Finset.mem_sdiff.mp b.2).2, U, hUsub, hW.image _, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hVlarge (by positivity : 0 ≤ (q ^ 2 / 2) ^ 2 / 2)
    rw [Fintype.card_coe] at hWsize
    calc
      (q ^ 6 / 32) * (S.card : ℝ) =
          ((q ^ 2 / 2) ^ 2 / 2) * ((q ^ 2 / 4) * (S.card : ℝ)) := by ring
      _ ≤ ((q ^ 2 / 2) ^ 2 / 2) * (V.card : ℝ) := hmul
      _ ≤ (W.card : ℝ) := hWsize
      _ = _ := by rw [hUcard]
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have heq : (F a ∩ F b) ∩ (F a ∩ F j) = F a ∩ F b ∩ F j := by
      ext x
      simp only [Finset.mem_inter]
      tauto
    have hh := hWinter j hj
    rw [heq] at hh
    convert hh using 1 <;> ring

end Submission.Obl.br3_heavy_transverse_projection_grid
