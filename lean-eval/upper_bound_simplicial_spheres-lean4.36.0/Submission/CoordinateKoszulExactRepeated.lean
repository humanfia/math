import Submission.CoordinateKoszulExactCore

open BigOperators

namespace Submission.Helpers.FaceRing

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {K : PreAbstractSimplicialComplex V}

attribute [local instance] Classical.propDecidable

lemma repeatedComponent_homotopy
    (K : PreAbstractSimplicialComplex V)
    (α : Multiset V) (v : V) (hvα : 2 ≤ α.count v)
    (r p : ℕ)
    (x : RawKoszulMultidegreeComponent K (r + 1) (p + 1) α) :
    rawKoszulMultidegreeComponentBoundary K r (p + 1) α
          (repeatedComponentHomotopy K α v hvα r (p + 1) x) +
        repeatedComponentHomotopy K α v hvα (r + 1) p
          (rawKoszulMultidegreeComponentBoundary K (r + 1) p α x) =
      x := by
  apply Subtype.ext
  funext I
  ext m
  change
    bigradedKoszulBoundary K coordinateCoefficients r (p + 1)
          (repeatedKoszulHomotopy K α v hvα r (p + 1) x.1) I m +
        repeatedKoszulHomotopy K α v hvα (r + 1) p
          (bigradedKoszulBoundary K coordinateCoefficients
            (r + 1) p x.1) I m =
      x.1 I m
  rw [bigradedKoszulBoundary_apply,
    repeatedKoszulHomotopy_apply]
  have hcoeffI (g : V → Piece K (r + 1)) :
      ((∑ i, g i) : Piece K (r + 1)) m = ∑ i, g i m := by
    simpa only [Finset.sum_apply] using
      congrFun (Finsupp.coe_finsetSum Finset.univ g) m
  rw [hcoeffI]
  simp only [mulLinear_coordinateCoefficients]
  let fI : V → ℚ := fun i =>
    if hiI : i ∉ (I : Finset V) then
      insertWedgeSign I i *
        (if him : i ∈ m.1 then
          repeatedKoszulHomotopy K α v hvα r (p + 1) x.1
            (insertWedgeIndex I i hiI)
            (eraseFaceMonomial K m i him)
        else 0)
    else 0
  have htermI (i : V) :
      ((if hiI : i ∉ (I : Finset V) then
          insertWedgeSign I i •
            mulVertex K i r
              (repeatedKoszulHomotopy K α v hvα r (p + 1) x.1
                (insertWedgeIndex I i hiI))
        else 0) : Piece K (r + 1)) m = fI i := by
    by_cases hiI : i ∉ (I : Finset V)
    · simp only [dif_pos hiI, fI, Finsupp.smul_apply,
        smul_eq_mul, mulVertex_apply]
    · simp only [dif_neg hiI, fI, Finsupp.zero_apply]
  simp_rw [htermI]
  change (∑ i, fI i) + _ = _
  have hsumI :
      (∑ i, fI i) =
        ∑ i ∈ Finset.univ.filter (fun i => i ∉ (I : Finset V)),
          fI i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _hi hiFilter
    have hiI : ¬i ∉ (I : Finset V) := by
      intro hiI
      exact hiFilter (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiI⟩)
    simp [fI, hiI]
  rw [hsumI]
  by_cases hvI : v ∈ (I : Finset V)
  · rw [dif_pos hvI]
    by_cases htotal : rawKoszulMultidegree I m = α
    · rw [dif_pos htotal]
      let J : Set.powersetCard V p := eraseWedgeIndex I v hvI
      let t : FaceMonomial K (r + 2) :=
        repeatedConsMonomial α v hvα I m hvI htotal
      have hvJ : v ∉ (J : Finset V) := by
        simp [J]
      have hIJ : insertWedgeIndex J v hvJ = I :=
        insertWedgeIndex_eraseWedgeIndex I v hvI
      have hvt : v ∈ t.1 := by
        simp [t]
      have hsourceV :
          eraseFaceMonomial K t v hvt = m := by
        exact eraseFaceMonomial_repeatedConsMonomial
          α v hvα I m hvI htotal
      let S : Finset V :=
        Finset.univ.filter fun i => i ∉ (J : Finset V)
      let fJ : V → ℚ := fun i =>
        if hiJ : i ∉ (J : Finset V) then
          insertWedgeSign J i *
            (if hit : i ∈ t.1 then
              x.1 (insertWedgeIndex J i hiJ)
                (eraseFaceMonomial K t i hit)
            else 0)
        else 0
      have hboundaryJ :
          bigradedKoszulBoundary K coordinateCoefficients
              (r + 1) p x.1 J t = ∑ i, fJ i := by
        rw [bigradedKoszulBoundary_apply]
        have hcoeffJ (g : V → Piece K (r + 2)) :
            ((∑ i, g i) : Piece K (r + 2)) t = ∑ i, g i t := by
          simpa only [Finset.sum_apply] using
            congrFun (Finsupp.coe_finsetSum Finset.univ g) t
        rw [hcoeffJ]
        simp only [mulLinear_coordinateCoefficients]
        apply Finset.sum_congr rfl
        intro i _hi
        by_cases hiJ : i ∉ (J : Finset V)
        · simp only [dif_pos hiJ, fJ, Finsupp.smul_apply,
            smul_eq_mul, mulVertex_apply]
        · simp only [dif_neg hiJ, fJ, Finsupp.zero_apply]
      rw [hboundaryJ]
      change
        (∑ i ∈ Finset.univ.filter (fun i => i ∉ (I : Finset V)),
            fI i) +
          insertWedgeSign J v * (∑ i, fJ i) =
        x.1 I m
      have hsumJ :
          (∑ i, fJ i) = ∑ i ∈ S, fJ i := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _hi hiS
        have hiJ : ¬i ∉ (J : Finset V) := by
          intro hiJ
          exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ⟩)
        simp [fJ, hiJ]
      rw [hsumJ]
      have hvS : v ∈ S := by
        simp [S, hvJ]
      have hSerase :
          S.erase v =
            Finset.univ.filter fun i => i ∉ (I : Finset V) := by
        have hJmem (i : V) :
            i ∈ (J : Finset V) ↔
              i ∈ (I : Finset V) ∧ i ≠ v := by
          dsimp only [J]
          exact mem_eraseWedgeIndex_iff I v i hvI
        ext i
        simp only [S, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and, hJmem]
        constructor
        · rintro ⟨hiv, hiJ⟩ hiI
          exact hiJ ⟨hiI, hiv⟩
        · intro hiI
          refine ⟨?_, ?_⟩
          · intro hiv
            subst i
            exact hiI hvI
          · rintro ⟨hiI', _hiv⟩
            exact hiI hiI'
      rw [← Finset.sum_erase_add S fJ hvS, hSerase]
      have hfJv :
          fJ v = insertWedgeSign J v * x.1 I m := by
        simp only [fJ, dif_pos hvJ, dif_pos hvt, hIJ, hsourceV]
      rw [hfJv]
      have hsignV :
          insertWedgeSign J v * insertWedgeSign J v = 1 := by
        rw [insertWedgeSign, ← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [mul_add, ← mul_assoc, hsignV, one_mul]
      suffices
          (∑ i ∈ Finset.univ.filter (fun i => i ∉ (I : Finset V)),
              fI i) +
            insertWedgeSign J v *
              (∑ i ∈ Finset.univ.filter (fun i => i ∉ (I : Finset V)),
                fJ i) = 0 by
        linarith
      rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i hi
      have hiI : i ∉ (I : Finset V) :=
        (Finset.mem_filter.mp hi).2
      have hiv : i ≠ v := fun h => hiI (h.symm ▸ hvI)
      have hiJ : i ∉ (J : Finset V) := by
        intro hiJ
        exact hiI ((mem_eraseWedgeIndex_iff I v i hvI).mp hiJ).1
      simp only [fI, fJ, dif_pos hiI, dif_pos hiJ]
      by_cases him : i ∈ m.1
      · have hit : i ∈ t.1 := by
          simp [t, hiv, him]
        rw [dif_pos him, dif_pos hit,
          repeatedKoszulHomotopy_apply]
        have hvInsert :
            v ∈
              (insertWedgeIndex I i hiI : Finset V) := by
          simpa only [insertWedgeIndex, Finset.mem_insert] using
            (Or.inr hvI : v = i ∨ v ∈ (I : Finset V))
        rw [dif_pos hvInsert]
        have hdegree :=
          rawKoszulMultidegree_erase_insert K I i hiI m him
        have hsource :
            rawKoszulMultidegree
                (insertWedgeIndex I i hiI)
                (eraseFaceMonomial K m i him) = α :=
          hdegree.symm.trans htotal
        rw [dif_pos hsource]
        have hindex :=
          eraseWedgeIndex_insert_other I i v hiI hvI
        rw [hindex]
        have hmonomial :=
          repeatedConsMonomial_erase_other
            α v hvα I m hvI htotal i hiI him hsource
        rw [hmonomial]
        let y : ℚ :=
          x.1 (insertWedgeIndex J i hiJ)
            (eraseFaceMonomial K t i hit)
        change
          insertWedgeSign I i *
                (insertWedgeSign (insertWedgeIndex J i hiJ) v * y) +
              insertWedgeSign J v * (insertWedgeSign J i * y) = 0
        have hsignI :
            insertWedgeSign I i =
              insertWedgeSign (insertWedgeIndex J v hvJ) i := by
          rw [hIJ]
        rw [hsignI]
        have hcross := insertWedgeSign_cross J i v hiJ hvJ hiv
        calc
          insertWedgeSign (insertWedgeIndex J v hvJ) i *
                  (insertWedgeSign (insertWedgeIndex J i hiJ) v * y) +
                insertWedgeSign J v * (insertWedgeSign J i * y) =
              (insertWedgeSign (insertWedgeIndex J v hvJ) i *
                    insertWedgeSign (insertWedgeIndex J i hiJ) v +
                  insertWedgeSign J v * insertWedgeSign J i) * y := by
            ring
          _ = 0 := by rw [hcross]; ring
      · have hit : i ∉ t.1 := by
          simp [t, hiv, him]
        rw [dif_neg him, dif_neg hit]
        simp
    · rw [dif_neg htotal]
      have hxfix :=
        (mem_rawKoszulMultidegreeComponent_iff
          K (r + 1) (p + 1) α x.1).mp x.2
      have hxcoord := congrArg (fun y => y I m) hxfix
      rw [rawKoszulMultidegreeProjection_apply,
        if_neg htotal] at hxcoord
      rw [← hxcoord]
      simp only [add_zero]
      apply Finset.sum_eq_zero
      intro i hi
      have hiI : i ∉ (I : Finset V) :=
        (Finset.mem_filter.mp hi).2
      simp only [fI, dif_pos hiI]
      by_cases him : i ∈ m.1
      · rw [dif_pos him, repeatedKoszulHomotopy_apply]
        have hvInsert :
            v ∈
              (insertWedgeIndex I i hiI : Finset V) := by
          simpa only [insertWedgeIndex, Finset.mem_insert] using
            (Or.inr hvI : v = i ∨ v ∈ (I : Finset V))
        rw [dif_pos hvInsert]
        have hdegree :=
          rawKoszulMultidegree_erase_insert K I i hiI m him
        rw [dif_neg (fun h => htotal (hdegree.trans h))]
        simp
      · rw [dif_neg him]
        simp
  · rw [dif_neg hvI, add_zero]
    by_cases htotal : rawKoszulMultidegree I m = α
    · have hvm :=
        mem_monomial_of_repeated_rawMultidegree_not_wedge
          α v hvα I m hvI htotal
      rw [Finset.sum_eq_single v]
      · simp only [fI, dif_pos hvI, dif_pos hvm,
          repeatedKoszulHomotopy_apply]
        have hvInsert :
            v ∈
              (insertWedgeIndex I v hvI : Finset V) := by
          simpa only [insertWedgeIndex, Finset.mem_insert] using
            (Or.inl rfl : v = v ∨ v ∈ (I : Finset V))
        rw [dif_pos hvInsert]
        have hdegree :=
          rawKoszulMultidegree_erase_insert K I v hvI m hvm
        have hsource :
            rawKoszulMultidegree
                (insertWedgeIndex I v hvI)
                (eraseFaceMonomial K m v hvm) = α :=
          hdegree.symm.trans htotal
        rw [dif_pos hsource,
          eraseWedgeIndex_insert_self,
          repeatedConsMonomial_eraseFaceMonomial]
        have hsign :
            insertWedgeSign I v * insertWedgeSign I v = (1 : ℚ) := by
          rw [insertWedgeSign, ← pow_add, ← two_mul, pow_mul]
          norm_num
        rw [← mul_assoc, hsign, one_mul]
      · intro i hi hiv
        have hiI : i ∉ (I : Finset V) :=
          (Finset.mem_filter.mp hi).2
        simp only [fI, dif_pos hiI]
        by_cases him : i ∈ m.1
        · rw [dif_pos him, repeatedKoszulHomotopy_apply]
          rw [dif_neg]
          · simp
          · simpa only [insertWedgeIndex, Finset.mem_insert,
              not_or] using And.intro (Ne.symm hiv) hvI
        · rw [dif_neg him]
          simp
      · simp [hvI]
    · have hxfix :=
        (mem_rawKoszulMultidegreeComponent_iff
          K (r + 1) (p + 1) α x.1).mp x.2
      have hxcoord := congrArg (fun y => y I m) hxfix
      rw [rawKoszulMultidegreeProjection_apply,
        if_neg htotal] at hxcoord
      rw [← hxcoord]
      apply Finset.sum_eq_zero
      intro i hi
      have hiI : i ∉ (I : Finset V) :=
        (Finset.mem_filter.mp hi).2
      simp only [fI, dif_pos hiI]
      by_cases him : i ∈ m.1
      · rw [dif_pos him, repeatedKoszulHomotopy_apply]
        by_cases hiv : i = v
        · subst i
          have hdegree :=
            rawKoszulMultidegree_erase_insert K I v hvI m him
          have hvInsert :
              v ∈ (insertWedgeIndex I v hvI : Finset V) := by
            simpa only [insertWedgeIndex, Finset.mem_insert] using
              (Or.inl rfl : v = v ∨ v ∈ (I : Finset V))
          rw [dif_pos hvInsert, dif_neg
            (fun h => htotal (hdegree.trans h))]
          simp
        · rw [dif_neg (by
            simpa only [insertWedgeIndex, Finset.mem_insert,
              not_or] using And.intro (Ne.symm hiv) hvI)]
          simp
      · rw [dif_neg him]
        simp

lemma range_repeatedComponentBoundary_eq_ker
    (K : PreAbstractSimplicialComplex V)
    {r p : ℕ} (α : Multiset V) (v : V)
    (hvα : 2 ≤ α.count v) :
    LinearMap.range
        (rawKoszulMultidegreeComponentBoundary K r (p + 1) α) =
      LinearMap.ker
        (rawKoszulMultidegreeComponentBoundary K (r + 1) p α) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    exact bigradedKoszulBoundary_sq
      K coordinateCoefficients r p y.1
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    refine
      ⟨repeatedComponentHomotopy K α v hvα r (p + 1) x, ?_⟩
    have hhomotopy :=
      repeatedComponent_homotopy K α v hvα r p x
    rw [hx, map_zero, add_zero] at hhomotopy
    exact hhomotopy

end

end Submission.Helpers.FaceRing
