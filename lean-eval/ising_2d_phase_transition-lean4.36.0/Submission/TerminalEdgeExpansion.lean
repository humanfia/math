import Submission.TerminalMatching

open scoped BigOperators

namespace Submission.TerminalEdgeExpansion

open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorCombinatorics Submission.ExteriorPfaffian
open Submission.PfaffianEdges Submission.TerminalExpansion
open Submission.TerminalMatrix Submission.TerminalPfaffian

abbrev TerminalGraphEdge (L : ℕ) [NeZero L] :=
  (IsingSite L × Fin 6) ⊕ Submission.Helpers.IsingBond L

def terminalGraphEdgeStart {L : ℕ} [NeZero L] :
    TerminalGraphEdge L → Terminal L
  | Sum.inl pk => (pk.1, (localPair pk.2).1)
  | Sum.inr e => terminalBondStart e

def terminalGraphEdgeEnd {L : ℕ} [NeZero L] :
    TerminalGraphEdge L → Terminal L
  | Sum.inl pk => (pk.1, (localPair pk.2).2)
  | Sum.inr e => terminalBondEnd e

def terminalGraphEdgeWeight {L : ℕ} [NeZero L]
    (i : Fin 4) (t : ℝ) : TerminalGraphEdge L → ℝ
  | Sum.inl _ => 1
  | Sum.inr e => t * terminalBondSign i e

def terminalGraphEdgeIndexStart {L : ℕ} [NeZero L]
    (e : TerminalGraphEdge L) : Fin (2 * (2 * L ^ 2)) :=
  terminalFinEquiv L (terminalGraphEdgeStart e)

def terminalGraphEdgeIndexEnd {L : ℕ} [NeZero L]
    (e : TerminalGraphEdge L) : Fin (2 * (2 * L ^ 2)) :=
  terminalFinEquiv L (terminalGraphEdgeEnd e)

theorem terminalGraphEdgeStart_ne_end {L : ℕ} [NeZero L]
    (e : TerminalGraphEdge L) :
    terminalGraphEdgeStart e ≠ terminalGraphEdgeEnd e := by
  cases e with
  | inl pk =>
      rcases pk with ⟨p, k⟩
      fin_cases k <;>
        norm_num [terminalGraphEdgeStart, terminalGraphEdgeEnd, localPair]
  | inr e =>
      exact TerminalMatrix.terminalBondStart_ne_end e

theorem terminalGraphEdgeIndexStart_ne_end {L : ℕ} [NeZero L]
    (e : TerminalGraphEdge L) :
    terminalGraphEdgeIndexStart e ≠ terminalGraphEdgeIndexEnd e :=
  (terminalFinEquiv L).injective.ne
    (terminalGraphEdgeStart_ne_end e)

noncomputable def terminalGraphEdgeMatrix
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (e : TerminalGraphEdge L) :
    Matrix (Fin (2 * (2 * L ^ 2))) (Fin (2 * (2 * L ^ 2))) ℝ :=
  orientedEdgeMatrix (terminalGraphEdgeIndexStart e)
    (terminalGraphEdgeIndexEnd e) (terminalGraphEdgeWeight i t e)

noncomputable def terminalGraphEdgeForm
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (e : TerminalGraphEdge L) :
    ExteriorAlgebra ℝ
      (Coordinate (Fin (2 * (2 * L ^ 2)))) :=
  terminalGraphEdgeWeight i t e •
    edgeWedge (terminalGraphEdgeIndexStart e)
      (terminalGraphEdgeIndexEnd e)

noncomputable def terminalGraphEdgeUnitForm
    (L : ℕ) [NeZero L] (e : TerminalGraphEdge L) :
    ExteriorAlgebra ℝ
      (Coordinate (Fin (2 * (2 * L ^ 2)))) :=
  edgeWedge (terminalGraphEdgeIndexStart e)
    (terminalGraphEdgeIndexEnd e)

noncomputable def terminalGraphEdgeList
    (L : ℕ) [NeZero L] : List (TerminalGraphEdge L) :=
  (Finset.univ : Finset (TerminalGraphEdge L)).sort (· < ·)

noncomputable def terminalGraphEdgeFormList
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    List (ExteriorAlgebra ℝ
      (Coordinate (Fin (2 * (2 * L ^ 2))))) :=
  (terminalGraphEdgeList L).map (terminalGraphEdgeForm L i t)

@[simp]
theorem terminalGraphEdgeList_toFinset (L : ℕ) [NeZero L] :
    (terminalGraphEdgeList L).toFinset =
      (Finset.univ : Finset (TerminalGraphEdge L)) := by
  simp [terminalGraphEdgeList]

theorem terminalGraphEdgeList_nodup (L : ℕ) [NeZero L] :
    (terminalGraphEdgeList L).Nodup := by
  exact Finset.nodup_sort _ _

def terminalSelectedEdgeList
    (L : ℕ) [NeZero L] (S : Finset (TerminalGraphEdge L)) :
    List (TerminalGraphEdge L) :=
  (terminalGraphEdgeList L).filter (· ∈ S)

def terminalGraphEndpointList
    (L : ℕ) [NeZero L] (es : List (TerminalGraphEdge L)) :
    List (Fin (2 * (2 * L ^ 2))) :=
  es.flatMap fun e =>
    [terminalGraphEdgeIndexStart e, terminalGraphEdgeIndexEnd e]

def IsTerminalMatching
    (L : ℕ) [NeZero L] (S : Finset (TerminalGraphEdge L)) : Prop :=
  (terminalGraphEndpointList L (terminalSelectedEdgeList L S)).Nodup

noncomputable instance instDecidableIsTerminalMatching
    (L : ℕ) [NeZero L] (S : Finset (TerminalGraphEdge L)) :
    Decidable (IsTerminalMatching L S) :=
  Classical.propDecidable _

noncomputable def terminalMatchingSign
    (L : ℕ) [NeZero L] (S : Finset (TerminalGraphEdge L)) : ℝ :=
  topCoefficient
    (listSubsetProduct (terminalGraphEdgeUnitForm L)
      (terminalGraphEdgeList L) S)

noncomputable def terminalSelectionWeight
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (S : Finset (TerminalGraphEdge L)) : ℝ :=
  ((terminalSelectedEdgeList L S).map
    (terminalGraphEdgeWeight i t)).prod

@[simp]
theorem terminalSelectedEdgeList_toFinset
    (L : ℕ) [NeZero L] (S : Finset (TerminalGraphEdge L)) :
    (terminalSelectedEdgeList L S).toFinset = S := by
  ext e
  simp [terminalSelectedEdgeList]

theorem terminalSelectedEdgeList_nodup
    (L : ℕ) [NeZero L] (S : Finset (TerminalGraphEdge L)) :
    (terminalSelectedEdgeList L S).Nodup :=
  (terminalGraphEdgeList_nodup L).filter _

theorem terminalSelectionWeight_eq_prod
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (S : Finset (TerminalGraphEdge L)) :
    terminalSelectionWeight L i t S =
      ∏ e ∈ S, terminalGraphEdgeWeight i t e := by
  rw [terminalSelectionWeight, ← List.prod_toFinset
    (terminalGraphEdgeWeight i t) (terminalSelectedEdgeList_nodup L S)]
  rw [terminalSelectedEdgeList_toFinset]

theorem terminalSelectionWeight_eq_external
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (S : Finset (TerminalGraphEdge L)) :
    terminalSelectionWeight L i t S =
      t ^ S.toRight.card *
        ∏ e ∈ S.toRight, terminalBondSign i e := by
  rw [terminalSelectionWeight_eq_prod,
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [terminalGraphEdgeWeight, Finset.prod_const_one, one_mul]
  rw [Finset.prod_mul_distrib]
  simp

theorem terminalGraphEdgeForm_prod
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (es : List (TerminalGraphEdge L)) :
    (es.map (terminalGraphEdgeForm L i t)).prod =
      (es.map (terminalGraphEdgeWeight i t)).prod •
        (es.map (terminalGraphEdgeUnitForm L)).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      simp [terminalGraphEdgeForm, terminalGraphEdgeUnitForm,
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

theorem listSubsetProduct_terminalGraphEdgeForm
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (S : Finset (TerminalGraphEdge L)) :
    listSubsetProduct (terminalGraphEdgeForm L i t)
        (terminalGraphEdgeList L) S =
      terminalSelectionWeight L i t S •
        listSubsetProduct (terminalGraphEdgeUnitForm L)
          (terminalGraphEdgeList L) S := by
  exact terminalGraphEdgeForm_prod L i t (terminalSelectedEdgeList L S)

theorem terminalGraphUnitForm_prod_eq_endpoint_prod
    (L : ℕ) [NeZero L] (es : List (TerminalGraphEdge L)) :
    (es.map (terminalGraphEdgeUnitForm L)).prod =
      ((terminalGraphEndpointList L es).map fun x =>
        ExteriorAlgebra.ι ℝ (coordinateBasis x)).prod := by
  induction es with
  | nil => simp [terminalGraphEndpointList]
  | cons e es ih =>
      simp [terminalGraphEndpointList, terminalGraphEdgeUnitForm,
        edgeWedge, ih, mul_assoc]

@[simp]
theorem terminalGraphEndpointList_length
    (L : ℕ) [NeZero L] (es : List (TerminalGraphEdge L)) :
    (terminalGraphEndpointList L es).length = 2 * es.length := by
  induction es with
  | nil => simp [terminalGraphEndpointList]
  | cons e es ih =>
      simp [terminalGraphEndpointList, ih]

@[simp]
theorem terminalSelectedEdgeList_length
    (L : ℕ) [NeZero L] (S : Finset (TerminalGraphEdge L)) :
    (terminalSelectedEdgeList L S).length = S.card := by
  rw [← List.toFinset_card_of_nodup
    (terminalSelectedEdgeList_nodup L S)]
  rw [terminalSelectedEdgeList_toFinset]

theorem terminalGraphEndpointList_mem_all_of_card
    (L : ℕ) [NeZero L] (S : Finset (TerminalGraphEdge L))
    (hmatching : IsTerminalMatching L S)
    (hcard : S.card = 2 * L ^ 2) :
    ∀ x : Fin (2 * (2 * L ^ 2)),
      x ∈ terminalGraphEndpointList L (terminalSelectedEdgeList L S) := by
  let endpoints :=
    terminalGraphEndpointList L (terminalSelectedEdgeList L S)
  have hendpointsCard :
      endpoints.toFinset.card = 2 * (2 * L ^ 2) := by
    rw [List.toFinset_card_of_nodup hmatching]
    simp [endpoints, hcard]
  have huniv : endpoints.toFinset =
      (Finset.univ : Finset (Fin (2 * (2 * L ^ 2)))) := by
    apply Finset.eq_univ_of_card
    simpa using hendpointsCard
  intro x
  rw [← List.mem_toFinset, huniv]
  simp

theorem terminalMatchingSign_sq
    (L : ℕ) [NeZero L] (S : Finset (TerminalGraphEdge L))
    (hmatching : IsTerminalMatching L S)
    (hcard : S.card = 2 * L ^ 2) :
    terminalMatchingSign L S ^ 2 = 1 := by
  let endpoints :=
    terminalGraphEndpointList L (terminalSelectedEdgeList L S)
  have hlength :
      endpoints.length = 2 * (2 * L ^ 2) := by
    simp [endpoints, hcard]
  have hall :
      ∀ x : Fin (2 * (2 * L ^ 2)), x ∈ endpoints :=
    terminalGraphEndpointList_mem_all_of_card L S hmatching hcard
  let endpointEquiv :
      Fin (2 * (2 * L ^ 2)) ≃ Fin (2 * (2 * L ^ 2)) :=
    (finCongr hlength).symm.trans
      (hmatching.getEquivOfForallMemList endpoints hall)
  have hproduct :
      ((endpoints.map fun x =>
          ExteriorAlgebra.ι ℝ (coordinateBasis x)).prod) =
        ExteriorAlgebra.ιMulti ℝ (2 * (2 * L ^ 2))
          (coordinateBasis ∘ endpointEquiv) := by
    rw [ExteriorAlgebra.ιMulti_apply]
    change
      (endpoints.map fun x =>
          ExteriorAlgebra.ι ℝ (coordinateBasis x)).prod =
        (List.ofFn fun i =>
          ExteriorAlgebra.ι ℝ
            (coordinateBasis (endpointEquiv i))).prod
    congr 1
    rw [← List.ofFn_get endpoints]
    apply List.ofFn_inj.2
    intro i
    simp [endpointEquiv]
  rw [terminalMatchingSign, terminalGraphUnitForm_prod_eq_endpoint_prod]
  change
    topCoefficient
      ((endpoints.map fun x =>
        ExteriorAlgebra.ι ℝ (coordinateBasis x)).prod) ^ 2 = 1
  rw [hproduct]
  exact topCoefficient_ιMulti_equiv_sq endpointEquiv

theorem terminalGraphUnitForm_prod_eq_zero_of_not_nodup
    (L : ℕ) [NeZero L] (es : List (TerminalGraphEdge L))
    (h : ¬(terminalGraphEndpointList L es).Nodup) :
    (es.map (terminalGraphEdgeUnitForm L)).prod = 0 := by
  rw [terminalGraphUnitForm_prod_eq_endpoint_prod]
  let endpoints := terminalGraphEndpointList L es
  have hnotinj :
      ¬Function.Injective
        (fun k : Fin endpoints.length =>
          coordinateBasis (endpoints.get k)) := by
    intro hinj
    apply h
    rw [List.nodup_iff_injective_get]
    intro a b hab
    exact hinj (congrArg coordinateBasis hab)
  have hι :=
    ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
      (R := ℝ)
      (v := fun k : Fin endpoints.length =>
        coordinateBasis (endpoints.get k)) hnotinj
  rw [ExteriorAlgebra.ιMulti_apply] at hι
  simpa [endpoints] using hι

theorem listSubsetProduct_unit_eq_zero_of_not_matching
    (L : ℕ) [NeZero L] (S : Finset (TerminalGraphEdge L))
    (h : ¬IsTerminalMatching L S) :
    listSubsetProduct (terminalGraphEdgeUnitForm L)
        (terminalGraphEdgeList L) S = 0 := by
  exact terminalGraphUnitForm_prod_eq_zero_of_not_nodup L
    (terminalSelectedEdgeList L S) h

theorem topCoefficient_edgeSet_eq_weight_mul_sign
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (S : Finset (TerminalGraphEdge L)) :
    topCoefficient
        (listSubsetProduct (terminalGraphEdgeForm L i t)
          (terminalGraphEdgeList L) S) =
      terminalSelectionWeight L i t S * terminalMatchingSign L S := by
  rw [listSubsetProduct_terminalGraphEdgeForm,
    topCoefficient_smul]
  rfl

theorem topCoefficient_edgeSet_eq_zero_of_not_matching
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (S : Finset (TerminalGraphEdge L))
    (h : ¬IsTerminalMatching L S) :
    topCoefficient
        (listSubsetProduct (terminalGraphEdgeForm L i t)
          (terminalGraphEdgeList L) S) = 0 := by
  rw [listSubsetProduct_terminalGraphEdgeForm,
    listSubsetProduct_unit_eq_zero_of_not_matching L S h]
  simp

theorem terminalFinMatrix_eq_sum_graphEdgeMatrix
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    terminalFinMatrix L i t =
      ∑ e : TerminalGraphEdge L, terminalGraphEdgeMatrix L i t e := by
  rw [terminalFinMatrix, terminalMatrix_eq_local_add_external,
    terminalLocalMatrix_eq_sum_edges,
    terminalExternalMatrix_eq_sum_edges]
  rw [Fintype.sum_sum_type]
  simp only [terminalGraphEdgeMatrix, terminalGraphEdgeIndexStart,
    terminalGraphEdgeIndexEnd, terminalGraphEdgeWeight,
    terminalGraphEdgeStart, terminalGraphEdgeEnd]
  simp_rw [Matrix.reindex_add, Matrix.reindex_sum,
    reindex_orientedEdgeMatrix]

theorem skewTwoForm_terminalFinMatrix_eq_sum_graphEdgeForm
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    skewTwoForm (terminalFinMatrix L i t) =
      ∑ e : TerminalGraphEdge L, terminalGraphEdgeForm L i t e := by
  rw [terminalFinMatrix_eq_sum_graphEdgeMatrix, skewTwoForm_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact skewTwoForm_orientedEdgeMatrix
    (terminalGraphEdgeIndexStart_ne_end e)
    (terminalGraphEdgeWeight i t e)

theorem terminalGraphEdgeForm_sq
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (e : TerminalGraphEdge L) :
    terminalGraphEdgeForm L i t e ^ 2 = 0 := by
  simpa [terminalGraphEdgeForm, edgeWedge, vectorWedge] using
    smul_vectorWedge_sq (terminalGraphEdgeWeight i t e)
      (coordinateBasis (terminalGraphEdgeIndexStart e))
      (coordinateBasis (terminalGraphEdgeIndexEnd e))

theorem terminalGraphEdgeForm_comm
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (e f : TerminalGraphEdge L) :
    Commute (terminalGraphEdgeForm L i t e)
      (terminalGraphEdgeForm L i t f) := by
  simpa [terminalGraphEdgeForm, edgeWedge, vectorWedge] using
    smul_vectorWedge_comm
      (terminalGraphEdgeWeight i t e)
      (terminalGraphEdgeWeight i t f)
      (coordinateBasis (terminalGraphEdgeIndexStart e))
      (coordinateBasis (terminalGraphEdgeIndexEnd e))
      (coordinateBasis (terminalGraphEdgeIndexStart f))
      (coordinateBasis (terminalGraphEdgeIndexEnd f))

theorem terminalGraphEdgeFormList_pairwise
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    (terminalGraphEdgeFormList L i t).Pairwise Commute := by
  rw [terminalGraphEdgeFormList]
  induction terminalGraphEdgeList L with
  | nil => simp
  | cons e l ih =>
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro x hx
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
      exact terminalGraphEdgeForm_comm L i t e f

theorem terminalGraphEdgeFormList_sq
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ)
    (x : ExteriorAlgebra ℝ
      (Coordinate (Fin (2 * (2 * L ^ 2)))))
    (hx : x ∈ terminalGraphEdgeFormList L i t) :
    x ^ 2 = 0 := by
  rw [terminalGraphEdgeFormList] at hx
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  exact terminalGraphEdgeForm_sq L i t e

theorem terminalGraphEdgeFormList_sum
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    (terminalGraphEdgeFormList L i t).sum =
      skewTwoForm (terminalFinMatrix L i t) := by
  rw [terminalGraphEdgeFormList, List.sum_map,
    terminalGraphEdgeList, Finset.sum_coe_sort]
  exact (skewTwoForm_terminalFinMatrix_eq_sum_graphEdgeForm L i t).symm

theorem terminalPfaffian_eq_topCoefficient_sublists
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    terminalPfaffian L i t =
      topCoefficient
        (((terminalGraphEdgeFormList L i t).sublistsLen (2 * L ^ 2)).map
          List.prod).sum := by
  rw [terminalPfaffian, Submission.PfaffianGaussian.finSkewPfaffian,
    skewPfaffian, topExteriorCoefficient_eq_topCoefficient]
  change
    topCoefficient (skewTwoForm (terminalFinMatrix L i t) ^ (2 * L ^ 2)) /
        (((2 * L ^ 2).factorial : ℕ) : ℝ) = _
  rw [← terminalGraphEdgeFormList_sum]
  rw [list_sum_pow_eq_factorial_nsmul_sum_sublistsLen_prod
    (terminalGraphEdgeFormList L i t)
    (terminalGraphEdgeFormList_sq L i t)
    (terminalGraphEdgeFormList_pairwise L i t)
    (2 * L ^ 2)]
  rw [topCoefficient_nsmul]
  simp [nsmul_eq_mul]

theorem terminalPfaffian_eq_sum_edgeSets
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    terminalPfaffian L i t =
      ∑ S ∈ (Finset.univ :
          Finset (TerminalGraphEdge L)).powersetCard (2 * L ^ 2),
        topCoefficient
          (listSubsetProduct (terminalGraphEdgeForm L i t)
            (terminalGraphEdgeList L) S) := by
  rw [terminalPfaffian, Submission.PfaffianGaussian.finSkewPfaffian,
    skewPfaffian, topExteriorCoefficient_eq_topCoefficient]
  change
    topCoefficient (skewTwoForm (terminalFinMatrix L i t) ^ (2 * L ^ 2)) /
        (((2 * L ^ 2).factorial : ℕ) : ℝ) = _
  rw [← terminalGraphEdgeFormList_sum]
  rw [list_sum_pow_eq_factorial_nsmul_elementary]
  · rw [topCoefficient_nsmul]
    simp only [terminalGraphEdgeFormList]
    rw [elementary_map_eq_sum_powersetCard
      (terminalGraphEdgeForm L i t) (2 * L ^ 2)
      (terminalGraphEdgeList L) (terminalGraphEdgeList_nodup L)]
    rw [terminalGraphEdgeList_toFinset]
    simp only [topCoefficient_finset_sum, nsmul_eq_mul]
    field_simp
  · exact terminalGraphEdgeFormList_sq L i t
  · exact terminalGraphEdgeFormList_pairwise L i t

end Submission.TerminalEdgeExpansion
