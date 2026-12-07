import Submission.Helpers

open scoped BigOperators Topology
open MeasureTheory ProbabilityTheory Filter

namespace Submission.Walks

noncomputable def pathWeight {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    (internalCount : ℕ) → Fin n → Fin n →
      (Fin internalCount → Fin n) → R
  | 0, start, finish, _ => A start finish
  | internalCount + 1, start, finish, internalVertices =>
      pathWeight A internalCount start (internalVertices (Fin.last internalCount))
          (Fin.init internalVertices) *
        A (internalVertices (Fin.last internalCount)) finish

theorem pow_succ_apply_eq_sum_pathWeight {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (internalCount : ℕ) (start finish : Fin n) :
    (A ^ (internalCount + 1)) start finish =
      ∑ internalVertices : Fin internalCount → Fin n,
        pathWeight A internalCount start finish internalVertices := by
  induction internalCount generalizing start finish with
  | zero =>
      simp [pathWeight]
  | succ internalCount inductionHypothesis =>
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [inductionHypothesis, Finset.sum_mul]
      have init_snoc (lastVertex : Fin n) (initialVertices : Fin internalCount → Fin n) :
          Fin.init ((Fin.snocEquiv (fun _ : Fin (internalCount + 1) => Fin n))
            (lastVertex, initialVertices)) = initialVertices := by
        exact congrArg Prod.snd
          ((Fin.snocEquiv (fun _ : Fin (internalCount + 1) => Fin n)).left_inv
            (lastVertex, initialVertices))
      rw [← (Fin.snocEquiv (fun _ : Fin (internalCount + 1) => Fin n)).sum_comp]
      rw [Fintype.sum_prod_type]
      simp only [pathWeight, Fin.snocEquiv_apply, Fin.snoc_last, init_snoc, Fin.init_snoc]

abbrev PositiveClosedWalk (n internalCount : ℕ) :=
  Fin n × (Fin internalCount → Fin n)

noncomputable def closedWalkWeight {R : Type*} [CommSemiring R] {n internalCount : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (walk : PositiveClosedWalk n internalCount) : R :=
  pathWeight A internalCount walk.1 walk.1 walk.2

theorem trace_pow_succ_eq_sum_closedWalkWeight {R : Type*} [CommSemiring R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (internalCount : ℕ) :
    (A ^ (internalCount + 1)).trace =
      ∑ walk : PositiveClosedWalk n internalCount, closedWalkWeight A walk := by
  rw [Matrix.trace]
  change (∑ i, (A ^ (internalCount + 1)) i i) =
    ∑ walk : Fin n × (Fin internalCount → Fin n),
      pathWeight A internalCount walk.1 walk.1 walk.2
  rw [Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro i
  exact pow_succ_apply_eq_sum_pathWeight A internalCount i i

def pathEdges {n : ℕ} :
    (internalCount : ℕ) → Fin n → Fin n →
      (Fin internalCount → Fin n) → List Helpers.UpperIndex
  | 0, start, finish, _ => [Helpers.symmetricUpperIndex start finish]
  | internalCount + 1, start, finish, internalVertices =>
      pathEdges internalCount start (internalVertices (Fin.last internalCount))
          (Fin.init internalVertices) ++
        [Helpers.symmetricUpperIndex (internalVertices (Fin.last internalCount)) finish]

def closedWalkEdges {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) : List Helpers.UpperIndex :=
  pathEdges internalCount walk.1 walk.1 walk.2

theorem length_pathEdges {n : ℕ} (internalCount : ℕ) (start finish : Fin n)
    (internalVertices : Fin internalCount → Fin n) :
    (pathEdges internalCount start finish internalVertices).length = internalCount + 1 := by
  induction internalCount generalizing start finish with
  | zero => simp [pathEdges]
  | succ internalCount inductionHypothesis =>
      simp [pathEdges, inductionHypothesis]

theorem length_closedWalkEdges {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) :
    (closedWalkEdges walk).length = internalCount + 1 :=
  length_pathEdges internalCount walk.1 walk.1 walk.2

def pathVertices {n : ℕ} :
    (internalCount : ℕ) → Fin n → Fin n →
      (Fin internalCount → Fin n) → Finset (Fin n)
  | 0, start, finish, _ => {start, finish}
  | internalCount + 1, start, finish, internalVertices =>
      insert finish (pathVertices internalCount start
        (internalVertices (Fin.last internalCount)) (Fin.init internalVertices))

def pathFinEdges {n : ℕ} :
    (internalCount : ℕ) → Fin n → Fin n →
      (Fin internalCount → Fin n) → List (Sym2 (Fin n))
  | 0, start, finish, _ => [s(start, finish)]
  | internalCount + 1, start, finish, internalVertices =>
      pathFinEdges internalCount start (internalVertices (Fin.last internalCount))
          (Fin.init internalVertices) ++
        [s(internalVertices (Fin.last internalCount), finish)]

def closedWalkVertices {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) : Finset (Fin n) :=
  pathVertices internalCount walk.1 walk.1 walk.2

theorem exists_fin_succ_iff_last_or_init {α : Type*} {internalCount : ℕ}
    (values : Fin (internalCount + 1) → α) (value : α) :
    (∃ i, values i = value) ↔
      values (Fin.last internalCount) = value ∨
        ∃ i, Fin.init values i = value := by
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, ?_⟩) i
    rfl
  · rintro (last | ⟨i, initial⟩)
    · exact ⟨Fin.last internalCount, last⟩
    · exact ⟨i.castSucc, initial⟩

theorem mem_pathVertices_iff {n : ℕ} (internalCount : ℕ)
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n)
    (vertex : Fin n) :
    vertex ∈ pathVertices internalCount start finish internalVertices ↔
      vertex = start ∨ vertex = finish ∨ ∃ i, internalVertices i = vertex := by
  induction internalCount generalizing finish with
  | zero => simp [pathVertices]
  | succ internalCount inductionHypothesis =>
      rw [pathVertices, Finset.mem_insert,
        inductionHypothesis (internalVertices (Fin.last internalCount))
          (Fin.init internalVertices),
        exists_fin_succ_iff_last_or_init internalVertices vertex]
      tauto

noncomputable def walkVertex {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) : Fin (internalCount + 1) → Fin n :=
  Fin.cases walk.1 walk.2

@[simp]
theorem walkVertex_zero {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) : walkVertex walk 0 = walk.1 := rfl

@[simp]
theorem walkVertex_succ {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) (i : Fin internalCount) :
    walkVertex walk i.succ = walk.2 i := rfl

theorem walkVertex_mem_closedWalkVertices {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) (i : Fin (internalCount + 1)) :
    walkVertex walk i ∈ closedWalkVertices walk := by
  rw [closedWalkVertices, mem_pathVertices_iff]
  refine Fin.cases (Or.inl rfl) (fun j => Or.inr (Or.inr ⟨j, rfl⟩)) i

noncomputable def walksWithVertexCount (n internalCount vertexCount : ℕ) :
    Finset (PositiveClosedWalk n internalCount) := by
  classical
  exact Finset.univ.filter fun walk => (closedWalkVertices walk).card = vertexCount

noncomputable def encodeWalkBySupport {n internalCount vertexCount : ℕ} :
    ↥(walksWithVertexCount n internalCount vertexCount) →
      Σ support : {support : Finset (Fin n) // support.card = vertexCount},
        Fin (internalCount + 1) → ↥support.1 :=
  fun walk => ⟨⟨closedWalkVertices walk.val, by
      simpa only [walksWithVertexCount, Finset.mem_filter, Finset.mem_univ,
        true_and] using walk.property⟩,
    fun i => ⟨walkVertex walk.val i, by
      change walkVertex (n := n) walk.val i ∈ closedWalkVertices walk.val
      exact walkVertex_mem_closedWalkVertices walk.val i⟩⟩

theorem encodeWalkBySupport_injective {n internalCount vertexCount : ℕ} :
    Function.Injective
      (encodeWalkBySupport (n := n) (internalCount := internalCount)
        (vertexCount := vertexCount)) := by
  intro walk walk' encoded
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun value => (value.2 0).val) encoded
  · funext i
    exact congrArg (fun value => (value.2 i.succ).val) encoded

theorem card_walksWithVertexCount_le {n internalCount vertexCount : ℕ}
    (vertexCountLe : vertexCount ≤ internalCount + 1) :
    (walksWithVertexCount n internalCount vertexCount).card ≤
      n ^ vertexCount * (internalCount + 1) ^ (internalCount + 1) := by
  let encodedType :=
    Σ support : {support : Finset (Fin n) // support.card = vertexCount},
      Fin (internalCount + 1) → ↥support.1
  have encodingBound :
      Fintype.card ↥(walksWithVertexCount n internalCount vertexCount) ≤
        Fintype.card encodedType :=
    Fintype.card_le_of_injective encodeWalkBySupport encodeWalkBySupport_injective
  have encodedCard : Fintype.card encodedType =
      n.choose vertexCount * vertexCount ^ (internalCount + 1) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    have supportCard
        (support : {support : Finset (Fin n) // support.card = vertexCount}) :
        support.val.card = vertexCount := support.property
    simp_rw [supportCard]
    simp [Fintype.card_finset_len]
  rw [Fintype.card_coe, encodedCard] at encodingBound
  refine encodingBound.trans ?_
  exact Nat.mul_le_mul (Nat.choose_le_pow n vertexCount)
    (Nat.pow_le_pow_left vertexCountLe (internalCount + 1))

def closedWalkFinEdgeSupport {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) : Finset (Sym2 (Fin n)) :=
  (pathFinEdges internalCount walk.1 walk.1 walk.2).toFinset

theorem start_mem_pathVertices {n : ℕ} (internalCount : ℕ)
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n) :
    start ∈ pathVertices internalCount start finish internalVertices := by
  induction internalCount generalizing finish with
  | zero => simp [pathVertices]
  | succ internalCount inductionHypothesis =>
      simp [pathVertices, inductionHypothesis]

theorem finish_mem_pathVertices {n : ℕ} (internalCount : ℕ)
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n) :
    finish ∈ pathVertices internalCount start finish internalVertices := by
  cases internalCount <;> simp [pathVertices]

theorem mem_pathVertices_of_mem_pathFinEdges {n : ℕ} (internalCount : ℕ)
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n)
    {edge : Sym2 (Fin n)} (edgeMem : edge ∈
      (pathFinEdges internalCount start finish internalVertices).toFinset)
    {vertex : Fin n} (vertexMem : vertex ∈ edge) :
    vertex ∈ pathVertices internalCount start finish internalVertices := by
  induction internalCount generalizing finish with
  | zero =>
      have edgeEq : edge = s(start, finish) := by
        simpa [pathFinEdges] using edgeMem
      subst edge
      simpa [pathVertices, Sym2.mem_iff] using vertexMem
  | succ internalCount inductionHypothesis =>
      let lastVertex := internalVertices (Fin.last internalCount)
      let oldEdges := pathFinEdges internalCount start lastVertex (Fin.init internalVertices)
      let newEdge : Sym2 (Fin n) := s(lastVertex, finish)
      have edgeCases : edge = newEdge ∨ edge ∈ oldEdges.toFinset := by
        simpa [pathFinEdges, oldEdges, newEdge] using edgeMem
      rcases edgeCases with newEdgeEq | oldEdge
      · subst edge
        rcases (Sym2.mem_iff.mp vertexMem) with rfl | rfl
        · exact Finset.mem_insert_of_mem
            (finish_mem_pathVertices internalCount start lastVertex
              (Fin.init internalVertices))
        · simp [pathVertices]
      · exact Finset.mem_insert_of_mem
          (inductionHypothesis lastVertex (Fin.init internalVertices) oldEdge)

theorem card_pathVertices_le_card_pathFinEdges_add_one {n : ℕ}
    (internalCount : ℕ) (start finish : Fin n)
    (internalVertices : Fin internalCount → Fin n) :
    (pathVertices internalCount start finish internalVertices).card ≤
      (pathFinEdges internalCount start finish internalVertices).toFinset.card + 1 := by
  induction internalCount generalizing finish with
  | zero =>
      simpa [pathVertices, pathFinEdges, add_comm] using
        (Finset.card_insert_le start ({finish} : Finset (Fin n)))
  | succ internalCount inductionHypothesis =>
      let lastVertex := internalVertices (Fin.last internalCount)
      let oldVertices := pathVertices internalCount start lastVertex
        (Fin.init internalVertices)
      let oldEdges := (pathFinEdges internalCount start lastVertex
        (Fin.init internalVertices)).toFinset
      let newEdge : Sym2 (Fin n) := s(lastVertex, finish)
      have oldBound : oldVertices.card ≤ oldEdges.card + 1 :=
        inductionHypothesis lastVertex (Fin.init internalVertices)
      have reduced :
          (insert finish oldVertices).card ≤ (insert newEdge oldEdges).card + 1 := by
        by_cases finishOld : finish ∈ oldVertices
        · rw [Finset.insert_eq_self.mpr finishOld]
          calc
            oldVertices.card ≤ oldEdges.card + 1 := oldBound
            _ ≤ (insert newEdge oldEdges).card + 1 :=
              Nat.add_le_add_right
                (Finset.card_le_card (Finset.subset_insert newEdge oldEdges)) 1
        · have newEdgeFresh : newEdge ∉ oldEdges := by
            intro newEdgeMem
            have finishInNew : finish ∈ newEdge := by simp [newEdge, Sym2.mem_iff]
            exact finishOld (mem_pathVertices_of_mem_pathFinEdges internalCount
              start lastVertex (Fin.init internalVertices) newEdgeMem finishInNew)
          rw [Finset.card_insert_of_notMem finishOld,
            Finset.card_insert_of_notMem newEdgeFresh]
          exact Nat.add_le_add_right oldBound 1
      simpa [pathVertices, pathFinEdges, oldVertices, oldEdges, newEdge] using reduced

theorem card_closedWalkVertices_le_finEdges_add_one {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) :
    (closedWalkVertices walk).card ≤ (closedWalkFinEdgeSupport walk).card + 1 :=
  card_pathVertices_le_card_pathFinEdges_add_one
    internalCount walk.1 walk.1 walk.2

def edgeMultiplicity {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) (edge : Helpers.UpperIndex) : ℕ :=
  @List.count Helpers.UpperIndex instBEqOfDecidableEq edge (closedWalkEdges walk)

def edgeSupport {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) : Finset Helpers.UpperIndex :=
  (closedWalkEdges walk).toFinset

def finEdgeToUpperIndex {n : ℕ} : Sym2 (Fin n) ↪ Helpers.UpperIndex :=
  (Sym2.sortEquiv : Sym2 (Fin n) ≃ Helpers.SizeUpperIndex n).toEmbedding |>.trans
    ⟨Helpers.SizeUpperIndex.toUpperIndex,
      Helpers.SizeUpperIndex.toUpperIndex_injective⟩

@[simp]
theorem finEdgeToUpperIndex_mk {n : ℕ} (i j : Fin n) :
    finEdgeToUpperIndex s(i, j) = Helpers.symmetricUpperIndex i j := by
  apply Subtype.ext
  apply Prod.ext <;> simp [finEdgeToUpperIndex, Helpers.SizeUpperIndex.toUpperIndex,
    Helpers.symmetricUpperIndex]

theorem map_pathFinEdges_finEdgeToUpperIndex {n : ℕ}
    (internalCount : ℕ) (start finish : Fin n)
    (internalVertices : Fin internalCount → Fin n) :
    (pathFinEdges internalCount start finish internalVertices).map
        finEdgeToUpperIndex =
      pathEdges internalCount start finish internalVertices := by
  induction internalCount generalizing start finish with
  | zero => simp [pathFinEdges, pathEdges]
  | succ internalCount inductionHypothesis =>
      simp [pathFinEdges, pathEdges, inductionHypothesis]

theorem edgeSupport_eq_map_closedWalkFinEdgeSupport {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) :
    edgeSupport walk = (closedWalkFinEdgeSupport walk).map finEdgeToUpperIndex := by
  rw [edgeSupport, closedWalkEdges, closedWalkFinEdgeSupport]
  rw [← map_pathFinEdges_finEdgeToUpperIndex]
  exact (Finset.map_toFinset (f := finEdgeToUpperIndex)
    (s := (↑(pathFinEdges internalCount walk.1 walk.1 walk.2) :
      Multiset (Sym2 (Fin n))))).symm

theorem card_edgeSupport_eq_card_closedWalkFinEdgeSupport {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) :
    (edgeSupport walk).card = (closedWalkFinEdgeSupport walk).card := by
  rw [edgeSupport_eq_map_closedWalkFinEdgeSupport, Finset.card_map]

theorem card_closedWalkVertices_le_edgeSupport_add_one {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) :
    (closedWalkVertices walk).card ≤ (edgeSupport walk).card + 1 := by
  rw [card_edgeSupport_eq_card_closedWalkFinEdgeSupport]
  exact card_closedWalkVertices_le_finEdges_add_one walk

theorem mem_edgeSupport_iff {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) (edge : Helpers.UpperIndex) :
    edge ∈ edgeSupport walk ↔ edge ∈ closedWalkEdges walk := by
  simp [edgeSupport]

theorem edgeMultiplicity_pos_iff_mem {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) (edge : Helpers.UpperIndex) :
    0 < edgeMultiplicity walk edge ↔ edge ∈ edgeSupport walk := by
  simp [edgeMultiplicity, edgeSupport, List.count_pos_iff]

noncomputable def symmetricMatrixOfUpper {R : Type*} [CommSemiring R] {n : ℕ}
    (entry : Helpers.UpperIndex → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => entry (Helpers.symmetricUpperIndex i j)

theorem pathWeight_symmetricMatrixOfUpper {R : Type*} [CommSemiring R] {n : ℕ}
    (entry : Helpers.UpperIndex → R) (internalCount : ℕ) (start finish : Fin n)
    (internalVertices : Fin internalCount → Fin n) :
    pathWeight (symmetricMatrixOfUpper entry) internalCount start finish internalVertices =
      ((pathEdges internalCount start finish internalVertices).map entry).prod := by
  induction internalCount generalizing start finish with
  | zero => simp [pathWeight, pathEdges, symmetricMatrixOfUpper]
  | succ internalCount inductionHypothesis =>
      simp [pathWeight, pathEdges, symmetricMatrixOfUpper, inductionHypothesis,
        List.prod_append]

theorem closedWalkWeight_symmetricMatrixOfUpper {R : Type*} [CommSemiring R]
    {n internalCount : ℕ} (entry : Helpers.UpperIndex → R)
    (walk : PositiveClosedWalk n internalCount) :
    closedWalkWeight (symmetricMatrixOfUpper entry) walk =
      ((closedWalkEdges walk).map entry).prod :=
  pathWeight_symmetricMatrixOfUpper entry internalCount walk.1 walk.1 walk.2

theorem closedWalkWeight_eq_prod_multiplicity {R : Type*} [CommSemiring R]
    {n internalCount : ℕ} (entry : Helpers.UpperIndex → R)
    (walk : PositiveClosedWalk n internalCount) :
    closedWalkWeight (symmetricMatrixOfUpper entry) walk =
      ∏ edge ∈ edgeSupport walk, entry edge ^ edgeMultiplicity walk edge := by
  rw [closedWalkWeight_symmetricMatrixOfUpper]
  simpa only [edgeSupport, edgeMultiplicity] using
    (Finset.prod_list_map_count (closedWalkEdges walk) entry)

noncomputable def randomClosedWalkWeight {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walk : PositiveClosedWalk n internalCount) (ω : Ω) : ℝ :=
  ((closedWalkEdges walk).map fun edge =>
    Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω).prod

noncomputable def groupedRandomClosedWalkWeight {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walk : PositiveClosedWalk n internalCount) (ω : Ω) : ℝ :=
  ∏ edge : ↥(edgeSupport walk),
    Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
      edgeMultiplicity walk edge

theorem randomClosedWalkWeight_eq_grouped {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walk : PositiveClosedWalk n internalCount) (ω : Ω) :
    randomClosedWalkWeight μ cutoff X walk ω =
      groupedRandomClosedWalkWeight μ cutoff X walk ω := by
  rw [randomClosedWalkWeight, groupedRandomClosedWalkWeight]
  calc
    ((closedWalkEdges walk).map fun edge =>
        Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω).prod =
        ∏ edge ∈ edgeSupport walk,
          Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
            edgeMultiplicity walk edge := by
      simpa only [edgeSupport, edgeMultiplicity] using
        (Finset.prod_list_map_count (closedWalkEdges walk)
          (fun edge => Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω))
    _ = ∏ edge : ↥(edgeSupport walk),
          Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
            edgeMultiplicity walk edge :=
      Finset.prod_subtype (edgeSupport walk) (fun _ => Iff.rfl) _

theorem integral_groupedRandomClosedWalkWeight_eq_prod {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    (cutoff : ℝ) {n internalCount : ℕ} (walk : PositiveClosedWalk n internalCount) :
    (∫ ω, groupedRandomClosedWalkWeight μ cutoff X walk ω ∂μ) =
      ∏ edge : ↥(edgeSupport walk),
        ∫ ω, Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
          edgeMultiplicity walk edge ∂μ := by
  let restrictedEntry : ↥(edgeSupport walk) → Ω → ℝ := fun edge =>
    Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge
  let power : (edge : ↥(edgeSupport walk)) → ℝ → ℝ := fun edge value =>
    value ^ edgeMultiplicity walk edge
  have independence : ProbabilityTheory.iIndepFun restrictedEntry μ :=
    (h.normalizedCenteredTruncated_independent cutoff).precomp Subtype.val_injective
  have entryMeasurable : ∀ edge, AEMeasurable (restrictedEntry edge) μ :=
    fun edge => (h.normalizedCenteredTruncatedEntry_measurable cutoff edge).aemeasurable
  have powerMeasurable : ∀ edge,
      AEStronglyMeasurable (power edge) (μ.map (restrictedEntry edge)) :=
    fun edge => (continuous_id.pow (edgeMultiplicity walk edge)).aestronglyMeasurable
  have factorization := independence.integral_fun_prod_comp entryMeasurable powerMeasurable
  simpa only [groupedRandomClosedWalkWeight, restrictedEntry, power] using factorization

theorem integral_randomClosedWalkWeight_eq_prod {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    (cutoff : ℝ) {n internalCount : ℕ} (walk : PositiveClosedWalk n internalCount) :
    (∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ) =
      ∏ edge : ↥(edgeSupport walk),
        ∫ ω, Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
          edgeMultiplicity walk edge ∂μ := by
  apply Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    randomClosedWalkWeight_eq_grouped μ cutoff X walk ω))
  exact integral_groupedRandomClosedWalkWeight_eq_prod h cutoff walk

theorem integral_randomClosedWalkWeight_eq_zero_of_singleton {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    (cutoff : ℝ) {n internalCount : ℕ} (walk : PositiveClosedWalk n internalCount)
    (edge : Helpers.UpperIndex) (edgeMem : edge ∈ edgeSupport walk)
    (singleton : edgeMultiplicity walk edge = 1) :
    ∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ = 0 := by
  rw [integral_randomClosedWalkWeight_eq_prod h cutoff walk]
  apply Finset.prod_eq_zero (s := Finset.univ)
    (i := (⟨edge, edgeMem⟩ : ↥(edgeSupport walk))) (Finset.mem_univ _)
  rw [singleton]
  simpa only [pow_one, Subtype.coe_mk] using
    h.normalizedCenteredTruncated_mean cutoff edge

theorem normalizedTruncatedWignerMatrix_eq_symmetricMatrixOfUpper
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Helpers.normalizedTruncatedWignerMatrix μ cutoff X n ω =
      symmetricMatrixOfUpper (n := n) (fun edge =>
        ((Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω : ℝ) : ℂ)) := rfl

theorem closedWalkWeight_normalizedTruncatedWignerMatrix
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ) {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) (ω : Ω) :
    closedWalkWeight (Helpers.normalizedTruncatedWignerMatrix μ cutoff X n ω) walk =
      ((randomClosedWalkWeight μ cutoff X walk ω : ℝ) : ℂ) := by
  rw [normalizedTruncatedWignerMatrix_eq_symmetricMatrixOfUpper,
    closedWalkWeight_symmetricMatrixOfUpper]
  rw [randomClosedWalkWeight]
  simpa [List.map_map, Function.comp_def] using
    (map_list_prod Complex.ofRealHom
      ((closedWalkEdges walk).map fun edge =>
        Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω)).symm

theorem abs_list_map_prod_le_pow {α : Type*} (values : List α)
    (value : α → ℝ) {bound : ℝ} (boundNonneg : 0 ≤ bound)
    (bounded : ∀ item ∈ values, |value item| ≤ bound) :
    |(values.map value).prod| ≤ bound ^ values.length := by
  induction values with
  | nil => simp
  | cons item values inductionHypothesis =>
      rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
      exact mul_le_mul (bounded item (by simp))
        (inductionHypothesis (fun other mem => bounded other (by simp [mem])))
        (by positivity) boundNonneg

theorem randomClosedWalkWeight_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    (cutoff : ℝ) {n internalCount : ℕ} (walk : PositiveClosedWalk n internalCount) :
    Measurable (randomClosedWalkWeight μ cutoff X walk) := by
  change Measurable (fun ω => ((closedWalkEdges walk).map fun edge =>
    Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω).prod)
  induction closedWalkEdges walk with
  | nil => simp
  | cons edge edges inductionHypothesis =>
      simp only [List.map_cons, List.prod_cons]
      exact (h.normalizedCenteredTruncatedEntry_measurable cutoff edge).mul
        inductionHypothesis

theorem randomClosedWalkWeight_integrable_of_variance_lower {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff)
    {n internalCount : ℕ} (walk : PositiveClosedWalk n internalCount)
    (varianceLower : ∀ edge ∈ edgeSupport walk,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    Integrable (randomClosedWalkWeight μ cutoff X walk) μ := by
  apply Integrable.of_bound
    (randomClosedWalkWeight_measurable h cutoff walk).aestronglyMeasurable
    ((4 * cutoff) ^ (internalCount + 1))
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, randomClosedWalkWeight]
  calc
    |((closedWalkEdges walk).map fun edge =>
        Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω).prod| ≤
        (4 * cutoff) ^ (closedWalkEdges walk).length := by
      apply abs_list_map_prod_le_pow _ _ (by positivity)
      intro edge edgeMem
      apply h.abs_normalizedCenteredTruncatedEntry_le cutoffNonneg edge ω
      exact varianceLower edge (mem_edgeSupport_iff walk edge |>.2 edgeMem)
    _ = (4 * cutoff) ^ (internalCount + 1) := by
      rw [length_closedWalkEdges]

def SingletonFree {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) : Prop :=
  ∀ edge ∈ edgeSupport walk, 2 ≤ edgeMultiplicity walk edge

theorem normalizedCenteredTruncatedEntry_pow_integrable_of_variance_lower
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (edge : Helpers.UpperIndex)
    (varianceLower : (1 / 4 : ℝ) ≤
      Helpers.centeredTruncatedVariance μ cutoff X edge) (power : ℕ) :
    Integrable (fun ω =>
      Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^ power) μ := by
  refine Integrable.of_bound
    (Measurable.aestronglyMeasurable
      ((h.normalizedCenteredTruncatedEntry_measurable cutoff edge).pow_const power))
    ((4 * cutoff) ^ power) ?_
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (h.abs_normalizedCenteredTruncatedEntry_le cutoffNonneg edge ω varianceLower) power

theorem abs_integral_normalizedCenteredTruncatedEntry_pow_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (edge : Helpers.UpperIndex)
    (varianceLower : (1 / 4 : ℝ) ≤
      Helpers.centeredTruncatedVariance μ cutoff X edge)
    {power : ℕ} (powerTwo : 2 ≤ power) :
    |∫ ω, Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^ power ∂μ| ≤
      (4 * cutoff) ^ (power - 2) := by
  let entry := Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge
  have variancePos : 0 < Helpers.centeredTruncatedVariance μ cutoff X edge := by
    linarith
  have entryBound : ∀ ω, |entry ω| ≤ 4 * cutoff := fun ω =>
    h.abs_normalizedCenteredTruncatedEntry_le cutoffNonneg edge ω varianceLower
  have powerIntegrable : Integrable (fun ω => entry ω ^ power) μ :=
    normalizedCenteredTruncatedEntry_pow_integrable_of_variance_lower
      h cutoffNonneg edge varianceLower power
  have majorantIntegrable : Integrable
      (fun ω => (4 * cutoff) ^ (power - 2) * entry ω ^ 2) μ :=
    (h.normalizedCenteredTruncatedEntry_square_integrable cutoff edge).const_mul _
  calc
    |∫ ω, entry ω ^ power ∂μ| ≤ ∫ ω, |entry ω ^ power| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ ω, (4 * cutoff) ^ (power - 2) * entry ω ^ 2 ∂μ := by
      apply integral_mono powerIntegrable.abs majorantIntegrable
      intro ω
      change |entry ω ^ power| ≤ (4 * cutoff) ^ (power - 2) * entry ω ^ 2
      rw [abs_pow, show power = power - 2 + 2 by omega, pow_add, sq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (entryBound ω) (power - 2)) (sq_nonneg _)
    _ = (4 * cutoff) ^ (power - 2) := by
      rw [MeasureTheory.integral_const_mul,
        h.normalizedCenteredTruncated_secondMoment cutoff edge variancePos, mul_one]

theorem abs_integral_randomClosedWalkWeight_le_excessMultiplicity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) {n internalCount : ℕ}
    {walk : PositiveClosedWalk n internalCount} (singletonFree : SingletonFree walk)
    (varianceLower : ∀ edge ∈ edgeSupport walk,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    |∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ| ≤
      (4 * cutoff) ^ (internalCount + 1 - 2 * (edgeSupport walk).card) := by
  rw [integral_randomClosedWalkWeight_eq_prod h cutoff walk, Finset.abs_prod]
  calc
    ∏ edge : ↥(edgeSupport walk),
        |∫ ω, Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
          edgeMultiplicity walk edge ∂μ| ≤
        ∏ edge : ↥(edgeSupport walk),
          (4 * cutoff) ^ (edgeMultiplicity walk edge - 2) := by
      apply Finset.prod_le_prod₀
      · intro edge _
        exact abs_nonneg _
      · intro edge _
        exact abs_integral_normalizedCenteredTruncatedEntry_pow_le h cutoffNonneg
          edge (varianceLower edge edge.property) (singletonFree edge edge.property)
    _ = (4 * cutoff) ^ (internalCount + 1 - 2 * (edgeSupport walk).card) := by
      rw [show (∏ edge : ↥(edgeSupport walk),
          (4 * cutoff) ^ (edgeMultiplicity walk edge - 2)) =
          (4 * cutoff) ^
            (∑ edge : ↥(edgeSupport walk), (edgeMultiplicity walk edge - 2)) by
        simpa using Finset.prod_pow_eq_pow_sum
          (Finset.univ : Finset ↥(edgeSupport walk))
          (fun edge => edgeMultiplicity walk edge - 2) (4 * cutoff)]
      congr 1
      rw [show (∑ edge : ↥(edgeSupport walk),
          (edgeMultiplicity walk edge - 2)) =
          (∑ edge : ↥(edgeSupport walk), edgeMultiplicity walk edge) -
            ∑ _edge : ↥(edgeSupport walk), 2 by
        simpa using Finset.sum_tsub_distrib
          (Finset.univ : Finset ↥(edgeSupport walk))
          (fun edge _ => singletonFree edge edge.property)]
      rw [show (∑ edge : ↥(edgeSupport walk), edgeMultiplicity walk edge) =
          internalCount + 1 by
        calc
          (∑ edge : ↥(edgeSupport walk), edgeMultiplicity walk edge) =
              ∑ edge ∈ edgeSupport walk, edgeMultiplicity walk edge :=
            (Finset.sum_subtype (edgeSupport walk) (fun _ => Iff.rfl)
              (edgeMultiplicity walk)).symm
          _ = (closedWalkEdges walk).length := by
            simpa only [edgeSupport, edgeMultiplicity] using
              List.sum_toFinset_count_eq_length (closedWalkEdges walk)
          _ = internalCount + 1 := length_closedWalkEdges walk]
      simp [Nat.mul_comm]

theorem trace_pow_succ_re_normalizedTruncatedWignerMatrix
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (cutoff : ℝ)
    (X : ℕ → ℕ → Ω → ℝ) (n internalCount : ℕ) (ω : Ω) :
    ((Helpers.normalizedTruncatedWignerMatrix μ cutoff X n ω ^
      (internalCount + 1)).trace).re =
      ∑ walk : PositiveClosedWalk n internalCount,
        randomClosedWalkWeight μ cutoff X walk ω := by
  rw [trace_pow_succ_eq_sum_closedWalkWeight, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro walk _
  rw [closedWalkWeight_normalizedTruncatedWignerMatrix]
  simp

theorem integral_trace_pow_succ_re_normalizedTruncatedWignerMatrix
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (n internalCount : ℕ)
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    (∫ ω, ((Helpers.normalizedTruncatedWignerMatrix μ cutoff X n ω ^
      (internalCount + 1)).trace).re ∂μ) =
      ∑ walk : PositiveClosedWalk n internalCount,
        ∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ := by
  have pointwise : (fun ω =>
      ((Helpers.normalizedTruncatedWignerMatrix μ cutoff X n ω ^
        (internalCount + 1)).trace).re) =
      fun ω => ∑ walk : PositiveClosedWalk n internalCount,
        randomClosedWalkWeight μ cutoff X walk ω := by
    funext ω
    exact trace_pow_succ_re_normalizedTruncatedWignerMatrix
      μ cutoff X n internalCount ω
  rw [pointwise]
  apply integral_finsetSum
  intro walk _
  apply randomClosedWalkWeight_integrable_of_variance_lower h cutoffNonneg
  intro edge _
  exact varianceLower edge

theorem two_mul_card_edgeSupport_le_length_of_singletonFree
    {n internalCount : ℕ} {walk : PositiveClosedWalk n internalCount}
    (singletonFree : SingletonFree walk) :
    2 * (edgeSupport walk).card ≤ internalCount + 1 := by
  calc
    2 * (edgeSupport walk).card = ∑ edge ∈ edgeSupport walk, (2 : ℕ) := by
      simp [mul_comm]
    _ ≤ ∑ edge ∈ edgeSupport walk, edgeMultiplicity walk edge := by
      exact Finset.sum_le_sum fun edge edgeMem => singletonFree edge edgeMem
    _ = internalCount + 1 := by
      rw [show (∑ edge ∈ edgeSupport walk, edgeMultiplicity walk edge) =
          (closedWalkEdges walk).length by
        simpa only [edgeSupport, edgeMultiplicity] using
          List.sum_toFinset_count_eq_length (closedWalkEdges walk)]
      exact length_closedWalkEdges walk

theorem card_edgeSupport_le_half_length_of_singletonFree
    {n internalCount : ℕ} {walk : PositiveClosedWalk n internalCount}
    (singletonFree : SingletonFree walk) :
    (edgeSupport walk).card ≤ (internalCount + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
  simpa [mul_comm] using
    two_mul_card_edgeSupport_le_length_of_singletonFree singletonFree

theorem card_closedWalkVertices_le_half_length_add_one_of_singletonFree
    {n internalCount : ℕ} {walk : PositiveClosedWalk n internalCount}
    (singletonFree : SingletonFree walk) :
    (closedWalkVertices walk).card ≤ (internalCount + 1) / 2 + 1 :=
  (card_closedWalkVertices_le_edgeSupport_add_one walk).trans
    (Nat.add_le_add_right
      (card_edgeSupport_le_half_length_of_singletonFree singletonFree) 1)

noncomputable def walksWithProfile
    (n internalCount vertexCount edgeCount : ℕ) :
    Finset (PositiveClosedWalk n internalCount) := by
  classical
  exact Finset.univ.filter fun walk => SingletonFree walk ∧
    (closedWalkVertices walk).card = vertexCount ∧
    (edgeSupport walk).card = edgeCount

theorem walksWithProfile_subset_walksWithVertexCount
    (n internalCount vertexCount edgeCount : ℕ) :
    walksWithProfile n internalCount vertexCount edgeCount ⊆
      walksWithVertexCount n internalCount vertexCount := by
  intro walk walkMem
  simp only [walksWithProfile, Finset.mem_filter, Finset.mem_univ, true_and] at walkMem
  simp [walksWithVertexCount, walkMem.2.1]

theorem card_walksWithProfile_le {n internalCount vertexCount edgeCount : ℕ}
    (vertexCountLe : vertexCount ≤ internalCount + 1) :
    (walksWithProfile n internalCount vertexCount edgeCount).card ≤
      n ^ vertexCount * (internalCount + 1) ^ (internalCount + 1) :=
  (Finset.card_le_card
    (walksWithProfile_subset_walksWithVertexCount n internalCount vertexCount edgeCount)).trans
      (card_walksWithVertexCount_le vertexCountLe)

theorem mem_walksWithProfile_iff {n internalCount vertexCount edgeCount : ℕ}
    {walk : PositiveClosedWalk n internalCount} :
    walk ∈ walksWithProfile n internalCount vertexCount edgeCount ↔
      SingletonFree walk ∧ (closedWalkVertices walk).card = vertexCount ∧
        (edgeSupport walk).card = edgeCount := by
  simp [walksWithProfile]

theorem abs_sum_integral_randomClosedWalkWeight_profile_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff)
    (n internalCount vertexCount edgeCount : ℕ)
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    |∑ walk ∈ walksWithProfile n internalCount vertexCount edgeCount,
        ∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ| ≤
      (walksWithProfile n internalCount vertexCount edgeCount).card *
        (4 * cutoff) ^ (internalCount + 1 - 2 * edgeCount) := by
  calc
    |∑ walk ∈ walksWithProfile n internalCount vertexCount edgeCount,
        ∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ| ≤
        ∑ walk ∈ walksWithProfile n internalCount vertexCount edgeCount,
          |∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _walk ∈ walksWithProfile n internalCount vertexCount edgeCount,
        (4 * cutoff) ^ (internalCount + 1 - 2 * edgeCount) := by
      apply Finset.sum_le_sum
      intro walk walkMem
      have profile := (mem_walksWithProfile_iff.mp walkMem)
      simpa only [profile.2.2] using
        abs_integral_randomClosedWalkWeight_le_excessMultiplicity
          h cutoffNonneg profile.1 (fun edge edgeMem => varianceLower edge)
    _ = (walksWithProfile n internalCount vertexCount edgeCount).card *
        (4 * cutoff) ^ (internalCount + 1 - 2 * edgeCount) := by
      simp

noncomputable def singletonFreeWalks (n internalCount : ℕ) :
    Finset (PositiveClosedWalk n internalCount) := by
  classical
  exact Finset.univ.filter SingletonFree

theorem edgeSupport_card_le_length {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) :
    (edgeSupport walk).card ≤ internalCount + 1 := by
  exact (List.toFinset_card_le (closedWalkEdges walk)).trans_eq
    (length_closedWalkEdges walk)

theorem closedWalkVertices_card_lt_length_add_one_of_singletonFree
    {n internalCount : ℕ} {walk : PositiveClosedWalk n internalCount}
    (singletonFree : SingletonFree walk) :
    (closedWalkVertices walk).card < internalCount + 2 := by
  have := card_closedWalkVertices_le_half_length_add_one_of_singletonFree singletonFree
  omega

theorem edgeSupport_card_lt_length_add_one {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) :
    (edgeSupport walk).card < internalCount + 2 := by
  have := edgeSupport_card_le_length walk
  omega

theorem sum_singletonFreeWalks_eq_sum_profiles
    {R : Type*} [AddCommMonoid R] (n internalCount : ℕ)
    (value : PositiveClosedWalk n internalCount → R) :
    (∑ walk ∈ singletonFreeWalks n internalCount, value walk) =
      ∑ vertexCount ∈ Finset.range (internalCount + 2),
        ∑ edgeCount ∈ Finset.range (internalCount + 2),
          ∑ walk ∈ walksWithProfile n internalCount vertexCount edgeCount, value walk := by
  let walks := singletonFreeWalks n internalCount
  let vertexCount : PositiveClosedWalk n internalCount → ℕ := fun walk =>
    (closedWalkVertices walk).card
  let edgeCount : PositiveClosedWalk n internalCount → ℕ := fun walk =>
    (edgeSupport walk).card
  have verticesInRange : ∀ walk ∈ walks,
      vertexCount walk ∈ Finset.range (internalCount + 2) := by
    intro walk walkMem
    change walk ∈ singletonFreeWalks n internalCount at walkMem
    simp only [singletonFreeWalks, Finset.mem_filter, Finset.mem_univ, true_and] at walkMem
    exact Finset.mem_range.mpr
      (closedWalkVertices_card_lt_length_add_one_of_singletonFree walkMem)
  have edgesInRange : ∀ walk ∈ walks,
      edgeCount walk ∈ Finset.range (internalCount + 2) := by
    intro walk _
    exact Finset.mem_range.mpr (edgeSupport_card_lt_length_add_one walk)
  have vertexPartition := Finset.sum_fiberwise_eq_sum_filter walks
    (Finset.range (internalCount + 2)) vertexCount value
  have edgePartition (fixedVertexCount : ℕ) :=
    Finset.sum_fiberwise_eq_sum_filter
      (walks.filter fun walk => vertexCount walk = fixedVertexCount)
      (Finset.range (internalCount + 2)) edgeCount value
  calc
    (∑ walk ∈ singletonFreeWalks n internalCount, value walk) =
        ∑ walk ∈ walks, value walk := rfl
    _ = ∑ walk ∈ walks with vertexCount walk ∈ Finset.range (internalCount + 2),
        value walk := by
      rw [Finset.filter_true_of_mem verticesInRange]
    _ = ∑ vertex ∈ Finset.range (internalCount + 2),
        ∑ walk ∈ walks with vertexCount walk = vertex, value walk := vertexPartition.symm
    _ = ∑ vertex ∈ Finset.range (internalCount + 2),
        ∑ edge ∈ Finset.range (internalCount + 2),
          ∑ walk ∈ walksWithProfile n internalCount vertex edge, value walk := by
      apply Finset.sum_congr rfl
      intro vertex _
      let vertexWalks := walks.filter fun walk => vertexCount walk = vertex
      have filteredEdgesInRange : ∀ walk ∈ vertexWalks,
          edgeCount walk ∈ Finset.range (internalCount + 2) := by
        intro walk walkMem
        exact edgesInRange walk (Finset.mem_filter.mp walkMem).1
      have edgeFilter :
          vertexWalks.filter
              (fun walk => edgeCount walk ∈ Finset.range (internalCount + 2)) =
            vertexWalks := Finset.filter_true_of_mem filteredEdgesInRange
      calc
        (∑ walk ∈ walks with vertexCount walk = vertex, value walk) =
            ∑ walk ∈ vertexWalks, value walk := rfl
        _ = ∑ walk ∈ vertexWalks with
              edgeCount walk ∈ Finset.range (internalCount + 2), value walk := by
            rw [edgeFilter]
        _ = ∑ edge ∈ Finset.range (internalCount + 2),
              ∑ walk ∈ vertexWalks with edgeCount walk = edge, value walk :=
            (edgePartition vertex).symm
        _ = ∑ edge ∈ Finset.range (internalCount + 2),
              ∑ walk ∈ walksWithProfile n internalCount vertex edge, value walk := by
            apply Finset.sum_congr rfl
            intro edge _
            congr 1
            ext walk
            simp only [vertexWalks, walks, vertexCount, edgeCount, singletonFreeWalks,
              walksWithProfile, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto

theorem normalized_power_identity {n length edgeCount : ℕ} (nPos : 0 < n)
    (twiceEdgesLe : 2 * edgeCount ≤ length) (value : ℝ) :
    (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length * (n : ℝ) ^ (edgeCount + 1) *
        value ^ (length - 2 * edgeCount) =
      (value / Real.sqrt n) ^ (length - 2 * edgeCount) := by
  obtain ⟨excess, rfl⟩ := Nat.exists_eq_add_of_le twiceEdgesLe
  have sqrtNe : Real.sqrt (n : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr nPos)
  have nNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nPos.ne'
  have sqrtSquare : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg n)
  have nPow : (n : ℝ) ^ edgeCount = Real.sqrt n ^ (2 * edgeCount) := by
    calc
      (n : ℝ) ^ edgeCount = (Real.sqrt n ^ 2) ^ edgeCount :=
        congrArg (fun x : ℝ => x ^ edgeCount) sqrtSquare.symm
      _ = Real.sqrt n ^ (2 * edgeCount) := by rw [pow_mul]
  have cancelN : (n : ℝ)⁻¹ * (n : ℝ) ^ (edgeCount + 1) =
      (n : ℝ) ^ edgeCount := by
    rw [pow_succ]
    field_simp
  simp only [Nat.add_sub_cancel_left]
  rw [div_pow]
  calc
    (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ (2 * edgeCount + excess) *
        (n : ℝ) ^ (edgeCount + 1) * value ^ excess =
        ((n : ℝ)⁻¹ * (n : ℝ) ^ (edgeCount + 1)) *
          (Real.sqrt n)⁻¹ ^ (2 * edgeCount + excess) * value ^ excess := by ring
    _ = (n : ℝ) ^ edgeCount *
        (Real.sqrt n)⁻¹ ^ (2 * edgeCount + excess) * value ^ excess := by
      rw [cancelN]
    _ = value ^ excess / Real.sqrt n ^ excess := by
      rw [nPow, pow_add, inv_pow, inv_pow]
      field_simp
    _ = _ := rfl

theorem normalized_paired_lower_vertex_identity {n edgeCount : ℕ} (nPos : 0 < n) :
    (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ (2 * edgeCount) * (n : ℝ) ^ edgeCount =
      (n : ℝ)⁻¹ := by
  have sqrtNe : Real.sqrt (n : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr nPos)
  have sqrtSquare : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg n)
  have nPow : (n : ℝ) ^ edgeCount = Real.sqrt n ^ (2 * edgeCount) := by
    calc
      (n : ℝ) ^ edgeCount = (Real.sqrt n ^ 2) ^ edgeCount :=
        congrArg (fun x : ℝ => x ^ edgeCount) sqrtSquare.symm
      _ = Real.sqrt n ^ (2 * edgeCount) := by rw [pow_mul]
  rw [nPow, inv_pow]
  field_simp

noncomputable def adaptiveCutoffRatio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  4 * Helpers.adaptiveCutoff μ X n / Real.sqrt n

theorem adaptiveCutoffRatio_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) :
    0 ≤ adaptiveCutoffRatio μ X n := by
  exact div_nonneg (mul_nonneg (by norm_num) (Helpers.adaptiveCutoff_nonneg μ X n))
    (Real.sqrt_nonneg _)

theorem tendsto_adaptiveCutoffRatio_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X) :
    Tendsto (adaptiveCutoffRatio μ X) atTop (𝓝 0) := by
  have scaled := (h.tendsto_adaptiveCutoff_div_sqrt_zero.const_mul 4)
  simp only [mul_zero] at scaled
  apply Tendsto.congr' _ scaled
  filter_upwards [] with n
  unfold adaptiveCutoffRatio
  ring

noncomputable def adaptiveProfileContribution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ)
    (length vertexCount edgeCount n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length *
    ∑ walk ∈ walksWithProfile n (length - 1) vertexCount edgeCount,
      ∫ ω, randomClosedWalkWeight μ (Helpers.adaptiveCutoff μ X n) X walk ω ∂μ

theorem eventually_abs_adaptiveProfileContribution_le_ratio
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length vertexCount edgeCount : ℕ} (lengthPos : 0 < length)
    (vertexLe : vertexCount ≤ edgeCount + 1)
    (twiceEdgesLt : 2 * edgeCount < length) :
    ∀ᶠ n : ℕ in atTop,
      |adaptiveProfileContribution μ X length vertexCount edgeCount n| ≤
        (length : ℝ) ^ length *
          adaptiveCutoffRatio μ X n ^ (length - 2 * edgeCount) := by
  have vertexLeLength : vertexCount ≤ length := by omega
  filter_upwards [eventually_gt_atTop 0,
    h.eventually_adaptiveCutoff_variance_ge_quarter_uniform]
      with n nPos varianceLower
  let cutoff := Helpers.adaptiveCutoff μ X n
  let walks := walksWithProfile n (length - 1) vertexCount edgeCount
  let walkSum := ∑ walk ∈ walks,
    ∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ
  have cutoffNonneg : 0 ≤ cutoff := Helpers.adaptiveCutoff_nonneg μ X n
  have cutoffPowerNonneg :
      0 ≤ (4 * cutoff) ^ (length - 2 * edgeCount) :=
    pow_nonneg (mul_nonneg (by norm_num) cutoffNonneg) _
  have internalLength : length - 1 + 1 = length := Nat.sub_add_cancel lengthPos
  have sumBound : |walkSum| ≤
      (walks.card : ℝ) * (4 * cutoff) ^ (length - 2 * edgeCount) := by
    simpa only [walkSum, walks, internalLength] using
      abs_sum_integral_randomClosedWalkWeight_profile_le h
        (Helpers.adaptiveCutoff_nonneg μ X n) n (length - 1)
        vertexCount edgeCount varianceLower
  have cardBound := card_walksWithProfile_le
    (n := n) (internalCount := length - 1) (vertexCount := vertexCount)
    (edgeCount := edgeCount) (by simpa only [internalLength] using vertexLeLength)
  have cardBoundNat : walks.card ≤
      n ^ vertexCount * length ^ length := by
    simpa only [walks, internalLength] using cardBound
  have cardBoundReal : (walks.card : ℝ) ≤
      (n : ℝ) ^ vertexCount * (length : ℝ) ^ length := by
    exact_mod_cast cardBoundNat
  have nOne : (1 : ℝ) ≤ n := by exact_mod_cast nPos
  have vertexPowerLe : (n : ℝ) ^ vertexCount ≤ (n : ℝ) ^ (edgeCount + 1) :=
    pow_le_pow_right₀ nOne vertexLe
  have normalizedIdentity := normalized_power_identity nPos twiceEdgesLt.le
    (4 * cutoff)
  change |(n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length * walkSum| ≤ _
  rw [abs_mul, abs_mul, abs_inv, abs_pow, abs_inv,
    abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length * |walkSum| ≤
        (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length *
          ((walks.card : ℝ) * (4 * cutoff) ^ (length - 2 * edgeCount)) := by
      gcongr
    _ ≤ (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length *
          (((n : ℝ) ^ vertexCount * (length : ℝ) ^ length) *
            (4 * cutoff) ^ (length - 2 * edgeCount)) := by
      gcongr
    _ ≤ (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length *
          (((n : ℝ) ^ (edgeCount + 1) * (length : ℝ) ^ length) *
            (4 * cutoff) ^ (length - 2 * edgeCount)) := by
      gcongr
    _ = (length : ℝ) ^ length *
          ((4 * cutoff / Real.sqrt n) ^ (length - 2 * edgeCount)) := by
      rw [← normalizedIdentity]
      ring
    _ = (length : ℝ) ^ length *
          adaptiveCutoffRatio μ X n ^ (length - 2 * edgeCount) := by
      rfl

theorem tendsto_adaptiveProfileContribution_zero_of_twiceEdges_lt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length vertexCount edgeCount : ℕ} (lengthPos : 0 < length)
    (vertexLe : vertexCount ≤ edgeCount + 1)
    (twiceEdgesLt : 2 * edgeCount < length) :
    Tendsto (adaptiveProfileContribution μ X length vertexCount edgeCount)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero'
  · filter_upwards [] with n
    exact abs_nonneg _
  · exact eventually_abs_adaptiveProfileContribution_le_ratio
      h lengthPos vertexLe twiceEdgesLt
  · have ratioPower := (tendsto_adaptiveCutoffRatio_zero h).pow
      (length - 2 * edgeCount)
    have exponentPos : 0 < length - 2 * edgeCount := Nat.sub_pos_iff_lt.mpr twiceEdgesLt
    have scaled := ratioPower.const_mul ((length : ℝ) ^ length)
    simpa [zero_pow exponentPos.ne'] using scaled

theorem eventually_abs_adaptiveProfileContribution_le_inv
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length vertexCount edgeCount : ℕ} (lengthPos : 0 < length)
    (vertexLe : vertexCount ≤ edgeCount) (twiceEdges : 2 * edgeCount = length) :
    ∀ᶠ n : ℕ in atTop,
      |adaptiveProfileContribution μ X length vertexCount edgeCount n| ≤
        (length : ℝ) ^ length * (n : ℝ)⁻¹ := by
  have vertexLeLength : vertexCount ≤ length := by omega
  filter_upwards [eventually_gt_atTop 0,
    h.eventually_adaptiveCutoff_variance_ge_quarter_uniform]
      with n nPos varianceLower
  let cutoff := Helpers.adaptiveCutoff μ X n
  let walks := walksWithProfile n (length - 1) vertexCount edgeCount
  let walkSum := ∑ walk ∈ walks,
    ∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ
  have internalLength : length - 1 + 1 = length := Nat.sub_add_cancel lengthPos
  have exponentZero : length - 2 * edgeCount = 0 := by omega
  have sumBound : |walkSum| ≤ (walks.card : ℝ) := by
    have bound := abs_sum_integral_randomClosedWalkWeight_profile_le h
      (Helpers.adaptiveCutoff_nonneg μ X n) n (length - 1)
      vertexCount edgeCount varianceLower
    simpa only [walkSum, walks, internalLength, exponentZero, pow_zero, mul_one] using bound
  have cardBound := card_walksWithProfile_le
    (n := n) (internalCount := length - 1) (vertexCount := vertexCount)
    (edgeCount := edgeCount) (by simpa only [internalLength] using vertexLeLength)
  have cardBoundNat : walks.card ≤ n ^ vertexCount * length ^ length := by
    simpa only [walks, internalLength] using cardBound
  have cardBoundReal : (walks.card : ℝ) ≤
      (n : ℝ) ^ vertexCount * (length : ℝ) ^ length := by
    exact_mod_cast cardBoundNat
  have nOne : (1 : ℝ) ≤ n := by exact_mod_cast nPos
  have vertexPowerLe : (n : ℝ) ^ vertexCount ≤ (n : ℝ) ^ edgeCount :=
    pow_le_pow_right₀ nOne vertexLe
  have normalizedIdentity := normalized_paired_lower_vertex_identity
    (edgeCount := edgeCount) nPos
  have sqrtInversePow : (Real.sqrt n)⁻¹ ^ length =
      (Real.sqrt n)⁻¹ ^ (2 * edgeCount) := by rw [twiceEdges]
  change |(n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length * walkSum| ≤ _
  rw [abs_mul, abs_mul, abs_inv, abs_pow, abs_inv,
    abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [sqrtInversePow]
  calc
    (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ (2 * edgeCount) * |walkSum| ≤
        (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ (2 * edgeCount) * walks.card := by
      gcongr
    _ ≤ (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ (2 * edgeCount) *
          ((n : ℝ) ^ vertexCount * (length : ℝ) ^ length) := by
      gcongr
    _ ≤ (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ (2 * edgeCount) *
          ((n : ℝ) ^ edgeCount * (length : ℝ) ^ length) := by
      gcongr
    _ = (length : ℝ) ^ length * (n : ℝ)⁻¹ := by
      calc
        (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ (2 * edgeCount) *
            ((n : ℝ) ^ edgeCount * (length : ℝ) ^ length) =
            ((n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ (2 * edgeCount) *
              (n : ℝ) ^ edgeCount) * (length : ℝ) ^ length := by ring
        _ = (n : ℝ)⁻¹ * (length : ℝ) ^ length := by rw [normalizedIdentity]
        _ = (length : ℝ) ^ length * (n : ℝ)⁻¹ := by ring

theorem tendsto_adaptiveProfileContribution_zero_of_paired_lower_vertex
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length vertexCount edgeCount : ℕ} (lengthPos : 0 < length)
    (vertexLe : vertexCount ≤ edgeCount) (twiceEdges : 2 * edgeCount = length) :
    Tendsto (adaptiveProfileContribution μ X length vertexCount edgeCount)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero'
  · filter_upwards [] with n
    exact abs_nonneg _
  · exact eventually_abs_adaptiveProfileContribution_le_inv
      h lengthPos vertexLe twiceEdges
  · have inverseLimit : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have scaled := inverseLimit.const_mul ((length : ℝ) ^ length)
    simpa using scaled

theorem walksWithProfile_eq_empty_of_vertex_gt_edge
    {n internalCount vertexCount edgeCount : ℕ}
    (vertexGt : edgeCount + 1 < vertexCount) :
    walksWithProfile n internalCount vertexCount edgeCount = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro walk walkMem
  have profile := mem_walksWithProfile_iff.mp walkMem
  have graphBound := card_closedWalkVertices_le_edgeSupport_add_one walk
  omega

theorem walksWithProfile_eq_empty_of_twice_edges_gt
    {n length vertexCount edgeCount : ℕ} (lengthPos : 0 < length)
    (twiceEdgesGt : length < 2 * edgeCount) :
    walksWithProfile n (length - 1) vertexCount edgeCount = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro walk walkMem
  have profile := mem_walksWithProfile_iff.mp walkMem
  have multiplicityBound :=
    two_mul_card_edgeSupport_le_length_of_singletonFree profile.1
  have internalLength : length - 1 + 1 = length := Nat.sub_add_cancel lengthPos
  omega

theorem adaptiveProfileContribution_eq_zero_of_vertex_gt_edge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) {length vertexCount edgeCount : ℕ}
    (vertexGt : edgeCount + 1 < vertexCount) (n : ℕ) :
    adaptiveProfileContribution μ X length vertexCount edgeCount n = 0 := by
  rw [adaptiveProfileContribution,
    walksWithProfile_eq_empty_of_vertex_gt_edge vertexGt]
  simp

theorem adaptiveProfileContribution_eq_zero_of_twice_edges_gt
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) {length vertexCount edgeCount : ℕ}
    (lengthPos : 0 < length) (twiceEdgesGt : length < 2 * edgeCount) (n : ℕ) :
    adaptiveProfileContribution μ X length vertexCount edgeCount n = 0 := by
  rw [adaptiveProfileContribution,
    walksWithProfile_eq_empty_of_twice_edges_gt lengthPos twiceEdgesGt]
  simp

theorem tendsto_adaptiveProfileContribution_zero_of_nonleading
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length vertexCount edgeCount : ℕ} (lengthPos : 0 < length)
    (nonleading : ¬(2 * edgeCount = length ∧ vertexCount = edgeCount + 1)) :
    Tendsto (adaptiveProfileContribution μ X length vertexCount edgeCount)
      atTop (𝓝 0) := by
  by_cases vertexLe : vertexCount ≤ edgeCount + 1
  · by_cases twiceEdgesLe : 2 * edgeCount ≤ length
    · by_cases twiceEdgesLt : 2 * edgeCount < length
      · exact tendsto_adaptiveProfileContribution_zero_of_twiceEdges_lt
          h lengthPos vertexLe twiceEdgesLt
      · have twiceEdges : 2 * edgeCount = length := by omega
        have vertexStrict : vertexCount ≤ edgeCount := by
          by_contra notLe
          apply nonleading
          constructor
          · exact twiceEdges
          · omega
        exact tendsto_adaptiveProfileContribution_zero_of_paired_lower_vertex
          h lengthPos vertexStrict twiceEdges
    · have twiceEdgesGt : length < 2 * edgeCount := by omega
      exact (tendsto_congr' (Filter.Eventually.of_forall fun n =>
        adaptiveProfileContribution_eq_zero_of_twice_edges_gt
          μ X lengthPos twiceEdgesGt n)).mpr tendsto_const_nhds
  · have vertexGt : edgeCount + 1 < vertexCount := by omega
    exact (tendsto_congr' (Filter.Eventually.of_forall fun n =>
      adaptiveProfileContribution_eq_zero_of_vertex_gt_edge μ X vertexGt n)).mpr
        tendsto_const_nhds

theorem edgeMultiplicity_eq_two_of_singletonFree_of_twice_card_eq_length
    {n internalCount : ℕ} {walk : PositiveClosedWalk n internalCount}
    (singletonFree : SingletonFree walk)
    (twiceCard : 2 * (edgeSupport walk).card = internalCount + 1)
    {edge : Helpers.UpperIndex} (edgeMem : edge ∈ edgeSupport walk) :
    edgeMultiplicity walk edge = 2 := by
  have multiplicitySum :
      (∑ other ∈ edgeSupport walk, edgeMultiplicity walk other) =
        internalCount + 1 := by
    simpa only [edgeSupport, edgeMultiplicity] using
      (List.sum_toFinset_count_eq_length (closedWalkEdges walk)).trans
        (length_closedWalkEdges walk)
  have differenceSum :
      (∑ other ∈ edgeSupport walk, (edgeMultiplicity walk other - 2)) = 0 := by
    rw [Finset.sum_tsub_distrib _ singletonFree, multiplicitySum]
    simp [twiceCard, Nat.mul_comm]
  have differenceZero :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp differenceSum
      edge edgeMem
  have multiplicityTwoLower := singletonFree edge edgeMem
  omega

theorem integral_randomClosedWalkWeight_eq_one_of_paired
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} {n internalCount : ℕ} {walk : PositiveClosedWalk n internalCount}
    (singletonFree : SingletonFree walk)
    (twiceCard : 2 * (edgeSupport walk).card = internalCount + 1)
    (varianceLower : ∀ edge ∈ edgeSupport walk,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    ∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ = 1 := by
  rw [integral_randomClosedWalkWeight_eq_prod h cutoff walk]
  apply Finset.prod_eq_one
  intro edge _
  have multiplicityTwo :=
    edgeMultiplicity_eq_two_of_singletonFree_of_twice_card_eq_length
      singletonFree twiceCard edge.property
  rw [multiplicityTwo]
  exact h.normalizedCenteredTruncated_secondMoment cutoff edge (by
    linarith [varianceLower edge edge.property])

theorem sum_integral_walksWithProfile_eq_card_of_paired
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (n internalCount vertexCount edgeCount : ℕ)
    (twiceEdges : 2 * edgeCount = internalCount + 1)
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    (∑ walk ∈ walksWithProfile n internalCount vertexCount edgeCount,
        ∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ) =
      (walksWithProfile n internalCount vertexCount edgeCount).card := by
  calc
    (∑ walk ∈ walksWithProfile n internalCount vertexCount edgeCount,
        ∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ) =
        ∑ _walk ∈ walksWithProfile n internalCount vertexCount edgeCount, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro walk walkMem
      have profile := mem_walksWithProfile_iff.mp walkMem
      apply integral_randomClosedWalkWeight_eq_one_of_paired h profile.1
      · simpa only [profile.2.2] using twiceEdges
      · intro edge _
        exact varianceLower edge
    _ = (walksWithProfile n internalCount vertexCount edgeCount).card := by simp

theorem eventually_adaptiveProfileContribution_eq_card_of_paired
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length vertexCount edgeCount : ℕ} (lengthPos : 0 < length)
    (twiceEdges : 2 * edgeCount = length) :
    ∀ᶠ n : ℕ in atTop,
      adaptiveProfileContribution μ X length vertexCount edgeCount n =
        (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length *
          (walksWithProfile n (length - 1) vertexCount edgeCount).card := by
  filter_upwards [h.eventually_adaptiveCutoff_variance_ge_quarter_uniform]
    with n varianceLower
  rw [adaptiveProfileContribution,
    sum_integral_walksWithProfile_eq_card_of_paired h n (length - 1)
      vertexCount edgeCount
      (by simpa only [Nat.sub_add_cancel lengthPos] using twiceEdges) varianceLower]

theorem singletonFree_iff_no_multiplicity_one {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) :
    SingletonFree walk ↔
      ∀ edge ∈ edgeSupport walk, edgeMultiplicity walk edge ≠ 1 := by
  constructor
  · intro singletonFree edge edgeMem multiplicityOne
    have := singletonFree edge edgeMem
    omega
  · intro noSingleton edge edgeMem
    have positive := (edgeMultiplicity_pos_iff_mem walk edge).2 edgeMem
    have notOne := noSingleton edge edgeMem
    omega

theorem sum_integral_randomClosedWalkWeight_eq_singletonFree
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    (cutoff : ℝ) (n internalCount : ℕ) :
    (∑ walk : PositiveClosedWalk n internalCount,
        ∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ) =
      ∑ walk ∈ singletonFreeWalks n internalCount,
        ∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ := by
  classical
  rw [singletonFreeWalks]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro walk _
  by_cases singletonFree : SingletonFree walk
  · simp [singletonFree]
  · simp only [singletonFree, ↓reduceIte]
    rw [SingletonFree] at singletonFree
    rw [not_forall] at singletonFree
    obtain ⟨edge, singletonFree⟩ := singletonFree
    rw [not_forall] at singletonFree
    obtain ⟨edgeMem, multiplicitySmall⟩ := singletonFree
    have multiplicityPositive := (edgeMultiplicity_pos_iff_mem walk edge).2 edgeMem
    have multiplicityOne : edgeMultiplicity walk edge = 1 := by omega
    exact integral_randomClosedWalkWeight_eq_zero_of_singleton
      h cutoff walk edge edgeMem multiplicityOne

theorem integral_trace_pow_succ_re_eq_singletonFree
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (n internalCount : ℕ)
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    (∫ ω, ((Helpers.normalizedTruncatedWignerMatrix μ cutoff X n ω ^
      (internalCount + 1)).trace).re ∂μ) =
      ∑ walk ∈ singletonFreeWalks n internalCount,
        ∫ ω, randomClosedWalkWeight μ cutoff X walk ω ∂μ := by
  rw [integral_trace_pow_succ_re_normalizedTruncatedWignerMatrix
    h cutoffNonneg n internalCount varianceLower]
  exact sum_integral_randomClosedWalkWeight_eq_singletonFree
    h cutoff n internalCount

end Submission.Walks
