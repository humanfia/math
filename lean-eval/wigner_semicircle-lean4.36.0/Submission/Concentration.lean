import Submission.Moments

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open SimpleGraph

namespace Submission.Concentration

def fourthDeviation {Ω : Type*} (Z : ℕ → Ω → ℝ)
    (epsilon : ℝ) (n : ℕ) : Set Ω :=
  {ω | epsilon ≤ |Z n ω|}

theorem measureReal_fourthDeviation_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : ℕ → Ω → ℝ} {epsilon : ℝ} (epsilonPos : 0 < epsilon)
    {n : ℕ} (integrableFourth : Integrable (fun ω => Z n ω ^ 4) μ) :
    μ.real (fourthDeviation Z epsilon n) ≤
      (∫ ω, Z n ω ^ 4 ∂μ) / epsilon ^ 4 := by
  let threshold := epsilon ^ 4
  have thresholdPos : 0 < threshold := pow_pos epsilonPos 4
  have badSubset : fourthDeviation Z epsilon n ⊆
      {ω | threshold ≤ Z n ω ^ 4} := by
    intro ω bad
    have powered := pow_le_pow_left₀ epsilonPos.le bad 4
    change threshold ≤ Z n ω ^ 4
    rw [show Z n ω ^ 4 = |Z n ω| ^ 4 by
      rw [show Z n ω ^ 4 = (Z n ω ^ 2) ^ 2 by ring,
        show |Z n ω| ^ 4 = (|Z n ω| ^ 2) ^ 2 by ring, sq_abs]]
    exact powered
  have measureOrder : μ.real (fourthDeviation Z epsilon n) ≤
      μ.real {ω | threshold ≤ Z n ω ^ 4} :=
    measureReal_mono badSubset
  have markovBound : threshold * μ.real {ω | threshold ≤ Z n ω ^ 4} ≤
      ∫ ω, Z n ω ^ 4 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => by positivity)
      integrableFourth threshold
  apply (le_div_iff₀ thresholdPos).2
  calc
    μ.real (fourthDeviation Z epsilon n) * threshold ≤
        threshold * μ.real {ω | threshold ≤ Z n ω ^ 4} := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left measureOrder thresholdPos.le
    _ ≤ ∫ ω, Z n ω ^ 4 ∂μ := markovBound

theorem summable_measureReal_fourthDeviation_of_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : ℕ → Ω → ℝ} {constant epsilon : ℝ}
    (_constantNonneg : 0 ≤ constant) (epsilonPos : 0 < epsilon)
    (integrableFourth : ∀ᶠ n : ℕ in atTop,
      Integrable (fun ω => Z n ω ^ 4) μ)
    (fourthMomentBound : ∀ᶠ n : ℕ in atTop,
      (∫ ω, Z n ω ^ 4 ∂μ) ≤ constant * ((n : ℝ) ^ 2)⁻¹) :
    Summable (fun n : ℕ => μ.real (fourthDeviation Z epsilon n)) := by
  apply Summable.of_norm_bounded_eventually_nat
    (Summable.mul_left (constant * epsilon⁻¹ ^ 4)
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)))
  filter_upwards [integrableFourth, fourthMomentBound] with n integrableN momentBound
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  calc
    μ.real (fourthDeviation Z epsilon n) ≤
        (∫ ω, Z n ω ^ 4 ∂μ) / epsilon ^ 4 :=
      measureReal_fourthDeviation_le epsilonPos integrableN
    _ ≤ (constant * ((n : ℝ) ^ 2)⁻¹) / epsilon ^ 4 :=
      div_le_div_of_nonneg_right momentBound (by positivity)
    _ = (constant * epsilon⁻¹ ^ 4) * ((n : ℝ) ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, inv_pow]
      ring

theorem tsum_fourthDeviation_ne_top_of_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : ℕ → Ω → ℝ} {constant epsilon : ℝ}
    (constantNonneg : 0 ≤ constant) (epsilonPos : 0 < epsilon)
    (integrableFourth : ∀ᶠ n : ℕ in atTop,
      Integrable (fun ω => Z n ω ^ 4) μ)
    (fourthMomentBound : ∀ᶠ n : ℕ in atTop,
      (∫ ω, Z n ω ^ 4 ∂μ) ≤ constant * ((n : ℝ) ^ 2)⁻¹) :
    (∑' n : ℕ, μ (fourthDeviation Z epsilon n)) ≠ ⊤ := by
  let probability : ℕ → ℝ := fun n => μ.real (fourthDeviation Z epsilon n)
  have probabilityNonneg : ∀ n, 0 ≤ probability n := fun _ => measureReal_nonneg
  have probabilitySummable : Summable probability :=
    summable_measureReal_fourthDeviation_of_bound constantNonneg epsilonPos
      integrableFourth fourthMomentBound
  have measureEq (n : ℕ) :
      μ (fourthDeviation Z epsilon n) = ENNReal.ofReal (probability n) := by
    dsimp only [probability]
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [tsum_congr measureEq]
  rw [← ENNReal.ofReal_tsum_of_nonneg probabilityNonneg probabilitySummable]
  exact ENNReal.ofReal_ne_top

theorem ae_tendsto_zero_of_fourth_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : ℕ → Ω → ℝ} {constant : ℝ}
    (constantNonneg : 0 ≤ constant)
    (integrableFourth : ∀ᶠ n : ℕ in atTop,
      Integrable (fun ω => Z n ω ^ 4) μ)
    (fourthMomentBound : ∀ᶠ n : ℕ in atTop,
      (∫ ω, Z n ω ^ 4 ∂μ) ≤ constant * ((n : ℝ) ^ 2)⁻¹) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
  have allScales : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ω ∉ fourthDeviation Z (1 / ((m : ℝ) + 1)) n := by
    rw [ae_all_iff]
    intro m
    exact ae_eventually_notMem
      (tsum_fourthDeviation_ne_top_of_bound constantNonneg (by positivity)
        integrableFourth fourthMomentBound)
  filter_upwards [allScales] with ω hω
  rw [Metric.tendsto_atTop]
  intro epsilon epsilonPos
  obtain ⟨m, scaleLt⟩ := exists_nat_one_div_lt epsilonPos
  obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp (hω m)
  refine ⟨threshold, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have notDeviation := hthreshold n hn
  have deviationSmall : |Z n ω| < 1 / ((m : ℝ) + 1) := by
    rw [fourthDeviation, Set.mem_setOf_eq] at notDeviation
    exact lt_of_not_ge notDeviation
  exact deviationSmall.trans scaleLt


noncomputable def vertexComponentSigmaEquiv {V : Type*} [Fintype V]
    (G : SimpleGraph V) : V ≃ Σ c : G.ConnectedComponent, c :=
  { toFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
    invFun := fun x => x.2.1
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨c, ⟨v, hv⟩⟩
      have componentEq : G.connectedComponentMk v = c := hv
      subst c
      rfl }

noncomputable def componentEdgeEmbedding {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) ↪ G.edgeSet where
  toFun ce := (Embedding.induce ce.1.supp).mapEdgeSet ce.2
  inj' := by
    rintro ⟨c, e⟩ ⟨d, f⟩ equal
    have edgeEqual : e.1.map (Function.Embedding.subtype (· ∈ c.supp)) =
        f.1.map (Function.Embedding.subtype (· ∈ d.supp)) :=
      congrArg Subtype.val equal
    let vertex : c := e.1.out.1
    have vertexInC : (vertex : V) ∈ c.supp := vertex.property
    have vertexInMappedC : (vertex : V) ∈
        e.1.map (Function.Embedding.subtype (· ∈ c.supp)) := by
      rw [Sym2.mem_map]
      exact ⟨vertex, Sym2.out_fst_mem _ , rfl⟩
    have vertexInMappedD : (vertex : V) ∈
        f.1.map (Function.Embedding.subtype (· ∈ d.supp)) := by
      rw [← edgeEqual]
      exact vertexInMappedC
    rw [Sym2.mem_map] at vertexInMappedD
    obtain ⟨vertexD, _vertexDMem, vertexDEq⟩ := vertexInMappedD
    have vertexInD : (vertex : V) ∈ d.supp := by
      rw [← vertexDEq]
      exact vertexD.property
    have componentEq : c = d :=
      SimpleGraph.ConnectedComponent.eq_of_common_vertex vertexInC vertexInD
    cases componentEq
    have ef : e = f := by
      apply Subtype.ext
      exact (Function.Embedding.subtype (· ∈ c.supp)).sym2Map.injective edgeEqual
    exact congrArg (fun edge => Sigma.mk c edge) ef

 theorem card_vertices_le_edges_add_components {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ G.edgeFinset.card + Nat.card G.ConnectedComponent := by
  classical
  have componentBounds :
      (∑ c : G.ConnectedComponent, Fintype.card c) ≤
        ∑ c : G.ConnectedComponent, ((c.toSimpleGraph).edgeFinset.card + 1) := by
    apply Finset.sum_le_sum
    intro c _
    simpa [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card] using
      c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have componentSum :
      (∑ c : G.ConnectedComponent, ((c.toSimpleGraph).edgeFinset.card + 1)) =
        (∑ c : G.ConnectedComponent, (c.toSimpleGraph).edgeFinset.card) +
          Nat.card G.ConnectedComponent := by
    simp [Finset.sum_add_distrib, Nat.card_eq_fintype_card]
  have cardBound :
      Fintype.card (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) ≤
        Fintype.card G.edgeSet :=
    Fintype.card_le_of_embedding (componentEdgeEmbedding G)
  rw [Fintype.card_sigma] at cardBound
  have edgeBound :
      (∑ c : G.ConnectedComponent, (c.toSimpleGraph).edgeFinset.card) ≤
        G.edgeFinset.card := by
    simpa [SimpleGraph.edgeFinset_card] using cardBound
  conv_lhs => rw [Fintype.card_congr (vertexComponentSigmaEquiv G), Fintype.card_sigma]
  omega


variable {V : Type*} [DecidableEq V]

def edgeVertexSupport (edges : Finset (Sym2 V)) : Finset V :=
  edges.biUnion Sym2.toFinset

abbrev IncidenceNode (edges : Finset (Sym2 V)) :=
  (↥(edgeVertexSupport edges)) ⊕ (↥edges)

def incidenceGraph (edges : Finset (Sym2 V)) : SimpleGraph (IncidenceNode edges) where
  Adj a b := match a, b with
    | Sum.inl vertex, Sum.inr edge => (vertex : V) ∈ (edge : Sym2 V)
    | Sum.inr edge, Sum.inl vertex => (vertex : V) ∈ (edge : Sym2 V)
    | _, _ => False
  symm := ⟨by
    intro a b relation
    cases a <;> cases b <;> exact relation⟩

abbrev IncidenceEdgeData (edges : Finset (Sym2 V)) :=
  Σ edge : ↥edges, {vertex : ↥(edgeVertexSupport edges) //
    (vertex : V) ∈ (edge : Sym2 V)}

theorem exists_incidenceEdgeData (edges : Finset (Sym2 V))
    (graphEdge : (incidenceGraph edges).edgeSet) :
    ∃ data : IncidenceEdgeData edges,
      graphEdge.1 = s(Sum.inl data.2.1, Sum.inr data.1) := by
  let first := graphEdge.1.out.1
  let second := graphEdge.1.out.2
  have edgeEq : s(first, second) = graphEdge.1 := Quot.out_eq graphEdge.1
  have adjacent : (incidenceGraph edges).Adj first second := by
    rw [← SimpleGraph.mem_edgeSet, edgeEq]
    exact graphEdge.2
  rcases firstEq : first with vertex | edge <;>
    rcases secondEq : second with otherVertex | otherEdge
  · simp [incidenceGraph, firstEq, secondEq] at adjacent
  · refine ⟨⟨otherEdge, ⟨vertex, ?_⟩⟩, ?_⟩
    · simpa [incidenceGraph, firstEq, secondEq] using adjacent
    · rw [← edgeEq]
      simp [firstEq, secondEq]
  · refine ⟨⟨edge, ⟨otherVertex, ?_⟩⟩, ?_⟩
    · simpa [incidenceGraph, firstEq, secondEq] using adjacent
    · rw [← edgeEq]
      simp [firstEq, secondEq, Sym2.eq_swap]
  · simp [incidenceGraph, firstEq, secondEq] at adjacent

noncomputable def incidenceEdgeData (edges : Finset (Sym2 V))
    (graphEdge : (incidenceGraph edges).edgeSet) : IncidenceEdgeData edges :=
  (exists_incidenceEdgeData edges graphEdge).choose

theorem incidenceEdge_eq_mk_data (edges : Finset (Sym2 V))
    (graphEdge : (incidenceGraph edges).edgeSet) :
    graphEdge.1 = s(Sum.inl (incidenceEdgeData edges graphEdge).2.1,
      Sum.inr (incidenceEdgeData edges graphEdge).1) :=
  (exists_incidenceEdgeData edges graphEdge).choose_spec

theorem incidenceEdgeData_injective (edges : Finset (Sym2 V)) :
    Function.Injective (incidenceEdgeData edges) := by
  intro first second equal
  apply Subtype.ext
  rw [incidenceEdge_eq_mk_data edges first, incidenceEdge_eq_mk_data edges second]
  rw [equal]

noncomputable def incidenceEdgeEmbedding (edges : Finset (Sym2 V)) :
    (incidenceGraph edges).edgeSet ↪ IncidenceEdgeData edges :=
  ⟨incidenceEdgeData edges, incidenceEdgeData_injective edges⟩

theorem card_incidenceGraph_edges_le (edges : Finset (Sym2 V)) :
    Nat.card (incidenceGraph edges).edgeSet ≤ 2 * edges.card := by
  classical
  have embeddingBound := Nat.card_le_card_of_injective
    (incidenceEdgeEmbedding edges) (incidenceEdgeEmbedding edges).injective
  rw [Nat.card_sigma] at embeddingBound
  calc
    Nat.card (incidenceGraph edges).edgeSet ≤
        ∑ edge : ↥edges,
          Nat.card {vertex : ↥(edgeVertexSupport edges) //
            (vertex : V) ∈ (edge : Sym2 V)} := embeddingBound
    _ ≤ ∑ _edge : ↥edges, 2 := by
      apply Finset.sum_le_sum
      intro edge _
      have subtypeEmbedding :
          {vertex : ↥(edgeVertexSupport edges) //
              (vertex : V) ∈ (edge : Sym2 V)} ↪
            ↥((edge : Sym2 V).toFinset) :=
        ⟨fun vertex => ⟨vertex.1.1, Sym2.mem_toFinset.mpr vertex.2⟩, by
          intro x y equal
          exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥((edge : Sym2 V).toFinset) => (z : V)) equal))⟩
      calc
        Nat.card {vertex : ↥(edgeVertexSupport edges) //
            (vertex : V) ∈ (edge : Sym2 V)} ≤
            Nat.card ↥((edge : Sym2 V).toFinset) :=
          Nat.card_le_card_of_injective subtypeEmbedding subtypeEmbedding.injective
        _ = (edge : Sym2 V).toFinset.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        _ ≤ 2 := by
          rw [Sym2.card_toFinset]
          split_ifs <;> omega
    _ = 2 * edges.card := by simp [mul_comm]


theorem card_le_two_of_four_surjective_partner {C : Type*} [Fintype C]
    (component : Fin 4 → C) (surjective : Function.Surjective component)
    (partner : ∀ i, ∃ j, j ≠ i ∧ component j = component i) :
    Fintype.card C ≤ 2 := by
  classical
  let first : C → Fin 4 := fun c => (surjective c).choose
  have firstSpec : ∀ c, component (first c) = c :=
    fun c => (surjective c).choose_spec
  let second : C → Fin 4 := fun c => (partner (first c)).choose
  have secondNe : ∀ c, second c ≠ first c :=
    fun c => (partner (first c)).choose_spec.1
  have secondSpec : ∀ c, component (second c) = c := by
    intro c
    rw [(partner (first c)).choose_spec.2, firstSpec]
  let pairMap : C → Fin 2 → Fin 4 := fun c index =>
    if index = 0 then first c else second c
  have pairMapSpec (c : C) (index : Fin 2) : component (pairMap c index) = c := by
    fin_cases index
    · simpa [pairMap] using firstSpec c
    · simpa [pairMap] using secondSpec c
  let pairEmbedding : C × Fin 2 ↪ Fin 4 :=
    { toFun := fun pair => pairMap pair.1 pair.2
      inj' := by
        rintro ⟨c, i⟩ ⟨d, j⟩ equal
        change pairMap c i = pairMap d j at equal
        have componentEq : c = d :=
          (pairMapSpec c i).symm.trans
            ((congrArg component equal).trans (pairMapSpec d j))
        subst d
        congr 1
        fin_cases i <;> fin_cases j
        · rfl
        · exfalso
          apply (secondNe c)
          simpa [pairMap] using equal.symm
        · exfalso
          apply (secondNe c)
          simpa [pairMap] using equal
        · rfl }
  have cardBound : Fintype.card (C × Fin 2) ≤ Fintype.card (Fin 4) :=
    Fintype.card_le_of_embedding pairEmbedding
  simp only [Fintype.card_prod, Fintype.card_fin] at cardBound
  omega


end Submission.Concentration



namespace Submission.Walks

theorem edgeVertexSupport_pathFinEdges {n : ℕ} (internalCount : ℕ)
    (start finish : Fin n) (internalVertices : Fin internalCount → Fin n) :
    Concentration.edgeVertexSupport
      (pathFinEdges internalCount start finish internalVertices).toFinset =
        pathVertices internalCount start finish internalVertices := by
  induction internalCount generalizing finish with
  | zero =>
      ext vertex
      simp [Concentration.edgeVertexSupport, pathFinEdges, pathVertices, Sym2.mem_iff]
  | succ internalCount inductionHypothesis =>
      let lastVertex := internalVertices (Fin.last internalCount)
      have lastMem : lastVertex ∈
          pathVertices internalCount start lastVertex (Fin.init internalVertices) :=
        finish_mem_pathVertices internalCount start lastVertex (Fin.init internalVertices)
      rw [pathFinEdges, List.toFinset_append, Concentration.edgeVertexSupport,
        Finset.union_biUnion]
      change Concentration.edgeVertexSupport
          (pathFinEdges internalCount start lastVertex
            (Fin.init internalVertices)).toFinset ∪
          Concentration.edgeVertexSupport [s(lastVertex, finish)].toFinset = _
      rw [inductionHypothesis]
      ext vertex
      change internalVertices (Fin.last internalCount) ∈
        pathVertices internalCount start (internalVertices (Fin.last internalCount))
          (Fin.init internalVertices) at lastMem
      simp [Concentration.edgeVertexSupport, pathVertices, lastVertex, Sym2.mem_iff]
      constructor
      · rintro (old | last | rfl)
        · exact Or.inr old
        · exact Or.inr (last ▸ lastMem)
        · exact Or.inl rfl
      · rintro (rfl | old)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl old

theorem edgeVertexSupport_closedWalkFinEdgeSupport {n internalCount : ℕ}
    (walk : PositiveClosedWalk n internalCount) :
    Concentration.edgeVertexSupport (closedWalkFinEdgeSupport walk) =
      closedWalkVertices walk := by
  exact edgeVertexSupport_pathFinEdges internalCount walk.1 walk.1 walk.2

end Submission.Walks


namespace Submission.Concentration

abbrev FourWalk (n internalCount : ℕ) :=
  Fin 4 → Walks.PositiveClosedWalk n internalCount

def fourFinEdgeSupport {n internalCount : ℕ} (walks : FourWalk n internalCount) :
    Finset (Sym2 (Fin n)) :=
  Finset.univ.biUnion fun index => Walks.closedWalkFinEdgeSupport (walks index)

def fourVertexSupport {n internalCount : ℕ} (walks : FourWalk n internalCount) :
    Finset (Fin n) :=
  Finset.univ.biUnion fun index => Walks.closedWalkVertices (walks index)

theorem edgeVertexSupport_fourFinEdgeSupport {n internalCount : ℕ}
    (walks : FourWalk n internalCount) :
    edgeVertexSupport (fourFinEdgeSupport walks) = fourVertexSupport walks := by
  rw [edgeVertexSupport, fourFinEdgeSupport, Finset.biUnion_biUnion]
  apply Finset.biUnion_congr rfl
  intro index _
  exact Walks.edgeVertexSupport_closedWalkFinEdgeSupport (walks index)

def incidenceVertexNode {V : Type*} [DecidableEq V]
    (edges : Finset (Sym2 V)) (vertex : V) (vertexMem : vertex ∈ edgeVertexSupport edges) :
    IncidenceNode edges :=
  Sum.inl ⟨vertex, vertexMem⟩

def incidenceFinEdgeNode {V : Type*} [DecidableEq V]
    (edges : Finset (Sym2 V)) (edge : Sym2 V) (edgeMem : edge ∈ edges) :
    IncidenceNode edges :=
  Sum.inr ⟨edge, edgeMem⟩

theorem mem_edgeVertexSupport_of_mem_pathVertices {n internalCount : ℕ}
    {edges : Finset (Sym2 (Fin n))} {start finish : Fin n}
    {internalVertices : Fin internalCount → Fin n}
    (supportSubset :
      (Walks.pathFinEdges internalCount start finish internalVertices).toFinset ⊆ edges)
    {vertex : Fin n}
    (vertexMem : vertex ∈ Walks.pathVertices internalCount start finish internalVertices) :
    vertex ∈ edgeVertexSupport edges := by
  have localMem : vertex ∈ edgeVertexSupport
      (Walks.pathFinEdges internalCount start finish internalVertices).toFinset := by
    rw [Walks.edgeVertexSupport_pathFinEdges]
    exact vertexMem
  exact Finset.biUnion_subset_biUnion_of_subset_left Sym2.toFinset supportSubset localMem

theorem path_incidence_reachable {n : ℕ} (edges : Finset (Sym2 (Fin n)))
    (internalCount : ℕ) (start finish : Fin n)
    (internalVertices : Fin internalCount → Fin n)
    (supportSubset :
      (Walks.pathFinEdges internalCount start finish internalVertices).toFinset ⊆ edges) :
    (∀ (vertex : Fin n)
        (vertexMem : vertex ∈
          Walks.pathVertices internalCount start finish internalVertices),
      (incidenceGraph edges).Reachable
        (incidenceVertexNode edges start
          (mem_edgeVertexSupport_of_mem_pathVertices supportSubset
            (Walks.start_mem_pathVertices internalCount start finish internalVertices)))
        (incidenceVertexNode edges vertex
          (mem_edgeVertexSupport_of_mem_pathVertices supportSubset vertexMem))) ∧
    (∀ (edge : Sym2 (Fin n))
        (edgeMem : edge ∈
          (Walks.pathFinEdges internalCount start finish internalVertices).toFinset),
      (incidenceGraph edges).Reachable
        (incidenceVertexNode edges start
          (mem_edgeVertexSupport_of_mem_pathVertices supportSubset
            (Walks.start_mem_pathVertices internalCount start finish internalVertices)))
        (incidenceFinEdgeNode edges edge (supportSubset edgeMem))) := by
  induction internalCount generalizing finish with
  | zero =>
      constructor
      · intro vertex vertexMem
        have vertexCases : vertex = start ∨ vertex = finish := by
          simpa [Walks.pathVertices] using vertexMem
        rcases vertexCases with vertexEq | vertexEq
        · subst vertex
          exact Reachable.refl _
        · subst vertex
          have edgeMem : s(start, finish) ∈ edges :=
            supportSubset (by simp [Walks.pathFinEdges])
          have startAdj : (incidenceGraph edges).Adj
              (incidenceVertexNode edges start
                (mem_edgeVertexSupport_of_mem_pathVertices supportSubset
                  (Walks.start_mem_pathVertices 0 start finish internalVertices)))
              (incidenceFinEdgeNode edges s(start, finish) edgeMem) := by
            exact Sym2.mem_mk_left start finish
          have finishAdj : (incidenceGraph edges).Adj
              (incidenceFinEdgeNode edges s(start, finish) edgeMem)
              (incidenceVertexNode edges finish
                (mem_edgeVertexSupport_of_mem_pathVertices supportSubset
                  (Walks.finish_mem_pathVertices 0 start finish internalVertices))) := by
            exact Sym2.mem_mk_right start finish
          exact startAdj.reachable.trans finishAdj.reachable
      · intro edge edgeMem
        have edgeEq : edge = s(start, finish) := by
          simpa [Walks.pathFinEdges] using edgeMem
        subst edge
        have startAdj : (incidenceGraph edges).Adj
            (incidenceVertexNode edges start
              (mem_edgeVertexSupport_of_mem_pathVertices supportSubset
                (Walks.start_mem_pathVertices 0 start finish internalVertices)))
            (incidenceFinEdgeNode edges s(start, finish) (supportSubset edgeMem)) := by
          exact Sym2.mem_mk_left start finish
        exact startAdj.reachable
  | succ internalCount inductionHypothesis =>
      let lastVertex := internalVertices (Fin.last internalCount)
      let oldInternalVertices := Fin.init internalVertices
      let oldEdges := Walks.pathFinEdges internalCount start lastVertex oldInternalVertices
      let newEdge : Sym2 (Fin n) := s(lastVertex, finish)
      have oldSubset : oldEdges.toFinset ⊆ edges := by
        intro edge edgeMem
        apply supportSubset
        change edge ∈ (oldEdges ++ [newEdge]).toFinset
        simp [edgeMem]
      have newEdgeMem : newEdge ∈ edges := by
        apply supportSubset
        change newEdge ∈ (oldEdges ++ [newEdge]).toFinset
        simp
      have oldReachable := inductionHypothesis lastVertex oldInternalVertices oldSubset
      have lastReachable := oldReachable.1 lastVertex
        (Walks.finish_mem_pathVertices internalCount start lastVertex oldInternalVertices)
      have lastAdjNew : (incidenceGraph edges).Adj
          (incidenceVertexNode edges lastVertex
            (mem_edgeVertexSupport_of_mem_pathVertices oldSubset
              (Walks.finish_mem_pathVertices internalCount start lastVertex oldInternalVertices)))
          (incidenceFinEdgeNode edges newEdge newEdgeMem) := by
        exact Sym2.mem_mk_left lastVertex finish
      have startToNew := lastReachable.trans lastAdjNew.reachable
      have newAdjFinish : (incidenceGraph edges).Adj
          (incidenceFinEdgeNode edges newEdge newEdgeMem)
          (incidenceVertexNode edges finish
            (mem_edgeVertexSupport_of_mem_pathVertices supportSubset
              (Walks.finish_mem_pathVertices (internalCount + 1) start finish
                internalVertices))) := by
        exact Sym2.mem_mk_right lastVertex finish
      constructor
      · intro vertex vertexMem
        have vertexCases : vertex = finish ∨
            vertex ∈ Walks.pathVertices internalCount start lastVertex oldInternalVertices := by
          simpa [Walks.pathVertices, lastVertex, oldInternalVertices] using vertexMem
        rcases vertexCases with rfl | oldMem
        · exact startToNew.trans newAdjFinish.reachable
        · exact oldReachable.1 vertex oldMem
      · intro edge edgeMem
        have edgeCases : edge = newEdge ∨ edge ∈ oldEdges.toFinset := by
          simpa [Walks.pathFinEdges, oldEdges, newEdge] using edgeMem
        rcases edgeCases with rfl | oldMem
        · exact startToNew
        · exact oldReachable.2 edge oldMem


end Submission.Concentration


namespace Submission.Concentration

def FourWalksOverlap {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (first second : Fin 4) : Prop :=
  ∃ edge, edge ∈ Walks.closedWalkFinEdgeSupport (walks first) ∧
    edge ∈ Walks.closedWalkFinEdgeSupport (walks second)

def FourWalksNoIsolated {n internalCount : ℕ} (walks : FourWalk n internalCount) : Prop :=
  ∀ first, ∃ second, second ≠ first ∧ FourWalksOverlap walks first second

theorem closedWalkFinEdgeSupport_subset_four {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (index : Fin 4) :
    Walks.closedWalkFinEdgeSupport (walks index) ⊆ fourFinEdgeSupport walks :=
  by
    rw [fourFinEdgeSupport]
    exact Finset.subset_biUnion_of_mem
      (fun current : Fin 4 => Walks.closedWalkFinEdgeSupport (walks current))
      (Finset.mem_univ index)

noncomputable def fourWalkStartNode {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (index : Fin 4) :
    IncidenceNode (fourFinEdgeSupport walks) :=
  incidenceVertexNode (fourFinEdgeSupport walks) (walks index).1
    (mem_edgeVertexSupport_of_mem_pathVertices
      (closedWalkFinEdgeSupport_subset_four walks index)
      (Walks.start_mem_pathVertices internalCount (walks index).1
        (walks index).1 (walks index).2))

noncomputable def fourWalkComponent {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (index : Fin 4) :
    (incidenceGraph (fourFinEdgeSupport walks)).ConnectedComponent :=
  (incidenceGraph (fourFinEdgeSupport walks)).connectedComponentMk
    (fourWalkStartNode walks index)

theorem fourWalk_vertex_reachable {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (index : Fin 4)
    {vertex : Fin n} (vertexMem : vertex ∈ Walks.closedWalkVertices (walks index)) :
    (incidenceGraph (fourFinEdgeSupport walks)).Reachable
      (fourWalkStartNode walks index)
      (incidenceVertexNode (fourFinEdgeSupport walks) vertex
        (by
          rw [edgeVertexSupport_fourFinEdgeSupport]
          exact Finset.mem_biUnion.mpr ⟨index, Finset.mem_univ _, vertexMem⟩)) := by
  exact (path_incidence_reachable (fourFinEdgeSupport walks) internalCount
    (walks index).1 (walks index).1 (walks index).2
    (closedWalkFinEdgeSupport_subset_four walks index)).1 vertex vertexMem

theorem fourWalk_edge_reachable {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (index : Fin 4)
    {edge : Sym2 (Fin n)}
    (edgeMem : edge ∈ Walks.closedWalkFinEdgeSupport (walks index)) :
    (incidenceGraph (fourFinEdgeSupport walks)).Reachable
      (fourWalkStartNode walks index)
      (incidenceFinEdgeNode (fourFinEdgeSupport walks) edge
        ((closedWalkFinEdgeSupport_subset_four walks index) edgeMem)) := by
  exact (path_incidence_reachable (fourFinEdgeSupport walks) internalCount
    (walks index).1 (walks index).1 (walks index).2
    (closedWalkFinEdgeSupport_subset_four walks index)).2 edge edgeMem

theorem fourWalkComponent_surjective {n internalCount : ℕ}
    (walks : FourWalk n internalCount) :
    Function.Surjective (fourWalkComponent walks) := by
  intro component
  let node := component.out
  have nodeComponent :
      (incidenceGraph (fourFinEdgeSupport walks)).connectedComponentMk node = component :=
    component.out_eq
  cases nodeEq : node with
  | inl vertex =>
      rw [nodeEq] at nodeComponent
      have vertexProperty := vertex.property
      change vertex.val ∈
        (fourFinEdgeSupport walks).biUnion Sym2.toFinset at vertexProperty
      rw [Finset.mem_biUnion] at vertexProperty
      obtain ⟨edge, edgeMemFour, vertexMemEdge⟩ := vertexProperty
      rw [fourFinEdgeSupport, Finset.mem_biUnion] at edgeMemFour
      obtain ⟨index, _, edgeMemWalk⟩ := edgeMemFour
      refine ⟨index, ?_⟩
      have toEdge := fourWalk_edge_reachable walks index edgeMemWalk
      have edgeToVertex : (incidenceGraph (fourFinEdgeSupport walks)).Reachable
          (incidenceFinEdgeNode (fourFinEdgeSupport walks) edge
            ((closedWalkFinEdgeSupport_subset_four walks index) edgeMemWalk))
          (Sum.inl vertex) := by
        exact (show (incidenceGraph (fourFinEdgeSupport walks)).Adj
          (incidenceFinEdgeNode (fourFinEdgeSupport walks) edge
            ((closedWalkFinEdgeSupport_subset_four walks index) edgeMemWalk))
          (Sum.inl vertex) from Sym2.mem_toFinset.mp vertexMemEdge).reachable
      exact (ConnectedComponent.sound (toEdge.trans edgeToVertex)).trans nodeComponent
  | inr edge =>
      rw [nodeEq] at nodeComponent
      have edgeProperty := edge.property
      change edge.val ∈ Finset.univ.biUnion
        (fun current : Fin 4 => Walks.closedWalkFinEdgeSupport (walks current)) at edgeProperty
      rw [Finset.mem_biUnion] at edgeProperty
      obtain ⟨index, _, edgeMemWalk⟩ := edgeProperty
      refine ⟨index, ?_⟩
      exact (ConnectedComponent.sound
        (fourWalk_edge_reachable walks index edgeMemWalk)).trans nodeComponent

theorem fourWalkComponent_partner_of_noIsolated {n internalCount : ℕ}
    {walks : FourWalk n internalCount} (noIsolated : FourWalksNoIsolated walks)
    (index : Fin 4) :
    ∃ partner, partner ≠ index ∧
      fourWalkComponent walks partner = fourWalkComponent walks index := by
  obtain ⟨partner, partnerNe, edge, edgeMemIndex, edgeMemPartner⟩ := noIsolated index
  refine ⟨partner, partnerNe, ?_⟩
  apply ConnectedComponent.sound
  exact (fourWalk_edge_reachable walks partner edgeMemPartner).trans
    (fourWalk_edge_reachable walks index edgeMemIndex).symm

theorem card_fourWalkComponents_le_two {n internalCount : ℕ}
    {walks : FourWalk n internalCount} (noIsolated : FourWalksNoIsolated walks) :
    Nat.card (incidenceGraph (fourFinEdgeSupport walks)).ConnectedComponent ≤ 2 := by
  rw [Nat.card_eq_fintype_card]
  exact card_le_two_of_four_surjective_partner (fourWalkComponent walks)
    (fourWalkComponent_surjective walks)
    (fourWalkComponent_partner_of_noIsolated noIsolated)

theorem card_fourVertexSupport_le_edgeSupport_add_two {n internalCount : ℕ}
    {walks : FourWalk n internalCount} (noIsolated : FourWalksNoIsolated walks) :
    (fourVertexSupport walks).card ≤ (fourFinEdgeSupport walks).card + 2 := by
  classical
  let edges := fourFinEdgeSupport walks
  let graph := incidenceGraph edges
  letI : DecidableRel graph.Adj := fun _ _ => Classical.propDecidable _
  have graphBound := card_vertices_le_edges_add_components graph
  have incidenceEdgeBound := card_incidenceGraph_edges_le edges
  have componentBound : Nat.card graph.ConnectedComponent ≤ 2 :=
    card_fourWalkComponents_le_two noIsolated
  have vertexSupportEq : edgeVertexSupport edges = fourVertexSupport walks :=
    edgeVertexSupport_fourFinEdgeSupport walks
  have vertexCardEq : (edgeVertexSupport edges).card = (fourVertexSupport walks).card :=
    congrArg Finset.card vertexSupportEq
  have graphEdgeCard : graph.edgeFinset.card = Nat.card graph.edgeSet := by
    simpa [Nat.card_eq_fintype_card] using (SimpleGraph.edgeFinset_card (G := graph))
  simp only [IncidenceNode, Fintype.card_sum, Fintype.card_coe] at graphBound
  rw [graphEdgeCard] at graphBound
  have edgesCardEq : edges.card = (fourFinEdgeSupport walks).card := rfl
  have graphEdgeNatEq : Nat.card graph.edgeSet =
      Nat.card (incidenceGraph edges).edgeSet := rfl
  omega


end Submission.Concentration


namespace Submission.Concentration

def selectedEdgeMultiset {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) : Multiset Helpers.UpperIndex :=
  indices.1.bind fun index =>
    (Walks.closedWalkEdges (walks index) : Multiset Helpers.UpperIndex)

def selectedEdgeSupport {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) : Finset Helpers.UpperIndex :=
  (selectedEdgeMultiset walks indices).toFinset

def selectedEdgeMultiplicity {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) (edge : Helpers.UpperIndex) : ℕ :=
  Multiset.count edge (selectedEdgeMultiset walks indices)

noncomputable def selectedRandomWalkWeight {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) (ω : Ω) : ℝ :=
  ((selectedEdgeMultiset walks indices).map fun edge =>
    Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω).prod

theorem selectedRandomWalkWeight_eq_prod {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) (ω : Ω) :
    selectedRandomWalkWeight μ cutoff X walks indices ω =
      ∏ index ∈ indices, Walks.randomClosedWalkWeight μ cutoff X (walks index) ω := by
  classical
  rw [selectedRandomWalkWeight, selectedEdgeMultiset, Multiset.map_bind,
    Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  rfl

theorem card_selectedEdgeMultiset {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4)) :
    (selectedEdgeMultiset walks indices).card = indices.card * (internalCount + 1) := by
  simp [selectedEdgeMultiset, Walks.length_closedWalkEdges, Multiset.card_bind]

theorem selectedRandomWalkWeight_eq_grouped {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) (ω : Ω) :
    selectedRandomWalkWeight μ cutoff X walks indices ω =
      ∏ edge ∈ selectedEdgeSupport walks indices,
        Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
          selectedEdgeMultiplicity walks indices edge := by
  unfold selectedRandomWalkWeight selectedEdgeSupport selectedEdgeMultiplicity
  simpa using Finset.prod_multiset_map_count (selectedEdgeMultiset walks indices)
    (fun edge => Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω)

noncomputable def groupedSelectedRandomWalkWeight {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) (ω : Ω) : ℝ :=
  ∏ edge : ↥(selectedEdgeSupport walks indices),
    Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
      selectedEdgeMultiplicity walks indices edge

theorem selectedRandomWalkWeight_eq_groupedSubtype {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) (ω : Ω) :
    selectedRandomWalkWeight μ cutoff X walks indices ω =
      groupedSelectedRandomWalkWeight μ cutoff X walks indices ω := by
  rw [selectedRandomWalkWeight_eq_grouped, groupedSelectedRandomWalkWeight]
  exact Finset.prod_subtype (selectedEdgeSupport walks indices) (fun _ => Iff.rfl) _

theorem integral_groupedSelectedRandomWalkWeight_eq_prod
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    (cutoff : ℝ) {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) :
    (∫ ω, groupedSelectedRandomWalkWeight μ cutoff X walks indices ω ∂μ) =
      ∏ edge : ↥(selectedEdgeSupport walks indices),
        ∫ ω, Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
          selectedEdgeMultiplicity walks indices edge ∂μ := by
  let restrictedEntry : ↥(selectedEdgeSupport walks indices) → Ω → ℝ := fun edge =>
    Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge
  let power : (edge : ↥(selectedEdgeSupport walks indices)) → ℝ → ℝ := fun edge value =>
    value ^ selectedEdgeMultiplicity walks indices edge
  have independence : iIndepFun restrictedEntry μ :=
    (h.normalizedCenteredTruncated_independent cutoff).precomp Subtype.val_injective
  have entryMeasurable : ∀ edge, AEMeasurable (restrictedEntry edge) μ :=
    fun edge => (h.normalizedCenteredTruncatedEntry_measurable cutoff edge).aemeasurable
  have powerMeasurable : ∀ edge,
      AEStronglyMeasurable (power edge) (μ.map (restrictedEntry edge)) :=
    fun edge => (continuous_id.pow
      (selectedEdgeMultiplicity walks indices edge)).aestronglyMeasurable
  have factorization := independence.integral_fun_prod_comp entryMeasurable powerMeasurable
  simpa only [groupedSelectedRandomWalkWeight, restrictedEntry, power] using factorization

theorem integral_selectedRandomWalkWeight_eq_prod
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    (cutoff : ℝ) {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) :
    (∫ ω, selectedRandomWalkWeight μ cutoff X walks indices ω ∂μ) =
      ∏ edge : ↥(selectedEdgeSupport walks indices),
        ∫ ω, Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
          selectedEdgeMultiplicity walks indices edge ∂μ := by
  apply Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    selectedRandomWalkWeight_eq_groupedSubtype μ cutoff X walks indices ω))
  exact integral_groupedSelectedRandomWalkWeight_eq_prod h cutoff walks indices

end Submission.Concentration

namespace Submission.Concentration

theorem sum_count_toFinset_eq_card {α : Type*} [DecidableEq α]
    (values : Multiset α) :
    ∑ value ∈ values.toFinset, values.count value = values.card := by
  let list := values.toList
  have listEq : (list : Multiset α) = values := Multiset.coe_toList values
  rw [← listEq]
  simpa only [List.toFinset_coe, Multiset.coe_count, Multiset.coe_card] using
    (List.sum_toFinset_count_eq_length list)

theorem sum_selectedEdgeMultiplicity {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4)) :
    (∑ edge : ↥(selectedEdgeSupport walks indices),
      selectedEdgeMultiplicity walks indices edge) =
        indices.card * (internalCount + 1) := by
  calc
    (∑ edge : ↥(selectedEdgeSupport walks indices),
        selectedEdgeMultiplicity walks indices edge) =
        ∑ edge ∈ selectedEdgeSupport walks indices,
          selectedEdgeMultiplicity walks indices edge :=
      (Finset.sum_subtype (selectedEdgeSupport walks indices)
        (fun _ => Iff.rfl) (selectedEdgeMultiplicity walks indices)).symm
    _ = (selectedEdgeMultiset walks indices).card :=
      sum_count_toFinset_eq_card (selectedEdgeMultiset walks indices)
    _ = indices.card * (internalCount + 1) :=
      card_selectedEdgeMultiset walks indices

def SelectedSingletonFree {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) : Prop :=
  ∀ edge ∈ selectedEdgeSupport walks indices,
    2 ≤ selectedEdgeMultiplicity walks indices edge

theorem integral_selectedRandomWalkWeight_eq_zero_of_singleton
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    (cutoff : ℝ) {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) (edge : Helpers.UpperIndex)
    (edgeMem : edge ∈ selectedEdgeSupport walks indices)
    (singleton : selectedEdgeMultiplicity walks indices edge = 1) :
    ∫ ω, selectedRandomWalkWeight μ cutoff X walks indices ω ∂μ = 0 := by
  rw [integral_selectedRandomWalkWeight_eq_prod h cutoff walks indices]
  apply Finset.prod_eq_zero (s := Finset.univ)
    (i := (⟨edge, edgeMem⟩ : ↥(selectedEdgeSupport walks indices))) (Finset.mem_univ _)
  rw [singleton]
  simpa only [pow_one, Subtype.coe_mk] using
    h.normalizedCenteredTruncated_mean cutoff edge

theorem selectedRandomWalkWeight_integrable_of_variance_lower
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4))
    (varianceLower : ∀ edge ∈ selectedEdgeSupport walks indices,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    Integrable (selectedRandomWalkWeight μ cutoff X walks indices) μ := by
  have groupedIntegrable : Integrable
      (groupedSelectedRandomWalkWeight μ cutoff X walks indices) μ := by
    apply Integrable.of_bound (by
      unfold groupedSelectedRandomWalkWeight
      exact Finset.aestronglyMeasurable_fun_prod
        (Finset.univ : Finset ↥(selectedEdgeSupport walks indices))
        (fun edge _ =>
          ((h.normalizedCenteredTruncatedEntry_measurable cutoff edge).pow_const
            (selectedEdgeMultiplicity walks indices edge)).aestronglyMeasurable)) ((4 * cutoff) ^ (indices.card * (internalCount + 1)))
    filter_upwards [] with ω
    rw [groupedSelectedRandomWalkWeight, Real.norm_eq_abs, Finset.abs_prod]
    calc
      ∏ edge : ↥(selectedEdgeSupport walks indices),
          |Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
            selectedEdgeMultiplicity walks indices edge| ≤
          ∏ edge : ↥(selectedEdgeSupport walks indices),
            (4 * cutoff) ^ selectedEdgeMultiplicity walks indices edge := by
        apply Finset.prod_le_prod₀
        · intro edge _
          exact abs_nonneg _
        · intro edge _
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (h.abs_normalizedCenteredTruncatedEntry_le cutoffNonneg edge ω
              (varianceLower edge edge.property)) _
      _ = (4 * cutoff) ^
          (∑ edge : ↥(selectedEdgeSupport walks indices),
            selectedEdgeMultiplicity walks indices edge) := by
        simpa using Finset.prod_pow_eq_pow_sum
          (Finset.univ : Finset ↥(selectedEdgeSupport walks indices))
          (fun edge : ↥(selectedEdgeSupport walks indices) =>
            selectedEdgeMultiplicity walks indices edge) (4 * cutoff)
      _ = (4 * cutoff) ^ (indices.card * (internalCount + 1)) := by
        rw [sum_selectedEdgeMultiplicity]
  exact groupedIntegrable.congr (ae_of_all _ fun ω =>
    (selectedRandomWalkWeight_eq_groupedSubtype μ cutoff X walks indices ω).symm)

theorem abs_integral_selectedRandomWalkWeight_le_excessMultiplicity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4))
    (singletonFree : SelectedSingletonFree walks indices)
    (varianceLower : ∀ edge ∈ selectedEdgeSupport walks indices,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    |∫ ω, selectedRandomWalkWeight μ cutoff X walks indices ω ∂μ| ≤
      (4 * cutoff) ^
        (indices.card * (internalCount + 1) -
          2 * (selectedEdgeSupport walks indices).card) := by
  rw [integral_selectedRandomWalkWeight_eq_prod h cutoff walks indices,
    Finset.abs_prod]
  calc
    ∏ edge : ↥(selectedEdgeSupport walks indices),
        |∫ ω, Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
          selectedEdgeMultiplicity walks indices edge ∂μ| ≤
        ∏ edge : ↥(selectedEdgeSupport walks indices),
          (4 * cutoff) ^ (selectedEdgeMultiplicity walks indices edge - 2) := by
      apply Finset.prod_le_prod₀
      · intro edge _
        exact abs_nonneg _
      · intro edge _
        exact Walks.abs_integral_normalizedCenteredTruncatedEntry_pow_le
          h cutoffNonneg edge (varianceLower edge edge.property)
            (singletonFree edge edge.property)
    _ = (4 * cutoff) ^
        (indices.card * (internalCount + 1) -
          2 * (selectedEdgeSupport walks indices).card) := by
      rw [show (∏ edge : ↥(selectedEdgeSupport walks indices),
          (4 * cutoff) ^ (selectedEdgeMultiplicity walks indices edge - 2)) =
          (4 * cutoff) ^
            (∑ edge : ↥(selectedEdgeSupport walks indices),
              (selectedEdgeMultiplicity walks indices edge - 2)) by
        simpa using Finset.prod_pow_eq_pow_sum
          (Finset.univ : Finset ↥(selectedEdgeSupport walks indices))
          (fun edge => selectedEdgeMultiplicity walks indices edge - 2) (4 * cutoff)]
      congr 1
      rw [show (∑ edge : ↥(selectedEdgeSupport walks indices),
          (selectedEdgeMultiplicity walks indices edge - 2)) =
          (∑ edge : ↥(selectedEdgeSupport walks indices),
            selectedEdgeMultiplicity walks indices edge) -
              ∑ _edge : ↥(selectedEdgeSupport walks indices), 2 by
        simpa using Finset.sum_tsub_distrib
          (Finset.univ : Finset ↥(selectedEdgeSupport walks indices))
          (fun edge _ => singletonFree edge edge.property)]
      rw [sum_selectedEdgeMultiplicity]
      simp [Nat.mul_comm]

end Submission.Concentration

namespace Submission.Concentration

theorem selectedEdgeSupport_eq_biUnion {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4)) :
    selectedEdgeSupport walks indices =
      indices.biUnion fun index => Walks.edgeSupport (walks index) := by
  ext edge
  simp [selectedEdgeSupport, selectedEdgeMultiset, Walks.edgeSupport]

theorem mem_closedWalkEdges_iff {n internalCount : ℕ}
    (walk : Walks.PositiveClosedWalk n internalCount) (edge : Helpers.UpperIndex) :
    edge ∈ Walks.closedWalkEdges walk ↔
      ∃ finEdge ∈ Walks.closedWalkFinEdgeSupport walk,
        Walks.finEdgeToUpperIndex finEdge = edge := by
  rw [Walks.closedWalkEdges, ← Walks.map_pathFinEdges_finEdgeToUpperIndex]
  simp [Walks.closedWalkFinEdgeSupport]

def fourUpperEdgeSupport {n internalCount : ℕ} (walks : FourWalk n internalCount) :
    Finset Helpers.UpperIndex :=
  selectedEdgeSupport walks Finset.univ

theorem fourUpperEdgeSupport_eq_map {n internalCount : ℕ}
    (walks : FourWalk n internalCount) :
    fourUpperEdgeSupport walks =
      (fourFinEdgeSupport walks).map Walks.finEdgeToUpperIndex := by
  rw [fourUpperEdgeSupport, selectedEdgeSupport_eq_biUnion]
  ext edge
  constructor
  · intro edgeMem
    obtain ⟨index, _, edgeMemWalk⟩ := Finset.mem_biUnion.mp edgeMem
    rw [Walks.edgeSupport_eq_map_closedWalkFinEdgeSupport] at edgeMemWalk
    obtain ⟨finEdge, finEdgeMem, finEdgeMap⟩ := Finset.mem_map.mp edgeMemWalk
    apply Finset.mem_map.mpr
    refine ⟨finEdge, ?_, finEdgeMap⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨index, Finset.mem_univ _, finEdgeMem⟩
  · intro edgeMem
    obtain ⟨finEdge, finEdgeMem, finEdgeMap⟩ := Finset.mem_map.mp edgeMem
    obtain ⟨index, _, finEdgeMemWalk⟩ := Finset.mem_biUnion.mp finEdgeMem
    apply Finset.mem_biUnion.mpr
    refine ⟨index, Finset.mem_univ _, ?_⟩
    rw [Walks.edgeSupport_eq_map_closedWalkFinEdgeSupport]
    exact Finset.mem_map.mpr ⟨finEdge, finEdgeMemWalk, finEdgeMap⟩

theorem card_fourUpperEdgeSupport {n internalCount : ℕ}
    (walks : FourWalk n internalCount) :
    (fourUpperEdgeSupport walks).card = (fourFinEdgeSupport walks).card := by
  rw [fourUpperEdgeSupport_eq_map, Finset.card_map]

end Submission.Concentration

namespace Submission.Concentration

theorem selectedEdgeMultiplicity_pos_iff_mem {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4))
    (edge : Helpers.UpperIndex) :
    0 < selectedEdgeMultiplicity walks indices edge ↔
      edge ∈ selectedEdgeSupport walks indices := by
  rw [selectedEdgeMultiplicity, selectedEdgeSupport, Multiset.count_pos,
    Multiset.mem_toFinset]

theorem abs_integral_selectedRandomWalkWeight_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4))
    (varianceLower : ∀ edge ∈ selectedEdgeSupport walks indices,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    |∫ ω, selectedRandomWalkWeight μ cutoff X walks indices ω ∂μ| ≤
      (4 * cutoff) ^
        (indices.card * (internalCount + 1) -
          2 * (selectedEdgeSupport walks indices).card) := by
  by_cases singletonFree : SelectedSingletonFree walks indices
  · exact abs_integral_selectedRandomWalkWeight_le_excessMultiplicity
      h cutoffNonneg walks indices singletonFree varianceLower
  · rw [SelectedSingletonFree] at singletonFree
    push Not at singletonFree
    obtain ⟨edge, edgeMem, multiplicityLt⟩ := singletonFree
    have multiplicityPos : 0 < selectedEdgeMultiplicity walks indices edge :=
      (selectedEdgeMultiplicity_pos_iff_mem walks indices edge).2 edgeMem
    have multiplicityOne : selectedEdgeMultiplicity walks indices edge = 1 := by omega
    rw [integral_selectedRandomWalkWeight_eq_zero_of_singleton
      h cutoff walks indices edge edgeMem multiplicityOne, abs_zero]
    positivity

end Submission.Concentration

namespace Submission.Concentration

theorem selectedEdgeSupport_subset_fourUpper {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4)) :
    selectedEdgeSupport walks indices ⊆ fourUpperEdgeSupport walks := by
  rw [selectedEdgeSupport_eq_biUnion, fourUpperEdgeSupport,
    selectedEdgeSupport_eq_biUnion]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ indices)

theorem two_mul_card_selectedEdgeSupport_le {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4))
    (singletonFree : SelectedSingletonFree walks indices) :
    2 * (selectedEdgeSupport walks indices).card ≤
      indices.card * (internalCount + 1) := by
  rw [← sum_selectedEdgeMultiplicity walks indices]
  calc
    2 * (selectedEdgeSupport walks indices).card =
        ∑ _edge : ↥(selectedEdgeSupport walks indices), 2 := by simp [mul_comm]
    _ ≤ ∑ edge : ↥(selectedEdgeSupport walks indices),
        selectedEdgeMultiplicity walks indices edge := by
      apply Finset.sum_le_sum
      intro edge _
      exact singletonFree edge edge.property

noncomputable def centeredRandomWalkWeight {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walk : Walks.PositiveClosedWalk n internalCount)
    (ω : Ω) : ℝ :=
  Walks.randomClosedWalkWeight μ cutoff X walk ω -
    ∫ ω', Walks.randomClosedWalkWeight μ cutoff X walk ω' ∂μ

noncomputable def centeredFourWalkProduct {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walks : FourWalk n internalCount) (ω : Ω) : ℝ :=
  ∏ index : Fin 4, centeredRandomWalkWeight μ cutoff X (walks index) ω

theorem centeredFourWalkProduct_eq_powerset_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (cutoff : ℝ)
    (X : ℕ → ℕ → Ω → ℝ) {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (ω : Ω) :
    centeredFourWalkProduct μ cutoff X walks ω =
      ∑ constants ∈ (Finset.univ : Finset (Fin 4)).powerset,
        (-1 : ℝ) ^ constants.card *
          selectedRandomWalkWeight μ cutoff X walks (Finset.univ \ constants) ω *
          ∏ index ∈ constants,
            ∫ ω', Walks.randomClosedWalkWeight μ cutoff X (walks index) ω' ∂μ := by
  unfold centeredFourWalkProduct centeredRandomWalkWeight
  rw [Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro constants constantsMem
  rw [selectedRandomWalkWeight_eq_prod]

end Submission.Concentration

namespace Submission.Concentration

theorem selectedRandomWalkWeight_singleton {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (index : Fin 4) (ω : Ω) :
    selectedRandomWalkWeight μ cutoff X walks {index} ω =
      Walks.randomClosedWalkWeight μ cutoff X (walks index) ω := by
  rw [selectedRandomWalkWeight_eq_prod]
  simp

theorem selectedEdgeSupport_singleton {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (index : Fin 4) :
    selectedEdgeSupport walks {index} = Walks.edgeSupport (walks index) := by
  rw [selectedEdgeSupport_eq_biUnion]
  simp

theorem card_fourUpperEdgeSupport_le_blocks {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (constants : Finset (Fin 4)) :
    (fourUpperEdgeSupport walks).card ≤
      (selectedEdgeSupport walks (Finset.univ \ constants)).card +
        ∑ index ∈ constants, (selectedEdgeSupport walks {index}).card := by
  let singletonSupports : Fin 4 → Finset Helpers.UpperIndex := fun index =>
    selectedEdgeSupport walks {index}
  have supportSubset : fourUpperEdgeSupport walks ⊆
      selectedEdgeSupport walks (Finset.univ \ constants) ∪
        constants.biUnion singletonSupports := by
    intro edge edgeMem
    rw [fourUpperEdgeSupport, selectedEdgeSupport_eq_biUnion,
      Finset.mem_biUnion] at edgeMem
    obtain ⟨index, _, edgeMemWalk⟩ := edgeMem
    by_cases indexMem : index ∈ constants
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨index, indexMem, ?_⟩
      change edge ∈ selectedEdgeSupport walks {index}
      rw [selectedEdgeSupport_singleton]
      exact edgeMemWalk
    · apply Finset.mem_union_left
      rw [selectedEdgeSupport_eq_biUnion, Finset.mem_biUnion]
      exact ⟨index, by simp [indexMem], edgeMemWalk⟩
  calc
    (fourUpperEdgeSupport walks).card ≤
        (selectedEdgeSupport walks (Finset.univ \ constants) ∪
          constants.biUnion singletonSupports).card :=
      Finset.card_le_card supportSubset
    _ ≤ (selectedEdgeSupport walks (Finset.univ \ constants)).card +
        (constants.biUnion singletonSupports).card :=
      Finset.card_union_le _ _
    _ ≤ (selectedEdgeSupport walks (Finset.univ \ constants)).card +
        ∑ index ∈ constants, (selectedEdgeSupport walks {index}).card := by
      apply Nat.add_le_add_left
      simpa [singletonSupports] using
        (Finset.card_biUnion_le (s := constants) (t := singletonSupports))

theorem centeredExpansion_exponent_le {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (constants : Finset (Fin 4))
    (constantsSubset : constants ⊆ Finset.univ)
    (jointSingletonFree :
      SelectedSingletonFree walks (Finset.univ \ constants))
    (singletonsSingletonFree :
      ∀ index ∈ constants, SelectedSingletonFree walks {index}) :
    ((Finset.univ \ constants).card * (internalCount + 1) -
        2 * (selectedEdgeSupport walks (Finset.univ \ constants)).card) +
      ∑ index ∈ constants,
        ((internalCount + 1) - 2 * (selectedEdgeSupport walks {index}).card) ≤
      4 * (internalCount + 1) - 2 * (fourUpperEdgeSupport walks).card := by
  have jointLower := two_mul_card_selectedEdgeSupport_le walks
    (Finset.univ \ constants) jointSingletonFree
  have singletonLower : ∀ index ∈ constants,
      2 * (selectedEdgeSupport walks {index}).card ≤ internalCount + 1 := by
    intro index indexMem
    simpa using two_mul_card_selectedEdgeSupport_le walks {index}
      (singletonsSingletonFree index indexMem)
  have singletonSumLower :
      2 * (∑ index ∈ constants, (selectedEdgeSupport walks {index}).card) ≤
        constants.card * (internalCount + 1) := by
    calc
      2 * (∑ index ∈ constants, (selectedEdgeSupport walks {index}).card) =
          ∑ index ∈ constants,
            2 * (selectedEdgeSupport walks {index}).card := by
        simp [Finset.mul_sum]
      _ ≤ ∑ _index ∈ constants, (internalCount + 1) := by
        apply Finset.sum_le_sum
        intro index indexMem
        exact singletonLower index indexMem
      _ = constants.card * (internalCount + 1) := by simp
  have singletonSubEq :
      (∑ index ∈ constants,
        ((internalCount + 1) - 2 * (selectedEdgeSupport walks {index}).card)) =
        constants.card * (internalCount + 1) -
          2 * (∑ index ∈ constants,
            (selectedEdgeSupport walks {index}).card) := by
    rw [Finset.sum_tsub_distrib constants (fun index indexMem =>
      singletonLower index indexMem)]
    simp [Finset.mul_sum]
  have partitionCard :
      (Finset.univ \ constants).card + constants.card = 4 := by
    simpa [Finset.union_eq_left.mpr constantsSubset] using
      Finset.card_sdiff_add_card (Finset.univ : Finset (Fin 4)) constants
  have lengthPartition :
      (Finset.univ \ constants).card * (internalCount + 1) +
        constants.card * (internalCount + 1) = 4 * (internalCount + 1) := by
    rw [← Nat.add_mul, partitionCard]
  have jointSubCancel := Nat.sub_add_cancel jointLower
  have singletonSubCancel := Nat.sub_add_cancel singletonSumLower
  have supportCard := card_fourUpperEdgeSupport_le_blocks walks constants
  omega

end Submission.Concentration

namespace Submission.Concentration

theorem abs_integral_randomClosedWalkWeight_le_general
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (index : Fin 4)
    (varianceLower : ∀ edge ∈ Walks.edgeSupport (walks index),
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    |∫ ω, Walks.randomClosedWalkWeight μ cutoff X (walks index) ω ∂μ| ≤
      (4 * cutoff) ^
        ((internalCount + 1) - 2 * (Walks.edgeSupport (walks index)).card) := by
  have bound := abs_integral_selectedRandomWalkWeight_le h cutoffNonneg walks {index}
    (by
      intro edge edgeMem
      rw [selectedEdgeSupport_singleton] at edgeMem
      exact varianceLower edge edgeMem)
  rw [show (∫ ω, selectedRandomWalkWeight μ cutoff X walks {index} ω ∂μ) =
      ∫ ω, Walks.randomClosedWalkWeight μ cutoff X (walks index) ω ∂μ by
    apply integral_congr_ae
    filter_upwards [] with ω
    exact selectedRandomWalkWeight_singleton μ cutoff X walks index ω] at bound
  simpa [selectedEdgeSupport_singleton] using bound

theorem abs_integral_centeredExpansionTerm_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (baseOne : 1 ≤ 4 * cutoff)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (constants : Finset (Fin 4)) (constantsSubset : constants ⊆ Finset.univ)
    (jointSingletonFree : SelectedSingletonFree walks (Finset.univ \ constants))
    (singletonsSingletonFree :
      ∀ index ∈ constants, SelectedSingletonFree walks {index})
    (varianceLower : ∀ edge ∈ fourUpperEdgeSupport walks,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    |∫ ω, (-1 : ℝ) ^ constants.card *
        selectedRandomWalkWeight μ cutoff X walks (Finset.univ \ constants) ω *
        (∏ index ∈ constants,
          ∫ ω', Walks.randomClosedWalkWeight μ cutoff X (walks index) ω' ∂μ) ∂μ| ≤
      (4 * cutoff) ^
        (4 * (internalCount + 1) - 2 * (fourUpperEdgeSupport walks).card) := by
  let jointIndices := (Finset.univ : Finset (Fin 4)) \ constants
  let constantProduct := ∏ index ∈ constants,
    ∫ ω', Walks.randomClosedWalkWeight μ cutoff X (walks index) ω' ∂μ
  have jointVariance : ∀ edge ∈ selectedEdgeSupport walks jointIndices,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge := by
    intro edge edgeMem
    exact varianceLower edge (selectedEdgeSupport_subset_fourUpper walks jointIndices edgeMem)
  have jointBound := abs_integral_selectedRandomWalkWeight_le_excessMultiplicity
    h cutoffNonneg walks jointIndices jointSingletonFree jointVariance
  have individualBound : ∀ index ∈ constants,
      |∫ ω, Walks.randomClosedWalkWeight μ cutoff X (walks index) ω ∂μ| ≤
        (4 * cutoff) ^
          ((internalCount + 1) - 2 * (selectedEdgeSupport walks {index}).card) := by
    intro index indexMem
    have bound := abs_integral_randomClosedWalkWeight_le_general h cutoffNonneg walks index
      (by
        intro edge edgeMem
        exact varianceLower edge (selectedEdgeSupport_subset_fourUpper walks {index}
          (by simpa [selectedEdgeSupport_singleton] using edgeMem)))
    simpa [selectedEdgeSupport_singleton] using bound
  have integralEq :
      (∫ ω, (-1 : ℝ) ^ constants.card *
        selectedRandomWalkWeight μ cutoff X walks jointIndices ω * constantProduct ∂μ) =
        (-1 : ℝ) ^ constants.card *
          (∫ ω, selectedRandomWalkWeight μ cutoff X walks jointIndices ω ∂μ) *
            constantProduct := by
    simp only [mul_assoc]
    rw [integral_const_mul, integral_mul_const]
  change |∫ ω, (-1 : ℝ) ^ constants.card *
      selectedRandomWalkWeight μ cutoff X walks jointIndices ω * constantProduct ∂μ| ≤ _
  rw [integralEq, abs_mul, abs_mul]
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have absConstantProduct : |constantProduct| =
      ∏ index ∈ constants,
        |∫ ω, Walks.randomClosedWalkWeight μ cutoff X (walks index) ω ∂μ| := by
    dsimp [constantProduct]
    rw [Finset.abs_prod]
  rw [absConstantProduct]
  calc
    |∫ ω, selectedRandomWalkWeight μ cutoff X walks jointIndices ω ∂μ| *
        ∏ index ∈ constants,
          |∫ ω, Walks.randomClosedWalkWeight μ cutoff X (walks index) ω ∂μ| ≤
      (4 * cutoff) ^
          (jointIndices.card * (internalCount + 1) -
            2 * (selectedEdgeSupport walks jointIndices).card) *
        ∏ index ∈ constants,
          (4 * cutoff) ^
            ((internalCount + 1) -
              2 * (selectedEdgeSupport walks {index}).card) := by
      apply mul_le_mul jointBound
      · apply Finset.prod_le_prod₀
        · intro index indexMem
          exact abs_nonneg _
        · intro index indexMem
          exact individualBound index indexMem
      · positivity
      · exact pow_nonneg (by positivity) _
    _ = (4 * cutoff) ^
        ((jointIndices.card * (internalCount + 1) -
            2 * (selectedEdgeSupport walks jointIndices).card) +
          ∑ index ∈ constants,
            ((internalCount + 1) -
              2 * (selectedEdgeSupport walks {index}).card)) := by
      have productPowers :
          (∏ index ∈ constants,
            (4 * cutoff) ^ ((internalCount + 1) -
              2 * (selectedEdgeSupport walks {index}).card)) =
            (4 * cutoff) ^ (∑ index ∈ constants,
              ((internalCount + 1) -
                2 * (selectedEdgeSupport walks {index}).card)) := by
        simpa using Finset.prod_pow_eq_pow_sum constants
          (fun index => (internalCount + 1) -
            2 * (selectedEdgeSupport walks {index}).card) (4 * cutoff)
      rw [productPowers, ← pow_add]
    _ ≤ (4 * cutoff) ^
        (4 * (internalCount + 1) - 2 * (fourUpperEdgeSupport walks).card) := by
      apply pow_le_pow_right₀ baseOne
      exact centeredExpansion_exponent_le walks constants constantsSubset
        jointSingletonFree singletonsSingletonFree

end Submission.Concentration

namespace Submission.Concentration

theorem exists_selected_singleton_of_not_singletonFree {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4))
    (notSingletonFree : ¬SelectedSingletonFree walks indices) :
    ∃ edge ∈ selectedEdgeSupport walks indices,
      selectedEdgeMultiplicity walks indices edge = 1 := by
  rw [SelectedSingletonFree] at notSingletonFree
  push Not at notSingletonFree
  obtain ⟨edge, edgeMem, multiplicityLt⟩ := notSingletonFree
  refine ⟨edge, edgeMem, ?_⟩
  have multiplicityPos : 0 < selectedEdgeMultiplicity walks indices edge :=
    (selectedEdgeMultiplicity_pos_iff_mem walks indices edge).2 edgeMem
  omega

theorem abs_integral_centeredExpansionTerm_le_general
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (baseOne : 1 ≤ 4 * cutoff)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (constants : Finset (Fin 4)) (constantsSubset : constants ⊆ Finset.univ)
    (varianceLower : ∀ edge ∈ fourUpperEdgeSupport walks,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    |∫ ω, (-1 : ℝ) ^ constants.card *
        selectedRandomWalkWeight μ cutoff X walks (Finset.univ \ constants) ω *
        (∏ index ∈ constants,
          ∫ ω', Walks.randomClosedWalkWeight μ cutoff X (walks index) ω' ∂μ) ∂μ| ≤
      (4 * cutoff) ^
        (4 * (internalCount + 1) - 2 * (fourUpperEdgeSupport walks).card) := by
  by_cases jointSingletonFree :
      SelectedSingletonFree walks (Finset.univ \ constants)
  · by_cases singletonsSingletonFree :
        ∀ index ∈ constants, SelectedSingletonFree walks {index}
    · exact abs_integral_centeredExpansionTerm_le h cutoffNonneg baseOne walks constants
        constantsSubset jointSingletonFree singletonsSingletonFree varianceLower
    · push Not at singletonsSingletonFree
      obtain ⟨index, indexMem, notSingletonFree⟩ := singletonsSingletonFree
      obtain ⟨edge, edgeMem, multiplicityOne⟩ :=
        exists_selected_singleton_of_not_singletonFree walks {index} notSingletonFree
      have selectedZero := integral_selectedRandomWalkWeight_eq_zero_of_singleton
        h cutoff walks {index} edge edgeMem multiplicityOne
      have rawZero :
          (∫ ω, Walks.randomClosedWalkWeight μ cutoff X (walks index) ω ∂μ) = 0 := by
        rw [← selectedZero]
        apply integral_congr_ae
        filter_upwards [] with ω
        exact (selectedRandomWalkWeight_singleton μ cutoff X walks index ω).symm
      have productZero :
          (∏ current ∈ constants,
            ∫ ω, Walks.randomClosedWalkWeight μ cutoff X (walks current) ω ∂μ) = 0 := by
        apply Finset.prod_eq_zero (s := constants) (i := index) indexMem
        exact rawZero
      simp [productZero]
      positivity
  · obtain ⟨edge, edgeMem, multiplicityOne⟩ :=
      exists_selected_singleton_of_not_singletonFree walks
        (Finset.univ \ constants) jointSingletonFree
    have selectedZero := integral_selectedRandomWalkWeight_eq_zero_of_singleton
      h cutoff walks (Finset.univ \ constants) edge edgeMem multiplicityOne
    simp only [mul_assoc]
    rw [integral_const_mul, integral_mul_const, selectedZero]
    simp
    positivity

end Submission.Concentration

namespace Submission.Concentration

theorem abs_integral_centeredFourWalkProduct_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (baseOne : 1 ≤ 4 * cutoff)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (varianceLower : ∀ edge ∈ fourUpperEdgeSupport walks,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    |∫ ω, centeredFourWalkProduct μ cutoff X walks ω ∂μ| ≤
      16 * (4 * cutoff) ^
        (4 * (internalCount + 1) - 2 * (fourUpperEdgeSupport walks).card) := by
  let expansionTerm : Finset (Fin 4) → Ω → ℝ := fun constants ω =>
    (-1 : ℝ) ^ constants.card *
      selectedRandomWalkWeight μ cutoff X walks (Finset.univ \ constants) ω *
      ∏ index ∈ constants,
        ∫ ω', Walks.randomClosedWalkWeight μ cutoff X (walks index) ω' ∂μ
  have expansionPointwise : (fun ω => centeredFourWalkProduct μ cutoff X walks ω) =
      fun ω => ∑ constants ∈ (Finset.univ : Finset (Fin 4)).powerset,
        expansionTerm constants ω := by
    funext ω
    exact centeredFourWalkProduct_eq_powerset_sum μ cutoff X walks ω
  have termIntegrable : ∀ constants ∈ (Finset.univ : Finset (Fin 4)).powerset,
      Integrable (expansionTerm constants) μ := by
    intro constants constantsMem
    have selectedIntegrable := selectedRandomWalkWeight_integrable_of_variance_lower
      h cutoffNonneg walks (Finset.univ \ constants) (by
        intro edge edgeMem
        exact varianceLower edge
          (selectedEdgeSupport_subset_fourUpper walks (Finset.univ \ constants) edgeMem))
    exact (selectedIntegrable.const_mul ((-1 : ℝ) ^ constants.card)).mul_const
      (∏ index ∈ constants,
        ∫ ω', Walks.randomClosedWalkWeight μ cutoff X (walks index) ω' ∂μ)
  rw [expansionPointwise]
  rw [integral_finsetSum _ termIntegrable]
  calc
    |∑ constants ∈ (Finset.univ : Finset (Fin 4)).powerset,
        ∫ ω, expansionTerm constants ω ∂μ| ≤
      ∑ constants ∈ (Finset.univ : Finset (Fin 4)).powerset,
        |∫ ω, expansionTerm constants ω ∂μ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _constants ∈ (Finset.univ : Finset (Fin 4)).powerset,
        (4 * cutoff) ^
          (4 * (internalCount + 1) - 2 * (fourUpperEdgeSupport walks).card) := by
      apply Finset.sum_le_sum
      intro constants constantsMem
      exact abs_integral_centeredExpansionTerm_le_general h cutoffNonneg baseOne walks
        constants (Finset.mem_powerset.mp constantsMem) varianceLower
    _ = 16 * (4 * cutoff) ^
        (4 * (internalCount + 1) - 2 * (fourUpperEdgeSupport walks).card) := by
      simp

end Submission.Concentration

namespace Submission.Concentration

theorem selectedEdgeMultiset_union {n internalCount : ℕ}
    (walks : FourWalk n internalCount) {first second : Finset (Fin 4)}
    (disjoint : Disjoint first second) :
    selectedEdgeMultiset walks (first ∪ second) =
      selectedEdgeMultiset walks first + selectedEdgeMultiset walks second := by
  rw [selectedEdgeMultiset, selectedEdgeMultiset, selectedEdgeMultiset,
    Finset.union_val]
  rw [← Multiset.add_eq_union_iff_disjoint.mpr (Finset.disjoint_val.mpr disjoint)]
  exact Multiset.add_bind _ _ _

theorem selectedEdgeSupport_union {n internalCount : ℕ}
    (walks : FourWalk n internalCount) {first second : Finset (Fin 4)}
    (disjoint : Disjoint first second) :
    selectedEdgeSupport walks (first ∪ second) =
      selectedEdgeSupport walks first ∪ selectedEdgeSupport walks second := by
  rw [selectedEdgeSupport, selectedEdgeMultiset_union walks disjoint,
    Multiset.toFinset_add]
  rfl

theorem selectedEdgeMultiplicity_union {n internalCount : ℕ}
    (walks : FourWalk n internalCount) {first second : Finset (Fin 4)}
    (disjoint : Disjoint first second) (edge : Helpers.UpperIndex) :
    selectedEdgeMultiplicity walks (first ∪ second) edge =
      selectedEdgeMultiplicity walks first edge +
        selectedEdgeMultiplicity walks second edge := by
  rw [selectedEdgeMultiplicity, selectedEdgeMultiset_union walks disjoint,
    Multiset.count_add]
  rfl

theorem integral_selectedRandomWalkWeight_union_of_disjoint_support
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    (cutoff : ℝ) {n internalCount : ℕ} (walks : FourWalk n internalCount)
    {first second : Finset (Fin 4)} (indicesDisjoint : Disjoint first second)
    (supportsDisjoint : Disjoint (selectedEdgeSupport walks first)
      (selectedEdgeSupport walks second)) :
    (∫ ω, selectedRandomWalkWeight μ cutoff X walks (first ∪ second) ω ∂μ) =
      (∫ ω, selectedRandomWalkWeight μ cutoff X walks first ω ∂μ) *
        ∫ ω, selectedRandomWalkWeight μ cutoff X walks second ω ∂μ := by
  rw [integral_selectedRandomWalkWeight_eq_prod h,
    integral_selectedRandomWalkWeight_eq_prod h,
    integral_selectedRandomWalkWeight_eq_prod h]
  let moment (indices : Finset (Fin 4)) (edge : Helpers.UpperIndex) : ℝ :=
    ∫ ω, Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω ^
      selectedEdgeMultiplicity walks indices edge ∂μ
  change (∏ edge : ↥(selectedEdgeSupport walks (first ∪ second)),
      moment (first ∪ second) edge) =
    (∏ edge : ↥(selectedEdgeSupport walks first), moment first edge) *
      ∏ edge : ↥(selectedEdgeSupport walks second), moment second edge
  calc
    (∏ edge : ↥(selectedEdgeSupport walks (first ∪ second)),
        moment (first ∪ second) edge) =
        ∏ edge ∈ selectedEdgeSupport walks (first ∪ second),
          moment (first ∪ second) edge :=
      (Finset.prod_subtype (selectedEdgeSupport walks (first ∪ second))
        (fun _ => Iff.rfl) (moment (first ∪ second))).symm
    _ = (∏ edge ∈ selectedEdgeSupport walks first, moment first edge) *
        ∏ edge ∈ selectedEdgeSupport walks second, moment second edge := by
      rw [selectedEdgeSupport_union walks indicesDisjoint,
        Finset.prod_union supportsDisjoint]
      congr 1
      · apply Finset.prod_congr rfl
        intro edge edgeMem
        dsimp [moment]
        rw [selectedEdgeMultiplicity_union walks indicesDisjoint]
        have notMem : edge ∉ selectedEdgeSupport walks second :=
          Finset.disjoint_left.mp supportsDisjoint edgeMem
        have countZero : selectedEdgeMultiplicity walks second edge = 0 := by
          exact Nat.eq_zero_of_not_pos fun positive => notMem
            ((selectedEdgeMultiplicity_pos_iff_mem walks second edge).1 positive)
        rw [countZero, Nat.add_zero]
      · apply Finset.prod_congr rfl
        intro edge edgeMem
        dsimp [moment]
        rw [selectedEdgeMultiplicity_union walks indicesDisjoint]
        have notMem : edge ∉ selectedEdgeSupport walks first :=
          Finset.disjoint_right.mp supportsDisjoint edgeMem
        have countZero : selectedEdgeMultiplicity walks first edge = 0 := by
          exact Nat.eq_zero_of_not_pos fun positive => notMem
            ((selectedEdgeMultiplicity_pos_iff_mem walks first edge).1 positive)
        rw [countZero, Nat.zero_add]
    _ = (∏ edge : ↥(selectedEdgeSupport walks first), moment first edge) *
        ∏ edge : ↥(selectedEdgeSupport walks second), moment second edge := by
      rw [Finset.prod_subtype (selectedEdgeSupport walks first) (fun _ => Iff.rfl),
        Finset.prod_subtype (selectedEdgeSupport walks second) (fun _ => Iff.rfl)]

end Submission.Concentration

namespace Submission.Concentration

theorem selectedEdgeSupport_mono {n internalCount : ℕ}
    (walks : FourWalk n internalCount) {first second : Finset (Fin 4)}
    (subset : first ⊆ second) :
    selectedEdgeSupport walks first ⊆ selectedEdgeSupport walks second := by
  rw [selectedEdgeSupport_eq_biUnion, selectedEdgeSupport_eq_biUnion]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ subset

noncomputable def selectedWeightFunctional {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4))
    (values : ↥(selectedEdgeSupport walks indices) → ℝ) : ℝ :=
  ∏ edge : ↥(selectedEdgeSupport walks indices),
    values edge ^ selectedEdgeMultiplicity walks indices edge

theorem measurable_selectedWeightFunctional {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4)) :
    Measurable (selectedWeightFunctional walks indices) := by
  unfold selectedWeightFunctional
  exact Finset.measurable_prod (Finset.univ :
    Finset ↥(selectedEdgeSupport walks indices)) fun edge _ =>
      (measurable_pi_apply edge).pow_const _

theorem selectedWeightFunctional_entries {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) (ω : Ω) :
    selectedWeightFunctional walks indices
      (fun edge => Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω) =
      selectedRandomWalkWeight μ cutoff X walks indices ω := by
  exact (selectedRandomWalkWeight_eq_groupedSubtype μ cutoff X walks indices ω).symm

noncomputable def centeredSelectedFunctional {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4))
    (values : ↥(selectedEdgeSupport walks indices) → ℝ) : ℝ :=
  ∏ index ∈ indices,
    if indexMem : index ∈ indices then
      selectedWeightFunctional walks {index}
        (fun edge => values
          ⟨edge, selectedEdgeSupport_mono walks
            (Finset.singleton_subset_iff.mpr indexMem) edge.property⟩) -
        ∫ ω, Walks.randomClosedWalkWeight μ cutoff X (walks index) ω ∂μ
    else 0

theorem measurable_centeredSelectedFunctional {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) :
    Measurable (centeredSelectedFunctional μ cutoff X walks indices) := by
  unfold centeredSelectedFunctional selectedWeightFunctional
  apply Finset.measurable_prod
  intro index indexMem
  simp only [indexMem, ↓reduceDIte]
  apply Measurable.sub_const
  apply Finset.measurable_prod
  intro edge edgeMem
  exact (measurable_pi_apply
    (⟨edge, selectedEdgeSupport_mono walks
      (Finset.singleton_subset_iff.mpr indexMem) edge.property⟩ :
      ↥(selectedEdgeSupport walks indices))).pow_const _

theorem centeredSelectedFunctional_entries {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (cutoff : ℝ) (X : ℕ → ℕ → Ω → ℝ)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4)) (ω : Ω) :
    centeredSelectedFunctional μ cutoff X walks indices
      (fun edge => Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω) =
      ∏ index ∈ indices, centeredRandomWalkWeight μ cutoff X (walks index) ω := by
  unfold centeredSelectedFunctional centeredRandomWalkWeight
  apply Finset.prod_congr rfl
  intro index indexMem
  simp only [indexMem, ↓reduceDIte]
  congr 1
  rw [selectedWeightFunctional_entries]
  exact selectedRandomWalkWeight_singleton μ cutoff X walks index ω

end Submission.Concentration

namespace Submission.Concentration

theorem indepFun_selectedRandom_centeredSelected
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    (cutoff : ℝ) {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (first second : Finset (Fin 4))
    (supportsDisjoint : Disjoint (selectedEdgeSupport walks first)
      (selectedEdgeSupport walks second)) :
    IndepFun
      (selectedRandomWalkWeight μ cutoff X walks first)
      (fun ω => ∏ index ∈ second,
        centeredRandomWalkWeight μ cutoff X (walks index) ω) μ := by
  let firstEntries : Ω → ↥(selectedEdgeSupport walks first) → ℝ := fun ω edge =>
    Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω
  let secondEntries : Ω → ↥(selectedEdgeSupport walks second) → ℝ := fun ω edge =>
    Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω
  have entriesIndependent : IndepFun firstEntries secondEntries μ :=
    (h.normalizedCenteredTruncated_independent cutoff).indepFun_finset
      (selectedEdgeSupport walks first) (selectedEdgeSupport walks second)
      supportsDisjoint (fun edge => h.normalizedCenteredTruncatedEntry_measurable cutoff edge)
  have composed := entriesIndependent.comp
    (measurable_selectedWeightFunctional walks first)
    (measurable_centeredSelectedFunctional μ cutoff X walks second)
  apply composed.congr
  · filter_upwards [] with ω
    change selectedWeightFunctional walks first (firstEntries ω) =
      selectedRandomWalkWeight μ cutoff X walks first ω
    exact selectedWeightFunctional_entries μ cutoff X walks first ω
  · filter_upwards [] with ω
    change centeredSelectedFunctional μ cutoff X walks second (secondEntries ω) =
      ∏ index ∈ second, centeredRandomWalkWeight μ cutoff X (walks index) ω
    exact centeredSelectedFunctional_entries μ cutoff X walks second ω

end Submission.Concentration

namespace Submission.Concentration

def FourWalkIsolated {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (index : Fin 4) : Prop :=
  ∀ other, other ≠ index → ¬FourWalksOverlap walks index other

theorem exists_isolated_of_not_noIsolated {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (notNoIsolated : ¬FourWalksNoIsolated walks) :
    ∃ index, FourWalkIsolated walks index := by
  rw [FourWalksNoIsolated] at notNoIsolated
  push Not at notNoIsolated
  obtain ⟨index, isolated⟩ := notNoIsolated
  refine ⟨index, fun other otherNe overlap => ?_⟩
  exact isolated other otherNe overlap

theorem edgeSupport_disjoint_of_not_overlap {n internalCount : ℕ}
    (walks : FourWalk n internalCount) {first second : Fin 4}
    (notOverlap : ¬FourWalksOverlap walks first second) :
    Disjoint (Walks.edgeSupport (walks first)) (Walks.edgeSupport (walks second)) := by
  rw [Walks.edgeSupport_eq_map_closedWalkFinEdgeSupport,
    Walks.edgeSupport_eq_map_closedWalkFinEdgeSupport,
    Finset.disjoint_map]
  apply Finset.disjoint_left.mpr
  intro edge edgeMemFirst edgeMemSecond
  exact notOverlap ⟨edge, edgeMemFirst, edgeMemSecond⟩

theorem isolated_selectedSupports_disjoint {n internalCount : ℕ}
    (walks : FourWalk n internalCount) {index : Fin 4}
    (isolated : FourWalkIsolated walks index) :
    Disjoint (selectedEdgeSupport walks {index})
      (selectedEdgeSupport walks (Finset.univ \ {index})) := by
  rw [selectedEdgeSupport_singleton, selectedEdgeSupport_eq_biUnion]
  apply Finset.disjoint_left.mpr
  intro edge edgeMemIndex edgeMemOthers
  obtain ⟨other, otherMem, edgeMemOther⟩ := Finset.mem_biUnion.mp edgeMemOthers
  have otherNe : other ≠ index := by simpa using otherMem
  exact Finset.disjoint_left.mp
    (edgeSupport_disjoint_of_not_overlap walks (isolated other otherNe))
      edgeMemIndex edgeMemOther

end Submission.Concentration

namespace Submission.Concentration

theorem abs_randomClosedWalkWeight_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) {n internalCount : ℕ}
    (walk : Walks.PositiveClosedWalk n internalCount)
    (varianceLower : ∀ edge ∈ Walks.edgeSupport walk,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge)
    (ω : Ω) :
    |Walks.randomClosedWalkWeight μ cutoff X walk ω| ≤
      (4 * cutoff) ^ (internalCount + 1) := by
  rw [Walks.randomClosedWalkWeight]
  calc
    |((Walks.closedWalkEdges walk).map fun edge =>
        Helpers.normalizedCenteredTruncatedEntry μ cutoff X edge ω).prod| ≤
        (4 * cutoff) ^ (Walks.closedWalkEdges walk).length := by
      apply Walks.abs_list_map_prod_le_pow _ _ (by positivity)
      intro edge edgeMem
      exact h.abs_normalizedCenteredTruncatedEntry_le cutoffNonneg edge ω
        (varianceLower edge (Walks.mem_edgeSupport_iff walk edge |>.2 edgeMem))
    _ = (4 * cutoff) ^ (internalCount + 1) := by
      rw [Walks.length_closedWalkEdges]

theorem centeredSelectedProduct_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (baseOne : 1 ≤ 4 * cutoff)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (indices : Finset (Fin 4))
    (varianceLower : ∀ edge ∈ fourUpperEdgeSupport walks,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    Integrable (fun ω => ∏ index ∈ indices,
      centeredRandomWalkWeight μ cutoff X (walks index) ω) μ := by
  have measurableProduct : Measurable (fun ω => ∏ index ∈ indices,
      centeredRandomWalkWeight μ cutoff X (walks index) ω) := by
    apply Finset.measurable_prod
    intro index indexMem
    unfold centeredRandomWalkWeight
    exact (Walks.randomClosedWalkWeight_measurable h cutoff (walks index)).sub_const _
  apply Integrable.of_bound measurableProduct.aestronglyMeasurable
    ((2 * (4 * cutoff) ^ (internalCount + 1)) ^ indices.card)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc
    ∏ index ∈ indices,
        |centeredRandomWalkWeight μ cutoff X (walks index) ω| ≤
      ∏ _index ∈ indices, 2 * (4 * cutoff) ^ (internalCount + 1) := by
      apply Finset.prod_le_prod₀
      · intro index indexMem
        exact abs_nonneg _
      · intro index indexMem
        unfold centeredRandomWalkWeight
        calc
          |Walks.randomClosedWalkWeight μ cutoff X (walks index) ω -
              ∫ ω', Walks.randomClosedWalkWeight μ cutoff X (walks index) ω' ∂μ| ≤
              |Walks.randomClosedWalkWeight μ cutoff X (walks index) ω| +
                |∫ ω', Walks.randomClosedWalkWeight μ cutoff X (walks index) ω' ∂μ| :=
            abs_sub _ _
          _ ≤ (4 * cutoff) ^ (internalCount + 1) +
              (4 * cutoff) ^ (internalCount + 1) := by
            apply add_le_add
            · exact abs_randomClosedWalkWeight_le h cutoffNonneg (walks index)
                (by
                  intro edge edgeMem
                  exact varianceLower edge (selectedEdgeSupport_subset_fourUpper walks {index}
                    (by simpa [selectedEdgeSupport_singleton] using edgeMem))) ω
            · have expectationBound := abs_integral_randomClosedWalkWeight_le_general
                h cutoffNonneg walks index (by
                  intro edge edgeMem
                  exact varianceLower edge (selectedEdgeSupport_subset_fourUpper walks {index}
                    (by simpa [selectedEdgeSupport_singleton] using edgeMem)))
              exact expectationBound.trans
                (pow_le_pow_right₀ baseOne (Nat.sub_le _ _))
          _ = 2 * (4 * cutoff) ^ (internalCount + 1) := by ring
    _ = (2 * (4 * cutoff) ^ (internalCount + 1)) ^ indices.card := by simp

end Submission.Concentration

namespace Submission.Concentration

theorem integral_centeredFourWalkProduct_eq_zero_of_isolated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (baseOne : 1 ≤ 4 * cutoff)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    {index : Fin 4} (isolated : FourWalkIsolated walks index)
    (varianceLower : ∀ edge ∈ fourUpperEdgeSupport walks,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    ∫ ω, centeredFourWalkProduct μ cutoff X walks ω ∂μ = 0 := by
  let others := (Finset.univ : Finset (Fin 4)) \ {index}
  let raw := selectedRandomWalkWeight μ cutoff X walks {index}
  let rest := fun ω => ∏ other ∈ others,
    centeredRandomWalkWeight μ cutoff X (walks other) ω
  have indicesDisjoint : Disjoint ({index} : Finset (Fin 4)) others := by
    simp [others]
  have supportsDisjoint : Disjoint (selectedEdgeSupport walks {index})
      (selectedEdgeSupport walks others) := by
    exact isolated_selectedSupports_disjoint walks isolated
  have independence : IndepFun raw rest μ :=
    indepFun_selectedRandom_centeredSelected h cutoff walks {index} others
      supportsDisjoint
  have rawIntegrable : Integrable raw μ :=
    selectedRandomWalkWeight_integrable_of_variance_lower h cutoffNonneg walks {index} (by
      intro edge edgeMem
      exact varianceLower edge (selectedEdgeSupport_subset_fourUpper walks {index} edgeMem))
  have restIntegrable : Integrable rest μ :=
    centeredSelectedProduct_integrable h cutoffNonneg baseOne walks others varianceLower
  have productIntegrable : Integrable (raw * rest) μ :=
    independence.integrable_mul rawIntegrable restIntegrable
  have constantProductIntegrable : Integrable
      (fun ω => (∫ ω', raw ω' ∂μ) * rest ω) μ :=
    restIntegrable.const_mul _
  have factorization :
      (∫ ω, raw ω * rest ω ∂μ) =
        (∫ ω, raw ω ∂μ) * ∫ ω, rest ω ∂μ :=
    independence.integral_mul_eq_mul_integral
      rawIntegrable.aestronglyMeasurable restIntegrable.aestronglyMeasurable
  have expectationEq :
      (∫ ω, raw ω ∂μ) =
        ∫ ω, Walks.randomClosedWalkWeight μ cutoff X (walks index) ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with ω
    exact selectedRandomWalkWeight_singleton μ cutoff X walks index ω
  have allIndices : ({index} : Finset (Fin 4)) ∪ others = Finset.univ := by
    ext other
    simp [others]
  have pointwise (ω : Ω) :
      centeredFourWalkProduct μ cutoff X walks ω =
        (raw ω - ∫ ω', raw ω' ∂μ) * rest ω := by
    rw [centeredFourWalkProduct, ← allIndices, Finset.prod_union indicesDisjoint]
    simp only [Finset.prod_singleton]
    rw [expectationEq]
    change centeredRandomWalkWeight μ cutoff X (walks index) ω * rest ω = _
    unfold centeredRandomWalkWeight raw
    rw [selectedRandomWalkWeight_singleton]
  apply Eq.trans (integral_congr_ae (ae_of_all _ pointwise))
  have integrandEq : (fun ω => (raw ω - ∫ ω', raw ω' ∂μ) * rest ω) =
      fun ω => raw ω * rest ω - (∫ ω', raw ω' ∂μ) * rest ω := by
    funext ω
    ring
  have productIntegrable' : Integrable (fun ω => raw ω * rest ω) μ := by
    apply productIntegrable.congr
    filter_upwards [] with ω
    rfl
  rw [integrandEq, integral_sub productIntegrable' constantProductIntegrable,
    factorization, integral_const_mul]
  ring

end Submission.Concentration
namespace Submission.Concentration

theorem selectedEdgeMultiplicity_eq_sum_singletons {n internalCount : ℕ}
    (walks : FourWalk n internalCount) (indices : Finset (Fin 4))
    (edge : Helpers.UpperIndex) :
    selectedEdgeMultiplicity walks indices edge =
      ∑ index ∈ indices, selectedEdgeMultiplicity walks {index} edge := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [selectedEdgeMultiplicity, selectedEdgeMultiset]
  | @insert index indices indexNotMem inductionHypothesis =>
      have disjoint : Disjoint ({index} : Finset (Fin 4)) indices := by
        simp [indexNotMem]
      rw [show insert index indices = ({index} : Finset (Fin 4)) ∪ indices by simp,
        selectedEdgeMultiplicity_union walks disjoint, inductionHypothesis]
      simp [indexNotMem]

theorem integral_centeredFourWalkProduct_eq_zero_of_singleton
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    {edge : Helpers.UpperIndex}
    (singleton : selectedEdgeMultiplicity walks Finset.univ edge = 1)
    (varianceLower : ∀ currentEdge ∈ fourUpperEdgeSupport walks,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X currentEdge) :
    ∫ ω, centeredFourWalkProduct μ cutoff X walks ω ∂μ = 0 := by
  classical
  let expansionTerm : Finset (Fin 4) → Ω → ℝ := fun constants ω =>
    (-1 : ℝ) ^ constants.card *
      selectedRandomWalkWeight μ cutoff X walks (Finset.univ \ constants) ω *
      ∏ index ∈ constants,
        ∫ ω', Walks.randomClosedWalkWeight μ cutoff X (walks index) ω' ∂μ
  have expansionPointwise : (fun ω => centeredFourWalkProduct μ cutoff X walks ω) =
      fun ω => ∑ constants ∈ (Finset.univ : Finset (Fin 4)).powerset,
        expansionTerm constants ω := by
    funext ω
    exact centeredFourWalkProduct_eq_powerset_sum μ cutoff X walks ω
  have termIntegrable : ∀ constants ∈ (Finset.univ : Finset (Fin 4)).powerset,
      Integrable (expansionTerm constants) μ := by
    intro constants constantsMem
    have selectedIntegrable := selectedRandomWalkWeight_integrable_of_variance_lower
      h cutoffNonneg walks (Finset.univ \ constants) (by
        intro currentEdge currentEdgeMem
        exact varianceLower currentEdge
          (selectedEdgeSupport_subset_fourUpper walks
            (Finset.univ \ constants) currentEdgeMem))
    exact (selectedIntegrable.const_mul ((-1 : ℝ) ^ constants.card)).mul_const
      (∏ index ∈ constants,
        ∫ ω', Walks.randomClosedWalkWeight μ cutoff X (walks index) ω' ∂μ)
  have termIntegralZero :
      ∀ constants ∈ (Finset.univ : Finset (Fin 4)).powerset,
        ∫ ω, expansionTerm constants ω ∂μ = 0 := by
    intro constants constantsMem
    have constantsSubset : constants ⊆ (Finset.univ : Finset (Fin 4)) :=
      Finset.mem_powerset.mp constantsMem
    let randomIndices := (Finset.univ : Finset (Fin 4)) \ constants
    have indicesDisjoint : Disjoint randomIndices constants := by
      exact Finset.sdiff_disjoint
    have allIndices : randomIndices ∪ constants = (Finset.univ : Finset (Fin 4)) := by
      ext index
      simp [randomIndices]
    have multiplicitySplit :
        selectedEdgeMultiplicity walks randomIndices edge +
          selectedEdgeMultiplicity walks constants edge = 1 := by
      rw [← selectedEdgeMultiplicity_union walks indicesDisjoint, allIndices]
      exact singleton
    rcases Nat.eq_zero_or_pos (selectedEdgeMultiplicity walks randomIndices edge) with
      randomZero | randomPos
    · have constantsOne : selectedEdgeMultiplicity walks constants edge = 1 := by omega
      have sumOne :
          (∑ index ∈ constants, selectedEdgeMultiplicity walks {index} edge) = 1 := by
        rw [← selectedEdgeMultiplicity_eq_sum_singletons walks constants edge]
        exact constantsOne
      obtain ⟨index, indexMem, indexNonzero⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (show
          (∑ index ∈ constants, selectedEdgeMultiplicity walks {index} edge) ≠ 0 by
            omega)
      have indexLeOne : selectedEdgeMultiplicity walks {index} edge ≤ 1 := by
        have := Finset.single_le_sum
          (s := constants)
          (f := fun current => selectedEdgeMultiplicity walks {current} edge)
          (fun _ _ => Nat.zero_le _) indexMem
        omega
      have indexOne : selectedEdgeMultiplicity walks {index} edge = 1 := by omega
      have indexEdgeMem : edge ∈ selectedEdgeSupport walks {index} :=
        (selectedEdgeMultiplicity_pos_iff_mem walks {index} edge).mp (by omega)
      have selectedZero := integral_selectedRandomWalkWeight_eq_zero_of_singleton
        h cutoff walks {index} edge indexEdgeMem indexOne
      have rawZero :
          (∫ ω, Walks.randomClosedWalkWeight μ cutoff X (walks index) ω ∂μ) = 0 := by
        rw [← selectedZero]
        apply integral_congr_ae
        filter_upwards [] with ω
        exact (selectedRandomWalkWeight_singleton μ cutoff X walks index ω).symm
      have productZero :
          (∏ current ∈ constants,
            ∫ ω, Walks.randomClosedWalkWeight μ cutoff X (walks current) ω ∂μ) = 0 := by
        apply Finset.prod_eq_zero (s := constants) (i := index) indexMem
        exact rawZero
      simp [expansionTerm, productZero]
    · have randomOne : selectedEdgeMultiplicity walks randomIndices edge = 1 := by omega
      have randomEdgeMem : edge ∈ selectedEdgeSupport walks randomIndices :=
        (selectedEdgeMultiplicity_pos_iff_mem walks randomIndices edge).mp randomPos
      have selectedZero := integral_selectedRandomWalkWeight_eq_zero_of_singleton
        h cutoff walks randomIndices edge randomEdgeMem randomOne
      simp only [expansionTerm, mul_assoc]
      rw [integral_const_mul, integral_mul_const, selectedZero]
      simp
  rw [expansionPointwise, integral_finsetSum _ termIntegrable]
  apply Finset.sum_eq_zero
  intro constants constantsMem
  exact termIntegralZero constants constantsMem

end Submission.Concentration
namespace Submission.Concentration

theorem closedWalkVertices_eq_image_walkVertex {n internalCount : ℕ}
    (walk : Walks.PositiveClosedWalk n internalCount) :
    Walks.closedWalkVertices walk =
      Finset.univ.image (Walks.walkVertex walk) := by
  classical
  ext vertex
  rw [Walks.closedWalkVertices, Walks.mem_pathVertices_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | ⟨index, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨index.succ, rfl⟩
  · rintro ⟨index, rfl⟩
    refine Fin.cases (Or.inl rfl) (fun position => ?_) index
    exact Or.inr (Or.inr ⟨position, rfl⟩)

theorem card_closedWalkVertices_le_length {n internalCount : ℕ}
    (walk : Walks.PositiveClosedWalk n internalCount) :
    (Walks.closedWalkVertices walk).card ≤ internalCount + 1 := by
  rw [closedWalkVertices_eq_image_walkVertex]
  calc
    (Finset.univ.image (Walks.walkVertex walk)).card ≤ Finset.univ.card :=
      Finset.card_image_le
    _ = internalCount + 1 := by simp

theorem card_fourVertexSupport_le_length {n internalCount : ℕ}
    (walks : FourWalk n internalCount) :
    (fourVertexSupport walks).card ≤ 4 * (internalCount + 1) := by
  rw [fourVertexSupport]
  calc
    (Finset.univ.biUnion fun index : Fin 4 =>
        Walks.closedWalkVertices (walks index)).card ≤
        ∑ index : Fin 4, (Walks.closedWalkVertices (walks index)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _index : Fin 4, (internalCount + 1) := by
      apply Finset.sum_le_sum
      intro index _
      exact card_closedWalkVertices_le_length (walks index)
    _ = 4 * (internalCount + 1) := by simp

noncomputable def fourWalksWithVertexCount
    (n internalCount vertexCount : ℕ) : Finset (FourWalk n internalCount) := by
  classical
  exact Finset.univ.filter fun walks =>
    (fourVertexSupport walks).card = vertexCount

noncomputable def encodeFourWalkBySupport {n internalCount vertexCount : ℕ} :
    ↥(fourWalksWithVertexCount n internalCount vertexCount) →
      Σ support : {support : Finset (Fin n) // support.card = vertexCount},
        Fin 4 → Fin (internalCount + 1) → ↥support.1 :=
  fun walks => ⟨⟨fourVertexSupport walks.val, by
      simpa only [fourWalksWithVertexCount, Finset.mem_filter, Finset.mem_univ,
        true_and] using walks.property⟩,
    fun index position => ⟨Walks.walkVertex (walks.val index) position, by
      change Walks.walkVertex (walks.val index) position ∈ fourVertexSupport walks.val
      simp only [fourVertexSupport, Finset.mem_biUnion]
      exact ⟨index, Finset.mem_univ _,
        Walks.walkVertex_mem_closedWalkVertices (walks.val index) position⟩⟩⟩

theorem encodeFourWalkBySupport_injective {n internalCount vertexCount : ℕ} :
    Function.Injective
      (encodeFourWalkBySupport (n := n) (internalCount := internalCount)
        (vertexCount := vertexCount)) := by
  intro walks walks' encoded
  apply Subtype.ext
  funext index
  apply Prod.ext
  · exact congrArg (fun value => (value.2 index 0).val) encoded
  · funext position
    exact congrArg (fun value => (value.2 index position.succ).val) encoded

theorem card_fourWalksWithVertexCount_le {n internalCount vertexCount : ℕ}
    (vertexCountLe : vertexCount ≤ 4 * (internalCount + 1)) :
    (fourWalksWithVertexCount n internalCount vertexCount).card ≤
      n ^ vertexCount *
        (4 * (internalCount + 1)) ^ (4 * (internalCount + 1)) := by
  let encodedType :=
    Σ support : {support : Finset (Fin n) // support.card = vertexCount},
      Fin 4 → Fin (internalCount + 1) → ↥support.1
  have encodingBound :
      Fintype.card ↥(fourWalksWithVertexCount n internalCount vertexCount) ≤
        Fintype.card encodedType :=
    Fintype.card_le_of_injective encodeFourWalkBySupport
      encodeFourWalkBySupport_injective
  have encodedCard : Fintype.card encodedType =
      n.choose vertexCount * vertexCount ^ (4 * (internalCount + 1)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    simp only [show ∀ support :
        {support : Finset (Fin n) // support.card = vertexCount},
      support.val.card = vertexCount by
        intro support
        exact support.property]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len]
    simp only [nsmul_eq_mul, Fintype.card_fin]
    congr 1
    rw [← Nat.pow_mul]
    rw [Nat.mul_comm (internalCount + 1) 4]
  rw [Fintype.card_coe, encodedCard] at encodingBound
  exact encodingBound.trans (Nat.mul_le_mul (Nat.choose_le_pow n vertexCount)
    (Nat.pow_le_pow_left vertexCountLe (4 * (internalCount + 1))))

noncomputable def admissibleFourWalksWithProfile
    (n internalCount vertexCount edgeCount : ℕ) :
    Finset (FourWalk n internalCount) := by
  classical
  exact Finset.univ.filter fun walks =>
    SelectedSingletonFree walks Finset.univ ∧ FourWalksNoIsolated walks ∧
      (fourVertexSupport walks).card = vertexCount ∧
      (fourUpperEdgeSupport walks).card = edgeCount

theorem admissibleFourWalksWithProfile_subset_vertexCount
    (n internalCount vertexCount edgeCount : ℕ) :
    admissibleFourWalksWithProfile n internalCount vertexCount edgeCount ⊆
      fourWalksWithVertexCount n internalCount vertexCount := by
  intro walks walksMem
  simp only [admissibleFourWalksWithProfile, fourWalksWithVertexCount,
    Finset.mem_filter, Finset.mem_univ, true_and] at walksMem ⊢
  exact walksMem.2.2.1

theorem card_admissibleFourWalksWithProfile_le
    {n internalCount vertexCount edgeCount : ℕ}
    (vertexCountLe : vertexCount ≤ 4 * (internalCount + 1)) :
    (admissibleFourWalksWithProfile n internalCount vertexCount edgeCount).card ≤
      n ^ vertexCount *
        (4 * (internalCount + 1)) ^ (4 * (internalCount + 1)) :=
  (Finset.card_le_card
    (admissibleFourWalksWithProfile_subset_vertexCount n internalCount
      vertexCount edgeCount)).trans
    (card_fourWalksWithVertexCount_le vertexCountLe)

noncomputable def admissibleFourWalks (n internalCount : ℕ) :
    Finset (FourWalk n internalCount) := by
  classical
  exact Finset.univ.filter fun walks =>
    SelectedSingletonFree walks Finset.univ ∧ FourWalksNoIsolated walks

theorem integral_centeredFourWalkProduct_eq_zero_of_not_admissible
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (baseOne : 1 ≤ 4 * cutoff)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (notAdmissible : ¬(SelectedSingletonFree walks Finset.univ ∧
      FourWalksNoIsolated walks))
    (varianceLower : ∀ edge ∈ fourUpperEdgeSupport walks,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    ∫ ω, centeredFourWalkProduct μ cutoff X walks ω ∂μ = 0 := by
  rcases not_and_or.mp notAdmissible with notSingletonFree | notNoIsolated
  · obtain ⟨edge, _edgeMem, multiplicityOne⟩ :=
      exists_selected_singleton_of_not_singletonFree walks Finset.univ
        notSingletonFree
    exact integral_centeredFourWalkProduct_eq_zero_of_singleton
      h cutoffNonneg walks multiplicityOne varianceLower
  · obtain ⟨index, isolated⟩ := exists_isolated_of_not_noIsolated walks notNoIsolated
    exact integral_centeredFourWalkProduct_eq_zero_of_isolated
      h cutoffNonneg baseOne walks isolated varianceLower

theorem sum_integral_centeredFourWalkProduct_eq_admissible
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (baseOne : 1 ≤ 4 * cutoff)
    {n internalCount : ℕ}
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    (∑ walks : FourWalk n internalCount,
      ∫ ω, centeredFourWalkProduct μ cutoff X walks ω ∂μ) =
      ∑ walks ∈ admissibleFourWalks n internalCount,
        ∫ ω, centeredFourWalkProduct μ cutoff X walks ω ∂μ := by
  classical
  let admissible : FourWalk n internalCount → Prop := fun walks =>
    SelectedSingletonFree walks Finset.univ ∧ FourWalksNoIsolated walks
  let value : FourWalk n internalCount → ℝ := fun walks =>
    ∫ ω, centeredFourWalkProduct μ cutoff X walks ω ∂μ
  calc
    (∑ walks : FourWalk n internalCount, value walks) =
        ∑ walks : FourWalk n internalCount,
          if admissible walks then value walks else 0 := by
      apply Finset.sum_congr rfl
      intro walks _
      by_cases walksAdmissible : admissible walks
      · simp [walksAdmissible]
      · rw [if_neg walksAdmissible]
        exact integral_centeredFourWalkProduct_eq_zero_of_not_admissible
          h cutoffNonneg baseOne walks walksAdmissible (fun edge _ =>
            varianceLower edge)
    _ = ∑ walks ∈ admissibleFourWalks n internalCount, value walks := by
      rw [← Finset.sum_filter]
      rfl

theorem card_fourUpperEdgeSupport_le_length {n internalCount : ℕ}
    (walks : FourWalk n internalCount) :
    (fourUpperEdgeSupport walks).card ≤ 4 * (internalCount + 1) := by
  rw [fourUpperEdgeSupport, selectedEdgeSupport]
  calc
    (selectedEdgeMultiset walks Finset.univ).toFinset.card ≤
        (selectedEdgeMultiset walks Finset.univ).card :=
      Multiset.toFinset_card_le _
    _ = Finset.univ.card * (internalCount + 1) :=
      card_selectedEdgeMultiset walks Finset.univ
    _ = 4 * (internalCount + 1) := by simp

theorem sum_admissibleFourWalks_eq_sum_profiles
    {R : Type*} [AddCommMonoid R] (n internalCount : ℕ)
    (value : FourWalk n internalCount → R) :
    (∑ walks ∈ admissibleFourWalks n internalCount, value walks) =
      ∑ vertexCount ∈ Finset.range (4 * (internalCount + 1) + 1),
        ∑ edgeCount ∈ Finset.range (4 * (internalCount + 1) + 1),
          ∑ walks ∈ admissibleFourWalksWithProfile n internalCount
            vertexCount edgeCount, value walks := by
  let walks := admissibleFourWalks n internalCount
  let vertexCount : FourWalk n internalCount → ℕ := fun current =>
    (fourVertexSupport current).card
  let edgeCount : FourWalk n internalCount → ℕ := fun current =>
    (fourUpperEdgeSupport current).card
  have verticesInRange : ∀ current ∈ walks,
      vertexCount current ∈ Finset.range (4 * (internalCount + 1) + 1) := by
    intro current _
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (card_fourVertexSupport_le_length current))
  have edgesInRange : ∀ current ∈ walks,
      edgeCount current ∈ Finset.range (4 * (internalCount + 1) + 1) := by
    intro current _
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (card_fourUpperEdgeSupport_le_length current))
  have vertexPartition := Finset.sum_fiberwise_eq_sum_filter walks
    (Finset.range (4 * (internalCount + 1) + 1)) vertexCount value
  have edgePartition (fixedVertexCount : ℕ) :=
    Finset.sum_fiberwise_eq_sum_filter
      (walks.filter fun current => vertexCount current = fixedVertexCount)
      (Finset.range (4 * (internalCount + 1) + 1)) edgeCount value
  calc
    (∑ current ∈ admissibleFourWalks n internalCount, value current) =
        ∑ current ∈ walks, value current := rfl
    _ = ∑ current ∈ walks with
          vertexCount current ∈ Finset.range (4 * (internalCount + 1) + 1),
        value current := by
      rw [Finset.filter_true_of_mem verticesInRange]
    _ = ∑ fixedVertexCount ∈ Finset.range (4 * (internalCount + 1) + 1),
          ∑ current ∈ walks with vertexCount current = fixedVertexCount,
            value current := vertexPartition.symm
    _ = ∑ fixedVertexCount ∈ Finset.range (4 * (internalCount + 1) + 1),
          ∑ fixedEdgeCount ∈ Finset.range (4 * (internalCount + 1) + 1),
            ∑ current ∈ admissibleFourWalksWithProfile n internalCount
              fixedVertexCount fixedEdgeCount, value current := by
      apply Finset.sum_congr rfl
      intro fixedVertexCount _
      let vertexWalks := walks.filter fun current =>
        vertexCount current = fixedVertexCount
      have filteredEdgesInRange : ∀ current ∈ vertexWalks,
          edgeCount current ∈ Finset.range (4 * (internalCount + 1) + 1) := by
        intro current currentMem
        exact edgesInRange current (Finset.mem_filter.mp currentMem).1
      have edgeFilter : vertexWalks.filter
          (fun current => edgeCount current ∈
            Finset.range (4 * (internalCount + 1) + 1)) = vertexWalks :=
        Finset.filter_true_of_mem filteredEdgesInRange
      calc
        (∑ current ∈ walks with vertexCount current = fixedVertexCount,
            value current) = ∑ current ∈ vertexWalks, value current := rfl
        _ = ∑ current ∈ vertexWalks with
              edgeCount current ∈ Finset.range (4 * (internalCount + 1) + 1),
            value current := by rw [edgeFilter]
        _ = ∑ fixedEdgeCount ∈ Finset.range (4 * (internalCount + 1) + 1),
              ∑ current ∈ vertexWalks with edgeCount current = fixedEdgeCount,
                value current := (edgePartition fixedVertexCount).symm
        _ = ∑ fixedEdgeCount ∈ Finset.range (4 * (internalCount + 1) + 1),
              ∑ current ∈ admissibleFourWalksWithProfile n internalCount
                fixedVertexCount fixedEdgeCount, value current := by
          apply Finset.sum_congr rfl
          intro fixedEdgeCount _
          congr 1
          ext current
          simp only [vertexWalks, walks, vertexCount, edgeCount,
            admissibleFourWalks, admissibleFourWalksWithProfile,
            Finset.mem_filter, Finset.mem_univ, true_and]
          tauto

theorem abs_sum_integral_admissibleFourWalkProfile_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (baseOne : 1 ≤ 4 * cutoff)
    {n internalCount vertexCount edgeCount : ℕ}
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    |∑ walks ∈ admissibleFourWalksWithProfile n internalCount
        vertexCount edgeCount,
      ∫ ω, centeredFourWalkProduct μ cutoff X walks ω ∂μ| ≤
      (admissibleFourWalksWithProfile n internalCount
        vertexCount edgeCount).card *
        (16 * (4 * cutoff) ^ (4 * (internalCount + 1) - 2 * edgeCount)) := by
  calc
    |∑ walks ∈ admissibleFourWalksWithProfile n internalCount
        vertexCount edgeCount,
      ∫ ω, centeredFourWalkProduct μ cutoff X walks ω ∂μ| ≤
        ∑ walks ∈ admissibleFourWalksWithProfile n internalCount
          vertexCount edgeCount,
          |∫ ω, centeredFourWalkProduct μ cutoff X walks ω ∂μ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _walks ∈ admissibleFourWalksWithProfile n internalCount
          vertexCount edgeCount,
          16 * (4 * cutoff) ^
            (4 * (internalCount + 1) - 2 * edgeCount) := by
      apply Finset.sum_le_sum
      intro walks walksMem
      have profile := (show SelectedSingletonFree walks Finset.univ ∧
          FourWalksNoIsolated walks ∧
          (fourVertexSupport walks).card = vertexCount ∧
          (fourUpperEdgeSupport walks).card = edgeCount by
        simpa only [admissibleFourWalksWithProfile, Finset.mem_filter,
          Finset.mem_univ, true_and] using walksMem)
      simpa only [profile.2.2.2] using abs_integral_centeredFourWalkProduct_le
        h cutoffNonneg baseOne walks (fun edge _ => varianceLower edge)
    _ = (admissibleFourWalksWithProfile n internalCount
          vertexCount edgeCount).card *
        (16 * (4 * cutoff) ^
          (4 * (internalCount + 1) - 2 * edgeCount)) := by simp

theorem admissibleFourWalkProfile_vertex_le_edge_add_two
    {n internalCount vertexCount edgeCount : ℕ}
    {walks : FourWalk n internalCount}
    (walksMem : walks ∈ admissibleFourWalksWithProfile n internalCount
      vertexCount edgeCount) :
    vertexCount ≤ edgeCount + 2 := by
  have profile := (show SelectedSingletonFree walks Finset.univ ∧
      FourWalksNoIsolated walks ∧
      (fourVertexSupport walks).card = vertexCount ∧
      (fourUpperEdgeSupport walks).card = edgeCount by
    simpa only [admissibleFourWalksWithProfile, Finset.mem_filter,
      Finset.mem_univ, true_and] using walksMem)
  have graphBound := card_fourVertexSupport_le_edgeSupport_add_two profile.2.1
  rw [profile.2.2.1, ← card_fourUpperEdgeSupport walks,
    profile.2.2.2] at graphBound
  exact graphBound

theorem admissibleFourWalkProfile_twice_edge_le_length
    {n internalCount vertexCount edgeCount : ℕ}
    {walks : FourWalk n internalCount}
    (walksMem : walks ∈ admissibleFourWalksWithProfile n internalCount
      vertexCount edgeCount) :
    2 * edgeCount ≤ 4 * (internalCount + 1) := by
  have profile := (show SelectedSingletonFree walks Finset.univ ∧
      FourWalksNoIsolated walks ∧
      (fourVertexSupport walks).card = vertexCount ∧
      (fourUpperEdgeSupport walks).card = edgeCount by
    simpa only [admissibleFourWalksWithProfile, Finset.mem_filter,
      Finset.mem_univ, true_and] using walksMem)
  have multiplicityBound := two_mul_card_selectedEdgeSupport_le
    walks Finset.univ profile.1
  change 2 * (fourUpperEdgeSupport walks).card ≤
    Finset.univ.card * (internalCount + 1) at multiplicityBound
  rw [profile.2.2.2] at multiplicityBound
  simpa using multiplicityBound

theorem fourth_normalization_identity {n length edgeCount : ℕ}
    (nPos : 0 < n) (twiceEdgesLe : 2 * edgeCount ≤ 4 * length)
    (value : ℝ) :
    ((n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length) ^ 4 *
        (n : ℝ) ^ (edgeCount + 2) *
        value ^ (4 * length - 2 * edgeCount) =
      ((n : ℝ) ^ 2)⁻¹ *
        (value / Real.sqrt n) ^ (4 * length - 2 * edgeCount) := by
  have normalizationPow :
      ((n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length) ^ 4 =
        (n : ℝ)⁻¹ ^ 4 * (Real.sqrt n)⁻¹ ^ (4 * length) := by
    rw [mul_pow]
    congr 1
    rw [← pow_mul, Nat.mul_comm length 4]
  rw [normalizationPow]
  have normalized := Walks.normalized_power_identity nPos twiceEdgesLe value
  calc
    (n : ℝ)⁻¹ ^ 4 * (Real.sqrt n)⁻¹ ^ (4 * length) *
        (n : ℝ) ^ (edgeCount + 2) *
          value ^ (4 * length - 2 * edgeCount) =
        ((n : ℝ) ^ 2)⁻¹ *
          ((n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ (4 * length) *
            (n : ℝ) ^ (edgeCount + 1) *
              value ^ (4 * length - 2 * edgeCount)) := by
      have nNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nPos.ne'
      field_simp
      ring
    _ = ((n : ℝ) ^ 2)⁻¹ *
        (value / Real.sqrt n) ^ (4 * length - 2 * edgeCount) := by
      rw [normalized]

def fourthProfileConstant (length : ℕ) : ℝ :=
  16 * (4 * length : ℝ) ^ (4 * length) * 4 ^ (4 * length)

theorem normalized_admissibleFourWalkProfile_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length n vertexCount edgeCount : ℕ} (lengthPos : 0 < length) (nPos : 0 < n)
    (cutoffRatioLe : Walks.adaptiveCutoffRatio μ X n ≤ 4)
    (baseOne : 1 ≤ 4 * Helpers.adaptiveCutoff μ X n)
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ
        (Helpers.adaptiveCutoff μ X n) X edge) :
    |((n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length) ^ 4 *
      (∑ walks ∈ admissibleFourWalksWithProfile n (length - 1)
          vertexCount edgeCount,
        ∫ ω, centeredFourWalkProduct μ (Helpers.adaptiveCutoff μ X n) X
          walks ω ∂μ)| ≤
      fourthProfileConstant length * ((n : ℝ) ^ 2)⁻¹ := by
  by_cases profileNonempty :
      (admissibleFourWalksWithProfile n (length - 1)
        vertexCount edgeCount).Nonempty
  · obtain ⟨walks, walksMem⟩ := profileNonempty
    have internalLength : length - 1 + 1 = length := Nat.sub_add_cancel lengthPos
    have vertexLe := admissibleFourWalkProfile_vertex_le_edge_add_two walksMem
    have twiceEdgesLe := admissibleFourWalkProfile_twice_edge_le_length walksMem
    rw [internalLength] at twiceEdgesLe
    have vertexLengthLe : vertexCount ≤ 4 * length := by omega
    have cardBoundNat := card_admissibleFourWalksWithProfile_le
      (n := n) (internalCount := length - 1) (vertexCount := vertexCount)
      (edgeCount := edgeCount) (by simpa only [internalLength] using vertexLengthLe)
    have cardBoundReal :
        ((admissibleFourWalksWithProfile n (length - 1)
          vertexCount edgeCount).card : ℝ) ≤
          (n : ℝ) ^ vertexCount * (4 * length : ℝ) ^ (4 * length) := by
      exact_mod_cast (by simpa only [internalLength] using cardBoundNat)
    have profileSumBound := abs_sum_integral_admissibleFourWalkProfile_le
      h (Helpers.adaptiveCutoff_nonneg μ X n) baseOne
      (n := n) (internalCount := length - 1) (vertexCount := vertexCount)
      (edgeCount := edgeCount) varianceLower
    rw [internalLength] at profileSumBound
    let normalization := (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length
    let profileSum :=
      ∑ current ∈ admissibleFourWalksWithProfile n (length - 1)
          vertexCount edgeCount,
        ∫ ω, centeredFourWalkProduct μ (Helpers.adaptiveCutoff μ X n) X
          current ω ∂μ
    have normalizationNonneg : 0 ≤ normalization := by
      dsimp [normalization]
      positivity
    have nOne : (1 : ℝ) ≤ n := by exact_mod_cast nPos
    have vertexPowerLe : (n : ℝ) ^ vertexCount ≤ (n : ℝ) ^ (edgeCount + 2) :=
      pow_le_pow_right₀ nOne vertexLe
    have ratioNonneg : 0 ≤ Walks.adaptiveCutoffRatio μ X n :=
      Walks.adaptiveCutoffRatio_nonneg μ X n
    have ratioPowerLe :
        Walks.adaptiveCutoffRatio μ X n ^ (4 * length - 2 * edgeCount) ≤
          (4 : ℝ) ^ (4 * length) := by
      calc
        Walks.adaptiveCutoffRatio μ X n ^ (4 * length - 2 * edgeCount) ≤
            (4 : ℝ) ^ (4 * length - 2 * edgeCount) :=
          pow_le_pow_left₀ ratioNonneg cutoffRatioLe _
        _ ≤ (4 : ℝ) ^ (4 * length) :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have normalizedIdentity := fourth_normalization_identity nPos twiceEdgesLe
      (4 * Helpers.adaptiveCutoff μ X n)
    change |normalization ^ 4 * profileSum| ≤ _
    rw [abs_mul, abs_pow, abs_of_nonneg normalizationNonneg]
    calc
      normalization ^ 4 * |profileSum| ≤
          normalization ^ 4 *
            ((admissibleFourWalksWithProfile n (length - 1)
                vertexCount edgeCount).card *
              (16 * (4 * Helpers.adaptiveCutoff μ X n) ^
                (4 * length - 2 * edgeCount))) := by
        gcongr
      _ ≤ normalization ^ 4 *
          (((n : ℝ) ^ vertexCount * (4 * length : ℝ) ^ (4 * length)) *
            (16 * (4 * Helpers.adaptiveCutoff μ X n) ^
              (4 * length - 2 * edgeCount))) := by
        gcongr
      _ ≤ normalization ^ 4 *
          (((n : ℝ) ^ (edgeCount + 2) * (4 * length : ℝ) ^ (4 * length)) *
            (16 * (4 * Helpers.adaptiveCutoff μ X n) ^
              (4 * length - 2 * edgeCount))) := by
        gcongr
      _ = (16 * (4 * length : ℝ) ^ (4 * length)) *
          (normalization ^ 4 * (n : ℝ) ^ (edgeCount + 2) *
            (4 * Helpers.adaptiveCutoff μ X n) ^
              (4 * length - 2 * edgeCount)) := by ring
      _ = (16 * (4 * length : ℝ) ^ (4 * length)) *
          (((n : ℝ) ^ 2)⁻¹ *
            Walks.adaptiveCutoffRatio μ X n ^
              (4 * length - 2 * edgeCount)) := by
        rw [normalizedIdentity]
        rfl
      _ ≤ (16 * (4 * length : ℝ) ^ (4 * length)) *
          (((n : ℝ) ^ 2)⁻¹ * (4 : ℝ) ^ (4 * length)) := by
        gcongr
      _ = fourthProfileConstant length * ((n : ℝ) ^ 2)⁻¹ := by
        unfold fourthProfileConstant
        ring
  · have profileEmpty : admissibleFourWalksWithProfile n (length - 1)
        vertexCount edgeCount = ∅ := Finset.not_nonempty_iff_eq_empty.mp profileNonempty
    simp [profileEmpty, fourthProfileConstant]
    positivity

noncomputable def adaptiveMomentDeviation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) (length n : ℕ) (ω : Ω) : ℝ :=
  Moments.adaptiveRandomMoment μ X length n ω -
    Moments.adaptiveExpectedMoment μ X length n

theorem adaptiveMomentDeviation_eq_centeredWalkSum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length n : ℕ} (lengthPos : 0 < length) (nPos : 0 < n)
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ
        (Helpers.adaptiveCutoff μ X n) X edge) (ω : Ω) :
    adaptiveMomentDeviation μ X length n ω =
      ((n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length) *
        ∑ walk : Walks.PositiveClosedWalk n (length - 1),
          centeredRandomWalkWeight μ (Helpers.adaptiveCutoff μ X n) X walk ω := by
  have internalLength : length - 1 + 1 = length := Nat.sub_add_cancel lengthPos
  rw [adaptiveMomentDeviation, Moments.adaptiveRandomMoment_eq_trace μ X length nPos,
    Moments.adaptiveExpectedMoment]
  simp only [Helpers.adaptiveNormalizedWignerMatrix]
  have tracePoint := Walks.trace_pow_succ_re_normalizedTruncatedWignerMatrix
    μ (Helpers.adaptiveCutoff μ X n) X n (length - 1) ω
  rw [internalLength] at tracePoint
  rw [tracePoint]
  have traceIntegral :=
    Walks.integral_trace_pow_succ_re_normalizedTruncatedWignerMatrix
      h (Helpers.adaptiveCutoff_nonneg μ X n) n (length - 1) varianceLower
  rw [internalLength] at traceIntegral
  rw [traceIntegral]
  unfold centeredRandomWalkWeight
  rw [Finset.sum_sub_distrib]
  ring

theorem adaptiveMomentDeviation_fourth_eq_fourWalkSum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length n : ℕ} (lengthPos : 0 < length) (nPos : 0 < n)
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ
        (Helpers.adaptiveCutoff μ X n) X edge) (ω : Ω) :
    adaptiveMomentDeviation μ X length n ω ^ 4 =
      ((n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length) ^ 4 *
        ∑ walks : FourWalk n (length - 1),
          centeredFourWalkProduct μ (Helpers.adaptiveCutoff μ X n) X walks ω := by
  rw [adaptiveMomentDeviation_eq_centeredWalkSum h lengthPos nPos varianceLower]
  rw [mul_pow, Fintype.sum_pow]
  rfl

theorem centeredFourWalkProduct_integrable_uniform
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {cutoff : ℝ} (cutoffNonneg : 0 ≤ cutoff) (baseOne : 1 ≤ 4 * cutoff)
    {n internalCount : ℕ} (walks : FourWalk n internalCount)
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ cutoff X edge) :
    Integrable (centeredFourWalkProduct μ cutoff X walks) μ := by
  have integrable := centeredSelectedProduct_integrable h cutoffNonneg baseOne walks
    Finset.univ (fun edge _ => varianceLower edge)
  unfold centeredFourWalkProduct
  exact integrable

theorem integral_adaptiveMomentDeviation_fourth_eq_fourWalkSum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length n : ℕ} (lengthPos : 0 < length) (nPos : 0 < n)
    (baseOne : 1 ≤ 4 * Helpers.adaptiveCutoff μ X n)
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ
        (Helpers.adaptiveCutoff μ X n) X edge) :
    (∫ ω, adaptiveMomentDeviation μ X length n ω ^ 4 ∂μ) =
      ((n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length) ^ 4 *
        ∑ walks : FourWalk n (length - 1),
          ∫ ω, centeredFourWalkProduct μ (Helpers.adaptiveCutoff μ X n) X
            walks ω ∂μ := by
  have pointwise : (fun ω => adaptiveMomentDeviation μ X length n ω ^ 4) =
      fun ω => ((n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length) ^ 4 *
        ∑ walks : FourWalk n (length - 1),
          centeredFourWalkProduct μ (Helpers.adaptiveCutoff μ X n) X walks ω := by
    funext ω
    exact adaptiveMomentDeviation_fourth_eq_fourWalkSum
      h lengthPos nPos varianceLower ω
  rw [pointwise, integral_const_mul]
  rw [integral_finsetSum]
  intro walks _
  exact centeredFourWalkProduct_integrable_uniform h
    (Helpers.adaptiveCutoff_nonneg μ X n) baseOne walks varianceLower

def fourthMomentConstant (length : ℕ) : ℝ :=
  (4 * length + 1 : ℝ) ^ 2 * fourthProfileConstant length

theorem adaptiveMomentDeviation_fourthMoment_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length n : ℕ} (lengthPos : 0 < length) (nPos : 0 < n)
    (cutoffRatioLe : Walks.adaptiveCutoffRatio μ X n ≤ 4)
    (baseOne : 1 ≤ 4 * Helpers.adaptiveCutoff μ X n)
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ
        (Helpers.adaptiveCutoff μ X n) X edge) :
    (∫ ω, adaptiveMomentDeviation μ X length n ω ^ 4 ∂μ) ≤
      fourthMomentConstant length * ((n : ℝ) ^ 2)⁻¹ := by
  let normalization := (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length
  let profileValue : ℕ → ℕ → ℝ := fun vertexCount edgeCount =>
    normalization ^ 4 *
      ∑ walks ∈ admissibleFourWalksWithProfile n (length - 1)
          vertexCount edgeCount,
        ∫ ω, centeredFourWalkProduct μ (Helpers.adaptiveCutoff μ X n) X
          walks ω ∂μ
  have integralEq := integral_adaptiveMomentDeviation_fourth_eq_fourWalkSum
    h lengthPos nPos baseOne varianceLower
  rw [sum_integral_centeredFourWalkProduct_eq_admissible
    h (Helpers.adaptiveCutoff_nonneg μ X n) baseOne varianceLower,
    sum_admissibleFourWalks_eq_sum_profiles] at integralEq
  have integralProfiles :
      (∫ ω, adaptiveMomentDeviation μ X length n ω ^ 4 ∂μ) =
        ∑ vertexCount ∈ Finset.range (4 * length + 1),
          ∑ edgeCount ∈ Finset.range (4 * length + 1),
            profileValue vertexCount edgeCount := by
    rw [integralEq]
    simp only [normalization, profileValue,
      Nat.sub_add_cancel lengthPos]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro vertexCount _
    rw [Finset.mul_sum]
  rw [integralProfiles]
  calc
    (∑ vertexCount ∈ Finset.range (4 * length + 1),
        ∑ edgeCount ∈ Finset.range (4 * length + 1),
          profileValue vertexCount edgeCount) ≤
        |∑ vertexCount ∈ Finset.range (4 * length + 1),
          ∑ edgeCount ∈ Finset.range (4 * length + 1),
            profileValue vertexCount edgeCount| := le_abs_self _
    _ ≤ ∑ vertexCount ∈ Finset.range (4 * length + 1),
        |∑ edgeCount ∈ Finset.range (4 * length + 1),
          profileValue vertexCount edgeCount| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ vertexCount ∈ Finset.range (4 * length + 1),
        ∑ edgeCount ∈ Finset.range (4 * length + 1),
          |profileValue vertexCount edgeCount| := by
      apply Finset.sum_le_sum
      intro vertexCount _
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _vertexCount ∈ Finset.range (4 * length + 1),
        ∑ _edgeCount ∈ Finset.range (4 * length + 1),
          fourthProfileConstant length * ((n : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro vertexCount _
      apply Finset.sum_le_sum
      intro edgeCount _
      exact normalized_admissibleFourWalkProfile_le h lengthPos nPos
        cutoffRatioLe baseOne varianceLower
    _ = fourthMomentConstant length * ((n : ℝ) ^ 2)⁻¹ := by
      simp [fourthMomentConstant]
      ring

theorem adaptiveMomentDeviation_fourth_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length n : ℕ} (lengthPos : 0 < length) (nPos : 0 < n)
    (baseOne : 1 ≤ 4 * Helpers.adaptiveCutoff μ X n)
    (varianceLower : ∀ edge,
      (1 / 4 : ℝ) ≤ Helpers.centeredTruncatedVariance μ
        (Helpers.adaptiveCutoff μ X n) X edge) :
    Integrable (fun ω => adaptiveMomentDeviation μ X length n ω ^ 4) μ := by
  let normalization := (n : ℝ)⁻¹ * (Real.sqrt n)⁻¹ ^ length
  have sumIntegrable : Integrable
      (fun ω => ∑ walks : FourWalk n (length - 1),
        centeredFourWalkProduct μ (Helpers.adaptiveCutoff μ X n) X walks ω) μ := by
    apply integrable_finsetSum
    intro walks _
    exact centeredFourWalkProduct_integrable_uniform h
      (Helpers.adaptiveCutoff_nonneg μ X n) baseOne walks varianceLower
  have scaledIntegrable : Integrable
      (fun ω => normalization ^ 4 *
        ∑ walks : FourWalk n (length - 1),
          centeredFourWalkProduct μ (Helpers.adaptiveCutoff μ X n) X walks ω) μ :=
    sumIntegrable.const_mul _
  apply scaledIntegrable.congr
  filter_upwards [] with ω
  exact (adaptiveMomentDeviation_fourth_eq_fourWalkSum
    h lengthPos nPos varianceLower ω).symm

theorem fourthMomentConstant_nonneg (length : ℕ) :
    0 ≤ fourthMomentConstant length := by
  simp [fourthMomentConstant, fourthProfileConstant]
  positivity

theorem eventually_adaptiveMomentDeviation_fourth_integrable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length : ℕ} (lengthPos : 0 < length) :
    ∀ᶠ n : ℕ in atTop,
      Integrable (fun ω => adaptiveMomentDeviation μ X length n ω ^ 4) μ := by
  filter_upwards [eventually_gt_atTop 0,
    h.tendsto_adaptiveCutoff_atTop.eventually_ge_atTop (1 / 4 : ℝ),
    h.eventually_adaptiveCutoff_variance_ge_quarter_uniform]
      with n nPos cutoffLower varianceLower
  have baseOne : 1 ≤ 4 * Helpers.adaptiveCutoff μ X n := by linarith
  exact adaptiveMomentDeviation_fourth_integrable h lengthPos nPos
    baseOne varianceLower

theorem eventually_adaptiveMomentDeviation_fourthMoment_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length : ℕ} (lengthPos : 0 < length) :
    ∀ᶠ n : ℕ in atTop,
      (∫ ω, adaptiveMomentDeviation μ X length n ω ^ 4 ∂μ) ≤
        fourthMomentConstant length * ((n : ℝ) ^ 2)⁻¹ := by
  have eventuallyRatio : ∀ᶠ n : ℕ in atTop,
      Walks.adaptiveCutoffRatio μ X n ≤ 4 :=
    (Walks.tendsto_adaptiveCutoffRatio_zero h).eventually_le_const
      (by norm_num : (0 : ℝ) < 4)
  filter_upwards [eventually_gt_atTop 0, eventuallyRatio,
    h.tendsto_adaptiveCutoff_atTop.eventually_ge_atTop (1 / 4 : ℝ),
    h.eventually_adaptiveCutoff_variance_ge_quarter_uniform]
      with n nPos ratioLe cutoffLower varianceLower
  have baseOne : 1 ≤ 4 * Helpers.adaptiveCutoff μ X n := by linarith
  exact adaptiveMomentDeviation_fourthMoment_le h lengthPos nPos
    ratioLe baseOne varianceLower

theorem ae_tendsto_adaptiveMomentDeviation_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length : ℕ} (lengthPos : 0 < length) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => adaptiveMomentDeviation μ X length n ω)
        atTop (𝓝 0) := by
  exact ae_tendsto_zero_of_fourth_moment_bound
    (fourthMomentConstant_nonneg length)
    (eventually_adaptiveMomentDeviation_fourth_integrable h lengthPos)
    (eventually_adaptiveMomentDeviation_fourthMoment_le h lengthPos)

theorem ae_tendsto_adaptiveRandomMoment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X)
    {length : ℕ} (lengthPos : 0 < length) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => Moments.adaptiveRandomMoment μ X length n ω)
        atTop (𝓝 (Moments.limitingMoment length)) := by
  filter_upwards [ae_tendsto_adaptiveMomentDeviation_zero h lengthPos] with ω deviationLimit
  have sumLimit := deviationLimit.add
    (Moments.tendsto_adaptiveExpectedMoment h lengthPos)
  have exactEventually :
      (fun n => Moments.adaptiveRandomMoment μ X length n ω) =ᶠ[atTop]
        (fun n => adaptiveMomentDeviation μ X length n ω +
          Moments.adaptiveExpectedMoment μ X length n) := by
    filter_upwards [] with n
    unfold adaptiveMomentDeviation
    ring
  simpa using (tendsto_congr' exactEventually).2 sumLimit

theorem adaptiveRandomMoment_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Moments.adaptiveRandomMoment μ X 0 n ω = 1 := by
  rw [Moments.adaptiveRandomMoment]
  simp

theorem limitingMoment_zero : Moments.limitingMoment 0 = 1 := by
  simp [Moments.limitingMoment]

theorem ae_tendsto_all_adaptiveRandomMoments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → ℕ → Ω → ℝ} (h : Helpers.WignerEntryFamily μ X) :
    ∀ᵐ ω ∂μ, ∀ length : ℕ,
      Tendsto (fun n => Moments.adaptiveRandomMoment μ X length n ω)
        atTop (𝓝 (Moments.limitingMoment length)) := by
  rw [ae_all_iff]
  intro length
  rcases length.eq_zero_or_pos with rfl | lengthPos
  · filter_upwards [] with ω
    simp [adaptiveRandomMoment_zero, limitingMoment_zero]
  · exact ae_tendsto_adaptiveRandomMoment h lengthPos

end Submission.Concentration
