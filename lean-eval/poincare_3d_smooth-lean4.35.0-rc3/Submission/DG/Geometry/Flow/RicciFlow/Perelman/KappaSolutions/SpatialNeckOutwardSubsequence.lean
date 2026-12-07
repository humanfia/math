-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/DisjointCompactSides.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckNesting.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOutwardSubsequence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckBusemannOutward
import Mathlib.Logic.Function.Iterate
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckBusemannProper

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/DisjointCompactSides.lean ======
section


set_option autoImplicit false

open Set Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

theorem compact_sides_nested_of_disjoint_slices
    {X : Type*} [TopologicalSpace X]
    (B1 U1 S1 B2 U2 S2 : Set X)
    (hB1 : IsPreconnected B1) (hU1 : IsPreconnected U1) (hS2 : IsPreconnected S2)
    (hB1op : IsOpen B1) (hU1op : IsOpen U1) (hB2op : IsOpen B2) (hU2op : IsOpen U2)
    (hdis1 : Disjoint B1 U1) (hdis2 : Disjoint B2 U2)
    (hcover1 : B1 ∪ U1 = S1ᶜ) (hcover2 : B2 ∪ U2 = S2ᶜ)
    (hK1 : closure B1 = U1ᶜ) (hK2 : closure B2 = U2ᶜ)
    (hfront1 : frontier U1 = S1) (hfront2 : frontier U2 = S2)
    (hcompact2 : IsCompact (closure B2)) (hnoncompact1 : ¬ IsCompact (closure U1))
    (hslices : Disjoint S1 S2) (hcommon : (B1 ∩ B2).Nonempty) :
    closure B1 ⊆ B2 ∨ closure B2 ⊆ B1 := by
  classical
  have hsplitSub : S2 ⊆ B1 ∪ U1 := by
    rw [hcover1]
    intro x hx hx1
    exact Set.disjoint_left.mp hslices hx1 hx
  rcases hS2.subset_or_subset hB1op hU1op hdis1 hsplitSub with hS2B1 | hS2U1
  · have hU1cover : U1 ⊆ B2 ∪ U2 := by
      rw [hcover2]
      intro x hx hxS2
      exact Set.disjoint_left.mp hdis1 (hS2B1 hxS2) hx
    have hU1U2 : U1 ⊆ U2 := by
      rcases hU1.subset_or_subset hB2op hU2op hdis2 hU1cover with hU1B2 | hU1U2
      · exact False.elim (hnoncompact1
          (hcompact2.of_isClosed_subset isClosed_closure (closure_mono hU1B2)))
      · exact hU1U2
    have hS1U2 : S1 ⊆ U2 := by
      intro x hx
      by_contra hnot
      have hxcl : x ∈ closure U2 := (closure_mono hU1U2)
        (frontier_subset_closure (hfront1.symm ▸ hx))
      have hxfront : x ∈ frontier U2 := by
        rw [frontier, hU2op.interior_eq]
        exact ⟨hxcl, hnot⟩
      exact Set.disjoint_left.mp hslices hx (hfront2 ▸ hxfront)
    right
    intro x hx
    have hnotU2 : x ∉ U2 := by simpa only [hK2, mem_compl_iff] using hx
    by_cases hxS1 : x ∈ S1
    · exact False.elim (hnotU2 (hS1U2 hxS1))
    · have hcases : x ∈ B1 ∪ U1 := by rw [hcover1]; exact hxS1
      rcases hcases with hxB1 | hxU1
      · exact hxB1
      · exact False.elim (hnotU2 (hU1U2 hxU1))
  · have hB1cover : B1 ⊆ B2 ∪ U2 := by
      rw [hcover2]
      intro x hx hxS2
      exact Set.disjoint_left.mp hdis1 hx (hS2U1 hxS2)
    have hB1B2 : B1 ⊆ B2 := hB1.subset_left_of_subset_union hB2op hU2op hdis2 hB1cover hcommon
    left
    intro x hx
    have hnotU1 : x ∉ U1 := by simpa only [hK1, mem_compl_iff] using hx
    have hnotU2 : x ∉ U2 := by
      simpa only [hK2, mem_compl_iff] using closure_mono hB1B2 hx
    by_cases hxS2 : x ∈ S2
    · exact False.elim (hnotU1 (hS2U1 hxS2))
    · have hcases : x ∈ B2 ∪ U2 := by rw [hcover2]; exact hxS2
      exact hcases.resolve_right hnotU2

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/DisjointCompactSides.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckNesting.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff _root_.Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance nestingSphereConnected : ConnectedSpace SpatialNeckSphere := by
  apply Subtype.connectedSpace
  apply isConnected_sphere
  · exact Module.one_lt_rank_of_one_lt_finrank (by simp)
  · norm_num

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

namespace SpatialNeckSideData

variable {h : SmoothRiemannianMetric I N} {y1 y2 : SpatialNeckSphere}
  {p1 p2 : N} {epsilon : ℝ}
  {W1 : SpatialNeckWitness h y1 p1 epsilon} {W2 : SpatialNeckWitness h y2 p2 epsilon}
  (D1 : SpatialNeckSideData W1) (D2 : SpatialNeckSideData W2)

theorem compact_sides_nested (hcores : Disjoint W1.core W2.core)
    (hcommon : (D1.lower 0 ∩ D2.lower 0).Nonempty) :
    closure (D1.lower 0) ⊆ D2.lower 0 ∨ closure (D2.lower 0) ⊆ D1.lower 0 := by
  have hepsilon := W1.epsilon_pos
  have hzero : |(0 : ℝ)| < epsilon⁻¹ + 1 := by rw [abs_zero]; positivity
  obtain ⟨hB1, hU1, hB1op, hU1op, hdis1, hcover1, _hcompact1, hnoncompact1,
    _hcl1, _hint1, _hBfr1, hfront1⟩ := D1.slice_spec 0 hzero
  obtain ⟨_hB2, _hU2, hB2op, hU2op, hdis2, hcover2, hcompact2, _hnoncompact2,
    _hcl2, _hint2, _hBfr2, hfront2⟩ := D2.slice_spec 0 hzero
  change D1.lower 0 ∪ D1.upper 0 = W1.centralSphereᶜ at hcover1
  change D2.lower 0 ∪ D2.upper 0 = W2.centralSphereᶜ at hcover2
  change frontier (D1.upper 0) = W1.centralSphere at hfront1
  change frontier (D2.upper 0) = W2.centralSphere at hfront2
  have hcentral : Continuous W2.centralMap := by
    apply W2.embedding.continuous.comp
    apply Continuous.subtype_mk
    exact continuous_id.prodMk continuous_const
  have hS2 : IsPreconnected W2.centralSphere := by
    rw [W2.centralSphere_eq_range]
    exact (isConnected_range hcentral).isPreconnected
  exact compact_sides_nested_of_disjoint_slices
    (D1.lower 0) (D1.upper 0) W1.centralSphere (D2.lower 0) (D2.upper 0) W2.centralSphere
    hB1.isPreconnected hU1.isPreconnected hS2 hB1op hU1op hB2op hU2op hdis1 hdis2
    hcover1 hcover2 (D1.closure_lower_eq_compl_upper 0 hzero)
    (D2.closure_lower_eq_compl_upper 0 hzero) hfront1 hfront2 hcompact2 hnoncompact1
    (hcores.mono W1.centralSphere_subset_core W2.centralSphere_subset_core) hcommon

section CompatibleMetric

variable [I.Boundaryless] [ConnectedSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

private local instance nestingC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

theorem mem_lower_zero_of_busemann_le (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h)
    {c : ℝ≥0 → N} (hc : Isometry c) {q : N}
    (hlevel : busemann c q ≤ busemann c p1) (hnotcore : q ∉ W1.core) :
    q ∈ D1.lower 0 := by
  have hgap := spatialNeckControlEpsilon_inverse_gap W1.epsilon_pos hsmall
  have hzero : |(0 : ℝ)| < epsilon⁻¹ + 1 := by
    rw [abs_zero]
    linarith [Real.pi_pos]
  have hA : |5 * Real.pi| < epsilon⁻¹ + 1 := by
    rw [abs_of_pos (by positivity : 0 < 5 * Real.pi)]
    linarith [Real.pi_pos]
  have hnotS : q ∉ W1.centralSphere := fun hx => hnotcore (W1.centralSphere_subset_core hx)
  have hcases : q ∈ D1.lower 0 ∪ D1.upper 0 := by
    rw [(D1.slice_spec 0 hzero).2.2.2.2.2.1]
    exact hnotS
  rcases hcases with hqin | hqout
  · exact hqin
  · have hnotzero : q ∉ closure (D1.lower 0) := by
      rw [D1.closure_lower_eq_compl_upper 0 hzero]
      exact fun hn => hn hqout
    have hnotA : q ∉ closure (D1.lower (5 * Real.pi)) := by
      rw [(D1.ordered_band 0 (5 * Real.pi) hzero hA (by positivity)).2.1]
      rintro (hx | ⟨z, hz, heq⟩)
      · exact hnotzero hx
      · apply hnotcore
        refine ⟨z, ?_, heq⟩
        change -epsilon⁻¹ ≤ z.val.2 ∧ z.val.2 ≤ epsilon⁻¹
        constructor <;> linarith [hz.1, hz.2, Real.pi_pos]
    have houtA : q ∈ D1.upper (5 * Real.pi) := by
      simpa only [D1.closure_lower_eq_compl_upper (5 * Real.pi) hA,
        mem_compl_iff, not_not] using hnotA
    exact False.elim ((not_lt_of_ge hlevel)
      (D1.busemann_outward_lt hEnorm hsmall hsec hc houtA))

theorem minimum_mem_lower_zero (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h)
    {c : ℝ≥0 → N} (hc : Isometry c) {q : N}
    (hmin : ∀ x : N, busemann c q ≤ busemann c x) (hnotcore : q ∉ W1.core) :
    q ∈ D1.lower 0 :=
  D1.mem_lower_zero_of_busemann_le hEnorm hsmall hsec hc (hmin p1) hnotcore

end CompatibleMetric

end SpatialNeckSideData

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckNesting.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOutwardSubsequence.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff _root_.Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [RiemannianBundle (fun q : N => TangentSpace I q)]
  [IsContinuousRiemannianBundle E (fun q : N => TangentSpace I q)]
  [IsRiemannianManifold I N]

private local instance outwardSubsequenceC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

theorem exists_outward_spatialNeck_subsequence
    {h : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) epsilon)
    (D : ∀ i : ℕ, SpatialNeckSideData (W i))
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h)
    {c : ℝ≥0 → N} (hc : Isometry c) (q : N)
    (hmin : ∀ x : N, busemann c q ≤ busemann c x)
    (hcores : Pairwise (fun i j : ℕ => Disjoint (W i).core (W j).core))
    (hescape : Tendsto centers atTop (cocompact N)) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      (∀ n : ℕ, q ∉ (W (phi n)).core) ∧
      ∀ n : ℕ, closure ((D (phi n)).lower 0) ⊆ (D (phi (n + 1))).lower 0 := by
  classical
  let good : ℕ → Prop := fun i => q ∉ (W i).core
  have hgood : ∀ᶠ i in atTop, good i := by
    by_cases hex : ∃ i : ℕ, q ∈ (W i).core
    · obtain ⟨i, hi⟩ := hex
      filter_upwards [eventually_gt_atTop i] with j hij
      exact fun hj => Set.disjoint_left.mp (hcores (ne_of_lt hij)) hi hj
    · exact Eventually.of_forall (fun i hi => hex ⟨i, hi⟩)
  have hepsilon := (W 0).epsilon_pos
  have hzero : |(0 : ℝ)| < epsilon⁻¹ + 1 := by rw [abs_zero]; positivity
  have hstep (i : {i : ℕ // good i}) :
      ∃ j : {j : ℕ // good j}, i.val < j.val ∧
        closure ((D i.val).lower 0) ⊆ (D j.val).lower 0 := by
    have hKi : IsCompact (closure ((D i.val).lower 0)) :=
      ((D i.val).slice_spec 0 hzero).2.2.2.2.2.2.1
    have hex : ∀ᶠ j in atTop, i.val < j ∧ centers j ∉ closure ((D i.val).lower 0) ∧ good j := by
      filter_upwards [eventually_gt_atTop i.val, hescape.eventually hKi.compl_mem_cocompact,
        hgood] with j hj havoid hgoodj
      exact ⟨hj, havoid, hgoodj⟩
    obtain ⟨j, hij, havoid, hgoodj⟩ := hex.exists
    have hqi : q ∈ (D i.val).lower 0 :=
      (D i.val).minimum_mem_lower_zero hEnorm hsmall hsec hc hmin i.property
    have hqj : q ∈ (D j).lower 0 :=
      (D j).minimum_mem_lower_zero hEnorm hsmall hsec hc hmin hgoodj
    have hnested := (D i.val).compact_sides_nested (D j)
      (hcores (ne_of_lt hij)) ⟨q, hqi, hqj⟩
    refine ⟨⟨j, hgoodj⟩, hij, ?_⟩
    rcases hnested with hout | hin
    · exact hout
    · have hpj : centers j ∈ closure ((D j).lower 0) := by
        rw [((D j).slice_spec 0 hzero).2.2.2.2.2.2.2.2.1]
        exact Or.inr (W j).marked_mem_centralSphere
      exact False.elim (havoid (subset_closure (hin hpj)))
  obtain ⟨i0, hi0⟩ := hgood.exists
  let next : {i : ℕ // good i} → {i : ℕ // good i} := fun i => Classical.choose (hstep i)
  have hnext (i : {i : ℕ // good i}) : i.val < (next i).val ∧
      closure ((D i.val).lower 0) ⊆ (D (next i).val).lower 0 := Classical.choose_spec (hstep i)
  let seq : ℕ → {i : ℕ // good i} := fun n => (next^[n]) ⟨i0, hi0⟩
  have hsucc (n : ℕ) : seq (n + 1) = next (seq n) :=
    Function.iterate_succ_apply' next n ⟨i0, hi0⟩
  let phi : ℕ → ℕ := fun n => (seq n).val
  have hmono : StrictMono phi := by
    apply strictMono_nat_of_lt_succ
    intro n
    change (seq n).val < (seq (n + 1)).val
    rw [hsucc]
    exact (hnext (seq n)).1
  refine ⟨phi, hmono, fun n => (seq n).property, ?_⟩
  intro n
  change closure ((D (seq n).val).lower 0) ⊆ (D (seq (n + 1)).val).lower 0
  rw [hsucc]
  exact (hnext (seq n)).2

theorem eventually_mem_spatialNeck_lower
    {h : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) epsilon)
    (D : ∀ i : ℕ, SpatialNeckSideData (W i))
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h)
    {c : ℝ≥0 → N} (hc : Isometry c) (q : N)
    (havoid : ∀ᶠ i in atTop, q ∉ (W i).core)
    (hescape : Tendsto centers atTop (cocompact N)) :
    ∀ᶠ i in atTop, q ∈ (D i).lower 0 := by
  have hK : IsCompact {x : N | busemann c x ≤ busemann c q} :=
    (D 0).busemann_sublevel_isCompact hEnorm hsmall hsec hc _
  filter_upwards [hescape.eventually hK.compl_mem_cocompact, havoid] with i hi hnot
  exact (D i).mem_lower_zero_of_busemann_le hEnorm hsmall hsec hc
    (not_le.mp hi).le hnot

theorem eventually_mem_spatialNeck_lower_of_pairwise_disjoint
    {h : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) epsilon)
    (D : ∀ i : ℕ, SpatialNeckSideData (W i))
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h)
    {c : ℝ≥0 → N} (hc : Isometry c) (q : N)
    (hcores : Pairwise (fun i j : ℕ => Disjoint (W i).core (W j).core))
    (hescape : Tendsto centers atTop (cocompact N)) :
    ∀ᶠ i in atTop, q ∈ (D i).lower 0 := by
  apply eventually_mem_spatialNeck_lower W D hEnorm hsmall hsec hc q _ hescape
  by_cases hex : ∃ i : ℕ, q ∈ (W i).core
  · obtain ⟨i, hi⟩ := hex
    filter_upwards [eventually_gt_atTop i] with j hij
    exact fun hj => Set.disjoint_left.mp (hcores (ne_of_lt hij)) hi hj
  · exact Eventually.of_forall (fun i hi => hex ⟨i, hi⟩)

theorem exists_outward_spatialNeck_exhaustion
    {h : SmoothRiemannianMetric I N} {marks : ℕ → SpatialNeckSphere}
    {centers : ℕ → N} {epsilon : ℝ}
    (W : ∀ i : ℕ, SpatialNeckWitness h (marks i) (centers i) epsilon)
    (D : ∀ i : ℕ, SpatialNeckSideData (W i))
    (hEnorm : IsMetricNorm (I := I) h)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (hsec : DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) h)
    {c : ℝ≥0 → N} (hc : Isometry c)
    (hcores : Pairwise (fun i j : ℕ => Disjoint (W i).core (W j).core))
    (hescape : Tendsto centers atTop (cocompact N)) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      (∀ n : ℕ, closure ((D (phi n)).lower 0) ⊆ (D (phi (n + 1))).lower 0) ∧
      ∀ K : Set N, IsCompact K → ∀ᶠ n in atTop, K ⊆ (D (phi n)).lower 0 := by
  obtain ⟨q, _, hmin⟩ := (D 0).exists_busemann_minimum hEnorm hsmall hsec hc
  obtain ⟨phi, hphi, _, hnested⟩ :=
    exists_outward_spatialNeck_subsequence W D hEnorm hsmall hsec hc q hmin hcores hescape
  refine ⟨phi, hphi, hnested, ?_⟩
  have hzero : |(0 : ℝ)| < epsilon⁻¹ + 1 := by
    rw [abs_zero]
    have hepsilon := (W 0).epsilon_pos
    positivity
  have hmono : Monotone (fun n => (D (phi n)).lower 0) := by
    apply monotone_nat_of_le_succ
    intro n
    exact subset_closure.trans (hnested n)
  intro K hK
  have hcover : K ⊆ ⋃ n, (D (phi n)).lower 0 := by
    intro x _
    have hevent := hphi.tendsto_atTop.eventually
      (eventually_mem_spatialNeck_lower_of_pairwise_disjoint
        W D hEnorm hsmall hsec hc x hcores hescape)
    obtain ⟨n, hn⟩ := hevent.exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => (D (phi n)).lower 0)
    (fun n => ((D (phi n)).slice_spec 0 hzero).2.2.1) hcover hmono.directed_le
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.trans (hmono hm)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckOutwardSubsequence.lean ======
