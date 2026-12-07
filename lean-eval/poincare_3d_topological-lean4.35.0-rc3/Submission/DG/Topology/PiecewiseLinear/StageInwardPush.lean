-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteBoundaryExhaustion.lean, DifferentialGeometry/Topology/PiecewiseLinear/TaperedInwardPushFixing.lean, DifferentialGeometry/Topology/PiecewiseLinear/StageInwardPushFrame.lean, DifferentialGeometry/Topology/PiecewiseLinear/StageInwardPush.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.LocallyFiniteLocalModel
import Submission.DG.Topology.PiecewiseLinear.TaperedInwardPush
import Submission.DG.Topology.PiecewiseLinear.PLPath
import Submission.DG.Topology.PiecewiseLinear.Product

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteBoundaryExhaustion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem inter_interior_eq_inter_interior_of_inter_eq {Y : Type*} [TopologicalSpace Y]
    {O A B : Set Y} (hO : IsOpen O) (h : O ∩ A = O ∩ B) :
    O ∩ interior A = O ∩ interior B := by
  have key : ∀ C D : Set Y, O ∩ C = O ∩ D → O ∩ interior C ⊆ O ∩ interior D := by
    intro C D hCD
    refine subset_inter inter_subset_left (interior_maximal ?_ (hO.inter isOpen_interior))
    intro y hy
    have hyC : y ∈ O ∩ C := ⟨hy.1, interior_subset hy.2⟩
    rw [hCD] at hyC
    exact hyC.2
  exact Subset.antisymm (key A B h) (key B A h.symm)

theorem isCombinatorialManifoldWithBoundary_bot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℕ) :
    IsCombinatorialManifoldWithBoundary m (⊥ : Geometry.SimplicialComplex ℝ E) := by
  cases m with
  | zero => exact fun _ hv => False.elim hv
  | succ k => exact fun _ hv => False.elim hv

section Empty

variable {n m : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [Nonempty X]

theorem isLocallyFinitePolyhedralManifoldWithBoundary_empty :
    IsLocallyFinitePolyhedralManifoldWithBoundary (n := n) m (∅ : Set X) := by
  refine (isPolyhedralManifoldWithBoundary_of_pieceIn
    (PLPieceIn.empty (n := n) (X := X) (EuclideanSpace ℝ (Fin 0))) ?_).isLocallyFinite
  exact isCombinatorialManifoldWithBoundary_bot m

theorem isLocallyFinitePolyhedralManifoldWithBoundary_sdiff_interior_of_isOpen {K : Set X}
    (hK : IsOpen K) :
    IsLocallyFinitePolyhedralManifoldWithBoundary (n := n) m (K \ interior K) := by
  rw [hK.interior_eq, Set.sdiff_self]
  exact isLocallyFinitePolyhedralManifoldWithBoundary_empty

end Empty

section Tower

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {U : Set X}

theorem LocallyFinitePieceTower.subset_interior_union_compl (T : LocallyFinitePieceTower n X U)
    (i : ℕ) : T.N i ⊆ interior (T.N (i + 1) ∪ Uᶜ) := by
  intro x hx
  obtain ⟨V, hV, hVN⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (T.subset_nhdsWithin i x hx)
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset hV fun y hy => ?_
  by_cases hyU : y ∈ U
  · exact Or.inl (hVN ⟨hy, hyU⟩)
  · exact Or.inr hyU

end Tower

section Frontier

variable {m : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]

namespace IsPolyhedralManifoldWithBoundary

theorem isLocallyFinite_sdiff_interior {K : Set X}
    (hK : IsPolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) :
    IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) m (K \ interior K) := by
  have hcl : IsClosed K := hK.isCompact.isClosed
  rw [← hcl.frontier_eq]
  exact hK.isPolyhedralManifold_frontier.isPolyhedralManifoldWithBoundary.isLocallyFinite

end IsPolyhedralManifoldWithBoundary

namespace IsLocallyFinitePolyhedralManifoldWithBoundary

omit [T2Space X] in
theorem exists_isOpen_inter_eq_of_isCompact {K : Set X}
    (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) {C : Set X}
    (hC : IsCompact C) (hCK : C ⊆ K) :
    ∃ O : Set X, IsOpen O ∧ C ⊆ O ∧ ∃ P : Set X,
      IsPolyhedralManifoldWithBoundary (n := m + 1) (m + 1) P ∧ P ⊆ K ∧ O ∩ K = O ∩ P := by
  obtain ⟨T, hT⟩ := hK
  obtain ⟨j, hj⟩ := T.exists_core_of_isCompact hC hCK
  refine ⟨interior (T.N (j + 1) ∪ Kᶜ), isOpen_interior, ?_, T.N (j + 1),
    ⟨T.piece (j + 1), hT (j + 1)⟩, T.subset (j + 1), ?_⟩
  · intro x hx
    exact T.subset_interior_union_compl j (T.core_space_subset j (hj hx))
  · refine Subset.antisymm (fun y hy => ⟨hy.1, ?_⟩) fun y hy => ⟨hy.1, T.subset (j + 1) hy.2⟩
    rcases interior_subset hy.1 with h | h
    · exact h
    · exact absurd hy.2 h

theorem exists_isOpen_inter_sdiff_interior_eq_of_isCompact {K : Set X}
    (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) {C : Set X}
    (hC : IsCompact C) (hCK : C ⊆ K) :
    ∃ O : Set X, IsOpen O ∧ C ⊆ O ∧ ∃ S : Set X, IsPolyhedralManifold (n := m + 1) m S ∧
      O ∩ (K \ interior K) = O ∩ S := by
  obtain ⟨O, hO, hCO, P, hP, -, hOP⟩ := hK.exists_isOpen_inter_eq_of_isCompact hC hCK
  refine ⟨O, hO, hCO, frontier P, hP.isPolyhedralManifold_frontier, ?_⟩
  have hint := inter_interior_eq_inter_interior_of_inter_eq hO hOP
  have hKP : ∀ y ∈ O, (y ∈ K ↔ y ∈ P) := fun y hy =>
    ⟨fun hyK => (hOP.subset ⟨hy, hyK⟩).2, fun hyP => (hOP.symm.subset ⟨hy, hyP⟩).2⟩
  have hIP : ∀ y ∈ O, (y ∈ interior K ↔ y ∈ interior P) := fun y hy =>
    ⟨fun hyK => (hint.subset ⟨hy, hyK⟩).2, fun hyP => (hint.symm.subset ⟨hy, hyP⟩).2⟩
  rw [hP.isCompact.isClosed.frontier_eq]
  ext y
  simp only [mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨hyO, hyK, hyni⟩
    exact ⟨hyO, (hKP y hyO).mp hyK, fun hyi => hyni ((hIP y hyO).mpr hyi)⟩
  · rintro ⟨hyO, hyP, hyni⟩
    exact ⟨hyO, (hKP y hyO).mpr hyP, fun hyi => hyni ((hIP y hyO).mp hyi)⟩

theorem exists_isCompact_exhaustion_sdiff_interior {K : Set X}
    (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) :
    ∃ A : ℕ → Set X, Monotone A ∧ (∀ i, IsCompact (A i)) ∧ ⋃ i, A i = K \ interior K ∧
      (∀ i, ∀ x ∈ A i, A (i + 1) ∈ 𝓝[K \ interior K] x) ∧
        ∀ i, ∃ O : Set X, IsOpen O ∧ A i ⊆ O ∧ ∃ S : Set X,
          IsPolyhedralManifold (n := m + 1) m S ∧ A i ⊆ S ∧
            O ∩ (K \ interior K) = O ∩ S := by
  obtain ⟨T, -⟩ := id hK
  refine ⟨fun i => T.N i \ interior K, fun i j hij => Set.sdiff_subset_sdiff_left (T.monotone hij),
    fun i => (T.isCompact i).diff isOpen_interior, ?_, ?_, ?_⟩
  · ext y
    simp only [mem_iUnion, Set.mem_sdiff]
    constructor
    · rintro ⟨i, hy, hyi⟩
      exact ⟨T.subset i hy, hyi⟩
    · rintro ⟨hy, hyi⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (T.iUnion_eq.symm ▸ hy)
      exact ⟨i, hi, hyi⟩
  · intro i x hx
    have h1 : T.N (i + 1) ∈ 𝓝[K \ interior K] x :=
      nhdsWithin_mono x Set.sdiff_subset (T.subset_nhdsWithin i x hx.1)
    refine Filter.mem_of_superset (Filter.inter_mem h1 self_mem_nhdsWithin) ?_
    rintro y ⟨hy, -, hyi⟩
    exact ⟨hy, hyi⟩
  · intro i
    obtain ⟨O, hO, hAO, S, hS, hOS⟩ :=
      hK.exists_isOpen_inter_sdiff_interior_eq_of_isCompact
        ((T.isCompact i).diff isOpen_interior) fun y hy => T.subset i hy.1
    exact ⟨O, hO, hAO, S, hS, fun y hy => (hOS.subset ⟨hAO hy, T.subset i hy.1, hy.2⟩).2, hOS⟩

end IsLocallyFinitePolyhedralManifoldWithBoundary

end Frontier

section Witness

theorem exists_isLocallyFinitePolyhedralManifoldWithBoundary_boundary_nonempty :
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)),
      IsLocallyFinitePolyhedralManifoldWithBoundary (n := 3) 3 K ∧
        (K \ interior K).Nonempty ∧
          IsLocallyFinitePolyhedralManifoldWithBoundary (n := 3) 2 (K \ interior K) := by
  obtain ⟨K, hK, hfr⟩ := exists_isPolyhedralManifoldWithBoundary_frontier_nonempty
  have hcl : IsClosed K := hK.isCompact.isClosed
  refine ⟨K, hK.isLocallyFinite, ?_, hK.isLocallyFinite_sdiff_interior (m := 2)⟩
  rw [← hcl.frontier_eq]
  exact hfr

end Witness

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteBoundaryExhaustion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TaperedInwardPushFixing.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Fixing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B W R D : Set E} {ρ : E × ℝ → E}

theorem IsPLHomeomorphOn.exists_pos_forall_le_seam_union
    (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (0 : ℝ) 1) W) (hW : IsPolyhedron W) (hD : IsPolyhedron D)
    (hBD : Disjoint B D) (hbottom : ∀ x ∈ B, ρ (x, 0) = x) {g : E → ℝ} {a : ℝ} (ha : 0 < a)
    (haone : a ≤ 1)
    (hseam : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ρ (y, t) ∈ R → g y = 0 ∨ a ≤ t) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ρ (y, t) ∈ R ∪ D → g y = 0 ∨ b ≤ t := by
  obtain ⟨c, hc, -, hcle⟩ := hρ.exists_pos_forall_le_of_disjoint hW hD hBD hbottom
  refine ⟨min a c, lt_min ha hc, (min_le_left _ _).trans haone, ?_⟩
  intro y hy t ht hmem
  rcases hmem with hmem | hmem
  · rcases hseam y hy t ht hmem with h0 | hle
    · exact Or.inl h0
    · exact Or.inr ((min_le_left _ _).trans hle)
  · exact Or.inr ((min_le_right _ _).trans (hcle y hy t ht hmem))

theorem IsPLHomeomorphOn.exists_piecewiseAffineOn_inward_leftInvOn_taper_fixing_dist_lt
    (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (0 : ℝ) 1) W) (hW : IsPolyhedron W) (hR : IsPolyhedron R)
    (hD : IsPolyhedron D) (hBD : Disjoint B D) (hDWR : D ⊆ W ∪ R) (hBc : IsCompact B)
    (hbottom : ∀ x ∈ B, ρ (x, 0) = x) {g : E → ℝ} (hgpl : IsPiecewiseAffineOn g univ)
    (hgpos : ∀ y : E, 0 ≤ g y) {a : ℝ} (ha : 0 < a) (haone : a ≤ 1)
    (hseam : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ρ (y, t) ∈ R → g y = 0 ∨ a ≤ t)
    {Z : Type*} [MetricSpace Z] {h : E → Z} (hh : ContinuousOn h W) {ε : ℝ} (hε : 0 < ε) :
    ∃ f f' : E → E, IsPiecewiseAffineOn f (W ∪ R) ∧ InjOn f (W ∪ R) ∧
      MapsTo f (W ∪ R) (W ∪ R) ∧ (∀ x ∈ W ∪ R, f x ∈ B → x ∈ B ∧ g x = 0) ∧
      EqOn f id R ∧ EqOn f id D ∧
      (∀ y ∈ B, g y = 0 → ∀ t ∈ Icc (0 : ℝ) 1, f (ρ (y, t)) = ρ (y, t)) ∧
      IsPiecewiseAffineOn f' (W ∪ R) ∧ MapsTo f' (W ∪ R) (W ∪ R) ∧ EqOn f' id R ∧
      EqOn f' id D ∧ LeftInvOn f' f (W ∪ R) ∧ ∀ x ∈ W ∪ R, dist (h (f x)) (h x) < ε := by
  obtain ⟨b, hb, hbone, hbseam⟩ :=
    hρ.exists_pos_forall_le_seam_union hW hD hBD hbottom ha haone hseam
  have hunion : W ∪ (R ∪ D) = W ∪ R := by
    rw [← union_assoc]
    exact union_eq_left.mpr hDWR
  obtain ⟨f, f', hfpl, hfinj, hfmap, hfB, hfRD, hfix0, hf'pl, hf'map, hf'RD, hinv, hdist⟩ :=
    hρ.exists_piecewiseAffineOn_inward_leftInvOn_taper_dist_lt hW (hR.union hD) hBc hbottom
      hgpl hgpos hb hbone hbseam hh hε
  rw [hunion] at hfpl hfinj hfmap hfB hf'pl hf'map hinv hdist
  exact ⟨f, f', hfpl, hfinj, hfmap, hfB, fun x hx => hfRD (mem_union_left D hx),
    fun x hx => hfRD (mem_union_right R hx), hfix0, hf'pl, hf'map,
    fun x hx => hf'RD (mem_union_left D hx), fun x hx => hf'RD (mem_union_right R hx),
    hinv, hdist⟩

end Fixing

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TaperedInwardPushFixing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/StageInwardPushFrame.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section LocalModel

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]

theorem IsLocallyFinitePolyhedralManifoldWithBoundary.exists_isOpen_inter_eq_frontier_of_isCompact
    {K : Set X} (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K)
    {A C : Set X} (hA : IsCompact A) (hC : IsCompact C) (hAK : A ⊆ K \ interior K)
    (hCK : C ⊆ interior K) :
    ∃ O : Set X, IsOpen O ∧ A ⊆ O ∧ C ⊆ O ∧ ∃ P : Set X,
      IsPolyhedralManifoldWithBoundary (n := m + 1) (m + 1) P ∧ P ⊆ K ∧ O ∩ K = O ∩ P ∧
        A ⊆ frontier P ∧ C ⊆ interior P ∧ frontier P ∩ O ⊆ K \ interior K := by
  obtain ⟨O, hO, hACO, P, hP, hPK, hOP⟩ :=
    hK.exists_isOpen_inter_eq_of_isCompact (hA.union hC)
      (union_subset (hAK.trans Set.sdiff_subset) (hCK.trans interior_subset))
  have hAO : A ⊆ O := subset_union_left.trans hACO
  have hCO : C ⊆ O := subset_union_right.trans hACO
  have hint : O ∩ interior K = O ∩ interior P :=
    inter_interior_eq_inter_interior_of_inter_eq hO hOP
  have hPcl : IsClosed P := hP.isCompact.isClosed
  refine ⟨O, hO, hAO, hCO, P, hP, hPK, hOP, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hxP : x ∈ P := (hOP.subset ⟨hAO hx, (hAK hx).1⟩).2
    rw [hPcl.frontier_eq]
    exact ⟨hxP, fun hxi => (hAK hx).2 (hint.symm.subset ⟨hAO hx, hxi⟩).2⟩
  · exact (hint.subset ⟨hCO hx, hCK hx⟩).2
  · rw [hPcl.frontier_eq] at hx
    refine ⟨(hOP.symm.subset ⟨hx.2, hx.1.1⟩).2, fun hxi => hx.1.2 ?_⟩
    exact (hint.subset ⟨hx.2, hxi⟩).2

omit [T2Space X] in
theorem isPLOn_of_isPLOn_local_of_eqOn_id {K P O S : Set X} {f : X → X}
    (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) (hO : IsOpen O)
    (hOP : O ∩ K = O ∩ P) (hS : IsClosed S) (hSO : S ⊆ O)
    (hf : IsPLOn (m + 1) (m + 1) f P) (hid : EqOn f id (K \ S)) :
    IsPLOn (m + 1) (m + 1) f K := by
  refine isPLOn_of_forall_exists_isOpen_inter_eq fun x hx => ?_
  by_cases hxO : x ∈ O
  · exact ⟨O, hO, hxO, P, hOP, hf x (hOP.subset ⟨hxO, hx⟩).2⟩
  · refine ⟨univ, isOpen_univ, mem_univ x, K, rfl, ?_⟩
    have hxS : x ∉ S := fun hmem => hxO (hSO hmem)
    refine piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_eventuallyEq_of_mem
      (hK.isPLOn_id x hx) ?_ hx
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hS.isOpen_compl.mem_nhds hxS)] with z hz hzS
    exact hid ⟨hz, hzS⟩

end LocalModel

section Transport

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

theorem PLPiece.isPLOn_transport {Y : Set X} (T : PLPiece n X Y)
    {F : EuclideanSpace ℝ (Fin T.ambientDim) → EuclideanSpace ℝ (Fin T.ambientDim)}
    (hF : IsPiecewiseAffineOn F T.piece.complex.space)
    (hFmap : MapsTo F T.piece.complex.space T.piece.complex.space) :
    IsPLOn n n
      (fun x => T.piece.map (F (Function.invFunOn T.piece.map T.piece.complex.space x))) Y := by
  refine T.piece.isPLOn_of_eqOn_comp_invFunOn (w := fun y => T.piece.map (F y)) ?_ fun _ _ => rfl
  exact T.piece.isPLOn_comp hF hFmap

end Transport

section Height

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPolyhedron_nonneg_piecewiseAffineOn_pos {B A U : Set E} (hB : IsPolyhedron B)
    (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ Z : Set E, IsPolyhedron Z ∧ B \ U ⊆ interior Z ∧
      ∃ g : E → ℝ, IsPiecewiseAffineOn g univ ∧ (∀ y : E, 0 ≤ g y) ∧
        (∀ y ∈ A, 0 < g y) ∧ ∀ y ∈ Z, g y = 0 := by
  obtain ⟨Z, hZ, hsub, hZA⟩ :=
    exists_isPolyhedron_neighborhood (hB.isCompact.diff hU) hA.isClosed.isOpen_compl
      fun y hy hyA => hy.2 (hAU hyA)
  obtain ⟨g, hgpl, hg0, hgzero⟩ := hZ.exists_nonneg_piecewiseAffine_zero_set
  refine ⟨Z, hZ, hsub, g, hgpl, hg0, fun y hy => ?_, fun y hy => (hgzero y).mpr hy⟩
  exact lt_of_le_of_ne (hg0 y) fun hzero => hZA ((hgzero y).mp hzero.symm) hy

end Height

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/StageInwardPushFrame.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/StageInwardPush.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifoldWithBoundary.exists_piecewiseAffineOn_stage_inward_dist_lt
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {A C U : Set E} (hA : IsCompact A)
    (hAB : A ⊆ (@boundaryComplex E _ _ (Classical.decEq _) 3 K).space) (hC : IsCompact C)
    (hCK : C ⊆ K.space)
    (hCB : ∀ x ∈ C, x ∉ (@boundaryComplex E _ _ (Classical.decEq _) 3 K).space)
    (hU : IsOpen U) (hAU : A ⊆ U) {Y : Type*} [MetricSpace Y] {h : E → Y}
    (hh : ContinuousOn h K.space) {ε : ℝ} (hε : 0 < ε) :
    ∃ f f' : E → E, ∃ S : Set E, IsCompact S ∧ S ⊆ K.space ∧ S ⊆ U ∧
      IsPiecewiseAffineOn f K.space ∧ InjOn f K.space ∧ MapsTo f K.space K.space ∧
      (∀ x ∈ K.space, f x ∈ (@boundaryComplex E _ _ (Classical.decEq _) 3 K).space → f x = x) ∧
      (∀ x ∈ A, f x ∉ (@boundaryComplex E _ _ (Classical.decEq _) 3 K).space) ∧
      EqOn f id C ∧ EqOn f id (K.space \ S) ∧ IsPiecewiseAffineOn f' K.space ∧
      MapsTo f' K.space K.space ∧ EqOn f' id C ∧ EqOn f' id (K.space \ S) ∧
      LeftInvOn f' f K.space ∧ ∀ x ∈ K.space, dist (h (f x)) (h x) < ε := by
  classical
  let B := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hB := (isCombinatorialManifold_boundaryComplex K hK).isCombinatorialManifoldWithBoundary
  obtain ⟨W, ρ, R, hWpoly, hWK, hρ, hbottom, -, -, hRfinite, -, hRspace, -, -⟩ :=
    hK.exists_isPLHomeomorphOn_surface_prod_Icc K B hB Subset.rfl (a := 0) (b := 1) (by norm_num)
  let _ : Finite R.faces := hRfinite.to_subtype
  have hRpoly : IsPolyhedron R.space := isPolyhedron_space R
  have hBpoly : IsPolyhedron B.space := isPolyhedron_space B
  have hBW : B.space ⊆ W := fun x hx =>
    hbottom x hx ▸ hρ.bijOn.mapsTo ⟨hx, le_rfl, zero_le_one⟩
  have hRK : R.space ⊆ K.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hcover : W ∪ R.space = K.space := by
    refine Subset.antisymm (union_subset hWK hRK) fun x hx => ?_
    by_cases hxW : x ∈ W
    · exact Or.inl hxW
    · exact Or.inr (hRspace.symm ▸ subset_closure ⟨hx, hxW⟩)
  have hnhds := hρ.mem_nhdsSetWithin_boundaryComplex K hK (by norm_num) hWK hbottom
  obtain ⟨O, hO, hBO, hOW⟩ := mem_nhdsSetWithin.mp hnhds
  have hKR : K.space \ W ⊆ Oᶜ := by
    rintro x ⟨hxK, hxW⟩ hxO
    exact hxW (hOW ⟨hxO, hxK⟩)
  have hRO : R.space ⊆ Oᶜ := by
    rw [hRspace]
    exact closure_minimal hKR hO.isClosed_compl
  have hBR : Disjoint B.space R.space :=
    Set.disjoint_left.mpr fun x hxB hxR => hRO hxR (hBO hxB)
  obtain ⟨a₁, ha₁, -, ha₁le⟩ := hρ.exists_pos_forall_le_of_disjoint hWpoly hRpoly hBR hbottom
  obtain ⟨Z, hZpoly, hZsub, g, hgpl, hg0, hgA, hgZ⟩ :=
    exists_isPolyhedron_nonneg_piecewiseAffineOn_pos hBpoly hA hU hAU
  set B' := B.space \ interior Z with hB'def
  have hB'B : B' ⊆ B.space := fun y hy => hy.1
  have hB'c : IsCompact B' := hBpoly.isCompact.diff isOpen_interior
  have hB'U : B' ⊆ U := by
    intro y hy
    by_contra hyU
    exact hy.2 (hZsub ⟨hy.1, hyU⟩)
  obtain ⟨V, hVopen, hV⟩ :=
    continuousOn_iff'.mp hρ.isPiecewiseAffineOn.continuousOn U hU
  set Λ := (B' ×ˢ Icc (0 : ℝ) 1) \ V with hΛdef
  have hΛc : IsCompact Λ := (hB'c.prod isCompact_Icc).diff hVopen
  have hΛpos : ∀ z ∈ Λ, 0 < z.2 := by
    intro z hz
    rcases lt_or_eq_of_le hz.1.2.1 with hlt | heq
    · exact hlt
    · exfalso
      have hzeta : ((z.1, z.2) : E × ℝ) = z := rfl
      have hz0 : ρ z = z.1 := by
        conv_lhs => rw [← hzeta, ← heq]
        exact hbottom z.1 (hB'B hz.1.1)
      have hmem : z ∈ ρ ⁻¹' U ∩ (B.space ×ˢ Icc (0 : ℝ) 1) :=
        ⟨by simpa only [mem_preimage, hz0] using hB'U hz.1.1, hB'B hz.1.1, hz.1.2⟩
      rw [hV] at hmem
      exact hz.2 hmem.1
  obtain ⟨a₀, ha₀, ha₀le⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ z ∈ Λ, a₀ ≤ z.2 := by
    rcases Λ.eq_empty_or_nonempty with hempty | hne
    · refine ⟨1, zero_lt_one, fun z hz => ?_⟩
      rw [hempty] at hz
      exact hz.elim
    · obtain ⟨z₀, hz₀, hmin⟩ := hΛc.exists_isMinOn hne continuous_snd.continuousOn
      exact ⟨z₀.2, hΛpos z₀ hz₀, fun z hz => hmin hz⟩
  set a := min a₁ (min (a₀ / 2) 1) with hadef
  have ha : 0 < a := lt_min ha₁ (lt_min (by linarith) zero_lt_one)
  have haone : a ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have haa₁ : a ≤ a₁ := min_le_left _ _
  have haa₀ : a < a₀ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hsmall : ∀ y ∈ B', ∀ t ∈ Icc (0 : ℝ) a, ρ (y, t) ∈ U := by
    intro y hy t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans haone⟩
    have hnotΛ : ((y, t) : E × ℝ) ∉ Λ := by
      intro hmem
      have h2 : a₀ ≤ t := ha₀le _ hmem
      linarith [ht.2]
    have hmemV : ((y, t) : E × ℝ) ∈ V := by
      by_contra hV'
      exact hnotΛ ⟨⟨hy, htI⟩, hV'⟩
    have hmem : ((y, t) : E × ℝ) ∈ V ∩ (B.space ×ˢ Icc (0 : ℝ) 1) :=
      ⟨hmemV, hB'B hy, htI⟩
    rw [← hV] at hmem
    exact hmem.1
  set S := ρ '' (B' ×ˢ Icc (0 : ℝ) a) with hSdef
  have hSprod : B' ×ˢ Icc (0 : ℝ) a ⊆ B.space ×ˢ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨hB'B hz.1, hz.2.1, hz.2.2.trans haone⟩
  have hSc : IsCompact S :=
    (hB'c.prod isCompact_Icc).image_of_continuousOn
      (hρ.isPiecewiseAffineOn.continuousOn.mono hSprod)
  have hSU : S ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hsmall z.1 hz.1 z.2 hz.2
  have hSK : S ⊆ K.space := by
    rintro _ ⟨z, hz, rfl⟩
    exact hWK (hρ.bijOn.mapsTo (hSprod hz))
  obtain ⟨D₀, hD₀poly, hCD₀, hD₀B⟩ :=
    exists_isPolyhedron_neighborhood hC hBpoly.isClosed.isOpen_compl hCB
  have hDsub : B.space ×ˢ Icc a 1 ⊆ B.space ×ˢ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨hz.1, le_trans ha.le hz.2.1, hz.2.2⟩
  set Dup := ρ '' (B.space ×ˢ Icc a 1) with hDupdef
  have hDuppoly : IsPolyhedron Dup :=
    (hBpoly.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      (hρ.isPiecewiseAffineOn.mono_of_isPolyhedron
        (hBpoly.prod isHPolytope_Icc.isPolyhedron) hDsub)
      (hρ.bijOn.injOn.mono hDsub)
  set D := D₀ ∩ K.space ∪ Dup with hDdef
  have hDpoly : IsPolyhedron D := (hD₀poly.inter (isPolyhedron_space K)).union hDuppoly
  have hBD : Disjoint B.space D := by
    refine Set.disjoint_left.mpr fun y hy hyD => ?_
    rcases hyD with ⟨hy₀, -⟩ | ⟨z, hz, hzy⟩
    · exact hD₀B hy₀ hy
    · rw [← hzy] at hy
      have h0 := (hρ.mem_bottom_iff_snd_eq_zero hbottom (hDsub hz)).mp hy
      have h1 : a ≤ z.2 := hz.2.1
      linarith
  have hDWR : D ⊆ W ∪ R.space := by
    rw [hcover]
    rintro y (⟨-, hy⟩ | ⟨z, hz, rfl⟩)
    · exact hy
    · exact hWK (hρ.bijOn.mapsTo (hDsub hz))
  have hseam : ∀ y ∈ B.space, ∀ t ∈ Icc (0 : ℝ) 1, ρ (y, t) ∈ R.space → g y = 0 ∨ a ≤ t :=
    fun y hy t ht hmem => Or.inr (haa₁.trans (ha₁le y hy t ht hmem))
  obtain ⟨f, f', hfpl, hfinj, hfmap, hfB, hfR, hfD, hfix0, hf'pl, hf'map, hf'R, hf'D, hinv,
      hdist⟩ :=
    hρ.exists_piecewiseAffineOn_inward_leftInvOn_taper_fixing_dist_lt hWpoly hRpoly hDpoly
      hBD hDWR hBpoly.isCompact hbottom hgpl hg0 ha haone hseam (hh.mono hWK) hε
  rw [hcover] at hfpl hfinj hfmap hfB hf'pl hf'map hinv hdist
  have hfBfix : ∀ x ∈ K.space, f x ∈ B.space → f x = x := by
    intro x hx hmem
    obtain ⟨hxB, hgx⟩ := hfB x hx hmem
    have hfx := hfix0 x hxB hgx 0 ⟨le_rfl, zero_le_one⟩
    rwa [hbottom x hxB] at hfx
  have hfA : ∀ x ∈ A, f x ∉ B.space := by
    intro x hx hmem
    obtain ⟨-, hgx⟩ := hfB x (hWK (hBW (hAB hx))) hmem
    exact (hgA x hx).ne' hgx
  have hfC : EqOn f id C := fun x hx => hfD (Or.inl ⟨interior_subset (hCD₀ hx), hCK hx⟩)
  have hf'C : EqOn f' id C := fun x hx => hf'D (Or.inl ⟨interior_subset (hCD₀ hx), hCK hx⟩)
  have hfS : EqOn f id (K.space \ S) := by
    intro x hx
    have hxWR : x ∈ W ∪ R.space := by rw [hcover]; exact hx.1
    rcases hxWR with hxW | hxR
    · have hτx : Function.invFunOn ρ (B.space ×ˢ Icc (0 : ℝ) 1) x ∈ B.space ×ˢ Icc (0 : ℝ) 1 :=
        hρ.symm.bijOn.mapsTo hxW
      have hrx : ρ (Function.invFunOn ρ (B.space ×ˢ Icc (0 : ℝ) 1) x) = x :=
        hρ.bijOn.invOn_invFunOn.2 hxW
      set z := Function.invFunOn ρ (B.space ×ˢ Icc (0 : ℝ) 1) x with hzdef
      have hzeta : ((z.1, z.2) : E × ℝ) = z := rfl
      by_cases hg : g z.1 = 0
      · have hfx := hfix0 z.1 hτx.1 hg z.2 hτx.2
        rw [hzeta, hrx] at hfx
        exact hfx
      · have hZmem : z.1 ∉ Z := fun hmem => hg (hgZ _ hmem)
        have hB'mem : z.1 ∈ B' := ⟨hτx.1, fun hmem => hZmem (interior_subset hmem)⟩
        by_cases hta : z.2 ≤ a
        · exact absurd ⟨z, ⟨hB'mem, hτx.2.1, hta⟩, hrx⟩ hx.2
        · exact hfD (Or.inr ⟨z, ⟨hτx.1, le_of_not_ge hta, hτx.2.2⟩, hrx⟩)
    · exact hfR hxR
  have hf'S : EqOn f' id (K.space \ S) := by
    intro x hx
    have h1 : f x = x := hfS hx
    have h2 := hinv hx.1
    rwa [h1] at h2
  exact ⟨f, f', S, hSc, hSK, hSU, hfpl, hfinj, hfmap, hfBfix, hfA, hfC, hfS, hf'pl, hf'map,
    hf'C, hf'S, hinv, hdist⟩

end Complex

section Manifold

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]

theorem IsLocallyFinitePolyhedralManifoldWithBoundary.exists_isPLOn_stage_inward_dist_lt
    {K : Set M₁} (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := 3) 3 K) {A C : Set M₁}
    (hA : IsCompact A) (hC : IsCompact C) (hAK : A ⊆ K \ interior K) (hCK : C ⊆ interior K)
    {h : M₁ → M₂} (hh : ContinuousOn h K) {δ : M₁ → ℝ} (hδ : ContinuousOn δ K)
    (hδpos : ∀ x ∈ K, 0 < δ x) :
    ∃ p q : M₁ → M₁, IsPLOn 3 3 p K ∧ InjOn p K ∧ MapsTo p K K ∧
      (∀ x ∈ K, p x ∈ interior K ∨ p x = x) ∧ (∀ x ∈ A, p x ∈ interior K) ∧ EqOn p id C ∧
      IsPLOn 3 3 q K ∧ MapsTo q K K ∧ EqOn q id C ∧ LeftInvOn q p K ∧
      ∀ x ∈ K, dist (h (p x)) (h x) < δ x := by
  classical
  obtain ⟨O, hO, hAO, hCO, P, hP, hPK, hOP, hAfr, hCint, -⟩ :=
    hK.exists_isOpen_inter_eq_frontier_of_isCompact hA hC hAK hCK
  obtain ⟨T, hT⟩ := id hP
  have _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  have hbij : BijOn T.piece.map T.piece.complex.space P := T.piece.bijOn
  have hinvmap : MapsTo (Function.invFunOn T.piece.map T.piece.complex.space) P
      T.piece.complex.space := fun _ hy => hbij.surjOn.mapsTo_invFunOn hy
  have hleft : LeftInvOn (Function.invFunOn T.piece.map T.piece.complex.space) T.piece.map
      T.piece.complex.space := hbij.invOn_invFunOn.1
  have hright : RightInvOn (Function.invFunOn T.piece.map T.piece.complex.space) T.piece.map P :=
    hbij.invOn_invFunOn.2
  have hPcompact : IsCompact P := hP.isCompact
  have hPcl : IsClosed P := hPcompact.isClosed
  have hfrP : frontier P ⊆ P := by
    rw [hPcl.frontier_eq]
    exact sdiff_subset
  have hmapK : MapsTo T.piece.map T.piece.complex.space K := hbij.mapsTo.mono_right hPK
  obtain ⟨U, hUopen, hU⟩ := continuousOn_iff'.mp T.piece.continuousOn O hO
  set A' := T.piece.complex.space ∩ T.piece.map ⁻¹' A with hA'def
  set C' := T.piece.complex.space ∩ T.piece.map ⁻¹' C with hC'def
  have hA'c : IsCompact A' :=
    IsCompact.of_isClosed_subset (isPolyhedron_space T.piece.complex).isCompact
      (T.piece.continuousOn.preimage_isClosed_of_isClosed
        (isPolyhedron_space T.piece.complex).isClosed hA.isClosed) inter_subset_left
  have hC'c : IsCompact C' :=
    IsCompact.of_isClosed_subset (isPolyhedron_space T.piece.complex).isCompact
      (T.piece.continuousOn.preimage_isClosed_of_isClosed
        (isPolyhedron_space T.piece.complex).isClosed hC.isClosed) inter_subset_left
  have hA'B : A' ⊆ (@boundaryComplex _ _ _ (Classical.decEq _) 3 T.piece.complex).space := by
    intro z hz
    by_contra hmem
    have hint : T.piece.map z ∈ interior P :=
      (T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT hz.1).mpr hmem
    exact (hAK hz.2).2 (interior_mono hPK hint)
  have hC'B : ∀ z ∈ C',
      z ∉ (@boundaryComplex _ _ _ (Classical.decEq _) 3 T.piece.complex).space := fun z hz =>
    (T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT hz.1).mp (hCint hz.2)
  have hA'U : A' ⊆ U := by
    intro z hz
    have hmem : z ∈ T.piece.map ⁻¹' O ∩ T.piece.complex.space := ⟨hAO hz.2, hz.1⟩
    rw [hU] at hmem
    exact hmem.1
  obtain ⟨ε, hε, hεle⟩ :=
    exists_pos_forall_le_of_continuousOn hPcompact (hδ.mono hPK) fun x hx => hδpos x (hPK hx)
  obtain ⟨f, f', S, hSc, hSK, hSU, hfpl, hfinj, hfmap, hfBfix, hfA, hfC, hfS, hf'pl, hf'map,
      hf'C, hf'S, hfinv, hfdist⟩ :=
    IsCombinatorialManifoldWithBoundary.exists_piecewiseAffineOn_stage_inward_dist_lt
      T.piece.complex hT hA'c hA'B hC'c inter_subset_left hC'B hUopen hA'U
      (hh.comp T.piece.continuousOn hmapK) hε
  have hSPc : IsCompact (T.piece.map '' S) :=
    hSc.image_of_continuousOn (T.piece.continuousOn.mono hSK)
  have hSPO : T.piece.map '' S ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    have hmem : z ∈ U ∩ T.piece.complex.space := ⟨hSU hz, hSK hz⟩
    rw [← hU] at hmem
    exact hmem.1
  set p : M₁ → M₁ :=
    P.piecewise (fun x => T.piece.map (f (Function.invFunOn T.piece.map
      T.piece.complex.space x))) id with hpdef
  set q : M₁ → M₁ :=
    P.piecewise (fun x => T.piece.map (f' (Function.invFunOn T.piece.map
      T.piece.complex.space x))) id with hqdef
  have hpP : ∀ x ∈ P,
      p x = T.piece.map (f (Function.invFunOn T.piece.map T.piece.complex.space x)) :=
    fun x hx => P.piecewise_eqOn _ _ hx
  have hqP : ∀ x ∈ P,
      q x = T.piece.map (f' (Function.invFunOn T.piece.map T.piece.complex.space x)) :=
    fun x hx => P.piecewise_eqOn _ _ hx
  have hpout : ∀ x ∉ P, p x = x := fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx
  have hqout : ∀ x ∉ P, q x = x := fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx
  have hplP : IsPLOn 3 3 p P := by
    intro x hx
    exact piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem
      (T.isPLOn_transport hfpl hfmap x hx) (fun y hy => hpP y hy) hx
  have hqlP : IsPLOn 3 3 q P := by
    intro x hx
    exact piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem
      (T.isPLOn_transport hf'pl hf'map x hx) (fun y hy => hqP y hy) hx
  have hpid : EqOn p id (K \ T.piece.map '' S) := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [hpP x hxP]
      have hfix : f (Function.invFunOn T.piece.map T.piece.complex.space x) =
          Function.invFunOn T.piece.map T.piece.complex.space x :=
        hfS ⟨hinvmap hxP, fun hmem => hx.2 ⟨_, hmem, hright hxP⟩⟩
      rw [hfix]
      exact hright hxP
    · exact hpout x hxP
  have hqid : EqOn q id (K \ T.piece.map '' S) := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [hqP x hxP]
      have hfix : f' (Function.invFunOn T.piece.map T.piece.complex.space x) =
          Function.invFunOn T.piece.map T.piece.complex.space x :=
        hf'S ⟨hinvmap hxP, fun hmem => hx.2 ⟨_, hmem, hright hxP⟩⟩
      rw [hfix]
      exact hright hxP
    · exact hqout x hxP
  refine ⟨p, q, isPLOn_of_isPLOn_local_of_eqOn_id hK hO hOP hSPc.isClosed hSPO hplP hpid, ?_,
    ?_, ?_, ?_, ?_, isPLOn_of_isPLOn_local_of_eqOn_id hK hO hOP hSPc.isClosed hSPO hqlP hqid,
    ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
    · rw [hpP x hxP, hpP y hyP] at hxy
      have h1 := hbij.injOn (hfmap (hinvmap hxP)) (hfmap (hinvmap hyP)) hxy
      have h2 := hfinj (hinvmap hxP) (hinvmap hyP) h1
      rw [← hright hxP, ← hright hyP, h2]
    · exfalso
      rw [hpP x hxP, hpout y hyP] at hxy
      exact hyP (by rw [← hxy]; exact hbij.mapsTo (hfmap (hinvmap hxP)))
    · exfalso
      rw [hpP y hyP, hpout x hxP] at hxy
      exact hxP (by rw [hxy]; exact hbij.mapsTo (hfmap (hinvmap hyP)))
    · rwa [hpout x hxP, hpout y hyP] at hxy
  · intro x hx
    by_cases hxP : x ∈ P
    · rw [hpP x hxP]
      exact hPK (hbij.mapsTo (hfmap (hinvmap hxP)))
    · rw [hpout x hxP]
      exact hx
  · intro x hx
    by_cases hxP : x ∈ P
    · by_cases hmem : f (Function.invFunOn T.piece.map T.piece.complex.space x) ∈
          (@boundaryComplex _ _ _ (Classical.decEq _) 3 T.piece.complex).space
      · refine Or.inr ?_
        rw [hpP x hxP, hfBfix _ (hinvmap hxP) hmem]
        exact hright hxP
      · refine Or.inl ?_
        rw [hpP x hxP]
        exact interior_mono hPK
          ((T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT
            (hfmap (hinvmap hxP))).mpr hmem)
    · exact Or.inr (hpout x hxP)
  · intro x hx
    have hxP : x ∈ P := hfrP (hAfr hx)
    have hxA' : Function.invFunOn T.piece.map T.piece.complex.space x ∈ A' :=
      ⟨hinvmap hxP, by rw [mem_preimage, hright hxP]; exact hx⟩
    rw [hpP x hxP]
    exact interior_mono hPK
      ((T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT
        (hfmap (hinvmap hxP))).mpr (hfA _ hxA'))
  · intro x hx
    have hxP : x ∈ P := interior_subset (hCint hx)
    have hxC' : Function.invFunOn T.piece.map T.piece.complex.space x ∈ C' :=
      ⟨hinvmap hxP, by rw [mem_preimage, hright hxP]; exact hx⟩
    rw [hpP x hxP]
    have hfix : f (Function.invFunOn T.piece.map T.piece.complex.space x) =
        Function.invFunOn T.piece.map T.piece.complex.space x := hfC hxC'
    rw [hfix]
    exact hright hxP
  · intro x hx
    by_cases hxP : x ∈ P
    · rw [hqP x hxP]
      exact hPK (hbij.mapsTo (hf'map (hinvmap hxP)))
    · rw [hqout x hxP]
      exact hx
  · intro x hx
    have hxP : x ∈ P := interior_subset (hCint hx)
    have hxC' : Function.invFunOn T.piece.map T.piece.complex.space x ∈ C' :=
      ⟨hinvmap hxP, by rw [mem_preimage, hright hxP]; exact hx⟩
    rw [hqP x hxP]
    have hfix : f' (Function.invFunOn T.piece.map T.piece.complex.space x) =
        Function.invFunOn T.piece.map T.piece.complex.space x := hf'C hxC'
    rw [hfix]
    exact hright hxP
  · intro x hx
    by_cases hxP : x ∈ P
    · have hfx : T.piece.map (f (Function.invFunOn T.piece.map T.piece.complex.space x)) ∈ P :=
        hbij.mapsTo (hfmap (hinvmap hxP))
      rw [hpP x hxP, hqP _ hfx, hleft (hfmap (hinvmap hxP)), hfinv (hinvmap hxP)]
      exact hright hxP
    · rw [hpout x hxP, hqout x hxP]
  · intro x hx
    by_cases hxP : x ∈ P
    · rw [hpP x hxP]
      have hd := hfdist _ (hinvmap hxP)
      simp only [Function.comp_apply] at hd
      rw [hright hxP] at hd
      exact hd.trans_le (hεle x hxP)
    · rw [hpout x hxP]
      simpa using hδpos x hx

end Manifold

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/StageInwardPush.lean ======
