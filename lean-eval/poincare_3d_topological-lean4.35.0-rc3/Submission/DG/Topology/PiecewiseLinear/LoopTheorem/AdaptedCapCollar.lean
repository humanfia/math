-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchNestedCell.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchNestedDescent.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/AdaptedCapCollar.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Covering.EmbeddedProjection
import Submission.DG.Topology.PiecewiseLinear.BallComplement
import Submission.DG.Topology.PiecewiseLinear.BranchBoundarySweep
import Submission.DG.Topology.PiecewiseLinear.Pasting
import Submission.DG.Topology.PiecewiseLinear.SingularCrossingLocality
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BranchInjection
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.CutAndPaste
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.InnermostCleanDisk
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneCollar

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchNestedCell.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem eventually_eq_inter_fiber_comp_openPartialHomeomorph {X α : Type*} [TopologicalSpace X]
    {d : ℕ} (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin d))) {f g : α → X} (P : Set α)
    {y : X} (hy : y ∈ e.source) (hfiber : ∀ᶠ z in 𝓝 y, P ∩ f ⁻¹' {z} = P ∩ g ⁻¹' {z}) :
    ∀ᶠ z in 𝓝 (e y), (P ∩ f ⁻¹' e.source) ∩ (e ∘ f) ⁻¹' {z} =
      (P ∩ g ⁻¹' e.source) ∩ (e ∘ g) ⁻¹' {z} := by
  have hback : ∀ᶠ z in 𝓝 (e y), P ∩ f ⁻¹' {e.symm z} = P ∩ g ⁻¹' {e.symm z} :=
    (e.continuousAt_symm (e.map_source hy))
      (show ∀ᶠ z in 𝓝 (e.symm (e y)), P ∩ f ⁻¹' {z} = P ∩ g ⁻¹' {z} from by rwa [e.left_inv hy])
  filter_upwards [e.open_target.mem_nhds (e.map_source hy), hback] with z hz heq
  have hiff : ∀ u : α → X, ∀ x : α,
      x ∈ (P ∩ u ⁻¹' e.source) ∩ (e ∘ u) ⁻¹' {z} ↔ x ∈ P ∩ u ⁻¹' {e.symm z} := by
    intro u x
    constructor
    · rintro ⟨⟨hxP, hxu⟩, hxz⟩
      have hxz' : e (u x) = z := hxz
      exact ⟨hxP, show u x = e.symm z by rw [← hxz', e.left_inv hxu]⟩
    · rintro ⟨hxP, hxu⟩
      have hxu' : u x = e.symm z := hxu
      exact ⟨⟨hxP, show u x ∈ e.source by rw [hxu']; exact e.map_target hz⟩,
        show e (u x) = z by rw [hxu', e.right_inv hz]⟩
  ext x
  rw [hiff f x, hiff g x]
  exact Set.ext_iff.mp heq x

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

def IsNestedDiskReplacementCell (hD : NormalSingularCellData D BdM B)
    (c : hD.singularSet.Branch) (G : SingularTwoCell M) : Prop :=
  ∃ J T Q E : Set (EuclideanSpace ℝ (Fin 2)),
  ∃ k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
    ¬hD.singularSet.IsBoundaryBranch c ∧
    IsPLSphere 1 J ∧ IsPLSphere 1 T ∧ Disjoint J T ∧
    hD.branchPreimage c = J ∪ T ∧
    IsPLBall 2 Q ∧ frontier Q = J ∧
    doublePointPreimage D D.domain ∩ Q = J ∧ InjOn (⇑D) Q ∧
    IsPLBall 2 E ∧ E ⊆ interior D.domain ∧ frontier E = T ∧ Q ⊆ interior E ∧
    IsPLHomeomorphOn k E Q ∧ k '' T = J ∧ EqOn (⇑D) (⇑D ∘ k) T ∧
    G.domain = D.domain ∧
    EqOn (⇑G) (⇑D) (D.domain \ E) ∧
    ⇑G '' G.domain ⊆ ⇑D '' D.domain ∧
    Set.range G.boundary = Set.range D.boundary ∧
    ⇑G '' G.domain ∩ BdM = Set.range G.boundary ∧
    Set.range G.boundary ⊆ B ∧
    (∀ x ∈ G.domain, ∃ W ∈ 𝓝[G.domain] x, InjOn (⇑G) W) ∧
    (∀ y, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2) ∧
    doublePointSet (⇑G) G.domain = doublePointSet (⇑D) ((D.domain \ E) ∪ Q) ∧
    doublePointSet (⇑G) G.domain ⊆ doublePointSet (⇑D) D.domain ∧
    Disjoint (doublePointSet (⇑G) G.domain) (hD.singularSet.branchCarrier c) ∧
    Nonempty (NormalSingularCellData G BdM B)

open Classical in
theorem exists_isNestedDiskReplacementCell [T2Space M] (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (hc : ¬hD.singularSet.IsBoundaryBranch c)
    {J T Q E : Set (EuclideanSpace ℝ (Fin 2))}
    {k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hJ : IsPLSphere 1 J) (hT : IsPLSphere 1 T) (hJT : Disjoint J T)
    (hpre : hD.branchPreimage c = J ∪ T)
    (hQ : IsPLBall 2 Q) (hfrontQ : frontier Q = J)
    (hclean : doublePointPreimage (⇑D) D.domain ∩ Q = J) (hinj : InjOn (⇑D) Q)
    (hE : IsPLBall 2 E) (hfrontE : frontier E = T)
    (hk : IsPLHomeomorphOn k E Q) (hkT : k '' T = J) (hkcompat : EqOn (⇑D) (⇑D ∘ k) T)
    (hnested : Q ⊆ interior E) :
    ∃ G : SingularTwoCell M, hD.IsNestedDiskReplacementCell c G := by
  classical
  have hDclosed : IsClosed D.domain := D.isPLBall_domain.isPolyhedron.isCompact.isClosed
  have hQclosed : IsClosed Q := hQ.isPolyhedron.isCompact.isClosed
  have hEclosed : IsClosed E := hE.isPolyhedron.isCompact.isClosed
  have hQE : Q ⊆ E := hnested.trans interior_subset
  have hTE : T ⊆ E := by
    rw [← hfrontE]
    exact hEclosed.frontier_subset
  have hTpre : T ⊆ hD.branchPreimage c := by
    rw [hpre]
    exact subset_union_right
  have hJpre : J ⊆ hD.branchPreimage c := by
    rw [hpre]
    exact subset_union_left
  have hEint : E ⊆ interior D.domain := by
    apply isPLBall_subset_interior_of_frontier_subset_interior hE D.isPLBall_domain
    rw [hfrontE]
    exact hTpre.trans (hD.branchPreimage_subset_interior_of_not_boundaryBranch hc)
  have hED : E ⊆ D.domain := hEint.trans interior_subset
  have hQD : Q ⊆ D.domain := hQE.trans hED
  have hpreDouble : hD.branchPreimage c ⊆ doublePointPreimage (⇑D) D.domain :=
    hD.branchPreimage_subset_doublePointPreimage c
  have hTQ : Disjoint T Q :=
    Set.disjoint_left.mpr fun x hxT hxQ =>
      Set.disjoint_left.mp hJT (hclean.subset ⟨hpreDouble (hTpre hxT), hxQ⟩) hxT
  have hJQ : J ⊆ Q := by
    rw [← hfrontQ]
    exact hQclosed.frontier_subset
  have hkmaps : MapsTo k E Q := hk.bijOn.mapsTo
  have hkinj : InjOn k E := hk.bijOn.injOn
  obtain ⟨r, hrE, hrout⟩ : ∃ r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ x ∈ E, r x = k x) ∧ (∀ x, x ∉ E → r x = x) :=
    ⟨E.piecewise k id, fun x hx => Set.piecewise_eq_of_mem _ _ _ hx,
      fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx⟩
  obtain ⟨G, hGdom, hGr⟩ : ∃ G : SingularTwoCell M, G.domain = D.domain ∧
      ∀ x, ⇑G x = ⇑D (r x) := by
    have hseam : E ∩ (D.domain \ interior E) = T := by
      rw [← hfrontE, hEclosed.frontier_eq]
      exact Subset.antisymm (fun x hx => ⟨hx.1, hx.2.2⟩) fun x hx => ⟨hx.1, hED hx.1, hx.2⟩
    have hcover : E ∪ (D.domain \ interior E) = D.domain := by
      refine Subset.antisymm (union_subset hED Set.sdiff_subset) fun x hx => ?_
      by_cases hxi : x ∈ interior E
      · exact Or.inl (interior_subset hxi)
      · exact Or.inr ⟨hx, hxi⟩
    have h₁ : IsPLOn 2 3 (⇑D ∘ k) E :=
      isPLOn_comp_isPiecewiseAffineOn_of_mapsTo D.isPLOn hk.isPiecewiseAffineOn
        (hkmaps.mono_right hQD)
    have h₂ : IsPLOn 2 3 (⇑D) (D.domain \ interior E) :=
      D.isPLOn.mono_of_isPolyhedron
        (D.isPLBall_domain.isPolyhedron.sdiff_interior_of_isPLBall hE) Set.sdiff_subset
    have h₃ : EqOn (⇑D ∘ k) (⇑D) (E ∩ (D.domain \ interior E)) := by
      rw [hseam]
      exact fun x hx => (hkcompat hx).symm
    have hPL : IsPLOn 2 3 (E.piecewise (⇑D ∘ k) (⇑D)) D.domain := by
      have h := IsPLOn.piecewise_of_isClosed h₁ h₂ hEclosed (hDclosed.sdiff isOpen_interior) h₃
      rwa [hcover] at h
    refine ⟨⟨D.domain, D.isPLBall_domain, E.piecewise (⇑D ∘ k) (⇑D), hPL⟩, rfl, fun x => ?_⟩
    by_cases hx : x ∈ E
    · change E.piecewise (⇑D ∘ k) (⇑D) x = ⇑D (r x)
      rw [Set.piecewise_eq_of_mem _ _ _ hx, hrE x hx]
      rfl
    · change E.piecewise (⇑D ∘ k) (⇑D) x = ⇑D (r x)
      rw [Set.piecewise_eq_of_notMem _ _ _ hx, hrout x hx]
  have hGcont : ContinuousOn (⇑G) D.domain := by
    rw [← hGdom]
    exact G.continuousOn
  have hrmaps : MapsTo r D.domain D.domain := by
    intro x hx
    by_cases hxE : x ∈ E
    · rw [hrE x hxE]
      exact hQD (hkmaps hxE)
    · rw [hrout x hxE]
      exact hx
  have hrinj : InjOn r D.domain := by
    intro x hx y hy hxy
    by_cases hxE : x ∈ E <;> by_cases hyE : y ∈ E
    · rw [hrE x hxE, hrE y hyE] at hxy
      exact hkinj hxE hyE hxy
    · rw [hrE x hxE, hrout y hyE] at hxy
      exact absurd (hQE (hxy ▸ hkmaps hxE)) hyE
    · rw [hrout x hxE, hrE y hyE] at hxy
      exact absurd (hQE (hxy ▸ hkmaps hyE)) hxE
    · rwa [hrout x hxE, hrout y hyE] at hxy
  have hrimage : r '' D.domain = (D.domain \ E) ∪ Q := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxE : x ∈ E
      · refine Or.inr ?_
        rw [hrE x hxE]
        exact hkmaps hxE
      · refine Or.inl ?_
        rw [hrout x hxE]
        exact ⟨hx, hxE⟩
    · rintro z (⟨hzD, hzE⟩ | hzQ)
      · exact ⟨z, hzD, hrout z hzE⟩
      · obtain ⟨w, hwE, hwz⟩ := hk.bijOn.surjOn hzQ
        exact ⟨w, hED hwE, (hrE w hwE).trans hwz⟩
  have hPD : (D.domain \ E) ∪ Q ⊆ D.domain := union_subset Set.sdiff_subset hQD
  have hdps : doublePointSet (⇑G) G.domain = doublePointSet (⇑D) ((D.domain \ E) ∪ Q) := by
    rw [doublePointSet_eq_image_of_pullback (D := D) (G := G) (pullback := r)
      (hGdom ▸ hrinj) (fun x _ => (hGr x).symm), hGdom, hrimage]
  have hdsub : doublePointSet (⇑G) G.domain ⊆ doublePointSet (⇑D) D.domain := by
    rw [hdps]
    rintro z ⟨u, hu, v, hv, huv, huz, hvz⟩
    exact ⟨u, hPD hu, v, hPD hv, huv, huz, hvz⟩
  have hfibreOut : ∀ y ∈ doublePointSet (⇑G) G.domain,
      D.domain ∩ ⇑D ⁻¹' {y} ⊆ D.domain \ E := by
    intro y hy
    rw [hdps] at hy
    obtain ⟨u, hu, v, hv, huv, huy, hvy⟩ := hy
    have hnotQ : ∀ w ∈ (D.domain \ E) ∪ Q, ∀ w' ∈ (D.domain \ E) ∪ Q, w ≠ w' →
        ⇑D w = y → ⇑D w' = y → w ∉ Q := by
      intro w hw w' hw' hww' hwy hw'y hwQ
      have hwJ : w ∈ J :=
        hclean.subset
          ⟨⟨hPD hw, ⟨w, hPD hw, w', hPD hw', hww', rfl, hw'y.trans hwy.symm⟩⟩, hwQ⟩
      have hwcar : ⇑D w ∈ hD.singularSet.branchCarrier c := (hJpre hwJ).2
      have hw'car : ⇑D w' ∈ hD.singularSet.branchCarrier c := by
        rw [hw'y, ← hwy]
        exact hwcar
      have hw'pre : w' ∈ hD.branchPreimage c := ⟨hPD hw', hw'car⟩
      rw [hpre] at hw'pre
      rcases hw'pre with hw'J | hw'T
      · exact hww' (hinj hwQ (hJQ hw'J) (hwy.trans hw'y.symm))
      · rcases hw' with ⟨-, hw'E⟩ | hw'Q
        · exact hw'E (hTE hw'T)
        · exact Set.disjoint_left.mp hTQ hw'T hw'Q
    have huD : u ∈ D.domain \ E := hu.resolve_right (hnotQ u hu v hv huv huy hvy)
    have hvD : v ∈ D.domain \ E := hv.resolve_right (hnotQ v hv u hu (Ne.symm huv) hvy huy)
    have hfib : D.domain ∩ ⇑D ⁻¹' {y} = {u, v} :=
      fiber_eq_pair_of_encard_le_two (⇑D) D.domain huD.1 hvD.1 huv huy hvy (hD.fiber_le_two y)
    rw [hfib]
    rintro w (rfl | rfl)
    · exact huD
    · exact hvD
  have hfibreEq : ∀ y ∈ doublePointSet (⇑G) G.domain,
      ∀ᶠ z in 𝓝 y, D.domain ∩ ⇑D ⁻¹' {z} = D.domain ∩ ⇑G ⁻¹' {z} := by
    intro y hy
    obtain ⟨a, b, hab, hfib⟩ := hD.exists_fiber_eq_pair (hdsub hy)
    have hsub := hfibreOut y hy
    rw [hfib] at hsub
    have ha : a ∈ D.domain \ E := hsub (Or.inl rfl)
    have hb : b ∈ D.domain \ E := hsub (Or.inr rfl)
    have hnhdsa : D.domain \ E ∈ 𝓝[D.domain] a :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hEclosed.isOpen_compl.mem_nhds ha.2))
    have hnhdsb : D.domain \ E ∈ 𝓝[D.domain] b :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hEclosed.isOpen_compl.mem_nhds hb.2))
    filter_upwards [eventually_preimage_subset_union_of_fiber_eq_pair (⇑D)
      D.isPLBall_domain.isPolyhedron.isCompact D.continuousOn hfib hnhdsa hnhdsb] with z hz
    have hzout : D.domain ∩ ⇑D ⁻¹' {z} ⊆ D.domain \ E := fun w hw => (hz hw).elim id id
    refine Subset.antisymm (fun w hw => ⟨hw.1, ?_⟩) fun w hw => ⟨hw.1, ?_⟩
    · change ⇑G w = z
      rw [hGr w, hrout w (hzout hw).2]
      exact hw.2
    · have hwE : w ∉ E := by
        intro hwE
        have hkw : k w ∈ D.domain ∩ ⇑D ⁻¹' {z} := by
          refine ⟨hQD (hkmaps hwE), ?_⟩
          have hww : ⇑G w = z := hw.2
          rw [hGr w, hrE w hwE] at hww
          exact hww
        exact (hzout hkw).2 (hQE (hkmaps hwE))
      change ⇑D w = z
      have hww : ⇑G w = z := hw.2
      rwa [hGr w, hrout w hwE] at hww
  have hinjtransfer : ∀ U : Set (EuclideanSpace ℝ (Fin 2)), U ⊆ D.domain → InjOn (⇑D) U →
      InjOn (⇑G) U := by
    intro U hUD hU
    have hmixed : ∀ x ∈ U, ∀ y ∈ U, x ∉ E → y ∈ E → ⇑G x ≠ ⇑G y := by
      intro x hx y hy hxE hyE hxy
      rw [hGr x, hrout x hxE, hGr y, hrE y hyE] at hxy
      have hne : x ≠ k y := fun h => hxE (hQE (h ▸ hkmaps hyE))
      have hky : k y ∈ J :=
        hclean.subset ⟨⟨hQD (hkmaps hyE),
          ⟨x, hUD hx, k y, hQD (hkmaps hyE), hne, hxy, rfl⟩⟩, hkmaps hyE⟩
      obtain ⟨t, htT, htk⟩ : ∃ t ∈ T, k t = k y := by
        rw [← hkT] at hky
        exact hky
      have hyT : y ∈ T := (hkinj (hTE htT) hyE htk) ▸ htT
      exact hxE (hTE ((hU hx hy (hxy.trans (hkcompat hyT).symm)) ▸ hyT))
    intro x hx y hy hxy
    by_cases hxE : x ∈ E <;> by_cases hyE : y ∈ E
    · rw [hGr x, hrE x hxE, hGr y, hrE y hyE] at hxy
      exact hkinj hxE hyE (hinj (hkmaps hxE) (hkmaps hyE) hxy)
    · exact absurd hxy.symm (hmixed y hy x hx hyE hxE)
    · exact absurd hxy (hmixed x hx y hy hxE hyE)
    · rw [hGr x, hrout x hxE, hGr y, hrout y hyE] at hxy
      exact hU hx hy hxy
  have hloc : ∀ x ∈ G.domain, ∃ W ∈ 𝓝[G.domain] x, InjOn (⇑G) W := by
    rw [hGdom]
    intro x hx
    obtain ⟨U, hU, hUinj⟩ := hD.locallyInjective x hx
    exact ⟨U ∩ D.domain, Filter.inter_mem hU self_mem_nhdsWithin,
      hinjtransfer _ inter_subset_right (hUinj.mono inter_subset_left)⟩
  have hfibre : ∀ y : M, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2 := by
    simp only [hGdom]
    intro y
    have himg : r '' (D.domain ∩ ⇑G ⁻¹' {y}) ⊆ D.domain ∩ ⇑D ⁻¹' {y} := by
      rintro _ ⟨x, ⟨hxD, hxy⟩, rfl⟩
      refine ⟨hrmaps hxD, ?_⟩
      change ⇑D (r x) = y
      rw [← hGr x]
      exact hxy
    calc (D.domain ∩ ⇑G ⁻¹' {y}).encard
        = (r '' (D.domain ∩ ⇑G ⁻¹' {y})).encard :=
          (Set.InjOn.encard_image (hrinj.mono inter_subset_left)).symm
      _ ≤ (D.domain ∩ ⇑D ⁻¹' {y}).encard := Set.encard_mono himg
      _ ≤ 2 := hD.fiber_le_two y
  have hfrontsub : frontier D.domain ⊆ D.domain \ E := by
    intro x hx
    have hxD : x ∈ D.domain := D.frontier_subset_domain hx
    exact ⟨hxD, fun hxE => (mem_interior_iff_notMem_frontier hxD).mp (hEint hxE) hx⟩
  have hoff : EqOn (⇑G) (⇑D) (D.domain \ E) := fun x hx => by
    rw [hGr x, hrout x hx.2]
  have hrangeim : ∀ H : SingularTwoCell M, Set.range H.boundary = ⇑H '' frontier H.domain := by
    intro H
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hrange : Set.range G.boundary = Set.range D.boundary := by
    rw [hrangeim G, hrangeim D, hGdom]
    exact Set.image_congr fun x hx => hoff (hfrontsub hx)
  have himage : ⇑G '' G.domain ⊆ ⇑D '' D.domain := by
    rw [hGdom]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨r x, hrmaps hx, (hGr x).symm⟩
  have hrangeB : Set.range G.boundary ⊆ B := by
    rw [hrange]
    exact hD.boundary_image_subset
  have hinterBd : ⇑G '' G.domain ∩ BdM = Set.range G.boundary := by
    refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · rw [hrange, ← hD.image_inter_boundary]
      exact ⟨himage hy.1, hy.2⟩
    · have hyD : y ∈ ⇑D '' D.domain ∩ BdM := by
        rw [hD.image_inter_boundary, ← hrange]
        exact hy
      refine ⟨?_, hyD.2⟩
      rw [hrangeim G] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, G.frontier_subset_domain hx, rfl⟩
  have hmiss : Disjoint (doublePointSet (⇑G) G.domain) (hD.singularSet.branchCarrier c) := by
    refine Set.disjoint_left.mpr fun y hy hycar => ?_
    obtain ⟨u, hu, -, -, -, huy, -⟩ := hdsub hy
    have hucar : ⇑D u ∈ hD.singularSet.branchCarrier c := by
      rw [huy]
      exact hycar
    have hupre : u ∈ hD.branchPreimage c := ⟨hu, hucar⟩
    rw [hpre] at hupre
    exact (hfibreOut y hy ⟨hu, huy⟩).2
      (hupre.elim (fun h => hQE (hJQ h)) fun h => hTE h)
  have hcross : ∀ y ∈ doublePointSet (⇑G) G.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ ⇑G ⁻¹' e.source)
          (⇑e '' (e.source ∩ BdM)) (e y) := by
    intro y hy
    obtain ⟨e, he, hye, hcr⟩ := hD.crossing y (hdsub hy)
    refine ⟨e, he, hye, ?_⟩
    rw [hGdom]
    exact HasPLNormalDoubleCrossingAt.of_eventually_eq_fiber
      (e.continuousOn.comp (hGcont.mono inter_subset_left) fun _ hx => hx.2)
      (eventually_eq_inter_fiber_comp_openPartialHomeomorph e D.domain hye (hfibreEq y hy)) hcr
  have hcompact : IsCompact (doublePointSet (⇑G) G.domain) :=
    isCompact_doublePointSet_of_isLocallyInjective
      G.isPLBall_domain.isPolyhedron.isCompact G.continuousOn
      (Covering.isLocallyInjective_domRestrict_iff.mpr hloc)
  have hopenin : ∀ y ∈ doublePointSet (⇑G) G.domain,
      doublePointSet (⇑G) G.domain ∈ 𝓝[doublePointSet (⇑D) D.domain] y := by
    rw [hGdom]
    refine doublePointSet_mem_nhdsWithin_of_pullback (O := (D.domain \ E) ∪ Q)
      (S := hD.singularSet.branchCarrier c) D.isPLBall_domain.isPolyhedron.isCompact
      D.continuousOn hD.fiber_le_two hrmaps (fun x _ => (hGr x).symm) hrinj ?_ ?_ ?_
      (hD.singularSet.isClosed_branchCarrier c) (hGdom ▸ hmiss)
    · intro x hx
      rw [← hrimage]
      exact ⟨x, hx, rfl⟩
    · rintro x (⟨hxD, hxE⟩ | hxQ) hxcar
      · exact Filter.mem_of_superset
          (Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (hEclosed.isOpen_compl.mem_nhds hxE)))
          Set.subset_union_left
      · have hxint : x ∈ interior Q := by
          refine (mem_interior_iff_notMem_frontier hxQ).mpr ?_
          rw [hfrontQ]
          exact fun hxJ => hxcar (hJpre hxJ).2
        exact Filter.mem_of_superset
          (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hxint))
          (interior_subset.trans Set.subset_union_right)
    · intro x hx _
      rw [← hrimage] at hx
      exact hx
  have hnormal : Nonempty (NormalSingularCellData G BdM B) :=
    ⟨{ locallyInjective := hloc
       fiber_le_two := hfibre
       boundary_image_subset := hrangeB
       image_inter_boundary := hinterBd
       singularSet := Classical.choice
         (hD.singularSet.restrict_to_clopen_doublePointSet hdsub hcompact hopenin)
       crossing := hcross }⟩
  exact ⟨G, J, T, Q, E, k, hc, hJ, hT, hJT, hpre, hQ, hfrontQ, hclean, hinj, hE, hEint,
    hfrontE, hnested, hk, hkT, hkcompat, hGdom, hoff, himage, hrange, hinterBd, hrangeB,
    hloc, hfibre, hdps, hdsub, hmiss, hnormal⟩

theorem nonempty_normalSingularCellData_of_isNestedDiskReplacementCell
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch} {G : SingularTwoCell M}
    (hG : hD.IsNestedDiskReplacementCell c G) :
    Nonempty (NormalSingularCellData G BdM B) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    -, -, hN⟩ := hG
  exact hN

theorem domain_eq_of_isNestedDiskReplacementCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {G : SingularTwoCell M}
    (hG : hD.IsNestedDiskReplacementCell c G) : G.domain = D.domain := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    -, hdom, -⟩ := hG
  exact hdom

theorem image_subset_of_isNestedDiskReplacementCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {G : SingularTwoCell M}
    (hG : hD.IsNestedDiskReplacementCell c G) : ⇑G '' G.domain ⊆ ⇑D '' D.domain := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, him, -⟩ := hG
  exact him

theorem range_boundary_eq_of_isNestedDiskReplacementCell (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} {G : SingularTwoCell M}
    (hG : hD.IsNestedDiskReplacementCell c G) :
    Set.range G.boundary = Set.range D.boundary := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hrange, -⟩ := hG
  exact hrange

theorem doublePointSet_subset_of_isNestedDiskReplacementCell
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch} {G : SingularTwoCell M}
    (hG : hD.IsNestedDiskReplacementCell c G) :
    doublePointSet (⇑G) G.domain ⊆ doublePointSet (⇑D) D.domain := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    hsub, -⟩ := hG
  exact hsub

theorem disjoint_doublePointSet_branchCarrier_of_isNestedDiskReplacementCell
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch} {G : SingularTwoCell M}
    (hG : hD.IsNestedDiskReplacementCell c G) :
    Disjoint (doublePointSet (⇑G) G.domain) (hD.singularSet.branchCarrier c) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -,
    -, hmiss, -⟩ := hG
  exact hmiss

theorem exists_isPLBall_eqOn_of_isNestedDiskReplacementCell
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch} {G : SingularTwoCell M}
    (hG : hD.IsNestedDiskReplacementCell c G) :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)), IsPLBall 2 E ∧ E ⊆ interior D.domain ∧
      EqOn (⇑G) (⇑D) (D.domain \ E) := by
  obtain ⟨-, -, -, E, -, -, -, -, -, -,
    -, -, -, -, hE, hEint, -, -, -, -,
    -, -, hoff, -⟩ := hG
  exact ⟨E, hE, hEint, hoff⟩

theorem not_isNestedDiskReplacementCell_self (hD : NormalSingularCellData D BdM B)
    (c : hD.singularSet.Branch) : ¬ hD.IsNestedDiskReplacementCell c D := by
  intro hG
  obtain ⟨z, hz⟩ := (hD.singularSet.branchCarrier_isConnected c).nonempty
  exact Set.disjoint_right.mp
    (hD.disjoint_doublePointSet_branchCarrier_of_isNestedDiskReplacementCell hG) hz
    (hD.singularSet.branchCarrier_subset_doublePointSet c hz)

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchNestedCell.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchNestedDescent.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v w

theorem subset_interior_or_disjoint_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S E : Set X} (hS : IsPreconnected S) (hE : IsClosed E)
    (hdisjoint : Disjoint S (frontier E)) : S ⊆ interior E ∨ Disjoint S E := by
  by_cases hin : (S ∩ E).Nonempty
  · refine Or.inl fun x hx => ?_
    by_contra hxi
    obtain ⟨y, hyS, hyE, hyout⟩ :=
      isPreconnected_closed_iff.mp hS E (interior E)ᶜ hE isOpen_interior.isClosed_compl
        (fun z _ => by
          by_cases hz : z ∈ E
          · exact Or.inl hz
          · exact Or.inr fun hzi => hz (interior_subset hzi))
        hin ⟨x, hx, hxi⟩
    refine Set.disjoint_left.mp hdisjoint hyS ?_
    rw [hE.frontier_eq]
    exact ⟨hyE, hyout⟩
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hin))

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

open Classical in
theorem exists_innermost_cleanDisk_replacement_of_exists_not_boundaryBranch [T2Space M]
    (hD : NormalSingularCellData D BdM B)
    (hclosed : ∃ c : hD.singularSet.Branch, ¬hD.singularSet.IsBoundaryBranch c) :
    ∃ c : hD.singularSet.Branch, ∃ J Q : Set (EuclideanSpace ℝ (Fin 2)),
      ¬hD.singularSet.IsBoundaryBranch c ∧ IsPLSphere 1 J ∧ IsPLBall 2 Q ∧
        Q ⊆ interior D.domain ∧ frontier Q = J ∧
          doublePointPreimage (⇑D) D.domain ∩ Q = J ∧
            (hD.branchPreimage c = J ∨
              ∃ (T E : Set (EuclideanSpace ℝ (Fin 2)))
                  (k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
                IsPLSphere 1 T ∧ Disjoint J T ∧ hD.branchPreimage c = J ∪ T ∧ InjOn (⇑D) Q ∧
                  IsPLBall 2 E ∧ frontier E = T ∧ IsPLHomeomorphOn k E Q ∧ k '' T = J ∧
                    EqOn (⇑D) (⇑D ∘ k) T ∧ (Q ⊆ interior E ∨ Disjoint Q E)) := by
  obtain ⟨c, J, Q, hc, hJ, hQ, hQsub, hfrontQ, hclean, hsplit⟩ :=
    hD.exists_innermost_isPLBall_doublePointPreimage_decomposition_with_coordinate hclosed
  have hQD : Q ⊆ D.domain := hQsub.trans interior_subset
  rcases hsplit with hsingle | ⟨T, hT, hJT, hpre, hJcoord, hTcoord⟩
  · exact ⟨c, J, Q, hc, hJ, hQ, hQsub, hfrontQ, hclean, Or.inl hsingle⟩
  · have hJsub : J ⊆ hD.branchPreimage c := by
      rw [hpre]
      exact subset_union_left
    have hTsub : T ⊆ hD.branchPreimage c := by
      rw [hpre]
      exact subset_union_right
    have hinj : InjOn (⇑D) Q :=
      hD.injOn_of_doublePointPreimage_inter_eq_of_branchCoordinate hJsub hQD hclean hJcoord
    obtain ⟨g, hg, hgcompat⟩ :=
      hD.exists_isPLHomeomorphOn_eqOn_of_branchCoordinate c hTsub hJsub hTcoord hJcoord
    obtain ⟨E, hE, hfrontE, -⟩ := isPLBall_of_isPLSphere_one hT
    have hgfrontier : IsPLHomeomorphOn g (frontier E) (frontier Q) := by
      rw [hfrontE, hfrontQ]
      exact hg
    obtain ⟨k, hk, hkg⟩ := exists_isPLHomeomorphOn_of_frontier hE hQ hgfrontier
    have hkT : k '' T = J := by
      rw [← hfrontE, Set.image_congr fun x hx => hkg hx, hfrontE, hg.bijOn.image_eq]
    have hkcompat : EqOn (⇑D) (⇑D ∘ k) T := by
      intro x hx
      have hxfront : x ∈ frontier E := by rwa [hfrontE]
      calc ⇑D x = ⇑D (g x) := hgcompat hx
        _ = (⇑D ∘ k) x := congrArg (⇑D) (hkg hxfront).symm
    have hTQ : Disjoint T Q :=
      Set.disjoint_left.mpr fun x hxT hxQ =>
        Set.disjoint_left.mp hJT
          (hclean.subset ⟨hD.branchPreimage_subset_doublePointPreimage c (hTsub hxT), hxQ⟩) hxT
    have hdich : Q ⊆ interior E ∨ Disjoint Q E := by
      refine subset_interior_or_disjoint_of_isPreconnected hQ.isConnected.isPreconnected
        hE.isPolyhedron.isCompact.isClosed ?_
      rw [hfrontE]
      exact hTQ.symm
    exact ⟨c, J, Q, hc, hJ, hQ, hQsub, hfrontQ, hclean,
      Or.inr ⟨T, E, k, hT, hJT, hpre, hinj, hE, hfrontE, hk, hkT, hkcompat, hdich⟩⟩

theorem exists_branchOrigin_of_isNestedDiskReplacementCell [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch} {G : SingularTwoCell M}
    (hGc : hD.IsNestedDiskReplacementCell c G) (hG : NormalSingularCellData G BdM B) :
    ∃ origin : hG.singularSet.Branch → hD.singularSet.Branch,
      Function.Injective origin ∧ ∀ b, origin b ≠ c := by
  obtain ⟨J, T, Q, E, -, -, -, -, hJT, hpre, hQ, hfrontQ, hclean, -, hE, hEint, hfrontE,
    hnested, -, -, -, -, -, -, -, -, -, -, -, hdps, hdsub, hmiss, -⟩ := hGc
  have hDclosed : IsClosed D.domain := D.isPLBall_domain.isPolyhedron.isCompact.isClosed
  have hQclosed : IsClosed Q := hQ.isPolyhedron.isCompact.isClosed
  have hEclosed : IsClosed E := hE.isPolyhedron.isCompact.isClosed
  have hQE : Q ⊆ E := hnested.trans interior_subset
  have hED : E ⊆ D.domain := hEint.trans interior_subset
  have hQD : Q ⊆ D.domain := hQE.trans hED
  have hTE : T ⊆ E := by
    rw [← hfrontE]
    exact hEclosed.frontier_subset
  have hJQ : J ⊆ Q := by
    rw [← hfrontQ]
    exact hQclosed.frontier_subset
  have hTQ : Disjoint T Q :=
    Set.disjoint_left.mpr fun x hxT hxQ =>
      Set.disjoint_left.mp hJT
        (hclean.subset
          ⟨hD.branchPreimage_subset_doublePointPreimage c (hpre ▸ Or.inr hxT), hxQ⟩) hxT
  have hwhole : ∀ a : hD.singularSet.Branch,
      hD.singularSet.branchCarrier a ⊆ doublePointSet (⇑G) G.domain ∨
        Disjoint (hD.singularSet.branchCarrier a) (doublePointSet (⇑G) G.domain) := by
    intro a
    by_cases hac : a = c
    · refine Or.inr ?_
      rw [hac]
      exact hmiss.symm
    · rw [hdps]
      refine hD.branchCarrier_subset_or_disjoint_doublePointSet
        (A := J ∪ T) (C := ∅) (P := (D.domain \ E) ∪ Q)
        (U₁ := Q ∪ (D.domain \ interior E)) (U₂ := E \ interior Q) (U₃ := ∅)
        (hQclosed.union (hDclosed.sdiff isOpen_interior))
        (hEclosed.sdiff isOpen_interior) isClosed_empty
        (by rw [hpre, union_empty])
        ?_ ?_ (inter_empty _) (union_subset Set.sdiff_subset hQD) ?_ ?_ hac
      · refine Subset.antisymm ?_ fun x hx => ?_
        · exact union_subset
            (union_subset (union_subset hQD Set.sdiff_subset)
              (Set.sdiff_subset.trans hED)) (empty_subset _)
        · by_cases hxE : x ∈ interior E
          · by_cases hxQ : x ∈ interior Q
            · exact Or.inl (Or.inl (Or.inl (interior_subset hxQ)))
            · exact Or.inl (Or.inr ⟨interior_subset hxE, hxQ⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨hx, hxE⟩))
      · refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
        · rcases hx.1 with hxQ | hxout
          · refine Or.inl ?_
            rw [← hfrontQ, hQclosed.frontier_eq]
            exact ⟨hxQ, hx.2.2⟩
          · refine Or.inr ?_
            rw [← hfrontE, hEclosed.frontier_eq]
            exact ⟨hx.2.1, hxout.2⟩
        · rcases hx with hxJ | hxT
          · have hxQ : x ∈ Q := hJQ hxJ
            refine ⟨Or.inl hxQ, hQE hxQ, ?_⟩
            have : x ∈ frontier Q := by rwa [hfrontQ]
            rw [hQclosed.frontier_eq] at this
            exact this.2
          · have hxE : x ∈ E := hTE hxT
            have hxfront : x ∈ frontier E := by rwa [hfrontE]
            rw [hEclosed.frontier_eq] at hxfront
            exact ⟨Or.inr ⟨hED hxE, hxfront.2⟩, hxE,
              fun hxQ => Set.disjoint_left.mp hTQ hxT (interior_subset hxQ)⟩
      · rintro x ⟨hxD, hxU⟩
        by_cases hxE : x ∈ E
        · refine Or.inr ?_
          by_contra hxQ
          exact hxU ⟨hxE, fun hxi => hxQ (interior_subset hxi)⟩
        · exact Or.inl ⟨hxD, hxE⟩
      · refine Set.disjoint_left.mpr ?_
        rintro x (⟨-, hxE⟩ | hxQ) ⟨⟨hxE', hxQ'⟩, hxA⟩
        · exact hxE hxE'
        · refine hxA (Or.inl ?_)
          rw [← hfrontQ, hQclosed.frontier_eq]
          exact ⟨hxQ, hxQ'⟩
  exact ⟨hD.singularSet.branchOrigin hG.singularSet hdsub,
    hD.singularSet.injective_branchOrigin_of_subset_or_disjoint hG.singularSet hdsub hwhole,
    hD.singularSet.branchOrigin_ne hG.singularSet hdsub hmiss⟩

theorem exists_descendingSurgery_of_isNestedDiskReplacementCell [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch} {G : SingularTwoCell M}
    (hGc : hD.IsNestedDiskReplacementCell c G) {C : Set M}
    (hside : MapsTo (⇑D) D.domain C)
    (hbuffer : ∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z)
    {Θ : Type v} [TopologicalSpace Θ] {Y : Type w} {ρ : M → Y} {γ : Θ → Y}
    (e : Θ ≃ₜ frontier D.domain) (hloop : ∀ θ, ρ (⇑D (e θ)) = γ θ) :
    ∃ Sg : hD.DescendingSurgery, MapsTo (⇑Sg.cell) Sg.cell.domain C ∧
      (∀ z ∈ Set.range Sg.cell.boundary, B ∈ 𝓝[BdM] z) ∧
        ∃ e' : Θ ≃ₜ frontier Sg.cell.domain, ∀ θ, ρ (⇑Sg.cell (e' θ)) = γ θ := by
  obtain ⟨hG⟩ := hD.nonempty_normalSingularCellData_of_isNestedDiskReplacementCell hGc
  obtain ⟨origin, hinj, hmiss⟩ := hD.exists_branchOrigin_of_isNestedDiskReplacementCell hGc hG
  obtain ⟨E, hE, hEint, hoff⟩ := hD.exists_isPLBall_eqOn_of_isNestedDiskReplacementCell hGc
  have hdom : G.domain = D.domain := hD.domain_eq_of_isNestedDiskReplacementCell hGc
  have hrange : Set.range G.boundary = Set.range D.boundary :=
    hD.range_boundary_eq_of_isNestedDiskReplacementCell hGc
  have himage : ⇑G '' G.domain ⊆ ⇑D '' D.domain :=
    hD.image_subset_of_isNestedDiskReplacementCell hGc
  have hfrontsub : frontier D.domain ⊆ D.domain \ E := by
    intro x hx
    have hxD : x ∈ D.domain := D.frontier_subset_domain hx
    exact ⟨hxD, fun hxE => (mem_interior_iff_notMem_frontier hxD).mp (hEint hxE) hx⟩
  refine ⟨DescendingSurgery.ofBranchInjection hD hG origin hinj hmiss, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, hwx⟩ := himage ⟨x, hx, rfl⟩
    exact hwx ▸ hside hw
  · intro z hz
    exact hbuffer z (hrange.subset hz)
  · change ∃ e' : Θ ≃ₜ frontier G.domain, ∀ θ, ρ (⇑G (e' θ)) = γ θ
    refine ⟨e.trans (Homeomorph.setCongr (congrArg frontier hdom).symm), fun θ => ?_⟩
    change ρ (⇑G ((e θ : frontier D.domain) : EuclideanSpace ℝ (Fin 2))) = γ θ
    rw [hoff (hfrontsub (e θ).property)]
    exact hloop θ

theorem exists_descendingSurgery_of_nested_innermost_cleanDisk [T2Space M]
    (hD : NormalSingularCellData D BdM B)
    {c : hD.singularSet.Branch} (hc : ¬hD.singularSet.IsBoundaryBranch c)
    {J T Q E : Set (EuclideanSpace ℝ (Fin 2))}
    {k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hJ : IsPLSphere 1 J) (hT : IsPLSphere 1 T) (hJT : Disjoint J T)
    (hpre : hD.branchPreimage c = J ∪ T)
    (hQ : IsPLBall 2 Q) (hfrontQ : frontier Q = J)
    (hclean : doublePointPreimage (⇑D) D.domain ∩ Q = J) (hinj : InjOn (⇑D) Q)
    (hE : IsPLBall 2 E) (hfrontE : frontier E = T)
    (hk : IsPLHomeomorphOn k E Q) (hkT : k '' T = J) (hkcompat : EqOn (⇑D) (⇑D ∘ k) T)
    (hnested : Q ⊆ interior E)
    {C : Set M} (hside : MapsTo (⇑D) D.domain C)
    (hbuffer : ∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z)
    {Θ : Type v} [TopologicalSpace Θ] {Y : Type w} {ρ : M → Y} {γ : Θ → Y}
    (e : Θ ≃ₜ frontier D.domain) (hloop : ∀ θ, ρ (⇑D (e θ)) = γ θ) :
    ∃ Sg : hD.DescendingSurgery, MapsTo (⇑Sg.cell) Sg.cell.domain C ∧
      (∀ z ∈ Set.range Sg.cell.boundary, B ∈ 𝓝[BdM] z) ∧
        ∃ e' : Θ ≃ₜ frontier Sg.cell.domain, ∀ θ, ρ (⇑Sg.cell (e' θ)) = γ θ := by
  obtain ⟨G, hGc⟩ := hD.exists_isNestedDiskReplacementCell hc hJ hT hJT hpre hQ hfrontQ hclean
    hinj hE hfrontE hk hkT hkcompat hnested
  exact hD.exists_descendingSurgery_of_isNestedDiskReplacementCell hGc hside hbuffer e hloop

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ClosedBranchNestedDescent.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/AdaptedCapCollar.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

private theorem twoSidedCollar_halves_of_upper_inside {J Q C : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} (hQ : IsClosed Q)
    (hfrontQ : frontier Q = J) (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C)
    (hρ0 : ∀ x ∈ J, ρ (x, 0) = x) (hup : ρ '' (J ×ˢ Ioc (0 : ℝ) 1) ⊆ interior Q)
    (hlo : Disjoint (ρ '' (J ×ˢ Ico (-1 : ℝ) 0)) Q) :
    C ∩ Q = ρ '' (J ×ˢ Icc (0 : ℝ) 1) ∧ C \ interior Q = ρ '' (J ×ˢ Icc (-1 : ℝ) 0) := by
  have hJQ : ∀ x ∈ J, x ∈ Q ∧ x ∉ interior Q := by
    intro x hx
    have hxfr : x ∈ frontier Q := hfrontQ.symm.subset hx
    rw [hQ.frontier_eq] at hxfr
    exact hxfr
  constructor
  · apply Subset.antisymm
    · intro y hy
      obtain ⟨⟨x, t⟩, hmem, rfl⟩ := hρ.bijOn.surjOn hy.1
      have hx : x ∈ J := hmem.1
      have ht : t ∈ Icc (-1 : ℝ) 1 := hmem.2
      rcases lt_or_ge t 0 with h | h
      · exact absurd hy.2 (Set.disjoint_left.mp hlo ⟨(x, t), ⟨hx, ht.1, h⟩, rfl⟩)
      · exact ⟨(x, t), ⟨hx, h, ht.2⟩, rfl⟩
    · rintro _ ⟨⟨x, t⟩, hmem, rfl⟩
      have hx : x ∈ J := hmem.1
      have ht : t ∈ Icc (0 : ℝ) 1 := hmem.2
      refine ⟨hρ.bijOn.mapsTo ⟨hx, by constructor <;> linarith [ht.1, ht.2]⟩, ?_⟩
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, hρ0 x hx]
        exact (hJQ x hx).1
      · exact interior_subset (hup ⟨(x, t), ⟨hx, h, ht.2⟩, rfl⟩)
  · apply Subset.antisymm
    · intro y hy
      obtain ⟨⟨x, t⟩, hmem, rfl⟩ := hρ.bijOn.surjOn hy.1
      have hx : x ∈ J := hmem.1
      have ht : t ∈ Icc (-1 : ℝ) 1 := hmem.2
      rcases le_or_gt t 0 with h | h
      · exact ⟨(x, t), ⟨hx, ht.1, h⟩, rfl⟩
      · exact absurd (hup ⟨(x, t), ⟨hx, h, ht.2⟩, rfl⟩) hy.2
    · rintro _ ⟨⟨x, t⟩, hmem, rfl⟩
      have hx : x ∈ J := hmem.1
      have ht : t ∈ Icc (-1 : ℝ) 0 := hmem.2
      refine ⟨hρ.bijOn.mapsTo ⟨hx, by constructor <;> linarith [ht.1, ht.2]⟩, ?_⟩
      rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h, hρ0 x hx]
        exact (hJQ x hx).2
      · exact fun hcon =>
          Set.disjoint_left.mp hlo ⟨(x, t), ⟨hx, ht.1, h⟩, rfl⟩ (interior_subset hcon)

private theorem isPLHomeomorphOn_neg_Icc_symm :
    IsPLHomeomorphOn (fun t : ℝ => -t) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap isHPolytope_Icc)
  refine ⟨?_, fun _ _ _ _ h => neg_injective h, ?_⟩
  · intro t ht
    change -1 ≤ -t ∧ -t ≤ 1
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · intro t ht
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, neg_neg t⟩

open Classical in
theorem exists_twoSidedCollar_of_frontier_eq {P Q G : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPLBall 2 P) (hQ : IsPLBall 2 Q) (hJP : frontier Q ⊆ interior P)
    (hG : IsOpen G) (hJG : frontier Q ⊆ G) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin 2)))
      (ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)),
      IsPolyhedron W ∧ W ⊆ G ∩ interior P ∧ (∀ x ∈ frontier Q, W ∈ 𝓝 x) ∧
        IsPLHomeomorphOn ρ (frontier Q ×ˢ Icc (-1 : ℝ) 1) W ∧
          (∀ x ∈ frontier Q, ρ (x, 0) = x) ∧
            W ∩ Q = ρ '' (frontier Q ×ˢ Icc (0 : ℝ) 1) ∧
              W \ interior Q = ρ '' (frontier Q ×ˢ Icc (-1 : ℝ) 0) := by
  classical
  set J := frontier Q with hJdef
  have hJ : IsPLSphere 1 J := hQ.isPLSphere_frontier
  have hJdom : J ⊆ P := hJP.trans interior_subset
  have hJconn : IsConnected J := IsPLSphere.isConnected (n := 0) hJ
  have hQclosed : IsClosed Q := hQ.isPolyhedron.isCompact.isClosed
  have hJQ : ∀ x ∈ J, x ∈ Q ∧ x ∉ interior Q := by
    intro x hx
    have hxfr : x ∈ frontier Q := hx
    rw [hQclosed.frontier_eq] at hxfr
    exact hxfr
  obtain ⟨K, hKfin, hKspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  have _ : Finite K.faces := hKfin.to_subtype
  have hKball : IsPLBall 2 K.space := by rw [hKspace]; exact hP
  have hKman : IsCombinatorialManifoldWithBoundary 2 K :=
    IsPLBall.isCombinatorialManifoldWithBoundary (n := 1) hKball
  have hJK : J ⊆ K.space := hJdom.trans hKspace.symm.subset
  have hUopen : IsOpen (G ∩ interior P) := hG.inter isOpen_interior
  have hJU : J ⊆ G ∩ interior P := fun x hx => ⟨hJG hx, hJP hx⟩
  obtain ⟨W, ρ, hWpoly, -, hWU, hWnhds, hρ, hρ0⟩ :=
    hKman.exists_bicollar_of_isPLSphere_one K (isOrientable_of_isPLBall hKball) hJ hJK
      (by
        rw [← frontier_space_eq_boundaryComplex_space_of_finrank (d := _) (n := 1) (by simp) K
          hKman, hKspace]
        exact Set.disjoint_left.mpr fun x hxJ hxfr =>
          (mem_interior_iff_notMem_frontier (hJdom hxJ)).mp (hJP hxJ) hxfr)
      (Filter.mem_inf_of_left (mem_nhdsSet_iff_forall.mpr fun x hx => hUopen.mem_nhds (hJU hx)))
  have hJW : J ⊆ W := by
    intro x hx
    have hmem := hρ.bijOn.mapsTo
      (⟨hx, by norm_num⟩ : ((x, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈
        J ×ˢ Icc (-1 : ℝ) 1)
    rwa [hρ0 x hx] at hmem
  have hWnhd : ∀ x ∈ J, W ∈ 𝓝 x := by
    obtain ⟨O, hO, hJO, hOW⟩ := mem_nhdsSetWithin.mp hWnhds
    intro x hx
    refine Filter.mem_of_superset ((hO.inter isOpen_interior).mem_nhds ⟨hJO hx, hJP hx⟩)
      fun y hy => hOW ⟨hy.1, hKspace.symm.subset (interior_subset hy.2)⟩
  have hclass : ∀ y ∈ W,
      y ∈ ρ '' (J ×ˢ Ico (-1 : ℝ) 0) ∨ y ∈ J ∨ y ∈ ρ '' (J ×ˢ Ioc (0 : ℝ) 1) := by
    intro y hy
    obtain ⟨⟨x, t⟩, hmem, rfl⟩ := hρ.bijOn.surjOn hy
    have hx : x ∈ J := hmem.1
    have ht : t ∈ Icc (-1 : ℝ) 1 := hmem.2
    rcases lt_trichotomy t 0 with h | h | h
    · exact Or.inl ⟨(x, t), ⟨hx, ht.1, h⟩, rfl⟩
    · subst h
      refine Or.inr (Or.inl ?_)
      rw [hρ0 x hx]
      exact hx
    · exact Or.inr (Or.inr ⟨(x, t), ⟨hx, h, ht.2⟩, rfl⟩)
  have hpre' : ∀ S : Set ℝ, S ⊆ Icc (-1 : ℝ) 1 → IsPreconnected S →
      IsPreconnected (ρ '' (J ×ˢ S)) := fun S hS hSconn =>
    (hJconn.isPreconnected.prod hSconn).image _
      (hρ.isPiecewiseAffineOn.continuousOn.mono (prod_mono Subset.rfl hS))
  have hdisjJ : ∀ S : Set ℝ, S ⊆ Icc (-1 : ℝ) 1 → (0 : ℝ) ∉ S →
      Disjoint (ρ '' (J ×ˢ S)) J := by
    intro S hS h0
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨x, t⟩, hmem, rfl⟩ hJmem
    have hx : x ∈ J := hmem.1
    have ht : t ∈ S := hmem.2
    have hpair : ((ρ (x, t), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) = (x, t) :=
      hρ.bijOn.injOn ⟨hJmem, by norm_num⟩ ⟨hx, hS ht⟩ (hρ0 _ hJmem)
    have hzero : (0 : ℝ) = t := congrArg Prod.snd hpair
    apply h0
    rw [hzero]
    exact ht
  have hIoc : Ioc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hIco : Ico (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 1 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hupdich := subset_interior_or_disjoint_of_isPreconnected
    (hpre' _ hIoc (convex_Ioc (0 : ℝ) 1).isPreconnected) hQclosed
    (hdisjJ _ hIoc (by simp))
  have hlodich := subset_interior_or_disjoint_of_isPreconnected
    (hpre' _ hIco (convex_Ico (-1 : ℝ) 0).isPreconnected) hQclosed
    (hdisjJ _ hIco (by simp))
  obtain ⟨x₀, hx₀⟩ := hJconn.nonempty
  obtain ⟨ρ', hρ', hρ'0, hup, hlo⟩ :
      ∃ ρ' : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2),
        IsPLHomeomorphOn ρ' (J ×ˢ Icc (-1 : ℝ) 1) W ∧ (∀ x ∈ J, ρ' (x, 0) = x) ∧
          ρ' '' (J ×ˢ Ioc (0 : ℝ) 1) ⊆ interior Q ∧
            Disjoint (ρ' '' (J ×ˢ Ico (-1 : ℝ) 0)) Q := by
    rcases hupdich with hupin | hupout
    · rcases hlodich with hloin | hloout
      · refine absurd (mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset (hWnhd x₀ hx₀) fun y hy => ?_)) (hJQ x₀ hx₀).2
        rcases hclass y hy with h | h | h
        · exact interior_subset (hloin h)
        · exact (hJQ y h).1
        · exact interior_subset (hupin h)
      · exact ⟨ρ, hρ, hρ0, hupin, hloout⟩
    · rcases hlodich with hloin | hloout
      · refine ⟨ρ ∘ Prod.map (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          fun t : ℝ => -t,
          (hJ.isPolyhedron.isPLHomeomorphOn_id.prodMap isPLHomeomorphOn_neg_Icc_symm).trans hρ,
          fun x hx => ?_, ?_, ?_⟩
        · change ρ (x, -(0 : ℝ)) = x
          rw [neg_zero]
          exact hρ0 x hx
        · rintro _ ⟨⟨x, t⟩, hmem, rfl⟩
          have hx : x ∈ J := hmem.1
          have ht : t ∈ Ioc (0 : ℝ) 1 := hmem.2
          exact hloin ⟨(x, -t), ⟨hx, by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
        · refine Set.disjoint_left.mpr ?_
          rintro _ ⟨⟨x, t⟩, hmem, rfl⟩ hQmem
          have hx : x ∈ J := hmem.1
          have ht : t ∈ Ico (-1 : ℝ) 0 := hmem.2
          exact Set.disjoint_left.mp hupout
            ⟨(x, -t), ⟨hx, by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩ hQmem
      · obtain ⟨y, hyW, hyQ⟩ := mem_closure_iff_nhds.mp
          (by rw [hQ.closure_interior]; exact (hJQ x₀ hx₀).1) W (hWnhd x₀ hx₀)
        rcases hclass y hyW with h | h | h
        · exact absurd (interior_subset hyQ) (Set.disjoint_left.mp hloout h)
        · exact absurd hyQ (hJQ y h).2
        · exact absurd (interior_subset hyQ) (Set.disjoint_left.mp hupout h)
  obtain ⟨hCQ, hCout⟩ :=
    twoSidedCollar_halves_of_upper_inside hQclosed hJdef.symm hρ' hρ'0 hup hlo
  exact ⟨W, ρ', hWpoly, hWU, hWnhd, hρ', hρ'0, hCQ, hCout⟩

private theorem interior_union_eq_of_isClosed_of_disjoint {X : Type*} [TopologicalSpace X]
    {Q E : Set X} (hQ : IsClosed Q) (hE : IsClosed E) (hQE : Disjoint Q E) :
    interior (Q ∪ E) = interior Q ∪ interior E := by
  apply Subset.antisymm
  · intro x hx
    rcases interior_subset hx with hxQ | hxE
    · have hxE : x ∉ E := Set.disjoint_left.mp hQE hxQ
      have hsub : interior (Q ∪ E) ∩ Eᶜ ⊆ Q := by
        rintro y ⟨hy, hyE⟩
        rcases interior_subset hy with hyQ | hyE'
        · exact hyQ
        · exact absurd hyE' hyE
      exact Or.inl (interior_maximal hsub (isOpen_interior.inter hE.isOpen_compl) ⟨hx, hxE⟩)
    · have hxQ : x ∉ Q := fun hxQ => Set.disjoint_left.mp hQE hxQ hxE
      have hsub : interior (Q ∪ E) ∩ Qᶜ ⊆ E := by
        rintro y ⟨hy, hyQ⟩
        rcases interior_subset hy with hyQ' | hyE
        · exact absurd hyQ' hyQ
        · exact hyE
      exact Or.inr (interior_maximal hsub (isOpen_interior.inter hQ.isOpen_compl) ⟨hx, hxQ⟩)
  · exact union_subset (interior_mono subset_union_left) (interior_mono subset_union_right)

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

open Classical in
theorem exists_isTwoSidedBranchCollar_of_branchPreimage_eq_union [T2Space M]
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    (hc : ¬hD.singularSet.IsBoundaryBranch c) {J T Q E : Set (EuclideanSpace ℝ (Fin 2))}
    (hpre : hD.branchPreimage c = J ∪ T) (hQ : IsPLBall 2 Q) (hfrontQ : frontier Q = J)
    (hE : IsPLBall 2 E) (hfrontE : frontier E = T) (hdisjoint : Disjoint Q E) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)),
      hD.IsTwoSidedBranchCollar c (J ∪ T) (Q ∪ E) C ρ ∧
        Disjoint (ρ '' (J ×ˢ Icc (-1 : ℝ) 1)) E ∧ Disjoint (ρ '' (T ×ˢ Icc (-1 : ℝ) 1)) Q := by
  classical
  subst hfrontQ hfrontE
  have hQclosed : IsClosed Q := hQ.isPolyhedron.isCompact.isClosed
  have hEclosed : IsClosed E := hE.isPolyhedron.isCompact.isClosed
  have hJQ : frontier Q ⊆ Q := hQclosed.frontier_subset
  have hTE : frontier E ⊆ E := hEclosed.frontier_subset
  have hJT : Disjoint (frontier Q) (frontier E) := hdisjoint.mono hJQ hTE
  have hJpoly : IsPolyhedron (frontier Q) := hQ.isPLSphere_frontier.isPolyhedron
  have hTpoly : IsPolyhedron (frontier E) := hE.isPLSphere_frontier.isPolyhedron
  have hint : frontier Q ∪ frontier E ⊆ interior D.domain := by
    rw [← hpre]
    exact hD.branchPreimage_subset_interior_of_not_boundaryBranch hc
  have _ : Finite hD.singularSet.Branch := hD.singularSet.finite_branch
  have hrest : doublePointPreimage D D.domain \ (frontier Q ∪ frontier E) =
      ⋃ b ∈ {b : hD.singularSet.Branch | b ≠ c}, hD.branchPreimage b := by
    apply Subset.antisymm
    · intro x hx
      have hxu : x ∈ ⋃ b, hD.branchPreimage b := by
        rw [hD.iUnion_branchPreimage]
        exact hx.1
      obtain ⟨b, hb⟩ := mem_iUnion.mp hxu
      refine mem_biUnion ?_ hb
      intro hbc
      exact hx.2 (hpre.subset (hbc ▸ hb))
    · intro x hx
      obtain ⟨b, hbc, hb⟩ := mem_iUnion₂.mp hx
      refine ⟨hD.branchPreimage_subset_doublePointPreimage b hb, fun hxJT => ?_⟩
      exact Set.disjoint_left.mp (hD.pairwise_disjoint_branchPreimage hbc) hb
        (hpre.symm.subset hxJT)
  have hrestclosed :
      IsClosed (doublePointPreimage D D.domain \ (frontier Q ∪ frontier E)) := by
    rw [hrest]
    exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun b _ =>
      (hD.branchPreimage_isCompact b).isClosed
  have hJTdpp : frontier Q ∪ frontier E ⊆ doublePointPreimage D D.domain := by
    rw [← hpre]
    exact hD.branchPreimage_subset_doublePointPreimage c
  have hrestJ : doublePointPreimage D D.domain \ frontier Q =
      frontier E ∪ (doublePointPreimage D D.domain \ (frontier Q ∪ frontier E)) := by
    ext x
    constructor
    · rintro ⟨hx, hxJ⟩
      by_cases hxT : x ∈ frontier E
      · exact Or.inl hxT
      · exact Or.inr ⟨hx, fun h => h.elim hxJ hxT⟩
    · rintro (hxT | ⟨hx, hxJT⟩)
      · exact ⟨hJTdpp (Or.inr hxT), fun hxJ => Set.disjoint_left.mp hJT hxJ hxT⟩
      · exact ⟨hx, fun hxJ => hxJT (Or.inl hxJ)⟩
  have hrestT : doublePointPreimage D D.domain \ frontier E =
      frontier Q ∪ (doublePointPreimage D D.domain \ (frontier Q ∪ frontier E)) := by
    ext x
    constructor
    · rintro ⟨hx, hxT⟩
      by_cases hxJ : x ∈ frontier Q
      · exact Or.inl hxJ
      · exact Or.inr ⟨hx, fun h => h.elim hxJ hxT⟩
    · rintro (hxJ | ⟨hx, hxJT⟩)
      · exact ⟨hJTdpp (Or.inl hxJ), fun hxT => Set.disjoint_left.mp hJT hxJ hxT⟩
      · exact ⟨hx, fun hxT => hxJT (Or.inr hxT)⟩
  have hrestJclosed : IsClosed (doublePointPreimage D D.domain \ frontier Q) := by
    rw [hrestJ]
    exact hTpoly.isCompact.isClosed.union hrestclosed
  have hrestTclosed : IsClosed (doublePointPreimage D D.domain \ frontier E) := by
    rw [hrestT]
    exact hJpoly.isCompact.isClosed.union hrestclosed
  obtain ⟨U₁, U₂, hU₁, hU₂, hJU₁, hTU₂, hU₁₂⟩ :=
    SeparatedNhds.of_isCompact_isCompact hJpoly.isCompact hTpoly.isCompact hJT
  obtain ⟨WJ, ρJ, hWJpoly, hWJsub, hWJnhd, hρJ, hρJ0, hWJQ, hWJout⟩ :=
    exists_twoSidedCollar_of_frontier_eq
      (G := U₁ ∩ (doublePointPreimage D D.domain \ frontier Q)ᶜ ∩ Eᶜ)
      D.isPLBall_domain hQ (fun x hx => hint (Or.inl hx))
      ((hU₁.inter hrestJclosed.isOpen_compl).inter hEclosed.isOpen_compl)
      (fun x hx =>
        ⟨⟨hJU₁ hx, fun h => h.2 hx⟩, fun hxE => Set.disjoint_left.mp hdisjoint (hJQ hx) hxE⟩)
  obtain ⟨WT, ρT, hWTpoly, hWTsub, hWTnhd, hρT, hρT0, hWTE, hWTout⟩ :=
    exists_twoSidedCollar_of_frontier_eq
      (G := U₂ ∩ (doublePointPreimage D D.domain \ frontier E)ᶜ ∩ Qᶜ)
      D.isPLBall_domain hE (fun x hx => hint (Or.inr hx))
      ((hU₂.inter hrestTclosed.isOpen_compl).inter hQclosed.isOpen_compl)
      (fun x hx =>
        ⟨⟨hTU₂ hx, fun h => h.2 hx⟩, fun hxQ => Set.disjoint_left.mp hdisjoint hxQ (hTE hx)⟩)
  have hWJWT : Disjoint WJ WT :=
    hU₁₂.mono (fun x hx => (hWJsub hx).1.1.1) fun x hx => (hWTsub hx).1.1.1
  have hWJE : Disjoint WJ E := Set.disjoint_left.mpr fun x hx => (hWJsub hx).1.2
  have hWTQ : Disjoint WT Q := Set.disjoint_left.mpr fun x hx => (hWTsub hx).1.2
  have hPQ : frontier Q ×ˢ Icc (-1 : ℝ) 1 ∩ frontier E ×ˢ Icc (-1 : ℝ) 1 = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun p hp =>
      Set.disjoint_left.mp hJT hp.1.1 hp.2.1
  obtain ⟨ρ, hρ, hρJeq, hρTeq⟩ :
      ∃ ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2),
        IsPLHomeomorphOn ρ ((frontier Q ∪ frontier E) ×ˢ Icc (-1 : ℝ) 1) (WJ ∪ WT) ∧
          EqOn ρ ρJ (frontier Q ×ˢ Icc (-1 : ℝ) 1) ∧
            EqOn ρ ρT (frontier E ×ˢ Icc (-1 : ℝ) 1) := by
    have hpw := hρJ.piecewise hρT (hJpoly.prod isHPolytope_Icc.isPolyhedron)
      (hTpoly.prod isHPolytope_Icc.isPolyhedron) (by rw [hPQ]; exact eqOn_empty _ _)
      (by rw [hPQ, image_empty]; exact (Set.disjoint_iff_inter_eq_empty.mp hWJWT).symm)
    rw [← union_prod] at hpw
    exact ⟨_, hpw, fun p hp => ite_eq_left hp,
      fun p hp => ite_eq_right fun h => Set.disjoint_left.mp hJT h.1 hp.1⟩
  have himage : ∀ S : Set ℝ, S ⊆ Icc (-1 : ℝ) 1 →
      ρ '' ((frontier Q ∪ frontier E) ×ˢ S) =
        ρJ '' (frontier Q ×ˢ S) ∪ ρT '' (frontier E ×ˢ S) := by
    intro S hS
    rw [union_prod, image_union, (hρJeq.mono (prod_mono Subset.rfl hS)).image_eq,
      (hρTeq.mono (prod_mono Subset.rfl hS)).image_eq]
  have hρ0 : ∀ x ∈ frontier Q ∪ frontier E, ρ (x, 0) = x := by
    rintro x (hx | hx)
    · rw [hρJeq ⟨hx, by norm_num, by norm_num⟩]
      exact hρJ0 x hx
    · rw [hρTeq ⟨hx, by norm_num, by norm_num⟩]
      exact hρT0 x hx
  have hJW : frontier Q ⊆ WJ := by
    intro x hx
    have hmem := hρJ.bijOn.mapsTo
      (⟨hx, by norm_num⟩ : ((x, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈
        frontier Q ×ˢ Icc (-1 : ℝ) 1)
    rwa [hρJ0 x hx] at hmem
  have hTW : frontier E ⊆ WT := by
    intro x hx
    have hmem := hρT.bijOn.mapsTo
      (⟨hx, by norm_num⟩ : ((x, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈
        frontier E ×ˢ Icc (-1 : ℝ) 1)
    rwa [hρT0 x hx] at hmem
  have hdpp : doublePointPreimage D D.domain ∩ (WJ ∪ WT) = frontier Q ∪ frontier E := by
    apply Subset.antisymm
    · rintro x ⟨hxd, hxJ | hxT⟩
      · by_contra hxJT
        exact (hWJsub hxJ).1.1.2 ⟨hxd, fun h => hxJT (Or.inl h)⟩
      · by_contra hxJT
        exact (hWTsub hxT).1.1.2 ⟨hxd, fun h => hxJT (Or.inr h)⟩
    · intro x hx
      refine ⟨hJTdpp hx, ?_⟩
      rcases hx with hx | hx
      · exact Or.inl (hJW hx)
      · exact Or.inr (hTW hx)
  have hIcc01 : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hIcc10 : Icc (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc le_rfl (by norm_num)
  have hCQ : (WJ ∪ WT) ∩ (Q ∪ E) = ρ '' ((frontier Q ∪ frontier E) ×ˢ Icc (0 : ℝ) 1) := by
    rw [himage _ hIcc01, ← hWJQ, ← hWTE]
    ext x
    constructor
    · rintro ⟨hxJ | hxT, hxQ | hxE⟩
      · exact Or.inl ⟨hxJ, hxQ⟩
      · exact absurd hxE (Set.disjoint_left.mp hWJE hxJ)
      · exact absurd hxQ (Set.disjoint_left.mp hWTQ hxT)
      · exact Or.inr ⟨hxT, hxE⟩
    · rintro (⟨hxJ, hxQ⟩ | ⟨hxT, hxE⟩)
      · exact ⟨Or.inl hxJ, Or.inl hxQ⟩
      · exact ⟨Or.inr hxT, Or.inr hxE⟩
  have hintQE : interior (Q ∪ E) = interior Q ∪ interior E :=
    interior_union_eq_of_isClosed_of_disjoint hQclosed hEclosed hdisjoint
  have hCout : (WJ ∪ WT) \ interior (Q ∪ E) =
      ρ '' ((frontier Q ∪ frontier E) ×ˢ Icc (-1 : ℝ) 0) := by
    rw [himage _ hIcc10, ← hWJout, ← hWTout, hintQE]
    ext x
    constructor
    · rintro ⟨hxJ | hxT, hxint⟩
      · exact Or.inl ⟨hxJ, fun h => hxint (Or.inl h)⟩
      · exact Or.inr ⟨hxT, fun h => hxint (Or.inr h)⟩
    · rintro (⟨hxJ, hxQ⟩ | ⟨hxT, hxE⟩)
      · refine ⟨Or.inl hxJ, ?_⟩
        rintro (h | h)
        · exact hxQ h
        · exact Set.disjoint_left.mp hWJE hxJ (interior_subset h)
      · refine ⟨Or.inr hxT, ?_⟩
        rintro (h | h)
        · exact Set.disjoint_left.mp hWTQ hxT (interior_subset h)
        · exact hxE h
  have hCint : WJ ∪ WT ⊆ interior D.domain :=
    union_subset (fun x hx => (hWJsub hx).2) fun x hx => (hWTsub hx).2
  have hρJimg : ρ '' (frontier Q ×ˢ Icc (-1 : ℝ) 1) = WJ := by
    rw [hρJeq.image_eq, hρJ.image_eq]
  have hρTimg : ρ '' (frontier E ×ˢ Icc (-1 : ℝ) 1) = WT := by
    rw [hρTeq.image_eq, hρT.image_eq]
  refine ⟨WJ ∪ WT, ρ, ⟨hpre, hWJpoly.union hWTpoly, hCint,
    union_subset_union hJW hTW, ?_, hρ, hρ0, hdpp, hCQ, hCout, ?_, ?_, ?_⟩,
    hρJimg ▸ hWJE, hρTimg ▸ hWTQ⟩
  · rintro x (hx | hx)
    · exact Filter.mem_of_superset (hWJnhd x hx) subset_union_left
    · exact Filter.mem_of_superset (hWTnhd x hx) subset_union_right
  · rw [hCQ]
    exact hρ.restrict
      ((hJpoly.union hTpoly).prod (isHPolytope_Icc (a := (0 : ℝ)) (b := 1)).isPolyhedron)
      (prod_mono Subset.rfl hIcc01)
  · rw [hCout]
    exact hρ.restrict
      ((hJpoly.union hTpoly).prod (isHPolytope_Icc (a := (-1 : ℝ)) (b := 0)).isPolyhedron)
      (prod_mono Subset.rfl hIcc10)
  · apply Subset.antisymm
    · rintro y ⟨⟨z, hz, rfl⟩, hydouble⟩
      exact ⟨z, hdpp.subset ⟨⟨interior_subset (hCint hz.1), hydouble⟩, hz.1⟩, rfl⟩
    · rintro y ⟨z, hz, rfl⟩
      refine ⟨⟨z, ⟨?_, ?_⟩, rfl⟩, (hJTdpp hz).2⟩
      · rcases hz with hz | hz
        · exact Or.inl (hJW hz)
        · exact Or.inr (hTW hz)
      · rcases hz with hz | hz
        · exact Or.inl (hJQ hz)
        · exact Or.inr (hTE hz)

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/AdaptedCapCollar.lean ======
