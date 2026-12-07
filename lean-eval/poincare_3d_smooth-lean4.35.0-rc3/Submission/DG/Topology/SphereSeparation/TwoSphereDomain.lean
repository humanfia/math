-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Connected/DomainEquality.lean, DifferentialGeometry/Topology/VanKampen/TwoBoundaryCollars.lean, DifferentialGeometry/Topology/VanKampen/SphereBoundaryInjection.lean, DifferentialGeometry/Topology/SphereSeparation/CollarSide.lean, DifferentialGeometry/Topology/SphereSeparation/OuterBoundary.lean, DifferentialGeometry/Topology/SphereSeparation/TwoSphereDomain.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Connected.Basic
import Submission.DG.Topology.VanKampen.BoundaryCollarOrientation
import Submission.DG.Topology.VanKampen.BoundaryCollarRestriction
import Submission.DG.Topology.Compactness.FiniteSeparation
import Mathlib.Topology.Piecewise
import Submission.DG.Topology.VanKampen.BoundaryCollarInjection
import Submission.DG.Topology.VanKampen.SmoothTwoSidedCollarBridge
import Submission.DG.Topology.Manifold.SmoothBicollar
import Submission.DG.Topology.SphereSeparation.LocalSides
import Submission.DG.Topology.VanKampen.TwoSidedCollarSeparation
import Mathlib.Topology.Connected.Clopen
import Submission.DG.Topology.SphereSeparation.BallSideRelations
import Submission.DG.Topology.SphereSeparation.SchoenfliesSides
import Submission.DG.Geometry.Boundary.NestedBallInterior

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Connected/DomainEquality.lean ======
section


open Set

namespace DifferentialGeometry.Topology

theorem eq_of_regularClosed_subset_of_frontier_disjoint
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : closure (interior A) = A) (hB : closure (interior B) = B)
    (hconn : IsPreconnected (interior B)) (hne : A.Nonempty)
    (hsub : A ⊆ B) (hd : Disjoint (frontier A) (interior B)) : A = B := by
  have hi : (interior A).Nonempty := by
    by_contra h
    have hempty := Set.not_nonempty_iff_eq_empty.mp h
    rw [hempty, closure_empty] at hA
    exact hne.ne_empty hA.symm
  have hinc : interior A ⊆ interior B := interior_mono hsub
  have hreverse : interior B ⊆ interior A := by
    apply hconn.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨x, hx⟩ := hi
      exact ⟨x, hinc hx, hx⟩
    · rintro x ⟨hx, hxB⟩
      rw [hA] at hx
      apply (mem_interior_iff_notMem_frontier hx).mpr
      exact fun hf ↦ hd.le_bot ⟨hf, hxB⟩
  rw [← hA, ← hB, Set.Subset.antisymm hinc hreverse]

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/DomainEquality.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/TwoBoundaryCollars.lean ======
section


noncomputable section

open Set

namespace DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar

theorem exists_outward_collar_of_two_components
    {B C X : Type*} [TopologicalSpace B] [CompactSpace B] [ConnectedSpace B]
    [TopologicalSpace C] [CompactSpace C] [ConnectedSpace C]
    [TopologicalSpace X] [T2Space X]
    {e : B → X} {f : C → X} (c : TwoSidedCollar e) (d : TwoSidedCollar f)
    {K : Set X} (hregular : closure (interior K) = K)
    (hfront : frontier K = Set.range e ∪ Set.range f)
    (hd : Disjoint (Set.range e) (Set.range f)) :
    ∃ h : TwoSidedCollar (Sum.elim e f),
      ∀ p : (B ⊕ C) × ℝ, h.toFun p ∈ K ↔ p.2 ≤ 0 := by
  obtain ⟨U, V, hU, hV, heU, hfV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact
      (isCompact_range c.continuous_e) (isCompact_range d.continuous_e) hd
  obtain ⟨c', hc'U, _⟩ := c.exists_subcollar_subset_open hU heU
  obtain ⟨d', hd'V, _⟩ := d.exists_subcollar_subset_open hV hfV
  have hc'front := c'.frontier_zero_of_disjoint_rest hfront (hUV.mono hc'U hfV)
  have hd'front := d'.frontier_zero_of_disjoint_rest
    (hfront.trans (union_comm _ _)) (hUV.symm.mono hd'V heU)
  obtain ⟨c'', hc'', hcside⟩ := c'.exists_outward_collar_of_frontier_zero hregular hc'front
  obtain ⟨d'', hd'', hdside⟩ := d'.exists_outward_collar_of_frontier_zero hregular hd'front
  let hdisj := hUV.mono (hc''.trans hc'U) (hd''.trans hd'V)
  refine ⟨c''.sum d'' hdisj, ?_⟩
  rintro ⟨b | b, t⟩
  · exact hcside (b, t)
  · exact hdside (b, t)

end DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/TwoBoundaryCollars.lean ======

-- ====== begin DifferentialGeometry/Topology/VanKampen/SphereBoundaryInjection.lean ======
section


noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

private def sumSelfHomeomorphBoolProd (S : Type*) [TopologicalSpace S] :
    (S ⊕ S) ≃ₜ Bool × S where
  toEquiv := (Equiv.boolProdEquivSum S).symm
  continuous_toFun :=
    (continuous_const.prodMk continuous_id).sumElim (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    change Continuous (fun p : Bool × S ↦ if p.1 = true then Sum.inr p.2 else Sum.inl p.2)
    have hcl : IsClopen {p : Bool × S | p.1 = true} :=
      (isClopen_discrete ({true} : Set Bool)).preimage continuous_fst
    exact Continuous.if (by simp only [hcl.frontier_eq, mem_empty_iff_false, false_implies, implies_true])
      (continuous_inr.comp continuous_snd) (continuous_inl.comp continuous_snd)

theorem subsingleton_pathHomotopicQuotient_sum_sphereTwo (x y : SphereTwo ⊕ SphereTwo) :
    Subsingleton (Path.Homotopic.Quotient x y) :=
  subsingleton_pathHomotopicQuotient_of_homotopyEquiv
    (sumSelfHomeomorphBoolProd SphereTwo).toHomotopyEquiv
    (subsingleton_pathHomotopicQuotient_prod
      subsingleton_pathHomotopicQuotient_of_totallyDisconnected (fun _ _ ↦ inferInstance)) x y

theorem exists_outward_collar_of_two_spherical_boundaries
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Set M} (hregular : closure (interior K) = K)
    (e₀ e₁ : SphereTwo → M)
    (he₀ : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₀)
    (he₁ : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₁)
    (hfront : frontier K = range e₀ ∪ range e₁)
    (hd : Disjoint (range e₀) (range e₁)) :
    ∃ c : ThreeManifold.TwoSidedCollar (Sum.elim e₀ e₁),
      ∀ p : (SphereTwo ⊕ SphereTwo) × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0 := by
  obtain ⟨c₀⟩ := exists_smoothTwoSidedCollar_of_smoothSphereEmbedding e₀ he₀
  obtain ⟨c₁⟩ := exists_smoothTwoSidedCollar_of_smoothSphereEmbedding e₁ he₁
  exact c₀.toTwoSidedCollar.exists_outward_collar_of_two_components c₁.toTwoSidedCollar
    hregular hfront hd

theorem injective_fundamentalGroup_map_of_two_spherical_boundaries
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Set M} [PathConnectedSpace K] (hregular : closure (interior K) = K)
    (e₀ e₁ : SphereTwo → M)
    (he₀ : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₀)
    (he₁ : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₁)
    (hfront : frontier K = range e₀ ∪ range e₁)
    (hd : Disjoint (range e₀) (range e₁)) (x₀ : K) :
    Function.Injective (FundamentalGroup.map (VanKampen.subsetToAmbient K) x₀) := by
  obtain ⟨c, hside⟩ := exists_outward_collar_of_two_spherical_boundaries
    hregular e₀ e₁ he₀ he₁ hfront hd
  apply c.injective_fundamentalGroup_map_domain (hregular ▸ isClosed_closure) ?_
    hside subsingleton_pathHomotopicQuotient_sum_sphereTwo x₀
  rw [hfront]
  rintro x (⟨s, rfl⟩ | ⟨s, rfl⟩)
  · exact ⟨Sum.inl s, rfl⟩
  · exact ⟨Sum.inr s, rfl⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/VanKampen/SphereBoundaryInjection.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/CollarSide.lean ======
section


noncomputable section
open Set Topology

namespace DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar

variable {B X : Type*} [TopologicalSpace B] [ConnectedSpace B] [TopologicalSpace X]
  {e : B → X}

theorem range_subset_domain_union_compactSide
    (c : TwoSidedCollar e) (d : DifferentialGeometry.Topology.SphereSeparation.SphereSides (Set.range e))
    {K : Set X} (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (hinterior : interior K ⊆ d.endSide) : c.range ⊆ K ∪ d.compactSide := by
  let N := c.toFun '' ((univ : Set B) ×ˢ Iio (0 : ℝ))
  let P := c.toFun '' ((univ : Set B) ×ˢ Ioi (0 : ℝ))
  have hN : IsConnected N :=
    (isConnected_univ.prod isConnected_Iio).image _ c.isOpenEmbedding_toFun.continuous.continuousOn
  have hP : IsConnected P :=
    (isConnected_univ.prod isConnected_Ioi).image _ c.isOpenEmbedding_toFun.continuous.continuousOn
  have hNopen : IsOpen N := c.isOpenEmbedding_toFun.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  have hNK : N ⊆ K := by
    rintro x ⟨p, hp, rfl⟩
    exact (hside p).mpr hp.2.le
  have hNE : N ⊆ d.endSide := by
    apply Set.Subset.trans _ hinterior
    simpa only [hNopen.interior_eq] using interior_mono hNK
  have havoid (p : B × ℝ) (hp : p.2 ≠ 0) : c.toFun p ∉ Set.range e := by
    rintro ⟨b, hb⟩
    have heq := c.isOpenEmbedding_toFun.injective (hb.symm.trans (c.zero_eq b).symm)
    exact hp (congrArg Prod.snd heq)
  have hNS : N ⊆ (Set.range e)ᶜ := by
    rintro x ⟨p, hp, rfl⟩
    exact havoid p hp.2.ne
  have hPS : P ⊆ (Set.range e)ᶜ := by
    rintro x ⟨p, hp, rfl⟩
    exact havoid p hp.2.ne'
  have hSrange : Set.range e ⊆ c.range := by
    rintro x ⟨b, rfl⟩
    exact ⟨(b, 0), c.zero_eq b⟩
  have hcover : c.range ⊆ (N ∪ Set.range e) ∪ P := by
    rintro x ⟨⟨b, t⟩, rfl⟩
    rcases lt_trichotomy t 0 with ht | ht | ht
    · exact Or.inl (Or.inl ⟨(b, t), ⟨mem_univ _, ht⟩, rfl⟩)
    · subst t
      exact Or.inl (Or.inr ⟨b, (c.zero_eq b).symm⟩)
    · exact Or.inr ⟨(b, t), ⟨mem_univ _, ht⟩, rfl⟩
  have hS : (Set.range e).Nonempty := Set.range_nonempty e
  have hPC : P ⊆ d.compactSide := by
    rcases d.neighborhood_halves_opposite hS hN hP hNS hPS c.isOpen_range hSrange hcover with h | h
    · obtain ⟨x, hx⟩ := hN.nonempty
      exact False.elim (d.disjoint.le_bot ⟨h.1.1 hx, hNE hx⟩)
    · exact h.1.2
  rintro x ⟨p, rfl⟩
  by_cases hp : p.2 ≤ 0
  · exact Or.inl ((hside p).mpr hp)
  · exact Or.inr (hPC ⟨p, ⟨mem_univ _, lt_of_not_ge hp⟩, rfl⟩)

end DifferentialGeometry.Topology.ThreeManifold.TwoSidedCollar
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/CollarSide.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/OuterBoundary.lean ======
section


noncomputable section
open Set Topology

namespace DifferentialGeometry.Topology.SphereSeparation

theorem interior_subset_compactSide_or_of_two_boundary_collars
    {B C X : Type*} [TopologicalSpace B] [ConnectedSpace B]
    [TopologicalSpace C] [ConnectedSpace C]
    [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    {e : B → X} {f : C → X}
    (c : ThreeManifold.TwoSidedCollar e) (d : ThreeManifold.TwoSidedCollar f)
    (s : SphereSides (range e)) (t : SphereSides (range f))
    {K : Set X} (hK : IsCompact K) (hconn : IsPreconnected (interior K))
    (hfront : frontier K = range e ∪ range f)
    (hc : ∀ p, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (hd : ∀ p, d.toFun p ∈ K ↔ p.2 ≤ 0) :
    interior K ⊆ s.compactSide ∨ interior K ⊆ t.compactSide := by
  have havoid : interior K ⊆ (range e ∪ range f)ᶜ := by
    rw [← hfront]
    intro x hx hf
    exact (disjoint_interior_frontier (s := K)).le_bot ⟨hx, hf⟩
  rcases s.subset_compactSide_or_subset_endSide hconn
      (fun _ hx he ↦ havoid hx (Or.inl he)) with hs | hs
  · exact Or.inl hs
  rcases t.subset_compactSide_or_subset_endSide hconn
      (fun _ hx hf ↦ havoid hx (Or.inr hf)) with ht | ht
  · exact Or.inr ht
  exfalso
  let A := (K ∪ closure s.compactSide) ∪ closure t.compactSide
  have hAc : IsCompact A :=
    (hK.union s.isCompact_closure_compactSide).union t.isCompact_closure_compactSide
  have heK : range e ⊆ K := by
    intro x hx
    exact hK.isClosed.frontier_subset (hfront ▸ Or.inl hx)
  have hfK : range f ⊆ K := by
    intro x hx
    exact hK.isClosed.frontier_subset (hfront ▸ Or.inr hx)
  have hAeq : A = (K ∪ s.compactSide) ∪ t.compactSide := by
    dsimp [A]
    rw [s.closure_compactSide, t.closure_compactSide]
    aesop
  have hcA : c.range ⊆ A := by
    rw [hAeq]
    exact (c.range_subset_domain_union_compactSide s hc hs).trans subset_union_left
  have hdA : d.range ⊆ A := by
    rw [hAeq]
    intro x hx
    rcases d.range_subset_domain_union_compactSide t hd ht hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
  have hAo : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rw [hAeq] at hx
    rcases hx with (hx | hx) | hx
    · by_cases hi : x ∈ interior K
      · exact Filter.mem_of_superset (isOpen_interior.mem_nhds hi)
          (interior_subset.trans (subset_union_left.trans subset_union_left))
      · have hf : x ∈ range e ∪ range f :=
          hfront ▸ (mem_frontier_iff_notMem_interior hx).mpr hi
        rcases hf with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · exact Filter.mem_of_superset
            (c.isOpen_range.mem_nhds ⟨(b, 0), c.zero_eq b⟩) hcA
        · exact Filter.mem_of_superset
            (d.isOpen_range.mem_nhds ⟨(b, 0), d.zero_eq b⟩) hdA
    · apply Filter.mem_of_superset (s.isOpen_compactSide.mem_nhds hx)
      rw [hAeq]
      exact subset_union_right.trans subset_union_left
    · apply Filter.mem_of_superset (t.isOpen_compactSide.mem_nhds hx)
      rw [hAeq]
      exact subset_union_right
  have hAuniv : A = univ := (show IsClopen A from ⟨hAc.isClosed, hAo⟩).eq_univ (by
    obtain ⟨x, hx⟩ := s.compactSide_nonempty
    exact ⟨x, Or.inl (Or.inr (subset_closure hx))⟩)
  apply s.not_isCompact_closure_endSide
  exact hAc.of_isClosed_subset isClosed_closure (hAuniv ▸ subset_univ _)

end DifferentialGeometry.Topology.SphereSeparation
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/OuterBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/TwoSphereDomain.lean ======
section


noncomputable section
open Set Metric Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem shell_of_outer_side
    {K S₀ S₁ : Set EuclideanThree} (hK : IsCompact K)
    (hregular : closure (interior K) = K) (hconn : IsPreconnected (interior K))
    (hfront : frontier K = S₀ ∪ S₁) (hd : Disjoint S₀ S₁)
    (hS₀ : S₀.Nonempty) (hS₁ : IsConnected S₁)
    (s : SphereSides S₀) (t : SphereSides S₁)
    (D₀ D₁ : Diffeomorph (𝓡 3) (𝓡 3) EuclideanThree EuclideanThree ∞)
    (hD₀ : s.compactSide = D₀ '' ball 0 1)
    (hD₀c : closure s.compactSide = D₀ '' closedBall 0 1)
    (hD₁ : t.compactSide = D₁ '' ball 0 1)
    (hD₁c : closure t.compactSide = D₁ '' closedBall 0 1)
    (houter : interior K ⊆ s.compactSide) :
    D₁ '' closedBall 0 1 ⊆ D₀ '' ball 0 1 ∧
      K = D₀ '' closedBall 0 1 \ D₁ '' ball 0 1 := by
  have hS₀K : S₀ ⊆ K := fun _ hx ↦ hK.isClosed.frontier_subset (hfront ▸ Or.inl hx)
  have hS₁K : S₁ ⊆ K := fun _ hx ↦ hK.isClosed.frontier_subset (hfront ▸ Or.inr hx)
  have hKB : K ⊆ closure s.compactSide := hregular ▸ closure_mono houter
  have hS₁B : S₁ ⊆ s.compactSide := by
    intro x hx
    have hxc := hKB (hS₁K hx)
    rw [s.closure_compactSide] at hxc
    exact hxc.resolve_right (fun hx₀ ↦ hd.le_bot ⟨hx₀, hx⟩)
  have hnest : closure t.compactSide ⊆ s.compactSide :=
    s.closure_compactSide_subset_of_sphere_subset t hd hS₁ hS₁B
  have hinner : interior K ⊆ t.endSide := by
    have havoid : interior K ⊆ S₁ᶜ := by
      intro x hx hf
      exact (disjoint_interior_frontier (s := K)).le_bot ⟨hx, hfront ▸ Or.inr hf⟩
    rcases t.subset_compactSide_or_subset_endSide hconn havoid with hi | hi
    · have hKB₁ : K ⊆ closure t.compactSide := hregular ▸ closure_mono hi
      obtain ⟨x, hx⟩ := hS₀
      exact False.elim (s.compactSide_disjoint_sphere.le_bot ⟨hnest (hKB₁ (hS₀K hx)), hx⟩)
    · exact hi
  have hKC : K ⊆ t.compactSideᶜ := by
    rw [← t.closure_endSide_eq_compl]
    exact hregular ▸ closure_mono hinner
  let A := closure s.compactSide \ t.compactSide
  have hKA : K ⊆ A := fun _ hx ↦ ⟨hKB hx, hKC hx⟩
  have hAeq : A = D₀ '' closedBall 0 1 \ D₁ '' ball 0 1 := by
    rw [show A = closure s.compactSide \ t.compactSide from rfl, hD₀c, hD₁]
  have hnestD : D₁ '' closedBall 0 1 ⊆ D₀ '' ball 0 1 := by
    rwa [hD₁c, hD₀] at hnest
  have hAc : IsPreconnected (interior A) := by
    rw [hAeq]
    exact DifferentialGeometry.Geometry.Boundary.isPreconnected_interior_nestedBallShell
      D₀.toPartialDiffeomorph D₁.toPartialDiffeomorph zero_lt_one
      (subset_univ _) (subset_univ _) hnestD (Classical.arbitrary SphereTwo)
  have hAr : closure (interior A) = A := by
    rw [hAeq]
    exact DifferentialGeometry.Geometry.Boundary.closure_interior_nestedBallShell
      D₀.toPartialDiffeomorph D₁.toPartialDiffeomorph zero_lt_one
      (subset_univ _) (subset_univ _) hnestD (Classical.arbitrary SphereTwo)
  have hiB : interior A ⊆ s.compactSide := by
    rw [← s.interior_closure_compactSide]
    exact interior_mono sdiff_subset
  have hiC : interior A ⊆ (closure t.compactSide)ᶜ := by
    rw [← interior_compl]
    exact interior_mono (fun _ hx ↦ hx.2)
  have hdisj : Disjoint (frontier K) (interior A) := by
    rw [hfront, Set.disjoint_left]
    rintro x (hx | hx) hi
    · exact s.compactSide_disjoint_sphere.le_bot ⟨hiB hi, hx⟩
    · apply hiC hi
      rw [t.closure_compactSide]
      exact Or.inr hx
  refine ⟨hnestD, ?_⟩
  rw [← hAeq]
  exact eq_of_regularClosed_subset_of_frontier_disjoint hregular hAr hAc
    (hS₀.mono hS₀K) hKA hdisj

theorem exists_nested_ball_shell_of_two_spherical_boundaries
    (hSch : smoothSchoenfliesThree) {K : Set EuclideanThree}
    (hK : IsCompact K) (hregular : closure (interior K) = K)
    (hconn : IsPreconnected (interior K)) (e₀ e₁ : SphereTwo → EuclideanThree)
    (he₀ : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₀)
    (he₁ : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e₁)
    (hfront : frontier K = range e₀ ∪ range e₁)
    (hd : Disjoint (range e₀) (range e₁)) :
    ∃ outer inner : Diffeomorph (𝓡 3) (𝓡 3) EuclideanThree EuclideanThree ∞,
      inner '' closedBall 0 1 ⊆ outer '' ball 0 1 ∧
      K = outer '' closedBall 0 1 \ inner '' ball 0 1 := by
  obtain ⟨D₀, s, _, hD₀, hD₀c⟩ := exists_ball_sphereSides_of_smoothSchoenflies hSch e₀ he₀
  obtain ⟨D₁, t, _, hD₁, hD₁c⟩ := exists_ball_sphereSides_of_smoothSchoenflies hSch e₁ he₁
  obtain ⟨c, hc⟩ := exists_outward_collar_of_two_spherical_boundaries
    hregular e₀ e₁ he₀ he₁ hfront hd
  have hside := interior_subset_compactSide_or_of_two_boundary_collars
    c.inl c.inr s t hK hconn hfront
    (fun p ↦ hc (Sum.inl p.1, p.2)) (fun p ↦ hc (Sum.inr p.1, p.2))
  rcases hside with hs | ht
  · exact ⟨D₀, D₁, shell_of_outer_side hK hregular hconn hfront hd
      (range_nonempty e₀) (isConnected_range he₁.contMDiff.continuous) s t D₀ D₁
      hD₀ hD₀c hD₁ hD₁c hs⟩
  · exact ⟨D₁, D₀, shell_of_outer_side hK hregular hconn (hfront.trans (union_comm _ _)) hd.symm
      (range_nonempty e₁) (isConnected_range he₀.contMDiff.continuous) t s D₁ D₀
      hD₁ hD₁c hD₀ hD₀c ht⟩

end DifferentialGeometry.Topology.SphereSeparation
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/TwoSphereDomain.lean ======
