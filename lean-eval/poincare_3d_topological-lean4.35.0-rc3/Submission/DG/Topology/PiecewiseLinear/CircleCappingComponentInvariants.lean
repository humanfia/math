-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PolyhedralAttachmentComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/DiskAttachmentComponentEuler.lean, DifferentialGeometry/Topology/PiecewiseLinear/ComponentCollaredTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/CircleCappingComponentInvariants.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.ComponentPartitionEquivalence
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphGluing
import Submission.DG.Topology.PiecewiseLinear.AnnulusCapping
import Submission.DG.Topology.PiecewiseLinear.BallReplacement
import Submission.DG.Topology.PiecewiseLinear.ComponentComplement
import Submission.DG.Topology.PiecewiseLinear.CollaredTraceUnion
import Submission.DG.Topology.PiecewiseLinear.CanonicalSurfaceSplit

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolyhedralAttachmentComponents.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsPLHomeomorphOn.exists_component_equiv_of_connected_attachment
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (Q : Geometry.SimplicialComplex ℝ F) {D : Set E} {f : E → F}
    (hD : IsPolyhedron D) (hDc : IsConnected D) (hmeet : IsConnected (K.space ∩ D))
    (hf : IsPLHomeomorphOn f (K.space ∪ D) Q.space) :
    ∃ (c₀ : ConnectedComponents K.space) (e : ConnectedComponents K.space ≃
        ConnectedComponents Q.space),
      K.space ∩ D ⊆ (connectedComponentComplex K c₀).space ∧
      ∀ c, IsPLHomeomorphOn f
        ((connectedComponentComplex K c).space ∪ if c = c₀ then D else ∅)
        (connectedComponentComplex Q (e c)).space := by
  classical
  let _ : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  let _ (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  obtain ⟨x, hx⟩ := hmeet.nonempty
  let c₀ := ConnectedComponents.mk (⟨x, hx.1⟩ : K.space)
  let B := fun c => (connectedComponentComplex K c).space
  have hBsub (c : ConnectedComponents K.space) : B c ⊆ K.space :=
    (subset_iUnion B c).trans (iUnion_connectedComponentComplex_space K).subset
  have hG : K.space ∩ D ⊆ B c₀ := by
    dsimp only [B, c₀]
    rw [connectedComponentComplex_mk, restrict_connectedComponentIn_space]
    exact hmeet.isPreconnected.subset_connectedComponentIn hx inter_subset_left
  have hBdis : Pairwise fun c d => Disjoint (B c) (B d) :=
    pairwise_disjoint_connectedComponentComplex_space K
  have hDdis (c : ConnectedComponents K.space) (hc : c ≠ c₀) : Disjoint D (B c) := by
    apply disjoint_left.mpr
    intro y hyD hyB
    exact disjoint_left.mp (hBdis (Ne.symm hc)) (hG ⟨hBsub c hyB, hyD⟩) hyB
  let P := fun c => B c ∪ if c = c₀ then D else ∅
  have hPsub (c : ConnectedComponents K.space) : P c ⊆ K.space ∪ D := by
    by_cases hc : c = c₀
    · simpa only [P, ite_eq_left hc] using union_subset_union (hBsub c) (Subset.rfl : D ⊆ D)
    · simpa only [P, ite_eq_right hc, union_empty] using (hBsub c).trans subset_union_left
  have hPpoly (c : ConnectedComponents K.space) : IsPolyhedron (P c) := by
    by_cases hc : c = c₀
    · simpa only [P, ite_eq_left hc] using (isPolyhedron_space (connectedComponentComplex K c)).union hD
    · simpa only [P, ite_eq_right hc, union_empty] using
        isPolyhedron_space (connectedComponentComplex K c)
  have hPc (c : ConnectedComponents K.space) : IsConnected (P c) := by
    by_cases hc : c = c₀
    · subst c
      simpa [P] using IsConnected.union ⟨x, hG hx, hx.2⟩
        (isConnected_connectedComponentComplex_space K c₀) hDc
    · simpa only [P, ite_eq_right hc, union_empty] using isConnected_connectedComponentComplex_space K c
  have hPdis : Pairwise fun c d => Disjoint (P c) (P d) := by
    intro c d hcd
    by_cases hc : c = c₀
    · subst c
      have hd : d ≠ c₀ := Ne.symm hcd
      simpa [P, hd] using (hBdis hcd).union_left (hDdis d hd)
    · by_cases hd : d = c₀
      · subst d
        simpa [P, hc] using (hBdis hcd).union_right (hDdis c hc).symm
      · simpa only [P, ite_eq_right hc, ite_eq_right hd, union_empty] using hBdis hcd
  have hPcover : (⋃ c, P c) = K.space ∪ D := by
    apply Subset.antisymm (iUnion_subset hPsub)
    rintro y (hyK | hyD)
    · obtain ⟨c, hc⟩ := mem_iUnion.mp ((iUnion_connectedComponentComplex_space K).symm.subset hyK)
      exact mem_iUnion.mpr ⟨c, Or.inl hc⟩
    · exact mem_iUnion.mpr ⟨c₀, Or.inr (by simpa using hyD)⟩
  have hfP (c : ConnectedComponents K.space) : IsPLHomeomorphOn f (P c) (f '' P c) :=
    hf.restrict (hPpoly c) (hPsub c)
  have hCc (c : ConnectedComponents K.space) : IsConnected (f '' P c) :=
    (hPc c).image f (hfP c).isPiecewiseAffineOn.continuousOn
  have hCcl (c : ConnectedComponents K.space) : IsClosed (f '' P c) :=
    ((hPpoly c).image_of_isPiecewiseAffineOn (hfP c).isPiecewiseAffineOn
      (hfP c).bijOn.injOn).isClosed
  have hCdis : Pairwise fun c d => Disjoint (f '' P c) (f '' P d) := by
    intro c d hcd
    apply disjoint_left.mpr
    rintro y ⟨z, hz, hzy⟩ ⟨w, hw, hwy⟩
    have hzw := hf.bijOn.injOn (hPsub c hz) (hPsub d hw) (hzy.trans hwy.symm)
    exact disjoint_left.mp (hPdis hcd) hz (hzw.symm ▸ hw)
  have hCcover : Q.space = ⋃ c, f '' P c := by
    rw [← hf.image_eq, ← hPcover, image_iUnion]
  obtain ⟨e, he⟩ := exists_equiv_connectedComponents_of_finite_partition Q
    (fun c => f '' P c) hCc hCcl hCdis hCcover
  refine ⟨c₀, e, hG, ?_⟩
  intro c
  rw [he c]
  exact hfP c

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolyhedralAttachmentComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DiskAttachmentComponentEuler.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsPLHomeomorphOn.exists_component_eulerChar_of_disk_attachment
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (Q : Geometry.SimplicialComplex ℝ F) [Finite Q.faces]
    {D : Set E} {r : (Fin 3 → ℝ) → E} {f : E → F}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : K.space ∩ D = r '' stdSimplexBoundary 2)
    (hf : IsPLHomeomorphOn f (K.space ∪ D) Q.space) :
    letI (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
      (connectedComponentComplex_faces_finite K c).to_subtype
    letI (c : ConnectedComponents Q.space) : Finite (connectedComponentComplex Q c).faces :=
      (connectedComponentComplex_faces_finite Q c).to_subtype
    ∃ (c₀ : ConnectedComponents K.space) (e : ConnectedComponents K.space ≃
        ConnectedComponents Q.space),
      K.space ∩ D ⊆ (connectedComponentComplex K c₀).space ∧
      (∀ c, IsPLHomeomorphOn f
        ((connectedComponentComplex K c).space ∪ if c = c₀ then D else ∅)
        (connectedComponentComplex Q (e c)).space) ∧
      eulerChar (connectedComponentComplex Q (e c₀)) =
        eulerChar (connectedComponentComplex K c₀) + 1 ∧
      ∀ c, c ≠ c₀ → eulerChar (connectedComponentComplex Q (e c)) =
        eulerChar (connectedComponentComplex K c) := by
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hG : IsPLSphere 1 (r '' stdSimplexBoundary 2) :=
    hr.isPLSphere_image_stdSimplexBoundary
  obtain ⟨c₀, e, hattach, hcomp⟩ :=
    hf.exists_component_equiv_of_connected_attachment K Q hD.isPolyhedron hD.isConnected
      (hmeet.symm ▸ hG.isConnected)
  let _ (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  let _ (c : ConnectedComponents Q.space) : Finite (connectedComponentComplex Q c).faces :=
    (connectedComponentComplex_faces_finite Q c).to_subtype
  refine ⟨c₀, e, hattach, hcomp, ?_, ?_⟩
  · let A := connectedComponentComplex K c₀
    have hAK : A.space ⊆ K.space :=
      (subset_iUnion (fun c => (connectedComponentComplex K c).space) c₀).trans
        (iUnion_connectedComponentComplex_space K).subset
    have hAD : A.space ∩ D = r '' stdSimplexBoundary 2 := Subset.antisymm
      (fun x hx => hmeet.subset ⟨hAK hx.1, hx.2⟩)
      (fun x hx => ⟨hattach (hmeet.symm.subset hx), (hmeet.symm.subset hx).2⟩)
    obtain ⟨B, hBfin, hBspace⟩ := hD.isPolyhedron.exists_simplicialComplex
    obtain ⟨R, hRfin, hRspace⟩ :=
      ((isPolyhedron_space A).union hD.isPolyhedron).exists_simplicialComplex
    let _ : Finite B.faces := hBfin.to_subtype
    let _ : Finite R.faces := hRfin.to_subtype
    have hχR := eulerChar_eq_add_of_space_union_of_isPLSphere_one R A B
      (by rw [hBspace]; exact hRspace) (by rw [hBspace, hAD]; exact hG)
    have hχB := eulerChar_of_isPLBall B (hBspace.symm ▸ hD)
    have hfR : IsPLHomeomorphOn f R.space (connectedComponentComplex Q (e c₀)).space := by
      rw [hRspace]
      simpa only [A, ↓reduceIte] using hcomp c₀
    have hχQ := eulerChar_eq_of_isPLHomeomorphOn R (connectedComponentComplex Q (e c₀)) hfR
    dsimp only [A] at hχR
    omega
  · intro c hc
    have hfC : IsPLHomeomorphOn f (connectedComponentComplex K c).space
        (connectedComponentComplex Q (e c)).space := by
      simpa only [ite_eq_right hc, union_empty] using hcomp c
    exact (eulerChar_eq_of_isPLHomeomorphOn (connectedComponentComplex K c)
      (connectedComponentComplex Q (e c)) hfC).symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DiskAttachmentComponentEuler.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ComponentCollaredTrace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem HasFiniteCollaredTrace.of_connected_component
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] {T : Set E3}
    (h : HasFiniteCollaredTrace K.space T) (c : ConnectedComponents K.space) :
    HasFiniteCollaredTrace (connectedComponentComplex K c).space T := by
  classical
  let _ : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  have hsub : (connectedComponentComplex K c).space ⊆ K.space :=
    (subset_iUnion (fun d => (connectedComponentComplex K d).space) c).trans
      (iUnion_connectedComponentComplex_space K).subset
  have hcover : (connectedComponentComplex K c).space ∪
      (K.space \ (connectedComponentComplex K c).space) = K.space := by
    refine Subset.antisymm (union_subset hsub sdiff_subset) ?_
    intro x hx
    by_cases hxc : x ∈ (connectedComponentComplex K c).space
    · exact Or.inl hxc
    · exact Or.inr ⟨hx, hxc⟩
  have hwhole : HasFiniteCollaredTrace ((connectedComponentComplex K c).space ∪
      (K.space \ (connectedComponentComplex K c).space)) T := hcover.symm ▸ h
  exact hwhole.of_disjoint_union_left (isPolyhedron_space (connectedComponentComplex K c))
    (isPolyhedron_sdiff_connectedComponentComplex K c).isClosed
    (disjoint_left.mpr fun _ hx hy => hy.2 hx)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ComponentCollaredTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CircleCappingComponentInvariants.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCircleCollar.of_connected_component
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {G : Set E}
    (h : HasPLCircleCollar K.space G) (c : ConnectedComponents K.space)
    (hG : G ⊆ (connectedComponentComplex K c).space) :
    HasPLCircleCollar (connectedComponentComplex K c).space G := by
  have hsub : (connectedComponentComplex K c).space ⊆ K.space :=
    (subset_iUnion (fun d => (connectedComponentComplex K d).space) c).trans
      (iUnion_connectedComponentComplex_space K).subset
  apply h.of_locally_eq (isPolyhedron_sdiff_connectedComponentComplex K c).isClosed.isOpen_compl
    (fun x hx hxR => hxR.2 (hG hx))
  ext x
  constructor
  · exact fun hx => ⟨hsub hx.1, hx.2⟩
  · rintro ⟨hxK, hxR⟩
    refine ⟨?_, hxR⟩
    by_contra hxc
    exact hxR ⟨hxK, hxc⟩

end General

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem mem_traceCircles_iff_subset {L P T G : Set E3}
    (hG : G ∈ traceCircles L T) (hPL : P ⊆ L) : G ∈ traceCircles P T ↔ G ⊆ P := by
  constructor
  · exact fun h => (traceCircles_subset h).trans inter_subset_left
  · intro hGP
    obtain ⟨x, hx, hEq, hSphere⟩ := hG
    have hxG : x ∈ G := hEq.symm ▸ mem_connectedComponentIn hx
    have hGT : G ⊆ T := by
      rw [hEq]
      exact (connectedComponentIn_subset _ _).trans inter_subset_right
    refine ⟨x, ⟨hGP hxG, hx.2⟩, ?_, hSphere⟩
    apply Subset.antisymm
    · exact hSphere.isConnected.isPreconnected.subset_connectedComponentIn hxG
        (fun y hy => ⟨hGP hy, hGT hy⟩)
    · rw [hEq]
      exact connectedComponentIn_mono x (fun y hy => ⟨hPL hy.1, hy.2⟩)

open Classical in
theorem IsCircleCapping.exists_component_capping
    (K Q : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite Q.faces] {T B : Set E3}
    (hcap : IsCircleCapping K.space Q.space T B) :
    letI (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
      (connectedComponentComplex_faces_finite K c).to_subtype
    letI (c : ConnectedComponents Q.space) : Finite (connectedComponentComplex Q c).faces :=
      (connectedComponentComplex_faces_finite Q c).to_subtype
    ∃ (c₀ : ConnectedComponents K.space) (e : ConnectedComponents K.space ≃
        ConnectedComponents Q.space),
      IsCircleCapping (connectedComponentComplex K c₀).space
        (connectedComponentComplex Q (e c₀)).space T (B ∩ (connectedComponentComplex K c₀).space) ∧
      (∀ c, c ≠ c₀ → ∃ f : E3 → E3, IsPLHomeomorphOn f
        (connectedComponentComplex K c).space (connectedComponentComplex Q (e c)).space ∧
          EqOn f id (B ∩ (connectedComponentComplex K c).space)) ∧
      eulerChar (connectedComponentComplex Q (e c₀)) =
        eulerChar (connectedComponentComplex K c₀) + 1 ∧
      ∀ c, c ≠ c₀ → eulerChar (connectedComponentComplex Q (e c)) =
        eulerChar (connectedComponentComplex K c) := by
  obtain ⟨D, r, f, hr, hDT, hmeet, hG, hcollar, hf, hfix⟩ := hcap
  obtain ⟨c₀, e, hattach, hcomp, hχ, hχrest⟩ :=
    IsPLHomeomorphOn.exists_component_eulerChar_of_disk_attachment K Q hr hmeet hf
  let _ (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  let _ (c : ConnectedComponents Q.space) : Finite (connectedComponentComplex Q c).faces :=
    (connectedComponentComplex_faces_finite Q c).to_subtype
  have hsub : (connectedComponentComplex K c₀).space ⊆ K.space :=
    (subset_iUnion (fun c => (connectedComponentComplex K c).space) c₀).trans
      (iUnion_connectedComponentComplex_space K).subset
  have hGsub := hmeet.symm.subset.trans hattach
  refine ⟨c₀, e, ?_, ?_, hχ, hχrest⟩
  · refine ⟨D, r, f, hr, hDT, ?_, (mem_traceCircles_iff_subset hG hsub).mpr hGsub,
      hcollar.of_connected_component K c₀ hGsub, ?_, ?_⟩
    · exact Subset.antisymm (fun x hx => hmeet.subset ⟨hsub hx.1, hx.2⟩)
        (fun x hx => ⟨hGsub hx, (hmeet.symm.subset hx).2⟩)
    · simpa only [↓reduceIte] using hcomp c₀
    · apply hfix.mono
      intro x hx
      exact ⟨hx.1.1, hx.2⟩
  · intro c hc
    refine ⟨f, by simpa only [ite_eq_right hc, union_empty] using hcomp c, ?_⟩
    apply hfix.mono
    intro x hx
    exact ⟨hx.1, fun hxG =>
      disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space K hc) hx.2 (hGsub hxG)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CircleCappingComponentInvariants.lean ======
