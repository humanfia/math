-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TowerGeometry/SectionTower.lean.
-- Adapted from o150/x0392 at 715ed45, TowerGeometry/SectionTower.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry.Approximate
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry.TerminalStage
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower.TerminalSections

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ)
open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry

/-- The initial stage is physical Euclidean space itself. -/
def euclideanStage {X : Type} [TopologicalSpace X] (f : C(X,R3)) : LiftedDisk f where
  ambient := TopCat.of R3
  hausdorff := inferInstanceAs (T2Space R3)
  projection := ContinuousMap.id R3
  localProjection := (Homeomorph.refl R3).isLocalHomeomorph
  disk := f
  projects _ := rfl

/-- An embedded physically piecewise-affine disk at a tower stage, with
the specified lifted boundary and its relative interior on the open side. -/
structure MarkedSection {p : AffineBasis (Fin 3) ℝ Plane} {f : C(triangle p,R3)}
    (L : LiftedDisk f) (O : Set R3) where
  disk : C(triangle p,L.ambient)
  injective : Injective disk
  rim : ∀ z : triangle p, z.val ∈ frontier (triangle p) → disk z = L.disk z
  proper : ∀ z : triangle p, z.val ∈ interior (triangle p) → L.projection (disk z) ∈ O
  affine : ∃ G : Finset (Plane →ᵃ[ℝ] R3), ∀ z : triangle p, ∃ A ∈ G, L.projection (disk z) = A z.val

/-- A finite tower starting at the actual tetrahedral midsection ends with
an embedded physically PL disk. All tower boundary markings project exactly
to the original homeomorphism. -/
theorem tower_for_midsection (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane)
    (h : R3 ≃ₜ R3) (germ : ∀ x ∈ sectionDisk b ∩ frontier (solid b), Germ h x) :
    ∃ f : C(triangle p,R3),
      (∀ z : triangle p, z.val ∈ frontier (triangle p) → f z = h (sectionMap b p z.val)) ∧
      ∃ L : LiftedDisk f, Relation.ReflTransGen (DiskTowerStep (fun _ _ => True)) (euclideanStage f) L ∧
        Nonempty (MarkedSection L (h '' interior (solid b))) := by
  classical
  obtain ⟨f,⟨n,⟨cover⟩⟩,⟨F,form⟩,proper,W,op,band,old,clean⟩ := proper_singular_section b p h germ
  obtain ⟨c,inside,outer⟩ := inner_triangle_in_rim_collar p op band
  let T := triangle p
  let ct : CompactSpace T := isCompact_iff_compactSpace.mp ((finite_range p).isCompact_convexHull ℝ)
  let cv : Convex ℝ T := convex_convexHull ℝ _
  let _ : ContractibleSpace T := cv.contractibleSpace ⟨p 0,subset_convexHull ℝ _ (mem_range_self 0)⟩
  let _ : LocallyPathConnectedSpace T := cv.locallyPathConnectedSpace
  obtain ⟨L,chain,sections⟩ := finite_tower_with_sections cover (euclideanStage f)
  let _ := L.hausdorff
  have aff (z : T) : ∃ A ∈ F, L.projection (L.disk z) = A z.val := (L.projects z).symm ▸ form z
  have single (z : T) (out : z.val ∉ interior (triangle c)) (w : T) (eq : L.disk z = L.disk w) : z = w :=
    clean z (outer ⟨z.property,out⟩) w ((L.projects z).symm.trans ((congrArg L.projection eq).trans (L.projects w)))
  let V := L.projection ⁻¹' (h '' interior (solid b))
  have vopen : IsOpen V := (h.isOpenMap _ isOpen_interior).preimage L.projection.continuous
  have whereInside (z : T) (hz : z.val ∈ interior T) : L.disk z ∈ V := by
    change L.projection (L.disk z) ∈ h '' interior (solid b)
    rw [L.projects]
    exact proper z hz
  obtain ⟨J,k,ki,fit,ex,side,G,affine⟩ := terminal_triangle_stage L.localProjection (sectionMap b p)
    (sectionProjection b p) (leftInverse_sectionMap b p) p c inside L.disk F aff sections single vopen whereInside
  refine ⟨f,fun z hz => old z (band hz),L,chain,⟨⟨k,ki,fun z hz => ?_,side,G,affine⟩⟩⟩
  exact ex z (fun inc => hz.2 (fit (J.closedRegion_eq_union ▸ Or.inl inc)))

/-- A one-step repair preserving the boundary data and open side propagates
through the entire finite tower. -/
theorem descend_marked_section {p : AffineBasis (Fin 3) ℝ Plane} {f : C(triangle p,R3)}
    {B L : LiftedDisk f} {O : Set R3}
    (one : ∀ (M : LiftedDisk f) (S : DoubleCoverStep M), MarkedSection S.next O → Nonempty (MarkedSection M O))
    (chain : Relation.ReflTransGen (DiskTowerStep (fun _ _ => True)) B L) (top : Nonempty (MarkedSection L O)) :
    Nonempty (MarkedSection B O) := by
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact top
  | head step _ ih =>
    obtain ⟨S,_,rfl⟩ := step
    exact ih.elim (one _ S)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry
