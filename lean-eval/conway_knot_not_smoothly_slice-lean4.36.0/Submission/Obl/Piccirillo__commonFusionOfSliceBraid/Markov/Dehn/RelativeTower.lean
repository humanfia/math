import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.TerminalDiskNeighborhood
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.HilbertSmith.DoubleCoverSectionsIffModTwoHomologyZero.DoubleCoverPullback

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory
open Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights Lib.PolyhedralRegions
open HilbertSmith.hs_collared_shell_homotopic_ends_pi1_bijective
open HilbertSmith.hs_double_cover_sections_iff_mod_two_homology_zero.DoubleCoverPullback (fiberEquiv)

/-- Pull back a double cover to the dominating space and lift the homotopy
from the composite to the identity to obtain a section over the entire target. -/
theorem sections_of_domination {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (g : C(Y,X)) (dom : (f.comp g).Homotopic (ContinuousMap.id Y))
    (split : DoubleCoverSections X) : DoubleCoverSections Y := by
  intro W _ π cov degree
  let p : C(W,Y) := ⟨π,cov.continuous⟩
  obtain ⟨s,cs,sec⟩ := split (MapPullback f p) (pullbackFst f p)
    (HilbertSmith.hs_double_cover_sections_iff_mod_two_homology_zero.DoubleCoverPullback.isCoveringMap f p cov)
    (fun x => (Nat.card_congr (fiberEquiv f p x)).trans (degree _))
  let u : C(Y,W) := ⟨fun y => (s (g y)).val.2,(continuous_subtype_val.comp (cs.comp g.continuous)).snd⟩
  obtain ⟨H⟩ := dom
  have start (y : Y) : H.toContinuousMap (0,y) = π (u y) :=
    (H.apply_zero y).trans ((congrArg f (sec (g y))).symm.trans (s (g y)).property)
  let G := cov.liftHomotopy H.toContinuousMap u start
  exact ⟨fun y => G (1,y),G.continuous.comp (continuous_const.prodMk continuous_id),fun y =>
    (congrFun (cov.liftHomotopy_lifts H.toContinuousMap u start) (1,y)).trans (H.apply_one y)⟩

/-- This hypothesis depends only on homotopy type. -/
theorem sections_of_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (split : DoubleCoverSections X) : DoubleCoverSections Y :=
  sections_of_domination e.toFun e.invFun e.right_inv split

/-- The finite tower splits covers of the disk image itself. In particular it
also splits covers of relative regular neighborhoods that retract to this image. -/
theorem terminal_image_sections {D U : Set R3} (compact : IsCompact D) (poly : HasCutPlanes D)
    (convex : Convex ℝ D) (ne : D.Nonempty) {p : R3 → R3} (disp : ScaledDisplacementOn p D)
    (op : IsOpen U) (into : MapsTo p D U) :
    ∃ f : C(R3,R3), EqOn f p D ∧ ∃ bound : range (f.restrict D) ⊆ U, ∃ L : LiftedDisk (f.restrict D),
      Relation.ReflTransGen (DiskTowerStep (fun _ _ => True)) (LiftedDisk.inOpen op bound) L ∧
      DoubleCoverSections (range L.disk) := by
  obtain ⟨f,eq,bound,L,reach,term⟩ := terminal_of_displacement compact poly convex ne disp op into
  let := L.hausdorff
  obtain ⟨N,_,split⟩ := term univ isOpen_univ (subset_univ _)
  obtain ⟨e,_⟩ := homotopy_equiv_of_strong_retraction (N.contains.trans interior_subset) N.deform
    N.continuous_deform N.at_zero N.at_one N.fixed
  exact ⟨f,eq,bound,L,reach,sections_of_equiv e.symm split⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
