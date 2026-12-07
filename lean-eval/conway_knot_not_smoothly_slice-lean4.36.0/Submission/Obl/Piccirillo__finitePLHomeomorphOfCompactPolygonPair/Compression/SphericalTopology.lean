-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SphericalTopology.lean.
import Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary.Puncture
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CompressionDisk

/-! The planar chart of a punctured boundary sphere can be chosen to
contain any given embedded circle. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SphericalTopology

open Set Metric Function Topology LeanEval.KnotTheory

theorem simplyConnected_sphere : SimplyConnectedSpace (sphere (0 : R3) 1) := by
  let := Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary.simplyConnectedPuncture
  let S := sphere (0 : R3) 1
  let T := Ioi (0 : ℝ)
  let u : T := ⟨1,(by norm_num : (0:ℝ) < 1)⟩
  let e := homeomorphUnitSphereProd R3
  let : SimplyConnectedSpace (S × T) := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have onto : Surjective (Prod.fst : S × T → S) := fun x => ⟨(x,u),rfl⟩
  refine simply_connected_iff_paths_homotopic'.mpr ⟨onto.pathConnectedSpace continuous_fst,?_⟩
  intro a b c d
  exact (SimplyConnectedSpace.paths_homotopic (c.prod (Path.refl u)) (d.prod (Path.refl u))).map
    (⟨Prod.fst,continuous_fst⟩ : C(S × T,S))

theorem circle_not_simply_connected : ¬SimplyConnectedSpace Circle := by
  intro hs
  let := hs
  let : LocallyPathConnectedSpace Circle := (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap Circle.exp.continuous Circle.exp_surjective).locallyPathConnectedSpace
  obtain ⟨k,⟨atOne,projects⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (ContinuousMap.id Circle) 1 (0:ℝ) (by simp)
  have eq : k ∘ Circle.exp = id := Circle.isCoveringMap_exp.eq_of_comp_eq
    (k.continuous.comp Circle.exp.continuous) continuous_id
    (funext (fun x => congrFun projects (Circle.exp x))) 0 (by simpa using atOne)
  have h := congrFun eq (2*Real.pi)
  change k (Circle.exp (2*Real.pi)) = 2*Real.pi at h
  rw [Circle.exp_two_pi,atOne] at h
  linarith [Real.pi_pos]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_boundary_corner_region_embedded_disk.exists_point_outside_circle, obligation o307, Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/Jordan.lean:33-48, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_sphere_boundary_corner_region_embedded_disk | open Set Metric
/-- An embedded circle in a simply connected Hausdorff space omits a point. -/
theorem exists_point_outside_circle {X : Type*} [TopologicalSpace X] [T2Space X]
    [SimplyConnectedSpace X] (c : C(Circle, X)) (hc : Function.Injective c) :
    ∃ p : X, p ∉ range c := by
  by_contra hn
  have hs : Function.Surjective c := by
    intro x
    by_contra hx
    exact hn ⟨x, hx⟩
  let e : Circle ≃ₜ X :=
    (show Continuous (Equiv.ofBijective c ⟨hc, hs⟩) from c.continuous).homeoOfEquivCompactToT2
  exact circle_not_simply_connected e.toHomotopyEquiv.simplyConnectedSpace

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SphericalTopology
