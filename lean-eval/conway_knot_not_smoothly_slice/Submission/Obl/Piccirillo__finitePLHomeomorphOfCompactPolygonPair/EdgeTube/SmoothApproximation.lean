-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SmoothApproximation.lean.
import Submission.Lib.AffineApproximation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Cutoff

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology NNReal ContDiff
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Lib.CubicalNeighborhood Submission.Lib.AffineApproximation

/-- The finitely many sign patterns suffice to choose all the affine maps. -/
theorem formulas_of_sign_cells {q : R3 → R3} (F : Finset Cut)
    (hq : ∀ x, ∃ A : R3 →ᵃ[ℝ] R3, ∀ y, KeepsSigns F x y → q y = A y) : Formulas q := by
  classical
  let code (x : R3) : Set F := {L | 0 ≤ L.val x}
  choose repr hrepr using fun i : range code => i.property
  choose A hA using fun i => hq (repr i)
  refine ⟨Finset.univ.image A, fun x => ?_⟩
  let i : range code := ⟨code x, mem_range_self x⟩
  refine ⟨A i, Finset.mem_image_of_mem A (Finset.mem_univ i), hA i x ?_⟩
  intro L hL hl
  exact (Set.ext_iff.mp (hrepr i) ⟨L, hL⟩).mp hl

/-- Simultaneous approximation of values and the Lipschitz norm of the
error on a compact convex set. The approximant has global affine formulas. -/
theorem smooth_affine_approximation {B : Set R3} (hc : IsCompact B) (hne : B.Nonempty)
    (cv : Convex ℝ B) {G : R3 → R3} (sm : ContDiff ℝ ∞ G) {k : ℝ≥0} (hk : 0 < k) :
    ∃ q : R3 → R3, Continuous q ∧ Formulas q ∧ (∀ x ∈ B, dist (q x) (G x) < k) ∧
      LipschitzOnWith k (fun x => q x - G x) B := by
  obtain ⟨q, F, cq, hq⟩ := approximate_on_cells hc hne cv sm (show 0 < (k : ℝ) from hk)
  refine ⟨q, cq, formulas_of_sign_cells F (fun x => (hq x).imp fun _ h => h.1), ?_, ?_⟩
  · intro x hx
    obtain ⟨_, _, h⟩ := hq x
    exact (h x hx (fun _ _ hi => hi)).1
  · apply lipschitzOn_of_cell_derivatives F cv (cq.sub sm.continuous)
    intro x hx
    obtain ⟨A, hA, hD⟩ := hq x
    let C : R3 →ᴬ[ℝ] R3 := ⟨A, A.continuous_of_finiteDimensional⟩
    refine ⟨fun y => A y - G y, fun y => A.linear.toContinuousLinearMap - fderiv ℝ G y,
      fun y hy => congrArg (· - G y) (hA y hy.2), fun y hy => ?_⟩
    exact ⟨C.hasFDerivAt.sub (sm.differentiable (by simp) y).hasFDerivAt,
      by simpa only [dist_eq_norm] using (hD y hy.1 hy.2).2.le⟩

/-- Assemble coordinate formulas into formulas with values in Euclidean three-space. -/
theorem formulas_coordinates {v : R3 → R3}
    (hv : ∀ i : Fin 3, Formulas (fun x => v x i)) : Formulas v := by
  classical
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  choose F hF using hv
  let A (c : ∀ i, F i) := e.symm.toLinearEquiv.toLinearMap.toAffineMap.comp
    (AffineMap.pi fun i => (c i).val)
  refine ⟨Finset.univ.image A, fun x => ?_⟩
  choose L hL he using fun i => hF i x
  let c (i) : F i := ⟨L i, hL i⟩
  refine ⟨A c, Finset.mem_image_of_mem A (Finset.mem_univ c), ?_⟩
  apply e.injective
  funext i
  exact he i

/-- A finite family valid as a germ can be represented by a globally
defined finite selection with the same germ. -/
theorem PLAt.iff_eventually_formulas {v : R3 → R3} {x : R3} :
    PLAt v x ↔ ∃ f : R3 → R3, Formulas f ∧ v =ᶠ[𝓝 x] f := by
  classical
  constructor
  · rintro ⟨F, hF⟩
    let good := fun y => ∃ A ∈ F, v y = A y
    let f (y : R3) := if good y then v y else 0
    refine ⟨f, ⟨insert (AffineMap.const ℝ R3 (0 : R3)) F, fun y => ?_⟩, ?_⟩
    · by_cases hy : good y
      · obtain ⟨A, ha, he⟩ := hy
        exact ⟨A, Finset.mem_insert_of_mem ha, (ite_eq_left (show good y from ⟨A, ha, he⟩)).trans he⟩
      · exact ⟨_, Finset.mem_insert_self .., ite_eq_right hy⟩
    · filter_upwards [hF] with y hy using (ite_eq_left hy).symm
  · rintro ⟨f, ⟨F, hF⟩, he⟩
    refine ⟨F, ?_⟩
    filter_upwards [he] with y hy using hy ▸ hF y

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
