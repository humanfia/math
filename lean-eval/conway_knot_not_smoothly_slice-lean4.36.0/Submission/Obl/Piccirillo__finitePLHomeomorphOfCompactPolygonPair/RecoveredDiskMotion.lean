import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedPolyhedralDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RelativeRimPerturbation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TriangulateNeatDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RelativeDiskMotion

open Set Function Metric Topology Geometry LeanEval.KnotTheory
open Submission.Lib.KnotMotion Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__projectVertexStep Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Topology ContDiff NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A recovered neat disk whose smooth rim moves to the rounding of a
polygon gives a finite simplicial spanning disk of the original polygon.
The entire disk lies in the prescribed open set. -/
theorem triangulated_disk_of_rim_motion (P : PLKnot) {F : unitInterval → ℝ → R3}
    (family : ProjectedFamily F) (start : F 0 = parameter P)
    (J : unitInterval → Knot) (c : Continuous (fun u : unitInterval × ℝ => (J u.1).curve u.2))
    (der : Continuous (fun u : unitInterval × ℝ => deriv (J u.1).curve u.2))
    (join : range (J 1).curve = range (F 1)) (param : RegularParameter (J 0).curve)
    {d : ↥(closedBall (0:ℂ) 1) → R3} (cd : Continuous d) (inj : Injective d)
    {ρ : R3 → ℝ} (sρ : ContDiff ℝ ∞ ρ) (reg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (edge : ∀ z, ρ (d z) = 0 ↔ ‖z.val‖ = 1) (charts : NeatDiskCharts d ρ)
    (rim : range (J 0).curve = d '' {z | ‖z.val‖ = 1})
    {W : Set R3} (ow : IsOpen W) (disk : range d ⊆ W)
    (inside : ∀ t s, F t s ∈ W) (swept : ∀ t s, (J t).curve s ∈ W) :
    TriangulatedDiskIn P W := by
  obtain ⟨ε,he,half,near⟩ := sample_inverse_perturbation_in_open param ow
    (range_subset_iff.mpr (swept 0))
  obtain ⟨H,C,T,E,cC,cw,off,distH,lip,ft,fe,incl,space,boundary⟩ :=
    triangulate_locally_smooth_disk cd inj sρ reg edge charts ow disk he
  obtain ⟨Q,sq,trace⟩ := polygon_of_triangulated_rim E fe cd inj (J 0) rim H
    (inverse_lipschitz_displacement H half lip).1 boundary
  have pQ := regularParameter_of_simple Q sq
  have last : SampleEquivalenceIn W (J 0).curve (parameter Q) := near H distH lip _ pQ.cont pQ.per pQ.inj
    ((range_polygon_parameter Q).trans (trace.trans (boundary.trans (congrArg (H ⁻¹' ·) rim.symm))))
  have first := family.match_samples_in_open ow inside (J 1).smooth.continuous (J 1).periodic (J 1).injOn join
  rw [start] at first
  let G (t : unitInterval) := (J (unitInterval.symm t)).curve
  have gF : ProjectedFamily G := (projected_of_knot_family J c der).reparam _
    unitInterval.continuous_symm (fun _ s => s) continuous_snd (fun _ => strictMono_id) (fun _ _ => rfl)
  have middle := gF.sampleEquivalenceIn ow (fun t s => swept (unitInterval.symm t) s)
  have beginG : G 0 = (J 1).curve := by simp [G]
  have endG : G 1 = (J 0).curve := by simp [G]
  rw [beginG,endG] at middle
  obtain ⟨g,pl,fixed,mark⟩ := finitePL_of_sample_equivalence_in P Q (.inl rfl) (.inl rfl)
    ((first.trans middle).trans last)
  have tW : T.space ⊆ W := by
    intro x hx
    by_contra xw
    have eq : H x = x := off (fun h => xw (cw h))
    rw [space] at hx
    change H x ∈ range d at hx
    rw [eq] at hx
    exact xw (disk hx)
  have et : E.space ⊆ T.space := by
    rw [space,boundary]
    exact preimage_mono (image_subset_range ..)
  apply transport_triangulated_disk P T E ft fe et tW (H.symm ∘ d)
    (H.symm.continuous.comp cd) (H.symm.injective.comp inj) _ _ g pl fixed (mark.trans trace)
  · rw [range_comp,space]
    exact H.toEquiv.image_symm_eq_preimage _
  · rw [image_comp,boundary]
    exact H.toEquiv.image_symm_eq_preimage _

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
