import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Concordance
import Submission.Lib.RoundWindingGerm
import Submission.Obl.Piccirillo__realizeTorusWindingPL.Twist

namespace Submission.Obl.Piccirillo__smoothFillingOfRoundTorusBoundary

open Set LeanEval.KnotTheory
open Submission.Lib.RoundTubeGeometry
open Submission.Lib.PolyhedralTorus (tube depth)
open Submission.Lib.RoundWindingGerm (smooth_slope roundBoundary)
open Submission.Lib.MarkedHandles (redCircle)
open Submission.Lib.SolidTorusSlopes (Torus slope boundaryPoint)
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
  (exists_boundary_action winding_of_action extend_concordance)
open scoped ContDiff

noncomputable section

abbrev squareToRound {r : ℝ} (hr : 0 < r) (hr' : r < 1) : tube ≃ₜ Tube r :=
  (squareRound hr).homeomorphOfImageSubsetSource (squareRound_source hr hr') (squareRound_image hr hr')

private theorem marked_frontier {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x : Tube r) (hx : x.val ∈ frontier (Tube r)) :
    ∃ z : Torus, squareToRound hr hr' (boundaryPoint z) = x := by
  let w := phase (base x.val)
  let m := phase (normal x.val)
  refine ⟨(anglePoint.symm w, anglePoint.symm m), Subtype.ext ?_⟩
  change squareRound hr (boundaryPoint _).val = x.val
  rw [squareRound_boundaryPoint]
  change place (anglePoint (anglePoint.symm w)) (r • (anglePoint (anglePoint.symm m) : ℂ)) = _
  have hn : r • (m : ℂ) = normal x.val := by
    simpa only [frontier_eq_radius hr hx] using norm_smul_phase (normal x.val)
  rw [anglePoint.apply_symm_apply, anglePoint.apply_symm_apply, hn]
  exact place_phase_normal x.val

/-- A concordance for null winding discrepancy can be used on the outer
collar, with a signed winding diffeomorphism on its inside. -/
theorem filling_of_concordance
    (concordance : ∀ b : Torus ≃ₜ Torus, (ContinuousMap.id Torus).Homotopic (b : C(Torus,Torus)) →
      ∃ K : (unitInterval × Torus) ≃ₜ (unitInterval × Torus),
        (∀ z, K (0,z) = (0,z)) ∧ ∀ z, K (1,z) = (1,b z))
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (u : Tube r ≃ₜ Tube r) :
    ∃ (v : Tube r ≃ₜ Tube r) (q : OpenPartialHomeomorph R3 R3),
      (∀ x : Tube r, x.val ∈ frontier (Tube r) → v x = u x) ∧ redCircle ⊆ q.source ∧
      q.source ⊆ interior (Tube r) ∧ q '' redCircle = redCircle ∧
      ContDiffOn ℝ ∞ q q.source ∧ ContDiffOn ℝ ∞ q.symm q.target ∧
      ∀ x : Tube r, x.val ∈ q.source → (v x).val = q x.val := by
  let E := squareToRound hr hr'
  let U := (E.trans u).trans E.symm
  obtain ⟨b, hb⟩ := exists_boundary_action U
  obtain ⟨e, d, k, hh⟩ := winding_of_action U b hb
  let c := Submission.Obl.Piccirillo__realizeTorusWindingPL.triangular e d k
  let b' := b.trans c.symm
  have hcancel : (c.symm : C(Torus,Torus)).comp (slope e d k) = ContinuousMap.id Torus :=
    ContinuousMap.ext (fun z => c.symm_apply_apply z)
  have hdiff : (ContinuousMap.id Torus).Homotopic (b' : C(Torus,Torus)) := by
    have h := (ContinuousMap.Homotopic.refl (c.symm : C(Torus,Torus))).comp hh
    rwa [hcancel] at h
  obtain ⟨K, h₀, h₁⟩ := concordance b' hdiff
  obtain ⟨g, hg, hfix⟩ := extend_concordance b' K h₀ h₁
  obtain ⟨p, q, hmark, hsrc, hcore, hin, himg, hf, hi, hagree⟩ := smooth_slope hr hr' e d k
  let v := ((E.symm.trans g).trans E).trans p
  refine ⟨v, q, ?_, hcore, hin, himg, hf, hi, ?_⟩
  · intro x hx
    obtain ⟨z, rfl⟩ := marked_frontier hr hr' x hx
    change p (E (g (E.symm (E (boundaryPoint z))))) = _
    rw [E.symm_apply_apply, hg z]
    change p (roundBoundary hr hr' (b' z)) = _
    rw [hmark]
    change E (boundaryPoint (c (c.symm (b z)))) = _
    rw [c.apply_symm_apply, ← hb z]
    exact E.apply_symm_apply _
  · intro x hx
    obtain ⟨y,rfl⟩ := E.surjective x
    have h := hx
    rw [hsrc] at h
    change ‖normal (squareRound hr y.val)‖ < r/2 at h
    rw [normal_squareRound hr hr' y.property] at h
    have hd : depth y.val ≤ 1/2 := by nlinarith
    change (p (E (g (E.symm (E y))))).val = q (E y).val
    rw [E.symm_apply_apply, hfix y hd]
    exact hagree (E y) hx

end
end Submission.Obl.Piccirillo__smoothFillingOfRoundTorusBoundary
