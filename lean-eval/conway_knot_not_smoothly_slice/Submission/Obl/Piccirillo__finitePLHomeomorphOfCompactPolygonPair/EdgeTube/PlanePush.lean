-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PlanePush.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.SmoothGerms
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AffineInverse

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology NNReal
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm (homeomorph_of_displacement)

/-- A global homeomorphism with a finite affine selection has this property
in both directions. -/
theorem charts_of_forward_selection (e : R3 ≃ₜ R3) (hf : Formulas e) : AffineCharts e := by
  obtain ⟨F,hF⟩ := hf
  let T := Homeomorph.Set.univ R3
  let q := T.trans (e.trans T.symm)
  obtain ⟨G,hG⟩ := Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.inverse_formulas_of_closed_source
    q isClosed_univ (by simp) F (fun x => hF x.val)
  exact ⟨⟨F,hF⟩, G, fun y => hG ⟨y,Set.mem_univ _⟩⟩

/-- A compact part of a level plane can be pushed a strictly positive
distance in a chosen transverse direction. The displacement vanishes outside
a compact part of the given open set. Both directions are finitely affine. -/
theorem small_normal_push (v : R3) {A U : Set R3} (cA : IsCompact A)
    (oU : IsOpen U) (hAU : A ⊆ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (e : R3 ≃ₜ R3) (D : Set R3) (d : R3 → ℝ), AffineCharts e ∧
      IsCompact D ∧ D ⊆ U ∧ EqOn e id Dᶜ ∧ (∀ x, e x = x + d x • v) ∧
      (∀ x, 0 ≤ d x) ∧ (∀ x ∈ A, 0 < d x) ∧ ∀ x, dist (e x) x < δ := by
  obtain ⟨β,L,fβ,lβ,bβ,cD,sD,one⟩ := exists_PL_cutoff cA oU hAU
  let B := ContinuousLinearMap.toSpanSingleton ℝ v
  obtain ⟨t,ht,htδ,hL⟩ := small_scale ‖v‖₊ (‖B‖₊*L) hδ
  let d (x : R3) := (t:ℝ) * β x
  have ld : LipschitzWith (t*L) d := scale_lipschitz lβ t
  let E (x : R3) := d x • v
  have lE : LipschitzWith (1/2 : ℝ≥0) E := by
    apply (B.lipschitzWith.comp ld).weaken
    simpa [mul_left_comm, mul_comm, mul_assoc] using hL
  obtain ⟨e, he⟩ := homeomorph_of_displacement E lE
  have fd : Formulas d := fβ.smul (t:ℝ)
  have fE : Formulas E := (Formulas.affine B.toLinearMap.toAffineMap).comp fd
  have fe : Formulas e := by
    rw [show ⇑e = fun x => x + E x from funext he]
    exact Formulas.id.add fE
  have hd (x : R3) : 0 ≤ d x := mul_nonneg t.2 (bβ x).1
  refine ⟨e,tsupport β,d, charts_of_forward_selection e fe,cD,sD,?_,he,hd,?_,?_⟩
  · intro x hx
    have z := image_eq_zero_of_notMem_tsupport hx
    simp [he, E, d, z]
  · intro x hx
    simp [d,(one x hx).eq_of_nhds,show 0 < (t:ℝ) from ht]
  · intro x
    rw [he, dist_eq_norm, add_sub_cancel_left]
    change ‖d x • v‖ < δ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hd x)]
    have hdx : d x ≤ (t:ℝ) := by simpa [d] using mul_le_mul_of_nonneg_left (bβ x).2 t.2
    exact (mul_le_mul_of_nonneg_right hdx (norm_nonneg _)).trans_lt htδ

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
