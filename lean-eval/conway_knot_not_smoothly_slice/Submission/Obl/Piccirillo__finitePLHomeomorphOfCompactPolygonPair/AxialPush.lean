import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedUnknot
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AffineCutoff
import Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.Displacement

open Set Metric Filter Function LeanEval.KnotTheory
open scoped Topology NNReal
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm (homeomorph_of_displacement)
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
noncomputable section

-- Adapted from same-tree o154/x0408, SmoothGerms.lean at 43fd48c.
theorem small_scale (A B : ℝ≥0) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ)*A < δ ∧ t*B ≤ 1/2 := by
  let x := min (δ / ((A:ℝ)+1)) ((1/2 : ℝ) / ((B:ℝ)+1))
  have hx : 0 < x := lt_min (div_pos hd (by positivity)) (div_pos (by norm_num) (by positivity))
  have h₁ : x*((A:ℝ)+1) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_left ..)
  have h₂ : x*((B:ℝ)+1) ≤ 1/2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨⟨x,hx.le⟩, hx, ?_, ?_⟩
  · change x*A < δ
    nlinarith
  · change x*B ≤ 1/2
    nlinarith

theorem scale_lipschitz {β : R3 → ℝ} {L : ℝ≥0} (lip : LipschitzWith L β) (t : ℝ≥0) :
    LipschitzWith (t*L) (fun x => (t : ℝ) * β x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ (t : ℝ) from t.2), ← Real.dist_eq, NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (lip.dist_le_mul x y) t.2


-- Adapted from same-tree o154/x0408, PlanePush.lean at 332641f.
theorem small_normal_push (v : R3) {A U : Set R3} (cA : IsCompact A)
    (oU : IsOpen U) (hAU : A ⊆ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (e : R3 ≃ₜ R3) (D : Set R3) (d : R3 → ℝ), AffineCharts e ∧
      IsCompact D ∧ D ⊆ U ∧ EqOn e id Dᶜ ∧ (∀ x, e x = x + d x • v) ∧
      (∀ x, 0 ≤ d x) ∧ (∀ x ∈ A, 0 < d x) ∧ ∀ x, dist (e x) x < δ := by
  obtain ⟨q,L,D,lq,fq,cD,sD,qn,qa,off⟩ := exists_affine_cutoff cA oU hAU
  let β (x : R3) := min 1 (q x)
  have fβ : Formulas β := (Formulas.const 1).min fq
  have lβ : LipschitzWith L β := by
    exact ((LipschitzWith.const (1:ℝ)).min lq).weaken (max_le (show 0 ≤ L from zero_le) le_rfl)
  have bβ (x : R3) : 0 ≤ β x ∧ β x ≤ 1 := ⟨le_min zero_le_one (qn x),min_le_left ..⟩
  have one (x : R3) (hx : x ∈ A) : β x = 1 := min_eq_left (qa x hx)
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
  refine ⟨e,D,d, DiskSweep.charts_of_formulas e fe,cD,sD,?_,he,hd,?_,?_⟩
  · intro x hx
    have z : β x = 0 := by simp [β,show q x = 0 from off hx]
    simp [he, E, d, z]
  · intro x hx
    simp [d,one x hx,show 0 < (t:ℝ) from ht]
  · intro x
    rw [he, dist_eq_norm, add_sub_cancel_left]
    change ‖d x • v‖ < δ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hd x)]
    have hdx : d x ≤ (t:ℝ) := by simpa [d] using mul_le_mul_of_nonneg_left (bβ x).2 t.2
    exact (mul_le_mul_of_nonneg_right hdx (norm_nonneg _)).trans_lt htδ

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
