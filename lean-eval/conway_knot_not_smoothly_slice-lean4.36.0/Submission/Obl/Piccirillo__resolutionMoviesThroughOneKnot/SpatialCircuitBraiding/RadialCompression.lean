-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/RadialCompression.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/RadialCompression.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.AngularEdges

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass TubeCoords
open scoped unitInterval

noncomputable section

/-- Scale a horizontal plane by a linear change of radius on the two sides
of the cylinder of radius m. Its two radial slopes are A and B. -/
private def radialFactor (m A B r : ℝ) := B+(A-B)*m/max m r

private theorem factor_inner {m r : ℝ} (hm : 0 < m) (hr : r ≤ m) (A B : ℝ) :
    radialFactor m A B r = A := by
  rw [radialFactor,max_eq_left hr,mul_div_cancel_right₀ _ hm.ne']
  ring

private theorem factor_outer {m r : ℝ} (hm : 0 < m) (hr : m ≤ r) (A B : ℝ) :
    radialFactor m A B r * r = A*m+B*(r-m) := by
  rw [radialFactor,max_eq_right hr,add_mul,div_mul_cancel₀ _ (hm.trans_le hr).ne']
  ring

private theorem factor_pos {m A B : ℝ} (hm : 0 < m) (ha : 0 < A) (hb : 0 < B) (r : ℝ) :
    0 < radialFactor m A B r := by
  rcases le_total r m with hr|hr
  · rwa [factor_inner hm hr]
  · have h := factor_outer hm hr A B
    exact pos_of_mul_pos_left (h ▸ add_pos_of_pos_of_nonneg (mul_pos ha hm)
      (mul_nonneg hb.le (sub_nonneg.mpr hr))) (hm.le.trans hr)

private theorem factor_inverse {m A B : ℝ} (hm : 0 < m) (ha : 0 < A) (hb : 0 < B) (r : ℝ) :
    radialFactor (A*m) A⁻¹ B⁻¹ (radialFactor m A B r*r) * radialFactor m A B r = 1 := by
  rcases le_total r m with hr|hr
  · rw [factor_inner hm hr,factor_inner (mul_pos ha hm) (mul_le_mul_of_nonneg_left hr ha.le),
      inv_mul_cancel₀ ha.ne']
  · have h := factor_outer hm hr A B
    have hr' : A*m ≤ radialFactor m A B r*r := by
      rw [h]; exact le_add_of_nonneg_right (mul_nonneg hb.le (sub_nonneg.mpr hr))
    have h' := factor_outer (mul_pos ha hm) hr' A⁻¹ B⁻¹
    apply mul_right_cancel₀ (hm.trans_le hr).ne'
    rw [mul_assoc,h',h]
    field_simp
    ring

private def radialMap (m A B C : ℝ) (x : R3) : R3 :=
  let s := radialFactor m A B ‖planar x‖
  BraidClosure.mkR3 (s*x 0) (s*x 1) (C*x 2)

private theorem planar_radial (m A B C : ℝ) (x : R3) :
    planar (radialMap m A B C x) = (radialFactor m A B ‖planar x‖ : ℝ) • planar x := by
  rw [Complex.real_smul]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]; rfl
  · rw [Complex.im_ofReal_mul]; rfl

private theorem norm_radial {m A B : ℝ} (hm : 0 < m) (ha : 0 < A) (hb : 0 < B) (C : ℝ) (x : R3) :
    ‖planar (radialMap m A B C x)‖ = radialFactor m A B ‖planar x‖ * ‖planar x‖ := by
  rw [planar_radial,norm_smul,Real.norm_eq_abs,abs_of_pos (factor_pos hm ha hb _)]

private theorem radial_inverse {m A B C : ℝ} (hm : 0 < m) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (x : R3) : radialMap (A*m) A⁻¹ B⁻¹ C⁻¹ (radialMap m A B C x) = x := by
  have prod := factor_inverse hm ha hb ‖planar x‖
  rw [← norm_radial hm ha hb C] at prod
  ext i
  fin_cases i
  · change _ * (radialFactor m A B ‖planar x‖ * x 0) = x 0
    rw [← mul_assoc,prod,one_mul]
  · change _ * (radialFactor m A B ‖planar x‖ * x 1) = x 1
    rw [← mul_assoc,prod,one_mul]
  · change C⁻¹*(C*x 2) = x 2
    rw [inv_mul_cancel_left₀ hc.ne']

private theorem continuous_radial (m A B C : ℝ → ℝ)
    (hm : ∀ t, 0 < m t) (cm : Continuous m) (ca : Continuous A) (cb : Continuous B) (cc : Continuous C) :
    Continuous (fun p : ℝ × R3 => radialMap (m p.1) (A p.1) (B p.1) (C p.1) p.2) := by
  have c (i : Fin 3) : Continuous (fun p : ℝ × R3 => p.2 i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_snd
  have f : Continuous (fun p : ℝ × R3 => radialFactor (m p.1) (A p.1) (B p.1) ‖planar p.2‖) :=
    (cb.comp continuous_fst).add ((((ca.sub cb).mul cm).comp continuous_fst).div
      ((cm.comp continuous_fst).max (continuous_planar.norm.comp continuous_snd))
      (fun p => ((hm p.1).trans_le (le_max_left ..)).ne'))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact f.mul (c 0)
  · exact f.mul (c 1)
  · exact (cc.comp continuous_fst).mul (c 2)

private theorem radial_identity (m : ℝ) : radialMap m 1 1 1 = id := by
  funext x
  have f : radialFactor m 1 1 ‖planar x‖ = 1 := by simp [radialFactor]
  ext i
  fin_cases i
  · change radialFactor m 1 1 ‖planar x‖*x 0 = x 0
    rw [f,one_mul]
  · change radialFactor m 1 1 ‖planar x‖*x 1 = x 1
    rw [f,one_mul]
  · change 1*x 2 = x 2
    rw [one_mul]

private def radialIsotopy {m : ℝ} (hm : 0 < m) (A B : ℝ → ℝ) (ca : Continuous A) (cb : Continuous B)
    (ha : ∀ t, 0 < A t) (hb : ∀ t, 0 < B t) (a0 : A 0 = 1) (b0 : B 0 = 1) : TopAmbientIsotopy where
  H := fun t => radialMap m (A t) (B t) (B t)
  Hinv := fun t => radialMap (A t*m) (A t)⁻¹ (B t)⁻¹ (B t)⁻¹
  continuous := continuous_radial (fun _ => m) A B B (fun _ => hm) continuous_const ca cb cb
  continuous_inv := continuous_radial (fun t => A t*m) (fun t => (A t)⁻¹) (fun t => (B t)⁻¹)
    (fun t => (B t)⁻¹) (fun t => mul_pos (ha t) hm) (ca.mul_const m)
    (ca.inv₀ (fun t => (ha t).ne')) (cb.inv₀ (fun t => (hb t).ne')) (cb.inv₀ (fun t => (hb t).ne'))
  inv_left := fun t => radial_inverse hm (ha t) (hb t) (hb t)
  inv_right := fun t x => by
    simpa only [inv_mul_cancel_left₀ (ha t).ne',inv_inv] using
      radial_inverse (mul_pos (ha t) hm) (inv_pos.mpr (ha t)) (inv_pos.mpr (hb t)) (inv_pos.mpr (hb t)) x
  start := by rw [a0,b0,radial_identity]

private theorem longitude_radial {m A B : ℝ} (hm : 0 < m) (ha : 0 < A) (hb : 0 < B) (C : ℝ) (x : R3)
    (hx : 0 < ‖planar x‖) :
    longitude (planar (radialMap m A B C x)) = longitude (planar x) ∧ planar (radialMap m A B C x) ≠ 0 := by
  have n := norm_radial hm ha hb C x
  have ne : planar (radialMap m A B C x) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [n]
    exact mul_pos (factor_pos hm ha hb _) hx
  refine ⟨Subtype.ext ?_,ne⟩
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ne))
  rw [radius_longitude,n,Complex.ofReal_mul,mul_assoc,radius_longitude,planar_radial,Complex.real_smul]

/-- On and outside the cylinder of radius m, a single spatial ambient
isotopy realizes the literal homothety z ↦ ε • z in every angular fiber. -/
theorem compress_cylindrical_fibers {m ε : ℝ} (hm : 0 < m) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ H : TopAmbientIsotopy, ∀ x : R3, m ≤ ‖planar x‖ →
      longitude (planar (H.H 1 x)) = longitude (planar x) ∧
      planar (H.H 1 x) ≠ 0 ∧ fiber (H.H 1 x) = ε • fiber x := by
  let w (t : ℝ) := max 0 (min t 1)
  have cw : Continuous w := continuous_const.max (continuous_id.min continuous_const)
  have w0 (t : ℝ) : 0 ≤ w t := le_max_left ..
  have w1 (t : ℝ) : w t ≤ 1 := max_le zero_le_one (min_le_right ..)
  let B (t : ℝ) := 1 - w t + w t * ε
  let A (t : ℝ) := B t + (1-B t)*2/m
  have cb : Continuous B := (continuous_const.sub cw).add (cw.mul continuous_const)
  have ca : Continuous A := cb.add (((continuous_const.sub cb).mul_const 2).div_const m)
  have hb (t : ℝ) : 0 < B t := by
    dsimp [B]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (w1 t)) (sub_nonneg.mpr he'),he]
  have hB (t : ℝ) : B t ≤ 1 := by
    dsimp [B]; nlinarith only [mul_nonneg (w0 t) (sub_nonneg.mpr he')]
  have ha (t : ℝ) : 0 < A t :=
    add_pos_of_pos_of_nonneg (hb t) (div_nonneg (mul_nonneg (sub_nonneg.mpr (hB t)) (by norm_num)) hm.le)
  have b0 : B 0 = 1 := by simp [B,w]
  have a0 : A 0 = 1 := by simp [A,b0]
  let H := radialIsotopy hm A B ca cb ha hb a0 b0
  refine ⟨H,fun x hx => ?_⟩
  have b1 : B 1 = ε := by simp [B,w]
  have a1 : A 1 = ε+(1-ε)*2/m := by simp only [A,b1]
  obtain ⟨angle,away⟩ := longitude_radial hm (ha 1) (hb 1) (B 1) x (hm.trans_le hx)
  refine ⟨angle,away,Complex.ext ?_ ?_⟩
  · rw [Complex.real_smul,Complex.re_ofReal_mul]
    change ‖planar (radialMap m (A 1) (B 1) (B 1) x)‖-2 = ε*(‖planar x‖-2)
    rw [norm_radial hm (ha 1) (hb 1),factor_outer hm hx,a1,b1]
    field_simp
    ring
  · rw [Complex.real_smul,Complex.im_ofReal_mul]
    change B 1 * x 2 = ε*x 2
    rw [b1]

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
