-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/SaddleAngle.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.SaddleReading.PhysicalSaddle

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SaddleReading.SaddleGerm

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass (phaseCircle phaseCircle_eq coe_phaseCircle phase tubePoint)
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.TubeCoords
open Submission.Lib.BraidSaddleMoves.SaddleBox (clock clock_strictMono mk_ext)
open scoped unitInterval
noncomputable section

def heading (p : R3) : Circle := longitude (planar p)

private theorem phase_coordinates (u : ℝ) :
    (phaseCircle (clock u) : ℂ) =
      (⟨(Real.sqrt (1+u^2))⁻¹,u*(Real.sqrt (1+u^2))⁻¹⟩ : ℂ) := by
  rw [coe_phaseCircle]
  have e : 2*Real.pi*clock u = Real.arctan u := by unfold clock; field_simp
  apply Complex.ext
  · change Real.cos (2*Real.pi*clock u) = _
    rw [e,Real.cos_arctan,one_div]
  · change Real.sin (2*Real.pi*clock u) = _
    rw [e,Real.sin_arctan,div_eq_mul_inv]

theorem heading_at_slope (p : R3) {u : ℝ} (hx : 0 < p 0) (hy : p 1 = p 0*u) :
    heading p = phaseCircle (clock u) := by
  let r := p 0 * Real.sqrt (1+u^2)
  have root : 0 < Real.sqrt (1+u^2) := Real.sqrt_pos.mpr (by positivity)
  have rp : 0 < r := mul_pos hx root
  let w : ℂ := ⟨r-2,p 2⟩
  have same : tubePoint (phaseCircle (clock u)) w = p := by
    rw [phase_coordinates]
    apply mk_ext
    · change (2+(r-2))*(Real.sqrt (1+u^2))⁻¹ = p 0
      dsimp only [r]; field_simp [root.ne']; ring
    · change (2+(r-2))*(u*(Real.sqrt (1+u^2))⁻¹) = p 1
      rw [hy]; dsimp only [r]; field_simp [root.ne']; ring
    · rfl
  exact same ▸ (tube_coordinates (phaseCircle (clock u)) w (by change 0 < 2+(r-2); linarith)).1

private theorem longitude_normalized {z : ℂ} (hz : z ≠ 0) : (longitude z : ℂ) = z/(‖z‖ : ℂ) := by
  let c : Circle := ⟨z/(‖z‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by simp [hz])⟩
  let w : ℂ := ⟨‖z‖-2,0⟩
  have rad : 0 < 2+w.re := by change 0 < 2+(‖z‖-2); linarith [norm_pos_iff.mpr hz]
  have eq : planar (tubePoint c w) = z := by
    rw [planar_tubePoint]
    change ((2+(‖z‖-2):ℝ):ℂ)*(z/(‖z‖:ℂ)) = z
    rw [show 2+(‖z‖-2) = ‖z‖ by ring]
    field_simp [hz]
  exact congrArg (fun a : Circle => (a:ℂ)) (eq ▸ (tube_coordinates c w rad).1)

theorem slope_of_heading (p : R3) {u : ℝ} (nz : planar p ≠ 0)
    (dir : heading p = phaseCircle (clock u)) : 0 < p 0 ∧ p 1 = p 0*u := by
  have eq := congrArg (fun c : Circle => (c:ℂ)) dir
  change (longitude (planar p):ℂ) = _ at eq
  rw [longitude_normalized nz,phase_coordinates] at eq
  have ne : (‖planar p‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr nz)
  have prod := (div_eq_iff ne).mp eq
  have re := congrArg Complex.re prod
  have im := congrArg Complex.im prod
  simp only [Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re] at re
  simp only [Complex.mul_im,Complex.ofReal_im,mul_zero,zero_add,Complex.ofReal_re] at im
  change p 0 = (Real.sqrt (1+u^2))⁻¹ * ‖planar p‖ at re
  change p 1 = u*(Real.sqrt (1+u^2))⁻¹*‖planar p‖ at im
  have pos : 0 < Real.sqrt (1+u^2) := Real.sqrt_pos.mpr (by positivity)
  exact ⟨re ▸ mul_pos (inv_pos.mpr pos) (norm_pos_iff.mpr nz),by rw [re,im]; ring⟩

theorem heading_dilation (p : R3) {r : ℝ} (hr : 0 < r) : heading (r • p) = heading p := by
  have planar_eq : planar (r • p) = (r:ℂ)*planar p := by
    apply Complex.ext <;> simp [planar,Complex.mul_re,Complex.mul_im] <;> rfl
  unfold heading
  rw [planar_eq]
  by_cases zero : planar p = 0
  · rw [zero,mul_zero]
  have rn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  apply Subtype.ext
  rw [longitude_normalized (mul_ne_zero rn zero),longitude_normalized zero,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr,Complex.ofReal_mul]
  field_simp [rn,zero]

theorem projective_heading (s : ℝ) (p : R3) : heading (projectiveTurn.H s p) = heading p := by
  obtain ⟨r,hr,eq⟩ := projective_dilation s p
  rw [eq,heading_dilation p hr]

theorem phase_at_point {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i j : Bool) (h : I) :
    heading (point q i j h) = phaseCircle (throughWindow q h) := by
  apply heading_at_slope
  · change 0 < 2/den q i h
    exact div_pos (by norm_num) (den_pos ⟨hq.1,by linarith [hq.2]⟩ h.2 i)
  · rfl

private theorem angle_bounds (q : ℝ) : clock q ∈ Ioo (-1/4:ℝ) (1/4) := by
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith [Real.neg_pi_div_two_lt_arctan q]
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith [Real.arctan_lt_pi_div_two q]

private theorem same_quarter {a b : ℝ} (ha : a ∈ Ioo (-1/4:ℝ) (1/4))
    (hb : b ∈ Ioo (-1/4:ℝ) (1/4)) (e : phaseCircle a = phaseCircle b) : a = b := by
  obtain ⟨k,eq⟩ := phaseCircle_eq.mp e
  have lo : (-1:ℝ) < (k:ℝ) := by linarith [ha.1,hb.2]
  have hi : (k:ℝ) < 1 := by linarith [ha.2,hb.1]
  have h₀ : (-1:ℤ) < k := by exact_mod_cast lo
  have h₁ : k < 1 := by exact_mod_cast hi
  have zero : k = 0 := by omega
  simpa [zero] using eq

theorem window_injective {q : ℝ} (hq : 0 < q) : Injective (fun t : I => phaseCircle (throughWindow q t)) := by
  intro s t e
  exact (throughWindow_strictMono hq).injective
    (same_quarter (angle_bounds _) (angle_bounds _) e)

private theorem complementary_arcs {a b : ℝ} (p : Path a b) (r : Path b (a+1))
    (up : StrictMono p) (rest : StrictMono r) {h t : I} (eq : phaseCircle (p h) = phaseCircle (r t)) :
    (h = 1 ∧ t = 0) ∨ (h = 0 ∧ t = 1) := by
  have h₀ : a ≤ p h := by simpa only [Path.source] using up.monotone (show (0:I) ≤ h from bot_le)
  have h₁ : p h ≤ b := by simpa only [Path.target] using up.monotone (show h ≤ (1:I) from le_top)
  have t₀ : b ≤ r t := by simpa only [Path.source] using rest.monotone (show (0:I) ≤ t from bot_le)
  have t₁ : r t ≤ a+1 := by simpa only [Path.target] using rest.monotone (show t ≤ (1:I) from le_top)
  obtain ⟨k,ek⟩ := phaseCircle_eq.mp eq
  have hi : (k:ℝ) ≤ 0 := by linarith only [ek,h₁,t₀]
  have lo : (-1:ℝ) ≤ (k:ℝ) := by linarith only [ek,h₀,t₁]
  have hi' : k ≤ 0 := by exact_mod_cast hi
  have lo' : -1 ≤ k := by exact_mod_cast lo
  rcases (show k = 0 ∨ k = -1 by omega) with rfl|rfl
  · simp only [Int.cast_zero,add_zero] at ek
    left
    exact ⟨up.injective ((show p h = b by linarith only [ek,h₁,t₀]).trans p.target.symm),
      rest.injective ((show r t = b by linarith only [ek,h₁,t₀]).trans r.source.symm)⟩
  · simp only [Int.cast_neg,Int.cast_one] at ek
    right
    exact ⟨up.injective ((show p h = a by linarith only [ek,h₀,t₁]).trans p.source.symm),
      rest.injective ((show r t = a+1 by linarith only [ek,h₀,t₁]).trans r.target.symm)⟩

theorem windows_meet_at_ends {q : ℝ} (hq : 0 < q) {h t : I}
    (eq : phaseCircle (throughWindow q h) = phaseCircle (aroundWindow q t)) :
    (h = 1 ∧ t = 0) ∨ (h = 0 ∧ t = 1) :=
  complementary_arcs _ _ (throughWindow_strictMono hq) (aroundWindow_strictMono q) eq

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SaddleReading.SaddleGerm
