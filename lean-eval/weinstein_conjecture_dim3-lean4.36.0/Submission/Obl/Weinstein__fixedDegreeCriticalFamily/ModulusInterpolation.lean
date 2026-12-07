import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ModulusLaplacian
import Submission.Obl.Weinstein__smallCurvaturePrimitive.Coordinates

/-! # An interior gradient estimate sensitive to the oscillation of the spinor modulus -/

noncomputable section

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnit

open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__interiorSpinorGradients
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_ball)
open Complex Metric Set
open scoped ContDiff Topology

private lemma scalar_map_smul (f : BoxSpace → ℂ) (x : BoxSpace) (k : ℝ) :
    cdMap 0 (k • f) x = k • cdMap 0 f x := by
  simp [cdMap, fderiv_const_smul_field]

private lemma scalar_lap_smul (V : Fin 3 → BoxSpace → BoxSpace) (f : BoxSpace → ℂ) (x : BoxSpace)
    (k : ℝ) : covLap V 0 (k • f) x = k • covLap V 0 f x := by
  have lin (g : BoxSpace → ℂ) (X : BoxSpace → BoxSpace) :
      cd 0 (k • g) X = k • cd 0 g X := by
    funext y
    simp [cd, cov, fderiv_const_smul_field]
  simp [covLap, lin, Finset.smul_sum]

/-- On an ellipsoid of radius ε/s, a scalar bounded by Cε² with frame
Laplacian bounded by Cs² and gradient bounded by Cs has center gradient O(εs). -/
theorem scalar_interpolation {τ N C : ℝ} {q : BoxFrame} (b : FrameBounds τ q N)
    (ht : 0 < τ) (hC : 1 ≤ C) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ (ε s : ℝ) (f : BoxSpace → ℂ) (p : BoxSpace),
      let P := place p (ε/s) (frameMap τ q p)
      0 < ε → ε ≤ 1 → 1 ≤ s → p ∈ region → MapsTo P (ball 0 2) region →
      ContDiffOn ℝ ∞ f wideBox →
      (∀ z, ‖z‖ ≤ 1 → ‖f (P z)‖ ≤ C*ε^2 ∧ ‖cdMap 0 f (P z)‖ ≤ C*s ∧
        ‖covLap (vec τ q) 0 f (P z)‖ ≤ C*s^2) →
      ‖cdMap 0 f p‖ ≤ J*ε*s := by
  obtain ⟨D,hD,est⟩ := scaled_scalar_estimate b ht hC
  refine ⟨D*(1+C), one_le_mul_of_one_le_of_one_le hD (by linarith), ?_⟩
  intro ε s f p P hε hε₁ hs hp him hf data
  have hs₀ : 0 < s := by linarith
  have hsc : (ε/s)*s = ε := div_mul_cancel₀ _ hs₀.ne'
  let k := (ε^2)⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  have hnorm (a : ℂ) : ‖k • a‖ = k*‖a‖ := by rw [norm_smul, Real.norm_of_nonneg hk.le]
  have hdiff (x : BoxSpace) : ‖cdMap 0 (k • f) x‖ = k*‖cdMap 0 f x‖ := by
    rw [scalar_map_smul, norm_smul, Real.norm_of_nonneg hk.le]
  have hmul : k*ε^2 = 1 := inv_mul_cancel₀ (by positivity)
  have hC₀ : 0 ≤ C := by linarith
  have hG : 0 ≤ k*(C*s) := by positivity
  have h := est p s (ε/s) (k*(C*s)) 0 (k • f) hp hs (div_pos hε hs₀)
    (hsc.trans_le hε₁) hG him contDiffOn_const (contDiffOn_const.smul hf)
    (fun x _ v w => by simp [curv]; positivity) (by
      intro z hz
      obtain ⟨r,d,l⟩ := data z hz
      rw [Pi.smul_apply, hnorm, hdiff, scalar_lap_smul, hnorm]
      refine ⟨(mul_le_mul_of_nonneg_left r hk.le).trans_eq ?_,
        mul_le_mul_of_nonneg_left d hk.le, (mul_le_mul_of_nonneg_left l hk.le).trans ?_⟩
      · linear_combination C*hmul
      · have h₁ : 0 ≤ s*(k*(C*s)) := mul_nonneg hs₀.le hG
        nlinarith only [mul_le_mul_of_nonneg_right hC h₁, mul_nonneg hC₀ (sq_nonneg s)])
  rw [hdiff, hsc] at h
  have hx : ε * (ε/s * (k * (C*s))) = C := by
    field_simp
    linear_combination hmul
  rw [hx] at h
  have hscaled := mul_le_mul_of_nonneg_right h (mul_nonneg hε.le hs₀.le)
  have hid : ε / s * (k * ‖cdMap 0 f p‖) * (ε*s) = ‖cdMap 0 f p‖ := by
    field_simp
    linear_combination ‖cdMap 0 f p‖ * hmul
  linarith only [hscaled, hid]

private theorem frame_place_mem_box {τ N ρ ε s : ℝ} {q : BoxFrame} (b : FrameBounds τ q N)
    (hρ : ρ < 1) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hs : 1 ≤ s)
    (hsρ : 4*N/(1-ρ) ≤ s) {p : BoxSpace} (hp : ‖p‖ ≤ ρ) :
    MapsTo (place p (ε/s) (frameMap τ q p)) (ball 0 2) box := by
  have hs₀ : 0 < s := by linarith
  have hn : 0 ≤ N := by linarith [b.one]
  have hp' : p ∈ region := mem_ball_zero_iff.mpr (by linarith)
  have hreach : 2*(ε/s)*N ≤ (1-ρ)/2 := by
    have h := (div_le_iff₀ (by linarith : 0 < 1-ρ)).mp hsρ
    have h' := mul_le_mul_of_nonneg_right hε₁ hn
    field_simp
    nlinarith only [h,h']
  intro z hz
  have h := place_sub_le (p := p) (b.direct p hp') (div_pos hε hs₀).le z
  rw [box_ball, mem_ball_zero_iff]
  have hz' := (mem_ball_zero_iff.mp hz).le
  have tri := norm_add_le (place p (ε/s) (frameMap τ q p) z - p) p
  rw [sub_add_cancel] at tri
  linarith only [tri, h, hp, hρ, hreach,
    mul_le_mul_of_nonneg_left hz' (mul_nonneg (div_pos hε hs₀).le hn)]

/-- If the first component has modulus at least 1−ε² on the open unit box,
its squared modulus has derivative O(εs) on every fixed smaller box at coupling s². -/
theorem near_unit_modulus_gradient (τ : ℝ) (q : BoxFrame) (K ρ : ℝ)
    (ht : 0 < τ) (hK : 0 < K) (hρ : ρ < 1) :
    ∃ J S : ℝ, 1 ≤ J ∧ 1 ≤ S ∧ ∀ (ε s : ℝ) (u : Field),
      0 < ε → ε ≤ 1 → S ≤ s → 1 ≤ ε*s → FieldEquations τ q K (s^2) u →
      (∀ x ∈ box, 1-ε^2 ≤ ‖u.α x‖) → ∀ p : BoxSpace, ‖p‖ ≤ ρ →
      ‖cdMap 0 (defect u.α) p‖ ≤ J*ε*s := by
  obtain ⟨N,b⟩ := frame_bounds ht q
  obtain ⟨P,hP,point⟩ := square_estimates b ht hK
  obtain ⟨G,hG,grad⟩ := gradient_bounds τ q K ht hK
  let U := max 1 K * (P+1)
  let D := 2*P*G
  let B := 2*P*(P*(1+G)) + 6*(G*N)^2
  let C := max 1 (max U (max D B))
  have hC : 1 ≤ C := le_max_left ..
  have uC : U ≤ C := (le_max_left ..).trans (le_max_right ..)
  have dC : D ≤ C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have bC : B ≤ C := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hP₀ : 0 ≤ P := by linarith
  have hG₀ : 0 ≤ G := by linarith
  have hN₀ : 0 ≤ N := by linarith [b.one]
  obtain ⟨J,hJ,est⟩ := scalar_interpolation b ht hC
  refine ⟨J, max 1 (4*N/(1-ρ)), hJ, le_max_left .., ?_⟩
  intro ε s u hε hε₁ hs' hεs hu near p hp
  have hs : 1 ≤ s := (le_max_left ..).trans hs'
  have hs₀ : 0 < s := by linarith
  have him := frame_place_mem_box b hρ hε hε₁ hs ((le_max_right ..).trans hs') hp
  have br : box ⊆ region := by rw [box_ball]; exact ball_subset_ball (by norm_num)
  have hp' : p ∈ region := mem_ball_zero_iff.mpr (by linarith)
  apply est ε s (defect u.α) p hε hε₁ hs hp' (fun z hz => br (him hz)) (defect_smooth hu.1)
  intro z hz
  let x := place p (ε/s) (frameMap τ q p) z
  have hx : x ∈ box := him (mem_ball_zero_iff.mpr (by linarith))
  have hr := br hx
  have hw := region_wide hr
  have e := point s u hs hu x hr
  have g := max_le_iff.mp (grad s u hs hu x hx)
  have hb : ‖cdMap u.A u.β x‖ ≤ G*s :=
    (show ‖cdMap u.A u.β x‖ ≤ s*‖cdMap u.A u.β x‖ by
      simpa using mul_le_mul_of_nonneg_right hs (norm_nonneg (cdMap u.A u.β x))).trans g.2
  have hn := e.alpha
  change ‖defect u.α x‖ ≤ _ ∧ ‖cdMap 0 (defect u.α) x‖ ≤ _ ∧
    ‖covLap (vec τ q) 0 (defect u.α) x‖ ≤ _
  constructor
  · have scale : 1 ≤ ε^2*s^2 := by
      simpa only [one_pow, mul_pow] using pow_le_pow_left₀ zero_le_one hεs 2
    have up : ‖u.α x‖ ≤ 1 + K*ε^2 := by
      apply (hu.2.2.2 x hw).1.trans
      apply add_le_add_right
      apply (div_le_iff₀ (sq_pos_of_pos hs₀)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left scale hK.le]
    have err : |‖u.α x‖-1| ≤ max 1 K * ε^2 := abs_le.mpr
      ⟨by linarith only [near x hx, mul_le_mul_of_nonneg_right (le_max_left 1 K) (sq_nonneg ε)],
       by linarith only [up, mul_le_mul_of_nonneg_right (le_max_right 1 K) (sq_nonneg ε)]⟩
    rw [defect_eq, Complex.norm_real, Real.norm_eq_abs,
      show ‖u.α x‖^2-1 = (‖u.α x‖-1)*(‖u.α x‖+1) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ ‖u.α x‖ + 1 by positivity)]
    calc
      _ ≤ (max 1 K * ε^2)*(P+1) := by gcongr
      _ = U*ε^2 := by dsimp [U]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right uC (sq_nonneg ε)
  constructor
  · apply (defect_gradient_le u.A
      ((hu.1.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp))).trans
    calc
      _ ≤ 2*P*(G*s) := by gcongr; exact g.1
      _ = D*s := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right dC hs₀.le
  · have l := (e.lap (G*s) (by positivity) g.1 hb).1
    have sl : ‖covLap (vec τ q) u.A u.α x‖ ≤ (P*(1+G))*s^2 := by
      apply l.trans
      have s₂ : s ≤ s^2 := by nlinarith only [mul_le_mul_of_nonneg_right hs hs₀.le]
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s₂ hG₀) hP₀]
    apply (defect_laplacian_le hu.2.2.1 hu.1 (vec_smooth τ q) hw (b.vec_le hr)).trans
    calc
      _ ≤ 2*P*((P*(1+G))*s^2) + 6*((G*s)*N)^2 := by
        gcongr
        exact g.1
      _ = B*s^2 := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right bC (sq_nonneg s)

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnit
