import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ModulusInterpolation

/-! # The full covariant derivative of the first component near unit modulus -/

noncomputable section

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnit

open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__interiorSpinorGradients
open Submission.Obl.Weinstein__smallCurvaturePrimitive (box_ball)
open Complex Metric Set
open scoped ContDiff Topology ComplexConjugate

private theorem horizontal_bound (a x y : ℂ) {U B D : ℝ} (ha : 1/2 ≤ ‖a‖) (hu : ‖a‖ ≤ U)
    (hE : ‖x + I*y‖ ≤ B) (hX : ‖conj x*a + conj a*x‖ ≤ D)
    (hY : ‖conj y*a + conj a*y‖ ≤ D) :
    ‖x‖ ≤ 2*(D+U*B) ∧ ‖y‖ ≤ 2*(D+U*B) := by
  let E := x + I*y
  let F := x - I*y
  have proj : conj a*F = (conj x*a + conj a*x) - I*(conj y*a + conj a*y) - a*conj E := by
    simp [E,F]; ring
  have hplus : ‖conj a*E‖ ≤ U*B := by
    rw [norm_mul, norm_conj]; exact mul_le_mul hu hE (norm_nonneg _) ((norm_nonneg a).trans hu)
  have hminus : ‖conj a*F‖ ≤ 2*D+U*B := by
    rw [proj]
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · apply (norm_sub_le _ _).trans
      rw [norm_mul, norm_I, one_mul]
      linarith
    · simpa [norm_mul, norm_conj] using hplus
  have hx : conj a*E + conj a*F = 2*conj a*x := by dsimp [E,F]; ring
  have hy : conj a*E - conj a*F = 2*conj a*(I*y) := by dsimp [E,F]; ring
  have n₁ := (norm_add_le (conj a*E) (conj a*F)).trans (add_le_add hplus hminus)
  have n₂ := (norm_sub_le (conj a*E) (conj a*F)).trans (add_le_add hplus hminus)
  rw [hx] at n₁
  rw [hy] at n₂
  simp only [norm_mul, Complex.norm_ofNat, norm_conj, norm_I, one_mul] at n₁ n₂
  constructor
  · nlinarith only [n₁, mul_le_mul_of_nonneg_right ha (norm_nonneg x)]
  · nlinarith only [n₂, mul_le_mul_of_nonneg_right ha (norm_nonneg y)]

/-- The two Dirac rows reconstruct all phase derivatives from the modulus
derivatives and the bounded first derivatives of the second spinor component. -/
theorem near_unit_spinor_gradient (τ : ℝ) (q : BoxFrame) (K ρ : ℝ)
    (ht : 0 < τ) (hK : 0 < K) (hρ : ρ < 1) :
    ∃ A S : ℝ, 1 ≤ A ∧ 1 ≤ S ∧ ∀ (ε s : ℝ) (u : Field),
      0 < ε → ε ≤ 1/2 → S ≤ s → 1 ≤ ε*s → FieldEquations τ q K (s^2) u →
      (∀ x ∈ box, 1-ε^2 ≤ ‖u.α x‖) → ∀ p : BoxSpace, ‖p‖ ≤ ρ →
      ‖cdMap u.A u.α p‖ ≤ A*ε*s := by
  obtain ⟨N,b⟩ := frame_bounds ht q
  obtain ⟨G,hG,grad⟩ := gradient_bounds τ q K ht hK
  obtain ⟨J,S,hJ,hS,modulus⟩ := near_unit_modulus_gradient τ q K ρ ht hK hρ
  let B := K+2*G*N
  let C := B+2*(J*N+(1+K)*B)
  have N₀ : 0 ≤ N := by linarith [b.one]
  have G₀ : 0 ≤ G := by linarith
  have J₀ : 0 ≤ J := by linarith
  have B₀ : 0 ≤ B := by dsimp [B]; positivity
  have C₀ : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨max 1 (3*N*C),S,le_max_left ..,hS,?_⟩
  intro ε s u hε hε₁ hs hεs hu near p hp
  have hs₁ := hS.trans hs
  have hs₀ : 0 < s := by linarith
  have hε₀ := hε.le
  have hbox : p ∈ box := by rw [box_ball]; exact mem_ball_zero_iff.mpr (hp.trans_lt hρ)
  have hr : p ∈ region := mem_ball_zero_iff.mpr (by linarith)
  have hw := region_wide hr
  have v := hu.2.2.2 p hw
  let α (i : Fin 3) := cov u.A u.α p (vec τ q i p)
  let β (i : Fin 3) := cov u.A u.β p (vec τ q i p)
  have mb := modulus ε s u hε (by linarith) hs hεs hu near p hp
  have betaG : ‖cdMap u.A u.β p‖ ≤ G := by
    apply le_of_mul_le_mul_left (a := s) _ hs₀
    simpa [mul_comm s G] using (max_le_iff.mp (grad s u hs₁ hu p hbox)).2
  have βb (i : Fin 3) : ‖β i‖ ≤ G*N := by
    change ‖cov u.A u.β p (vec τ q i p)‖ ≤ _
    rw [← cdMap_apply]
    exact ((cdMap u.A u.β p).le_opNorm (vec τ q i p)).trans
      (mul_le_mul betaG (b.vec_le hr i) (norm_nonneg _) G₀)
  have ab : ‖u.α p‖ ≤ 1+K := v.1.trans (add_le_add_right
    (div_le_self hK.le (one_le_pow₀ hs₁ (n := 2))) 1)
  have ah : 1/2 ≤ ‖u.α p‖ := by
    nlinarith only [near p hbox, mul_le_mul_of_nonneg_left hε₁ hε₀, hε₁]
  have tg : I*α 0 = diracTop τ q u p + β 1 - I*β 2 := by
    change I*α 0 = (I*α 0-β 1+I*β 2)+β 1-I*β 2
    ring
  have bg : α 1 + I*α 2 = diracBot τ q u p + I*β 0 := by
    change α 1+I*α 2 = (α 1+I*α 2-I*β 0)+I*β 0
    ring
  have tbound : ‖α 0‖ ≤ B := by
    have l := norm_sub_le (diracTop τ q u p + β 1) (I*β 2)
    rw [← tg, norm_mul, norm_I, one_mul, norm_mul, norm_I, one_mul] at l
    dsimp [B]
    linarith only [l, norm_add_le (diracTop τ q u p) (β 1), v.2.2.1, βb 1, βb 2]
  have bbound : ‖α 1+I*α 2‖ ≤ B := by
    rw [bg]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_I, one_mul]
    dsimp [B]
    linarith only [v.2.2.2.1, βb 0, mul_nonneg G₀ N₀]
  have dif (i : Fin 3) :
      ‖conj (α i)*u.α p + conj (u.α p)*α i‖ ≤ J*ε*s*N := by
    rw [← defect_derivative u.A
      ((hu.1.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp))]
    have app : cdMap 0 (defect u.α) p (vec τ q i p) = fderiv ℝ (defect u.α) p (vec τ q i p) := by
      simp [cdMap]
    rw [← app]
    exact ((cdMap 0 (defect u.α) p).le_opNorm _).trans
      (mul_le_mul mb (b.vec_le hr i) (norm_nonneg _) (by positivity))
  obtain ⟨hx,hy⟩ := horizontal_bound _ _ _ ah ab bbound (dif 1) (dif 2)
  have bt : B ≤ C*ε*s := by
    have BC : B ≤ C := le_add_of_nonneg_right (by positivity)
    nlinarith only [BC, mul_le_mul_of_nonneg_left hεs C₀]
  have bh : 2*(J*ε*s*N + (1+K)*B) ≤ C*ε*s := by
    dsimp [C]
    nlinarith only [mul_le_mul_of_nonneg_left hεs (show 0 ≤ (1+K)*B by positivity),
      mul_nonneg B₀ (mul_nonneg hε₀ hs₀.le)]
  have ax (i : Fin 3) : ‖cdMap u.A u.α p (vec τ q i p)‖ ≤ C*ε*s := by
    rw [cdMap_apply]
    change ‖α i‖ ≤ _
    fin_cases i
    · exact tbound.trans bt
    · exact hx.trans bh
    · exact hy.trans bh
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply (b.from_axes ht hr _ (by positivity) ax w).trans
  have h := mul_le_mul_of_nonneg_right (le_max_right 1 (3*N*C)) (mul_nonneg (mul_nonneg hε₀ hs₀.le) (norm_nonneg w))
  linarith only [h]

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnit
