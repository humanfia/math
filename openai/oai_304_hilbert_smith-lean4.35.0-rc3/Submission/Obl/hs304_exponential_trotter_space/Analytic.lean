import Submission.Obl.hs304_exponential_trotter_space.Refinement

namespace Submission.Obl.hs304_exponential_trotter_space

open Filter
open scoped Topology

variable {G : Type*} [Group G]

theorem SpeedLE.mono {l : GroupNorm G} {φ : ℝ → G} {L L' : ℝ}
    (hφ : SpeedLE l φ L) (hL : L ≤ L') : SpeedLE l φ L' := by
  intro t
  exact (hφ t).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg t))

theorem OneParam.div_pow {φ : ℝ → G} (hφ : OneParam φ) (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    φ (t / (n : ℝ)) ^ n = φ t := by
  rw [← hφ.map_nat_mul]
  congr 1
  field_simp

theorem trotterCauchyStatement (l : GroupNorm G) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hcomm : CommEstimate l R C) :
    TrotterCauchyStatement l := by
  intro L τ
  let A := |L| * |τ|
  have hA : 0 ≤ A := mul_nonneg (abs_nonneg L) (abs_nonneg τ)
  have hevent : ∀ᶠ n : ℕ in atTop, A / (n : ℝ) < R :=
    (tendsto_const_div_atTop_nhds_zero_nat A).eventually (gt_mem_nhds hR)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨C * A ^ 2 * Real.exp (4 * max C (2 / R) * A), N, ?_⟩
  intro φ ψ hφ hψ hspeedφ hspeedψ t ht n m hn hn0 hm0
  exact trotter_refinement_le l hR hC hcomm φ ψ hφ hψ (abs_nonneg L)
    (hspeedφ.mono (le_abs_self L)) (hspeedψ.mono (le_abs_self L)) t hA
    (mul_le_mul_of_nonneg_left (ht.trans (le_abs_self τ)) (abs_nonneg L))
    n m hn0 hm0 (hN n hn)

theorem trotterTangentStatement (l : GroupNorm G) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hcomm : CommEstimate l R C) :
    TrotterTangentStatement l := by
  intro L
  let B := |L|
  let K := max C (2 / R)
  let τ₀ := R / (2 * (B + 1))
  have hB : 0 ≤ B := abs_nonneg L
  have hK : 0 ≤ K := le_trans hC (le_max_left _ _)
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; positivity
  have hτR : 2 * (B + 1) * τ₀ = R := by
    dsimp [τ₀]
    field_simp
  have hBτ : B * τ₀ < R := by nlinarith [mul_nonneg hB hτ₀.le]
  refine ⟨C * B ^ 2 * Real.exp (4 * K * B * τ₀), τ₀, hτ₀, ?_⟩
  intro φ ψ hφ hψ hspeedφ hspeedψ t ht n hn
  have htime : B * |t| < R :=
    (mul_le_mul_of_nonneg_left ht hB).trans_lt hBτ
  have h := trotter_refinement_le l hR hC hcomm φ ψ hφ hψ hB
    (hspeedφ.mono (le_abs_self L)) (hspeedψ.mono (le_abs_self L)) t
    (mul_nonneg hB (abs_nonneg t)) le_rfl 1 n (by decide) hn (by simpa using htime)
  have hstart : trotter φ ψ t 1 = φ t * ψ t := by simp [trotter]
  simp only [one_mul, Nat.cast_one, div_one, hstart] at h
  rw [norm_symm] at h
  have hexp : Real.exp (4 * K * (B * |t|)) ≤ Real.exp (4 * K * B * τ₀) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ 4 * K * B by positivity)
    nlinarith only [hmul]
  calc
    _ ≤ C * (B * |t|) ^ 2 * Real.exp (4 * K * (B * |t|)) := h
    _ ≤ C * (B * |t|) ^ 2 * Real.exp (4 * K * B * τ₀) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hC (sq_nonneg _))
    _ = (C * B ^ 2 * Real.exp (4 * K * B * τ₀)) * t ^ 2 := by
      simp only [mul_pow, sq_abs]
      ring

theorem eqOfTangentStatement (l : GroupNorm G) {R C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hcomm : CommEstimate l R C) :
    EqOfTangentStatement l := by
  intro θ θ' hθ hθ' L hspeed M s₀ hs₀ herror
  let B := |L|
  let D := |M|
  let K := max C (2 / R)
  have hB : 0 ≤ B := abs_nonneg L
  have hD : 0 ≤ D := abs_nonneg M
  have hK : 0 ≤ K := le_trans hC (le_max_left _ _)
  have hspeed' : SpeedLE l θ' B := hspeed.mono (le_abs_self L)
  funext t
  have hsmall : ∀ᶠ n : ℕ in atTop, |t| / (n : ℝ) < s₀ :=
    (tendsto_const_div_atTop_nhds_zero_nat |t|).eventually (gt_mem_nhds hs₀)
  have hsmall' : ∀ᶠ n : ℕ in atTop, B * |t| / (n : ℝ) < R :=
    (tendsto_const_div_atTop_nhds_zero_nat (B * |t|)).eventually (gt_mem_nhds hR)
  have hbound : ∀ᶠ n : ℕ in atTop,
      l ((θ t)⁻¹ * θ' t) ≤ (Real.exp (K * B * |t|) * D * t ^ 2) / (n : ℝ) := by
    filter_upwards [hsmall, hsmall', eventually_gt_atTop (0 : ℕ)] with n hnsmall hnsmall' hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn'
    let u := t / (n : ℝ)
    have hu : |u| = |t| / (n : ℝ) := by
      dsimp [u]
      rw [abs_div, abs_of_pos hn']
    have husmall : |u| ≤ s₀ := hu ▸ hnsmall.le
    have hy : l (θ' u) < R := by
      calc
        _ ≤ B * |u| := hspeed' u
        _ = B * |t| / (n : ℝ) := by rw [hu]; ring
        _ < R := hnsmall'
    have hscale : (n : ℝ) * l (θ' u) ≤ B * |t| := by
      calc
        _ ≤ (n : ℝ) * (B * |u|) := mul_le_mul_of_nonneg_left (hspeed' u) hn'.le
        _ = B * |t| := by rw [hu]; field_simp
    have hexp : Real.exp ((n : ℝ) * K * l (θ' u)) ≤ Real.exp (K * B * |t|) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hscale hK
      nlinarith only [hmul]
    have herr : l ((θ u)⁻¹ * θ' u) ≤ D * u ^ 2 :=
      (herror u husmall).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg u))
    have hp := norm_pow_difference_exp l hR hcomm (x := θ u) hy n
    have hθt : θ u ^ n = θ t := hθ.div_pow t (Nat.ne_of_gt hn)
    have hθ't : θ' u ^ n = θ' t := hθ'.div_pow t (Nat.ne_of_gt hn)
    rw [hθt, hθ't] at hp
    calc
      _ ≤ (n : ℝ) * Real.exp ((n : ℝ) * K * l (θ' u)) * l ((θ u)⁻¹ * θ' u) := hp
      _ ≤ (n : ℝ) * Real.exp (K * B * |t|) * (D * u ^ 2) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hexp hn'.le
        · exact herr
        · exact apply_nonneg l _
        · positivity
      _ = (Real.exp (K * B * |t|) * D * t ^ 2) / (n : ℝ) := by
        dsimp [u]
        field_simp
  have hzero : l ((θ t)⁻¹ * θ' t) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (Real.exp (K * B * |t|) * D * t ^ 2)) hbound
  exact inv_mul_eq_one.mp (eq_one_of_map_eq_zero l (le_antisymm hzero (apply_nonneg l _)))

end Submission.Obl.hs304_exponential_trotter_space
