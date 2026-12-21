import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData
import Submission.Lib.K4ChartLifting.NormPriorForm
import Submission.Lib.K4ChartLifting.NormAngular

/-!
The literal atlas frame, enlarged by four times its slack, is the affine
normalization used for the plank mesh. Its size estimates come from the
accepted chart-lifting bounds; the whole assigned line has bounded start and
velocity in this very frame.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4ChartLifting

noncomputable section

def dyadicFrame (T : ℕ) (j : Fin (2 ^ T)) (c u : Plane)
    (D : Matrix (Fin 2) (Fin 2) ℝ) : Frame where
  t₀ := (j : ℝ) / (2 : ℝ) ^ T
  q := 1 / (2 : ℝ) ^ T
  c := c
  u := u
  D := D

/-- Apply the accepted normalization estimates to a literal dyadic frame. -/
theorem dyadicFrame_sizes {N : ℝ} {M T : ℕ} (j : Fin (2 ^ T))
    (c u : Plane) (D : Matrix (Fin 2) (Fin 2) ℝ) (hN : 1 ≤ N)
    (hD : IsUnit D.det) (hcu : ‖c‖ + ‖u‖ ≤ N ^ M)
    (hDi : (∑ i : Fin 2, ∑ k : Fin 2, |D⁻¹ i k|) ≤ N ^ M)
    (hDs : (∑ i : Fin 2, ∑ k : Fin 2, |D i k|) ≤ N ^ M)
    (hT : (2 : ℝ) ^ T ≤ N ^ M) :
    (dyadicFrame T j c u D).normBound ≤ 16 * N ^ (2 * M) ∧
      |(dyadicFrame T j c u D).normMatrix.det|⁻¹ ≤ N ^ (7 * M) := by
  let sys : ChartSystem 1 T := {
    count := 1, world := fun _ => 0, block := fun _ => j,
    center := fun _ => c, speed := fun _ => u, frame := fun _ => D,
    test := fun _ => 0, assignment := fun _ => ∅, event := fun _ => ∅ }
  exact ⟨sys.normBound_le 0 hN hcu hDi,
    sys.abs_det_normMatrix_inv_le 0 hD hN hT hDs⟩

theorem real_smul_matrix_inv (k : ℝ) (hk : k ≠ 0)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (hD : IsUnit D.det) :
    (k • D)⁻¹ = k⁻¹ • D⁻¹ := by
  letI : Invertible k := invertibleOfNonzero hk
  simpa only [invOf_eq_inv] using Matrix.inv_smul D k hD

def AtlasData.plankFrame {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (N α : ℝ) (v : Fin a.n) : Frame where
  t₀ := (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level
  q := 1 / (2 : ℝ) ^ p.T a.level
  c := a.center v
  u := a.velocity v
  D := (4 * N ^ α) • a.frame v

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- The atlas clock has a fixed natural power budget, independent of the
potential coefficients, intercept class and subsequent source cuts. -/
theorem AtlasData.Valid.clock_power_budget (hN : 1 ≤ N) (hκ₁ : 0 ≤ κ₁) (hL : 0 ≤ L) :
    (2 : ℝ) ^ p.T a.level ≤ N ^ ⌈(κ₁ + |δ₀|) * L⌉₊ := by
  have hsi : s a.level ≤ 1 := ha.2.2.1.trans (by norm_num)
  have hexp : (κ₁ * s a.level + δ₀) * L ≤ (κ₁ + |δ₀|) * L :=
    mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self δ₀]) hL
  calc
    _ ≤ N ^ ((κ₁ * s a.level + δ₀) * L) := (hp.level_bounds a.level ha.1).2.2.2.1
    _ ≤ N ^ (⌈(κ₁ + |δ₀|) * L⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (hexp.trans (Nat.le_ceil _))
    _ = N ^ ⌈(κ₁ + |δ₀|) * L⌉₊ := Real.rpow_natCast _ _

include hp ha in
set_option maxRecDepth 4096 in
/-- Both normalization budgets are fixed powers of the original resolution.
Only the original clock's upper exponent is needed; no selected mass enters. -/
theorem AtlasData.Valid.plankFrame_sizes (hN : 2 ≤ N) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {MT : ℕ} (hT : (2 : ℝ) ^ p.T a.level ≤ N ^ MT) (v : Fin a.n) :
    let F := a.plankFrame N α v
    let M := Mf + MT + 3
    0 < F.q ∧ IsUnit F.D.det ∧
      F.normBound ≤ N ^ (7 * M + 4) ∧ |F.normMatrix.det|⁻¹ ≤ N ^ (7 * M + 4) := by
  let M := Mf + MT + 3
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hnα : 1 ≤ N ^ α := Real.one_le_rpow hN1 hα0
  have hnα' : N ^ α ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 hα1
  have hk : 0 < 4 * N ^ α := by positivity
  have hk1 : 1 ≤ 4 * N ^ α := by linarith
  have hkinv : (4 * N ^ α)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hkpow : 4 * N ^ α ≤ N ^ 3 := by
    have hsq : 4 ≤ N ^ 2 := by nlinarith
    calc
      4 * N ^ α ≤ 4 * N := mul_le_mul_of_nonneg_left hnα' (by norm_num)
      _ ≤ N ^ 2 * N := mul_le_mul_of_nonneg_right hsq hN0.le
      _ = N ^ 3 := by ring
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2.1
  have hdet : IsUnit (a.frame v).det := isUnit_iff_ne_zero.mpr hc.1
  have hinv := real_smul_matrix_inv (4 * N ^ α) hk.ne' (a.frame v) hdet
  have hdet' : IsUnit (((4 * N ^ α) • a.frame v).det) := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hk.ne') hdet.ne_zero
  have hsum0 : 0 ≤ ∑ i : Fin 2, ∑ k : Fin 2, |a.frame v i k| := by positivity
  have hsumi0 : 0 ≤ ∑ i : Fin 2, ∑ k : Fin 2, |(a.frame v)⁻¹ i k| := by positivity
  have hsumbudget :
      (∑ i : Fin 2, ∑ k : Fin 2, |a.frame v i k|) +
        (∑ i : Fin 2, ∑ k : Fin 2, |(a.frame v)⁻¹ i k|) ≤ N ^ Mf := by
    simpa only [Finset.sum_add_distrib] using hc.2.2.1
  have hDi : (∑ i : Fin 2, ∑ k : Fin 2, |((4 * N ^ α) • a.frame v)⁻¹ i k|) ≤ N ^ M := by
    rw [hinv]
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul,
      abs_inv, abs_of_pos hk, ← Finset.mul_sum]
    exact (mul_le_of_le_one_left hsumi0 hkinv).trans
      ((by linarith : (∑ i : Fin 2, ∑ k : Fin 2, |(a.frame v)⁻¹ i k|) ≤ N ^ Mf).trans
        (pow_le_pow_right₀ hN1 (by dsimp [M]; omega)))
  have hDs : (∑ i : Fin 2, ∑ k : Fin 2, |((4 * N ^ α) • a.frame v) i k|) ≤ N ^ M := by
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hk, ← Finset.mul_sum]
    calc
      _ ≤ N ^ 3 * N ^ Mf := mul_le_mul hkpow (by linarith) hsum0 (by positivity)
      _ = N ^ (Mf + 3) := by rw [← pow_add]; congr 1; omega
      _ ≤ N ^ M := pow_le_pow_right₀ hN1 (by dsimp [M]; omega)
  have hbin : p.bin (a.original v) < 2 ^ p.T a.level := by
    rw [← (ha.2.2.2.2.2.2.2.2.1 v).1]
    exact hp.label_bin (a.original v)
  have hsize := dyadicFrame_sizes (N := N) (M := M) ⟨_, hbin⟩
    (a.center v) (a.velocity v) ((4 * N ^ α) • a.frame v) hN1 hdet'
    (hc.2.1.trans (pow_le_pow_right₀ hN1 (by dsimp [M]; omega))) hDi hDs
    (hT.trans (pow_le_pow_right₀ hN1 (by dsimp [M]; omega)))
  refine ⟨by dsimp [AtlasData.plankFrame]; positivity, hdet', ?_, ?_⟩
  · change (dyadicFrame _ ⟨_, hbin⟩ _ _ _).normBound ≤ _
    apply hsize.1.trans
    calc
      16 * N ^ (2 * M) ≤ N ^ 4 * N ^ (2 * M) :=
        mul_le_mul_of_nonneg_right ((show (16 : ℝ) ≤ 2 ^ 4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN 4)) (by positivity)
      _ = N ^ (2 * M + 4) := by rw [← pow_add]; congr 1; omega
      _ ≤ N ^ (7 * M + 4) := pow_le_pow_right₀ hN1 (by omega)
  · exact hsize.2.trans (pow_le_pow_right₀ hN1 (by omega))

include ha in
/-- The same literal enlarged frame puts every original assigned trajectory
inside the bounded line universe used by the plank theorem, for its whole
clock block. No duration pruning or later source selection is used. -/
theorem AtlasData.Valid.plankFrame_lines (hN : 0 < N) (v : Fin a.n)
    (l : Trajectory) (hl : l ∈ a.assigned v) :
    (∀ τ ∈ Icc (0 : ℝ) 1,
      ‖planarPoint ((a.plankFrame N α v).normTraj l) τ‖ ≤ 1 / 4) ∧
      ‖Submission.Lib.K4ChartLifting.velocity ((a.plankFrame N α v).normTraj l)‖ ≤ 1 / 2 := by
  let F := a.plankFrame N α v
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2.1
  have hdet : IsUnit (a.frame v).det := isUnit_iff_ne_zero.mpr hc.1
  have hna : 0 < N ^ α := Real.rpow_pos_of_pos hN _
  have hk : 0 < 4 * N ^ α := by positivity
  have hinv := real_smul_matrix_inv (4 * N ^ α) hk.ne' (a.frame v) hdet
  have hq : 0 < F.q := by dsimp [F, AtlasData.plankFrame]; positivity
  have hend : F.t₀ + F.q = ((p.bin (a.original v) : ℝ) + 1) /
      (2 : ℝ) ^ p.T a.level := by
    dsimp [F, AtlasData.plankFrame]
    ring
  have hfit : ∀ t ∈ Icc F.t₀ (F.t₀ + F.q),
      ‖Matrix.toEuclideanLin F.D⁻¹ (planarPoint l t - F.c - t • F.u)‖ ≤ 1 / 4 := by
    intro t ht
    rw [hend] at ht
    have hh := (((hc.2.2.2.2.2.2.2.2.2.1 l hl).2.2 t ht).1)
    change ‖Matrix.toEuclideanLin (a.frame v)⁻¹
      (planarPoint l t - a.center v - t • a.velocity v)‖ ≤ N ^ α at hh
    change ‖Matrix.toEuclideanLin ((4 * N ^ α) • a.frame v)⁻¹
      (planarPoint l t - a.center v - t • a.velocity v)‖ ≤ _
    simp only [hinv, map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hk)]
    calc
      _ ≤ (4 * N ^ α)⁻¹ * N ^ α := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 1 / 4 := by field_simp
  have hnorm (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖planarPoint (F.normTraj l) τ‖ ≤ 1 / 4 :=
    F.norm_planar_normTraj_le hq l hfit τ hτ
  refine ⟨hnorm, ?_⟩
  rw [velocity_eq_sub]
  have hzero := hnorm 0 ⟨le_rfl, zero_le_one⟩
  have hone := hnorm 1 ⟨zero_le_one, le_rfl⟩
  have hzero' : ‖Submission.Lib.K4ChartLifting.planarPoint
      ((a.plankFrame N α v).normTraj l) 0‖ ≤ 1 / 4 := hzero
  have hone' : ‖Submission.Lib.K4ChartLifting.planarPoint
      ((a.plankFrame N α v).normTraj l) 1‖ ≤ 1 / 4 := hone
  exact (norm_sub_le _ _).trans (by linarith only [hzero', hone'])

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
