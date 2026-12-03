import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Submission.Obl.k4_horizontal_supercritical_rate_candidates

/-- Three nearby depths, with margins for supercritical projection and the
wide-interval argument. The choices do not depend on a requested loss. -/
structure SupercriticalDepths (κ d U e₀ : ℝ) where
  s₀ : ℝ
  s : ℝ
  u : ℝ
  v : ℝ
  s₀_pos : 0 < s₀
  s₀_reconstruction : 100 * s₀ < e₀
  s₀_lt_s : s₀ < s
  u_pos : 0 < u
  v_pos : 0 < v
  v_lt_u : v < u
  v_matching : v < (1 - d) * u / 4
  terminal_lt_U : s + u < U
  terminal_near : s + u < 3 * s₀ / 2
  projection_margin : s + u < 2 * κ * s₀
  transverse_margin : (10 / (1 - d) + 3) * u < 2 * κ * (s - s₀)
  horizontal_margin : (10 / (1 - d) + 3) * u < κ * s

theorem exists_supercriticalDepths {κ d U e₀ : ℝ}
    (hκ : 0 < κ) (hcrit : 1 < 2 * κ) (hd : 0 ≤ d) (hd1 : d < 1)
    (hU : 0 < U) (he₀ : 0 < e₀) : Nonempty (SupercriticalDepths κ d U e₀) := by
  let s₀ := min (U / 4) (e₀ / 200)
  have hs₀ : 0 < s₀ := lt_min (by positivity) (by positivity)
  have hs₀U : s₀ ≤ U / 4 := min_le_left _ _
  have hs₀e : s₀ ≤ e₀ / 200 := min_le_right _ _
  let B := min (s₀ / 2) ((2 * κ - 1) * s₀)
  have hB : 0 < B := lt_min (by positivity) (mul_pos (by linarith) hs₀)
  have hBs₀ : B ≤ s₀ / 2 := min_le_left _ _
  have hBgap : B ≤ (2 * κ - 1) * s₀ := min_le_right _ _
  let δ := B / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδs₀ : δ ≤ s₀ / 8 := by dsimp [δ]; linarith
  have hδgap : 4 * δ ≤ (2 * κ - 1) * s₀ := by dsimp [δ]; linarith
  let C := 10 / (1 - d) + 3
  have h1d : 0 < 1 - d := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  let u := min (δ / 4) (κ * δ / (4 * C))
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  have huδ : u ≤ δ / 4 := min_le_left _ _
  have huC : C * u ≤ κ * δ / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * C)).mp
      (min_le_right (δ / 4) (κ * δ / (4 * C)))
    dsimp only [u]
    nlinarith
  let v := (1 - d) * u / 8
  have hv : 0 < v := by dsimp [v]; positivity
  have hvu : v < u := by
    have : (1 - d) * u ≤ u := by nlinarith
    dsimp only [v]
    linarith
  refine ⟨⟨s₀, s₀ + δ, u, v, hs₀, ?_, ?_, hu, hv, hvu, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · linarith
  · linarith
  · dsimp only [v]
    nlinarith [mul_pos h1d hu]
  · linarith
  · linarith
  · nlinarith
  · change C * u < 2 * κ * (s₀ + δ - s₀)
    nlinarith [mul_pos hκ hδ]
  · change C * u < κ * (s₀ + δ)
    nlinarith [mul_pos hκ hs₀, mul_pos hκ hδ]

/-- All three prepared depths have one positive compact range, as required by
the quantifier order in the frozen conclusion. -/
theorem SupercriticalDepths.exists_range {κ d U e₀ : ℝ}
    (q : SupercriticalDepths κ d U e₀) :
    ∃ R : ℝ, 1 < R ∧
      R⁻¹ ≤ q.s₀ ∧ q.s + q.u ≤ R ∧ R⁻¹ ≤ q.v ∧ q.v ≤ R := by
  let R := max 2 (max q.s₀⁻¹ (max (q.s + q.u) (max q.v⁻¹ q.v)))
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR : 0 < R := by linarith
  have hRs₀ : q.s₀⁻¹ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRsu : q.s + q.u ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRv : q.v⁻¹ ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hvR : q.v ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨R, by linarith, ?_, hRsu, ?_, hvR⟩
  · exact (inv_le_comm₀ hR q.s₀_pos).mpr hRs₀
  · exact (inv_le_comm₀ hR q.v_pos).mpr hRv

/-- The starting depth can obey an arbitrarily large fixed reconstruction
buffer, while all depth gains remain strictly positive. -/
theorem exists_bufferedSupercriticalDepths {κ d U e₀ buffer : ℝ}
    (hκ : 0 < κ) (hcrit : 1 < 2 * κ) (hd : 0 ≤ d) (hd1 : d < 1)
    (hU : 0 < U) (he₀ : 0 < e₀) (hbuffer : 100 < buffer) :
    ∃ q : SupercriticalDepths κ d U e₀, buffer * q.s₀ < U ∧ buffer * q.s₀ < e₀ := by
  have hb : 0 < buffer := by linarith only [hbuffer]
  have hb1 : 1 < buffer := by linarith only [hbuffer]
  obtain ⟨q⟩ := exists_supercriticalDepths hκ hcrit hd hd1
    (div_pos hU hb) (div_pos he₀ hb)
  have hUdiv : U / buffer < U := div_lt_self hU hb1
  have hediv : e₀ / buffer < e₀ := div_lt_self he₀ hb1
  have hs₀U : q.s₀ < U / buffer :=
    q.s₀_lt_s.trans ((lt_add_of_pos_right q.s q.u_pos).trans q.terminal_lt_U)
  have hs₀e : q.s₀ < e₀ / buffer := by
    nlinarith only [q.s₀_pos, q.s₀_reconstruction]
  refine ⟨{
    s₀ := q.s₀
    s := q.s
    u := q.u
    v := q.v
    s₀_pos := q.s₀_pos
    s₀_reconstruction := q.s₀_reconstruction.trans hediv
    s₀_lt_s := q.s₀_lt_s
    u_pos := q.u_pos
    v_pos := q.v_pos
    v_lt_u := q.v_lt_u
    v_matching := q.v_matching
    terminal_lt_U := q.terminal_lt_U.trans hUdiv
    terminal_near := q.terminal_near
    projection_margin := q.projection_margin
    transverse_margin := q.transverse_margin
    horizontal_margin := q.horizontal_margin }, ?_, ?_⟩
  · simpa only [mul_comm] using (lt_div_iff₀ hb).mp hs₀U
  · simpa only [mul_comm] using (lt_div_iff₀ hb).mp hs₀e

end Submission.Obl.k4_horizontal_supercritical_rate_candidates
