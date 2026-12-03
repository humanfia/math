-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushPruning.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushEnergy

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open scoped Classical

/-- The number of concentrated fine-line labels is controlled by the
point-direction dimension gap, with the same balancing loss as at dimension one. -/
theorem bad_labels_card {r s θ ε₀ η K Bt : ℝ} {P : Finset E2}
    {D S : Finset (E2 × E2)} (h : Data r s θ ε₀ η P D)
    (hs : 0 ≤ s) (hsθ : s < θ) (hθ : θ ≤ 1)
    (hr : r ≤ 1 / 100) (hη : 0 < η)
    (cls : E2 × E2 → E2 × E2) (hSD : S ⊆ D)
    (hgeo : ∀ q ∈ S, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    (hbal : Balanced S cls K) (hK : 0 ≤ K) (hBt : 0 < Bt) (K₀ : ℕ) :
    ((badLabels S cls r (1 - θ + s) Bt K₀).card : ℝ) * S.card ≤
      (K₀ + 1) *
        (10000 * (1 + Submission.Lib.BR3Incidence.energyConstant θ s) *
          r ^ (-(2 * θ) - 4 * η)) / Bt * (K * (S.image cls).card) := by
  have hr0 := h.r_pos
  let A := 10000 * (1 + Submission.Lib.BR3Incidence.energyConstant θ s) *
    r ^ (-(2 * θ) - 4 * η)
  have hβ : 1 - (1 - θ + s) = θ - s := by ring
  have hT : ∀ k : ℕ, 0 < Bt * (r * 2 ^ k) ^ (θ - s) := fun k => by positivity
  have henergy : ∀ k ≤ K₀, (((sameClass S cls).filter
      (fun qq => dist qq.1.1 qq.2.1 < r * 2 ^ k)).card : ℝ) ≤
        A * (r * 2 ^ k) ^ (θ - s) := by
    intro k _
    have hk : r ≤ r * 2 ^ k := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    exact near_class_pair_bound h hs hsθ hθ hr hη hk cls hSD hgeo
  have hw := bad_labels_weight_le S cls (r := r) K₀
    (fun k => A * (r * 2 ^ k) ^ (θ - s))
    (fun k => Bt * (r * 2 ^ k) ^ (θ - s)) hT henergy
  have hterm (k : ℕ) : A * (r * 2 ^ k) ^ (θ - s) /
      (Bt * (r * 2 ^ k) ^ (θ - s)) = A / Bt := by
    have hp : 0 < (r * 2 ^ k) ^ (θ - s) := by positivity
    field_simp
  have hsum : ∑ k ∈ range (K₀ + 1), A * (r * 2 ^ k) ^ (θ - s) /
      (Bt * (r * 2 ^ k) ^ (θ - s)) = (K₀ + 1) * (A / Bt) := by
    rw [sum_congr rfl (fun k _ => hterm k), sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  have hw' : ∑ q ∈ badLabels S cls r (1 - θ + s) Bt K₀,
      (classSize S cls q : ℝ) ≤ (K₀ + 1) * (A / Bt) := by
    rw [← hsum]
    simpa only [badLabels, hβ] using hw
  have hlow : ∀ q ∈ badLabels S cls r (1 - θ + s) Bt K₀,
      (S.card : ℝ) ≤ K * (S.image cls).card * (classSize S cls q : ℝ) :=
    fun q hq => card_le_balanced hbal (mem_filter.mp hq).1
  calc
    _ = ∑ _q ∈ badLabels S cls r (1 - θ + s) Bt K₀, (S.card : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ badLabels S cls r (1 - θ + s) Bt K₀,
        K * (S.image cls).card * (classSize S cls q : ℝ) := sum_le_sum hlow
    _ = K * (S.image cls).card *
        ∑ q ∈ badLabels S cls r (1 - θ + s) Bt K₀, (classSize S cls q : ℝ) := by
      rw [mul_sum]
    _ ≤ K * (S.image cls).card * ((K₀ + 1) * (A / Bt)) :=
      mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = _ := by dsimp [A]; ring

-- Point-dimension generalization of BR3AffineGain.High.bad_arith.
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bad_arith, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigLeaf.lean:30-59, lib da2150fe199f.
/-- The arithmetic of the bad-label bound: `4 · weight ≤ |S₁|²`. -/
theorem bad_arith {r δ η ε₀ s θ A S1 N K₀ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hη : η ≤ δ)
    (hε₀ : ε₀ ≤ δ) (hA : 0 ≤ A) (hK₀ : 0 ≤ K₀) (hN0 : 0 ≤ N)
    (hS1 : r ^ δ * r ^ (2 * η - θ - s) ≤ S1) (hN : N ≤ r ^ (-(2 * s) - ε₀))
    (hlog : 4 * A * K₀ ≤ r ^ (-(13 * δ))) :
    4 * (K₀ * (A * r ^ (-(2 * θ) - 4 * η)) / r ^ (-(25 * δ)) * (r ^ (-δ) * N)) ≤ S1 * S1 := by
  have hS1' : 0 ≤ r ^ δ * r ^ (2 * η - θ - s) := by positivity
  have hRHS : r ^ (2 * δ + 4 * η - 2 * θ - 2 * s) ≤ S1 * S1 := by
    have e : r ^ (2 * δ + 4 * η - 2 * θ - 2 * s) =
        (r ^ δ * r ^ (2 * η - θ - s)) * (r ^ δ * r ^ (2 * η - θ - s)) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
    rw [e]
    exact mul_le_mul hS1 hS1 hS1' (hS1'.trans hS1)
  have e1 : 4 * (K₀ * (A * r ^ (-(2 * θ) - 4 * η)) / r ^ (-(25 * δ)) * (r ^ (-δ) * N)) =
      (4 * A * K₀) * r ^ (-(2 * θ) - 4 * η + 24 * δ) * N := by
    have h1 : r ^ (-(2 * θ) - 4 * η + 24 * δ) = r ^ (-(2 * θ) - 4 * η) / r ^ (-(25 * δ)) * r ^ (-δ) := by
      rw [← Real.rpow_sub hr, ← Real.rpow_add hr]; ring_nf
    rw [h1]; ring
  have hpow0 : 0 ≤ r ^ (-(2 * θ) - 4 * η + 24 * δ) := (Real.rpow_pos_of_pos hr _).le
  have h2 : (4 * A * K₀) * r ^ (-(2 * θ) - 4 * η + 24 * δ) * N ≤
      r ^ (-(13 * δ)) * r ^ (-(2 * θ) - 4 * η + 24 * δ) * r ^ (-(2 * s) - ε₀) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hlog hpow0) hN hN0
    exact mul_nonneg (Real.rpow_pos_of_pos hr _).le hpow0
  have e2 : r ^ (-(13 * δ)) * r ^ (-(2 * θ) - 4 * η + 24 * δ) * r ^ (-(2 * s) - ε₀) =
      r ^ (-(2 * θ) - 4 * η + 11 * δ - 2 * s - ε₀) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
  have h3 : r ^ (-(2 * θ) - 4 * η + 11 * δ - 2 * s - ε₀) ≤ r ^ (2 * δ + 4 * η - 2 * θ - 2 * s) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  rw [e1]
  linarith


end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
