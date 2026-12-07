-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushEnergy.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushNumeric

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open scoped Classical

/-- Near pairs of labels that represent the same thin line have the full
gain from the gap between the point and direction exponents. -/
theorem pair_energy_upper {r s θ ε₀ η R : ℝ} {P : Finset E2}
    {D : Finset (E2 × E2)} {G : Finset ((E2 × E2) × (E2 × E2))}
    (h : Data r s θ ε₀ η P D) (hs : 0 ≤ s) (hsθ : s < θ) (hθ : θ ≤ 1)
    (hr : r ≤ 1 / 100) (hη : 0 < η) (hR : r ≤ R)
    (hG : ∀ qq ∈ G, qq.1 ∈ D ∧ qq.2 ∈ D ∧ dist qq.1.1 qq.2.1 < R ∧
      |inner ℝ (qq.2.1 - qq.1.1) qq.1.2| < 26 * r ∧
      (dist qq.2.2 qq.1.2 ≤ 2 * r ∨ dist qq.2.2 (-qq.1.2) ≤ 2 * r)) :
    (G.card : ℝ) ≤
      10000 * (1 + Submission.Lib.BR3Incidence.energyConstant θ s) *
        r ^ (-(2 * θ) - 4 * η) * R ^ (θ - s) := by
  have hr0 := h.r_pos
  have hR0 : 0 < R := hr0.trans_le hR
  have hX1 : 1 ≤ r ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 (by linarith) (by linarith)
  have hden : 0 < 1 - (1 / 2 : ℝ) ^ (θ - s) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
  let K := 4 * r ^ (-η) * (r ^ (-η) * (2 / r) ^ s +
    2 * r ^ (-η) * ((52 : ℝ) ^ s *
      ((r ^ (-η) / r ^ θ) * R ^ θ * (R / 2) ^ (-s) /
        (1 - (1 / 2 : ℝ) ^ (θ - s)))))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsum : (G.card : ℝ) ≤ ∑ _p ∈ P, K := by
    apply cls_card_le_sum (g := fun qq => qq.1.1)
      (fun qq hqq => (h.D_mem _ (hG qq hqq).1).1)
    intro p hp
    exact fcls_row h hs (lt_of_lt_of_le hsθ hθ) hsθ hr hR hG hp
  have hPcard := fcls_card_P h (show r ≤ 8 by linarith)
  have hid : (r ^ (-η)) ^ 4 * r ^ (-(2 * θ)) = r ^ (-(2 * θ) - 4 * η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
    congr 1
    norm_num
    ring
  calc
    _ ≤ (P.card : ℝ) * K := by simpa only [sum_const, nsmul_eq_mul] using hsum
    _ ≤ (r ^ (-η) * (8 / r) ^ θ) * K := mul_le_mul_of_nonneg_right hPcard hK
    _ ≤ 10000 * (1 + Submission.Lib.BR3Incidence.energyConstant θ s) *
        (r ^ (-η)) ^ 4 * r ^ (-(2 * θ)) * R ^ (θ - s) := by
      simpa only [K, mul_assoc] using upper_numeric hr0 hR hX1 hs hsθ hθ
    _ = _ := by rw [mul_assoc (10000 * _) ((r ^ (-η)) ^ 4), hid]

/-- The geometric form used to prune concentrated fine-line classes. -/
theorem near_class_pair_bound {r s θ ε₀ η R : ℝ} {P : Finset E2}
    {D S : Finset (E2 × E2)} (h : Data r s θ ε₀ η P D)
    (hs : 0 ≤ s) (hsθ : s < θ) (hθ : θ ≤ 1)
    (hr : r ≤ 1 / 100) (hη : 0 < η) (hR : r ≤ R)
    (cls : E2 × E2 → E2 × E2) (hSD : S ⊆ D)
    (hgeo : ∀ q ∈ S, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r)) :
    (((sameClass S cls).filter (fun qq => dist qq.1.1 qq.2.1 < R)).card : ℝ) ≤
      10000 * (1 + Submission.Lib.BR3Incidence.energyConstant θ s) *
        r ^ (-(2 * θ) - 4 * η) * R ^ (θ - s) := by
  apply pair_energy_upper h hs hsθ hθ hr hη hR
  intro qq hqq
  have hS4 : ∀ q ∈ S, ‖q.1‖ ≤ 4 := fun q hq => h.P_norm _ (h.D_mem q (hSD hq)).1
  obtain ⟨h₁, h₂, hnear, hstrip, hnormal⟩ := cls_mem_pairs hS4 hgeo hqq
  exact ⟨hSD h₁, hSD h₂, hnear, hstrip, hnormal⟩

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
