-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushProfiles.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushGeometry
import Submission.Obl.br3_rw_epsilon_gain.GeneralProfileLeaf

/-! Genuine point and direction profile bounds with independent dimensions. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bushOf_nonempty, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TopLevel.lean:73-77, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
section Profiles
variable {r s ε₀ ε : ℝ} {n : ℕ} {S : Finset (E2 × E2)}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem bushOf_nonempty (h : Data r s θ ε₀ ε (S.image Prod.fst) S) {p₀ : E2}
    (hp₀ : p₀ ∈ S.image Prod.fst) : (bushOf S p₀).Nonempty := by
  have _ := h
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp₀
  exact ⟨q.2, mem_bushOf.mpr (by simpa using hq)⟩

end Profiles
end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bushOf_unit, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TopLevel.lean:79-81, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
section Profiles
variable {r s ε₀ ε : ℝ} {n : ℕ} {S : Finset (E2 × E2)}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem bushOf_unit (h : Data r s θ ε₀ ε (S.image Prod.fst) S) (p₀ : E2) :
    ∀ e ∈ bushOf S p₀, ‖e‖ = 1 :=
  fun _ he => (h.D_mem _ (mem_bushOf.mp he)).2

end Profiles
end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bushProfile_n_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TopLevel.lean:135-174, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
section Profiles
variable {r s ε₀ ε : ℝ} {n : ℕ} {S : Finset (E2 × E2)}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem bushProfile_n_le (h : Data r s θ ε₀ ε (S.image Prod.fst) S) (hr1 : r < 1)
    (hn : 0 < n) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) :
    bushProfile r n S p₀ n ≤ s * n + ε * n + Real.logb (palBase r n) 2 := by
  have hr := h.r_pos
  have hB := palBase_gt_one hr hr1 hn
  have hB0 := palBase_pos (n := n) hr
  have hrB : r = palBase r n ^ (-(n : ℝ)) := (palBase_pow_n hr hn).symm
  have hle := cellProfile_le_card (bushOf_nonempty h hp₀) hB n
  have hbush := h.bush_le (by linarith) hp₀
  have e1 : r ^ (-ε) = palBase r n ^ ((n : ℝ) * ε) := by
    rw [rpow_eq_palBase hr hn]; ring_nf
  have e2 : 2 / r = 2 * palBase r n ^ (n : ℝ) := by
    calc 2 / r = 2 / palBase r n ^ (-(n : ℝ)) := by rw [← hrB]
      _ = 2 * palBase r n ^ (n : ℝ) := by
          rw [Real.rpow_neg hB0.le, div_inv_eq_mul]
  have e3 : (2 * palBase r n ^ (n : ℝ)) ^ s = (2 : ℝ) ^ s * palBase r n ^ (s * n) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hB0 _).le, ← Real.rpow_mul hB0.le]
    ring_nf
  have h2s : (2 : ℝ) ^ s ≤ palBase r n ^ (Real.logb (palBase r n) 2) := by
    rw [Real.rpow_logb hB0 hB.ne' (by norm_num)]
    calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      _ = 2 := Real.rpow_one 2
  have hcard : ((bushOf S p₀).card : ℝ) ≤
      palBase r n ^ ((n : ℝ) * ε + Real.logb (palBase r n) 2 + s * n) := by
    refine hbush.trans ?_
    rw [e2, e3, e1]
    have hprod : palBase r n ^ ((n : ℝ) * ε + Real.logb (palBase r n) 2 + s * n) =
        palBase r n ^ ((n : ℝ) * ε) * (palBase r n ^ (Real.logb (palBase r n) 2) *
          palBase r n ^ (s * n)) := by
      rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]; ring_nf
    rw [hprod]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hB0 _).le
    exact mul_le_mul_of_nonneg_right h2s (Real.rpow_pos_of_pos hB0 _).le
  have hpos : (0 : ℝ) < (bushOf S p₀).card := by
    exact_mod_cast (bushOf_nonempty h hp₀).card_pos
  have hlog := Real.logb_le_logb_of_le hB hpos hcard
  rw [Real.logb_rpow hB0 hB.ne'] at hlog
  have _ := hs0
  unfold bushProfile
  linarith

end Profiles
end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bushProfile_ge, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TopLevel.lean:83-133, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
section Profiles
variable {r s ε₀ ε : ℝ} {n : ℕ} {S : Finset (E2 × E2)}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem profile_lower {r s ε : ℝ} {n : ℕ} {Q : Finset E2}
    (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n) (hs1 : s ≤ 1)
    (hQ : Q.Nonempty) (hcardKT : r ^ (ε - s) ≤ (Q.card : ℝ))
    (hcount : ∀ x ∈ Q, ∀ ρ : ℝ, r ≤ ρ →
      ((Q.filter (fun z => dist z x ≤ ρ)).card : ℝ) ≤ r ^ (-ε) * (ρ / r) ^ s)
    {t : ℕ} (ht : t ≤ n) :
    s * t - 2 * ε * n - Real.logb (palBase r n) 2 ≤ cellProfile Q (palBase r n) t := by
  have hB := palBase_gt_one hr hr1 hn
  have hB0 := palBase_pos (n := n) hr
  have hρ0 : 0 < palBase r n ^ (-(t : ℝ)) := Real.rpow_pos_of_pos hB0 _
  have hρ : r ≤ 2 * palBase r n ^ (-(t : ℝ)) := by
    have := r_le_palScale hr hr1 hn ht
    unfold palScale at this
    linarith
  have hrB : r = palBase r n ^ (-(n : ℝ)) := (palBase_pow_n hr hn).symm
  have hcard : palBase r n ^ ((n : ℝ) * (s - ε)) ≤ (Q.card : ℝ) := by
    have h1 := hcardKT
    rw [rpow_eq_palBase hr hn] at h1
    have : -(n : ℝ) * (ε - s) = (n : ℝ) * (s - ε) := by ring
    rwa [this] at h1
  have hball : ∀ x ∈ Q,
      ((Q.filter (fun z => dist z x ≤ 2 * palBase r n ^ (-(t : ℝ)))).card : ℝ) ≤
        palBase r n ^ ((n : ℝ) * ε + s * ((n : ℝ) - t) + Real.logb (palBase r n) 2) := by
    intro x hx
    refine (hcount x hx _ hρ).trans ?_
    have e1 : r ^ (-ε) = palBase r n ^ ((n : ℝ) * ε) := by
      rw [rpow_eq_palBase hr hn]; ring_nf
    have e2 : 2 * palBase r n ^ (-(t : ℝ)) / r = 2 * palBase r n ^ ((n : ℝ) - t) := by
      calc 2 * palBase r n ^ (-(t : ℝ)) / r
          = 2 * palBase r n ^ (-(t : ℝ)) / palBase r n ^ (-(n : ℝ)) := by rw [← hrB]
        _ = 2 * (palBase r n ^ (-(t : ℝ)) / palBase r n ^ (-(n : ℝ))) := by ring
        _ = 2 * palBase r n ^ ((n : ℝ) - t) := by
            rw [← Real.rpow_sub hB0]; ring_nf
    have e3 : (2 * palBase r n ^ ((n : ℝ) - t)) ^ s =
        (2 : ℝ) ^ s * palBase r n ^ (s * ((n : ℝ) - t)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hB0 _).le, ← Real.rpow_mul hB0.le]
      ring_nf
    have h2s : (2 : ℝ) ^ s ≤ palBase r n ^ (Real.logb (palBase r n) 2) := by
      rw [Real.rpow_logb hB0 hB.ne' (by norm_num)]
      have hs0 : 0 ≤ s ∨ s < 0 := le_or_gt 0 s
      calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
        _ = 2 := Real.rpow_one 2
    rw [e2, e3, e1]
    have hprod : palBase r n ^ ((n : ℝ) * ε + s * ((n : ℝ) - t) + Real.logb (palBase r n) 2) =
        palBase r n ^ ((n : ℝ) * ε) * (palBase r n ^ (Real.logb (palBase r n) 2) *
          palBase r n ^ (s * ((n : ℝ) - t))) := by
      rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]; ring_nf
    rw [hprod]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hB0 _).le
    exact mul_le_mul_of_nonneg_right h2s (Real.rpow_pos_of_pos hB0 _).le
  have hge := cellProfile_ge_of_balls hQ hB t hcard hball
  linarith

end Profiles
end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open scoped Classical

/-- The angular lower profile uses the true direction exponent. -/
theorem bushProfile_ge {r s θ ε₀ ε : ℝ} {n : ℕ} {S : Finset (E2 × E2)}
    (h : Data r s θ ε₀ ε (S.image Prod.fst) S) (hr1 : r < 1) (hn : 0 < n)
    (hs1 : s ≤ 1) {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {t : ℕ} (ht : t ≤ n) :
    s * t - 2 * ε * n - Real.logb (palBase r n) 2 ≤ bushProfile r n S p₀ t :=
  profile_lower h.r_pos hr1 hn hs1 (bushOf_nonempty h hp₀) (h.D_card p₀ hp₀)
    (fun x hx ρ hρ => h.D_kt p₀ hp₀ x (bushOf_unit h p₀ x hx) ρ hρ) ht

/-- The point lower profile retains the actual point dimension theta. -/
theorem ptProfile_ge {r s θ ε₀ ε : ℝ} {n : ℕ} {S : Finset (E2 × E2)}
    (h : Data r s θ ε₀ ε (S.image Prod.fst) S) (hr1 : r < 1) (hn : 0 < n)
    (hθ : θ ≤ 1) {t : ℕ} (ht : t ≤ n) :
    θ * t - 2 * ε * n - Real.logb (palBase r n) 2 ≤ ptProfile r n S t :=
  profile_lower h.r_pos hr1 hn hθ h.P_ne h.P_card (fun x _ ρ hρ => h.P_kt x ρ hρ) ht

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
