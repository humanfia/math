-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part34.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part33

/-! Furstenberg bush estimate: dependency-ordered adaptation of accepted LOT code.
Each declaration keeps its exact returned provenance. The namespaces are owned
by this obligation. Simp registrations are local; decidability helpers are
transparent abbreviations. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable section WZAdaptation
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_osw_single_scale_heavy_pairs.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bushProfile_ge, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TopLevel.lean:83-133, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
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

theorem bushProfile_ge (h : FailData r s ε₀ ε (S.image Prod.fst) S) (hr1 : r < 1) (hn : 0 < n)
    (hs1 : s ≤ 1) {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {t : ℕ} (ht : t ≤ n) :
    s * t - 2 * ε * n - Real.logb (palBase r n) 2 ≤ bushProfile r n S p₀ t := by
  have hr := h.r_pos
  have hB := palBase_gt_one hr hr1 hn
  have hB0 := palBase_pos (n := n) hr
  have hρ0 : 0 < palBase r n ^ (-(t : ℝ)) := Real.rpow_pos_of_pos hB0 _
  have hρ : r ≤ 2 * palBase r n ^ (-(t : ℝ)) := by
    have := r_le_palScale hr hr1 hn ht
    unfold palScale at this
    linarith
  have hrB : r = palBase r n ^ (-(n : ℝ)) := (palBase_pow_n hr hn).symm
  have hcard : palBase r n ^ ((n : ℝ) * (s - ε)) ≤ ((bushOf S p₀).card : ℝ) := by
    have h1 := h.D_card p₀ hp₀
    rw [rpow_eq_palBase hr hn] at h1
    have : -(n : ℝ) * (ε - s) = (n : ℝ) * (s - ε) := by ring
    rwa [this] at h1
  have hball : ∀ x ∈ bushOf S p₀,
      (((bushOf S p₀).filter (fun z => dist z x ≤ 2 * palBase r n ^ (-(t : ℝ)))).card : ℝ) ≤
        palBase r n ^ ((n : ℝ) * ε + s * ((n : ℝ) - t) + Real.logb (palBase r n) 2) := by
    intro x hx
    refine (h.D_kt p₀ hp₀ x (bushOf_unit h p₀ x hx) _ hρ).trans ?_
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
  have hge := cellProfile_ge_of_balls (bushOf_nonempty h hp₀) hB t hcard hball
  unfold bushProfile
  linarith

end Profiles
end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellProfile_le_card, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/BushProfile.lean:346-353, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `F t ≤ log_B #Q`. -/
theorem cellProfile_le_card {Q : Finset E2} (hQ : Q.Nonempty) {B : ℝ} (hB : 1 < B) (t : ℕ) :
    cellProfile Q B t ≤ Real.logb B Q.card := by
  have hpos : (0 : ℝ) < cellCount Q (B ^ (-(t : ℝ))) := by exact_mod_cast cellCount_pos hQ _
  unfold cellProfile
  apply Real.logb_le_logb_of_le hB hpos
  unfold cellCount
  exact_mod_cast Finset.card_image_le

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bushProfile_n_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TopLevel.lean:135-174, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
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

theorem bushProfile_n_le (h : FailData r s ε₀ ε (S.image Prod.fst) S) (hr1 : r < 1)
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
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.coord_lip, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/BushProfile.lean:31-58, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- On the circle, where `|a| ≤ |b|` and `b` keeps its sign, `b` is a `1`-Lipschitz function
of `a`. -/
theorem coord_lip {a b a' b' : ℝ} (h : a ^ 2 + b ^ 2 = 1) (h' : a' ^ 2 + b' ^ 2 = 1)
    (h1 : |a| ≤ |b|) (h1' : |a'| ≤ |b'|) (hs : 0 < b * b') : |b - b'| ≤ |a - a'| := by
  have key : (b - b') * (b + b') = (a' - a) * (a' + a) := by nlinarith
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hs
  have hadd : |b + b'| = |b| + |b'| := by
    rw [abs_add_eq_add_abs_iff]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · exact Or.inl ⟨hb1.le, hb2.le⟩
    · exact Or.inr ⟨hb1.le, hb2.le⟩
  have hpos : 0 < |b + b'| := by
    rw [hadd]
    have := abs_pos.mpr hb
    have := abs_nonneg b'
    linarith
  have hsum : |a' + a| ≤ |b + b'| := by
    calc |a' + a| ≤ |a'| + |a| := abs_add_le _ _
      _ ≤ |b| + |b'| := by linarith
      _ = |b + b'| := hadd.symm
  have habs := congrArg abs key
  rw [abs_mul, abs_mul] at habs
  have h2 : |b - b'| * |b + b'| ≤ |a - a'| * |b + b'| := by
    rw [habs, abs_sub_comm a' a]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  exact le_of_mul_le_mul_right h2 hpos

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.floor_le_floor_add_one_of_abs_lt, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/BushProfile.lean:60-67, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Points within `ρ` have floors within one. -/
theorem floor_le_floor_add_one_of_abs_lt {x y ρ : ℝ} (hρ : 0 < ρ) (h : |x - y| < ρ) :
    ⌊x / ρ⌋ ≤ ⌊y / ρ⌋ + 1 := by
  have h1 : x / ρ ≤ y / ρ + 1 := by
    rw [div_add_one hρ.ne', div_le_div_iff_of_pos_right hρ]
    linarith [(abs_lt.mp h).2]
  have := Int.floor_le_floor h1
  rwa [Int.floor_add_one] at this

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.piece_count, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/BushProfile.lean:69-164, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- One arc: if `v` is a `1`-Lipschitz function of `u` on `Q`, a `ρ`-square of the
coordinates `(u, v)` holds at most `3 (ρ / ρ' + 2)` occupied `ρ'`-squares. -/
theorem piece_count (Q : Finset E2) (u v : E2 → ℝ)
    (hlip : ∀ e ∈ Q, ∀ e' ∈ Q, |v e - v e'| ≤ |u e - u e'|) {ρ ρ' : ℝ} (hρ' : 0 < ρ')
    (hρ : 0 < ρ) :
    ((Q.image (fun e => (⌊u e / ρ'⌋, ⌊v e / ρ'⌋))).card : ℝ) ≤
      3 * (ρ / ρ' + 2) * (Q.image (fun e => (⌊u e / ρ⌋, ⌊v e / ρ⌋))).card := by
  classical
  set f' : E2 → ℤ × ℤ := fun e => (⌊u e / ρ'⌋, ⌊v e / ρ'⌋) with hf'
  set f : E2 → ℤ × ℤ := fun e => (⌊u e / ρ⌋, ⌊v e / ρ⌋) with hf
  set g : E2 → (ℤ × ℤ) × ℤ := fun e => (f e, ⌊u e / ρ'⌋) with hg
  -- fine squares over a pair (coarse square, fine column): at most 3
  have h1 : ((Q.image f').card : ℝ) ≤ 3 * (Q.image g).card := by
    have hsub : Q.image f' ⊆
        (Q.image g).biUnion (fun w => (Q.filter (fun e => g e = w)).image f') := by
      intro t ht
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_biUnion.mpr ⟨g e, Finset.mem_image_of_mem g he,
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩, rfl⟩⟩
    have hfib : ∀ w ∈ Q.image g, ((Q.filter (fun e => g e = w)).image f').card ≤ 3 := by
      intro w hw
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hw
      have hsub2 : (Q.filter (fun e => g e = g e₀)).image f' ⊆
          ({⌊u e₀ / ρ'⌋} : Finset ℤ) ×ˢ Finset.Icc (⌊v e₀ / ρ'⌋ - 1) (⌊v e₀ / ρ'⌋ + 1) := by
        intro t ht
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨heQ, hge⟩ := Finset.mem_filter.mp he
        have hk : ⌊u e / ρ'⌋ = ⌊u e₀ / ρ'⌋ := (Prod.ext_iff.mp hge).2
        have hu : |u e - u e₀| < ρ' := abs_sub_lt_of_floor_eq hρ' hk
        have hv : |v e - v e₀| < ρ' := (hlip e heQ e₀ he₀).trans_lt hu
        have hv' : |v e₀ - v e| < ρ' := by rwa [abs_sub_comm]
        have b1 := floor_le_floor_add_one_of_abs_lt hρ' hv
        have b2 := floor_le_floor_add_one_of_abs_lt hρ' hv'
        refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hk,
          Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
        · show ⌊v e₀ / ρ'⌋ - 1 ≤ ⌊v e / ρ'⌋
          omega
        · show ⌊v e / ρ'⌋ ≤ ⌊v e₀ / ρ'⌋ + 1
          exact b1
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_product, Finset.card_singleton, Int.card_Icc] at hc
      have h3 : (⌊v e₀ / ρ'⌋ + 1 + 1 - (⌊v e₀ / ρ'⌋ - 1)).toNat = 3 := by omega
      rw [h3] at hc
      simpa using hc
    calc ((Q.image f').card : ℝ)
        ≤ ((Q.image g).biUnion (fun w => (Q.filter (fun e => g e = w)).image f')).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ w ∈ Q.image g, (((Q.filter (fun e => g e = w)).image f').card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ Q.image g, (3 : ℝ) :=
          Finset.sum_le_sum (fun w hw => by exact_mod_cast hfib w hw)
      _ = 3 * (Q.image g).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- fine columns over a coarse square: at most `ρ / ρ' + 2`
  have h2 : ((Q.image g).card : ℝ) ≤ (ρ / ρ' + 2) * (Q.image f).card := by
    have hsub : Q.image g ⊆
        (Q.image f).biUnion (fun c => (Q.filter (fun e => f e = c)).image g) := by
      intro t ht
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_biUnion.mpr ⟨f e, Finset.mem_image_of_mem f he,
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩, rfl⟩⟩
    have hfib : ∀ c ∈ Q.image f,
        (((Q.filter (fun e => f e = c)).image g).card : ℝ) ≤ ρ / ρ' + 2 := by
      intro c _
      have hsub2 : (Q.filter (fun e => f e = c)).image g ⊆
          ({c} : Finset (ℤ × ℤ)) ×ˢ
            Finset.Icc ⌊((c.1 : ℝ) * ρ) / ρ'⌋ ⌊((c.1 : ℝ) * ρ + ρ) / ρ'⌋ := by
        intro t ht
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨_, hfe⟩ := Finset.mem_filter.mp he
        have hc1 : ⌊u e / ρ⌋ = c.1 := by rw [← hfe]
        have l1 := Int.floor_le (u e / ρ)
        have l2 := Int.lt_floor_add_one (u e / ρ)
        rw [hc1] at l1 l2
        have hu1 : (c.1 : ℝ) * ρ ≤ u e := by rwa [le_div_iff₀ hρ] at l1
        have hu2 : u e ≤ (c.1 : ℝ) * ρ + ρ := by
          rw [div_lt_iff₀ hρ] at l2; linarith
        refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hfe, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
        · exact Int.floor_le_floor (div_le_div_of_nonneg_right hu1 hρ'.le)
        · exact Int.floor_le_floor (div_le_div_of_nonneg_right hu2 hρ'.le)
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_product, Finset.card_singleton, one_mul] at hc
      have hr := floor_range_card (a := (c.1 : ℝ) * ρ) hρ' hρ
      calc (((Q.filter (fun e => f e = c)).image g).card : ℝ)
          ≤ ((Finset.Icc ⌊((c.1 : ℝ) * ρ) / ρ'⌋ ⌊((c.1 : ℝ) * ρ + ρ) / ρ'⌋).card : ℝ) := by
            exact_mod_cast hc
        _ ≤ ρ / ρ' + 2 := hr
    calc ((Q.image g).card : ℝ)
        ≤ ((Q.image f).biUnion (fun c => (Q.filter (fun e => f e = c)).image g)).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ c ∈ Q.image f, (((Q.filter (fun e => f e = c)).image g).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ Q.image f, (ρ / ρ' + 2) := Finset.sum_le_sum hfib
      _ = (ρ / ρ' + 2) * (Q.image f).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc ((Q.image f').card : ℝ) ≤ 3 * (Q.image g).card := h1
    _ ≤ 3 * ((ρ / ρ' + 2) * (Q.image f).card) := by linarith
    _ = 3 * (ρ / ρ' + 2) * (Q.image f).card := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.unit_coords, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/BushProfile.lean:25-29, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The coordinates of a unit vector. -/
theorem unit_coords {e : E2} (he : ‖e‖ = 1) : e 0 ^ 2 + e 1 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq e
  rw [he, Fin.sum_univ_two] at h
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellCount_circle, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/BushProfile.lean:166-282, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Unit vectors: `cellCount Q ρ' ≤ 12 (ρ / ρ' + 2) cellCount Q ρ`. -/
theorem cellCount_circle (Q : Finset E2) (hQ : ∀ e ∈ Q, ‖e‖ = 1) {ρ ρ' : ℝ} (hρ' : 0 < ρ')
    (hρ : 0 < ρ) : (cellCount Q ρ' : ℝ) ≤ 12 * (ρ / ρ' + 2) * cellCount Q ρ := by
  classical
  set Q₁ := Q.filter (fun e => |e 0| ≤ |e 1| ∧ 0 < e 1) with hQ₁
  set Q₂ := Q.filter (fun e => |e 0| ≤ |e 1| ∧ e 1 < 0) with hQ₂
  set Q₃ := Q.filter (fun e => |e 1| ≤ |e 0| ∧ 0 < e 0) with hQ₃
  set Q₄ := Q.filter (fun e => |e 1| ≤ |e 0| ∧ e 0 < 0) with hQ₄
  have hcover : Q ⊆ Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄ := by
    intro e he
    have hu := unit_coords (hQ e he)
    simp only [hQ₁, hQ₂, hQ₃, hQ₄, Finset.mem_union, Finset.mem_filter]
    rcases le_total |e 0| |e 1| with h | h
    · rcases lt_trichotomy (e 1) 0 with h1 | h1 | h1
      · exact Or.inl (Or.inl (Or.inr ⟨he, h, h1⟩))
      · exfalso
        rw [h1, abs_zero] at h
        have h0 : e 0 = 0 := abs_nonpos_iff.mp h
        rw [h0, h1] at hu
        norm_num at hu
      · exact Or.inl (Or.inl (Or.inl ⟨he, h, h1⟩))
    · rcases lt_trichotomy (e 0) 0 with h1 | h1 | h1
      · exact Or.inr ⟨he, h, h1⟩
      · exfalso
        rw [h1, abs_zero] at h
        have h0 : e 1 = 0 := abs_nonpos_iff.mp h
        rw [h0, h1] at hu
        norm_num at hu
      · exact Or.inl (Or.inr ⟨he, h, h1⟩)
  -- each piece
  have hsteep : ∀ Q' : Finset E2, Q' ⊆ Q →
      (∀ e ∈ Q', ∀ e' ∈ Q', |e 1 - e' 1| ≤ |e 0 - e' 0|) →
      ((Q'.image (cellOf ρ')).card : ℝ) ≤ 3 * (ρ / ρ' + 2) * cellCount Q ρ := by
    intro Q' hQ' hlip
    have h := piece_count Q' (fun e => e 0) (fun e => e 1) hlip hρ' hρ
    have hsub : ((Q'.image (cellOf ρ)).card : ℝ) ≤ cellCount Q ρ := by
      unfold cellCount
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hQ')
    have hpos : 0 ≤ 3 * (ρ / ρ' + 2) := by positivity
    calc ((Q'.image (cellOf ρ')).card : ℝ)
        ≤ 3 * (ρ / ρ' + 2) * (Q'.image (cellOf ρ)).card := h
      _ ≤ 3 * (ρ / ρ' + 2) * cellCount Q ρ := mul_le_mul_of_nonneg_left hsub hpos
  have hflat : ∀ Q' : Finset E2, Q' ⊆ Q →
      (∀ e ∈ Q', ∀ e' ∈ Q', |e 0 - e' 0| ≤ |e 1 - e' 1|) →
      ((Q'.image (cellOf ρ')).card : ℝ) ≤ 3 * (ρ / ρ' + 2) * cellCount Q ρ := by
    intro Q' hQ' hlip
    have h := piece_count Q' (fun e => e 1) (fun e => e 0) hlip hρ' hρ
    have hswap : ∀ σ : ℝ, (Q'.image (fun e : E2 => (⌊e 1 / σ⌋, ⌊e 0 / σ⌋))).card =
        (Q'.image (cellOf σ)).card := by
      intro σ
      have : Q'.image (fun e : E2 => (⌊e 1 / σ⌋, ⌊e 0 / σ⌋)) =
          (Q'.image (cellOf σ)).image Prod.swap := by
        rw [Finset.image_image]; rfl
      rw [this, Finset.card_image_of_injective _ Prod.swap_injective]
    rw [hswap, hswap] at h
    have hsub : ((Q'.image (cellOf ρ)).card : ℝ) ≤ cellCount Q ρ := by
      unfold cellCount
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hQ')
    have hpos : 0 ≤ 3 * (ρ / ρ' + 2) := by positivity
    calc ((Q'.image (cellOf ρ')).card : ℝ)
        ≤ 3 * (ρ / ρ' + 2) * (Q'.image (cellOf ρ)).card := h
      _ ≤ 3 * (ρ / ρ' + 2) * cellCount Q ρ := mul_le_mul_of_nonneg_left hsub hpos
  have h1 := hsteep Q₁ (Finset.filter_subset _ _) (by
    intro e he e' he'
    obtain ⟨heQ, ha, hb⟩ := Finset.mem_filter.mp he
    obtain ⟨heQ', ha', hb'⟩ := Finset.mem_filter.mp he'
    exact coord_lip (unit_coords (hQ e heQ)) (unit_coords (hQ e' heQ')) ha ha'
      (mul_pos hb hb'))
  have h2 := hsteep Q₂ (Finset.filter_subset _ _) (by
    intro e he e' he'
    obtain ⟨heQ, ha, hb⟩ := Finset.mem_filter.mp he
    obtain ⟨heQ', ha', hb'⟩ := Finset.mem_filter.mp he'
    exact coord_lip (unit_coords (hQ e heQ)) (unit_coords (hQ e' heQ')) ha ha'
      (mul_pos_of_neg_of_neg hb hb'))
  have h3 := hflat Q₃ (Finset.filter_subset _ _) (by
    intro e he e' he'
    obtain ⟨heQ, ha, hb⟩ := Finset.mem_filter.mp he
    obtain ⟨heQ', ha', hb'⟩ := Finset.mem_filter.mp he'
    have hu := unit_coords (hQ e heQ)
    have hu' := unit_coords (hQ e' heQ')
    exact coord_lip (a := e 1) (b := e 0) (a' := e' 1) (b' := e' 0) (by linarith)
      (by linarith) ha ha' (mul_pos hb hb'))
  have h4 := hflat Q₄ (Finset.filter_subset _ _) (by
    intro e he e' he'
    obtain ⟨heQ, ha, hb⟩ := Finset.mem_filter.mp he
    obtain ⟨heQ', ha', hb'⟩ := Finset.mem_filter.mp he'
    have hu := unit_coords (hQ e heQ)
    have hu' := unit_coords (hQ e' heQ')
    exact coord_lip (a := e 1) (b := e 0) (a' := e' 1) (b' := e' 0) (by linarith)
      (by linarith) ha ha' (mul_pos_of_neg_of_neg hb hb'))
  have himg : Q.image (cellOf ρ') ⊆
      Q₁.image (cellOf ρ') ∪ Q₂.image (cellOf ρ') ∪ Q₃.image (cellOf ρ') ∪
        Q₄.image (cellOf ρ') := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
    have := hcover he
    simp only [Finset.mem_union] at this ⊢
    rcases this with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem _ h)))
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ h)))
    · exact Or.inl (Or.inr (Finset.mem_image_of_mem _ h))
    · exact Or.inr (Finset.mem_image_of_mem _ h)
  have hcard : (cellCount Q ρ' : ℝ) ≤ (Q₁.image (cellOf ρ')).card +
      (Q₂.image (cellOf ρ')).card + (Q₃.image (cellOf ρ')).card +
        (Q₄.image (cellOf ρ')).card := by
    unfold cellCount
    have := Finset.card_le_card himg
    have u1 := Finset.card_union_le (Q₁.image (cellOf ρ') ∪ Q₂.image (cellOf ρ') ∪
      Q₃.image (cellOf ρ')) (Q₄.image (cellOf ρ'))
    have u2 := Finset.card_union_le (Q₁.image (cellOf ρ') ∪ Q₂.image (cellOf ρ'))
      (Q₃.image (cellOf ρ'))
    have u3 := Finset.card_union_le (Q₁.image (cellOf ρ')) (Q₂.image (cellOf ρ'))
    have : (Q.image (cellOf ρ')).card ≤ (Q₁.image (cellOf ρ')).card +
        (Q₂.image (cellOf ρ')).card + (Q₃.image (cellOf ρ')).card +
          (Q₄.image (cellOf ρ')).card := by omega
    exact_mod_cast this
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellProfile_circle_lip, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/BushProfile.lean:303-326, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Unit vectors: `F j - F i ≤ (j - i) + log_B 36` for `i ≤ j`. -/
theorem cellProfile_circle_lip {Q : Finset E2} (hQ : Q.Nonempty) (hQ1 : ∀ e ∈ Q, ‖e‖ = 1)
    {B : ℝ} (hB : 1 < B) {i j : ℕ} (hij : i ≤ j) :
    cellProfile Q B j - cellProfile Q B i ≤ ((j : ℝ) - i) + Real.logb B 36 := by
  have hB0 : 0 < B := by linarith
  have hρi : 0 < B ^ (-(i : ℝ)) := Real.rpow_pos_of_pos hB0 _
  have hρj : 0 < B ^ (-(j : ℝ)) := Real.rpow_pos_of_pos hB0 _
  have h := cellCount_circle Q hQ1 hρj hρi
  have hratio : B ^ (-(i : ℝ)) / B ^ (-(j : ℝ)) = B ^ ((j : ℝ) - i) := by
    rw [← Real.rpow_sub hB0]; ring_nf
  rw [hratio] at h
  have hge1 : 1 ≤ B ^ ((j : ℝ) - i) := Real.one_le_rpow hB.le (by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith)
  have hpos_i : (0 : ℝ) < cellCount Q (B ^ (-(i : ℝ))) := by exact_mod_cast cellCount_pos hQ _
  have hpos_j : (0 : ℝ) < cellCount Q (B ^ (-(j : ℝ))) := by exact_mod_cast cellCount_pos hQ _
  have h' : (cellCount Q (B ^ (-(j : ℝ))) : ℝ) ≤ 36 * B ^ ((j : ℝ) - i) *
      cellCount Q (B ^ (-(i : ℝ))) := by
    refine h.trans ?_
    have : 12 * (B ^ ((j : ℝ) - i) + 2) ≤ 36 * B ^ ((j : ℝ) - i) := by linarith
    exact mul_le_mul_of_nonneg_right this hpos_i.le
  have := logb_le_of_le_mul_rpow hB hpos_j hpos_i (by norm_num) h'
  unfold cellProfile
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellCount_le_box, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Profiles.lean:116-149, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Pins of norm at most `4` occupy at most `(8 / ρ + 2) ^ 2` squares of side `ρ`. -/
theorem cellCount_le_box (Q : Finset E2) {ρ : ℝ} (hρ : 0 < ρ) (hQ4 : ∀ x ∈ Q, ‖x‖ ≤ 4) :
    (cellCount Q ρ : ℝ) ≤ (8 / ρ + 2) ^ 2 := by
  classical
  unfold cellCount
  have hsub : Q.image (cellOf ρ) ⊆ Finset.Icc ⌊(-4 : ℝ) / ρ⌋ ⌊((-4 : ℝ) + 8) / ρ⌋ ×ˢ
      Finset.Icc ⌊(-4 : ℝ) / ρ⌋ ⌊((-4 : ℝ) + 8) / ρ⌋ := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hn := hQ4 x hx
    have hc0 : |x 0| ≤ 4 := by
      have := PiLp.norm_apply_le x 0
      rw [Real.norm_eq_abs] at this
      exact this.trans hn
    have hc1 : |x 1| ≤ 4 := by
      have := PiLp.norm_apply_le x 1
      rw [Real.norm_eq_abs] at this
      exact this.trans hn
    have hb : ∀ t : ℝ, |t| ≤ 4 → ⌊(-4 : ℝ) / ρ⌋ ≤ ⌊t / ρ⌋ ∧ ⌊t / ρ⌋ ≤ ⌊((-4 : ℝ) + 8) / ρ⌋ := by
      intro t ht
      rw [abs_le] at ht
      exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right ht.1 hρ.le),
        Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hρ.le)⟩
    obtain ⟨a1, a2⟩ := hb _ hc0
    obtain ⟨a3, a4⟩ := hb _ hc1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a1, a2⟩, Finset.mem_Icc.mpr ⟨a3, a4⟩⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_product] at h1
  have h2 := floor_range_card (a := (-4 : ℝ)) hρ (show (0 : ℝ) < 8 by norm_num)
  calc ((Q.image (cellOf ρ)).card : ℝ)
      ≤ ((Finset.Icc ⌊(-4 : ℝ) / ρ⌋ ⌊((-4 : ℝ) + 8) / ρ⌋).card : ℝ) *
        ((Finset.Icc ⌊(-4 : ℝ) / ρ⌋ ⌊((-4 : ℝ) + 8) / ρ⌋).card : ℝ) := by exact_mod_cast h1
    _ ≤ (8 / ρ + 2) * (8 / ρ + 2) := mul_le_mul h2 h2 (Nat.cast_nonneg _) (by positivity)
    _ = (8 / ρ + 2) ^ 2 := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellProfile_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Profiles.lean:222-242, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `halving_select`'s bottom hypothesis: `G i ≤ 2 i + log_B 100` for pins of norm `≤ 4`. -/
theorem cellProfile_le {Q : Finset E2} (hQ : Q.Nonempty) (hQ4 : ∀ x ∈ Q, ‖x‖ ≤ 4) {B : ℝ}
    (hB : 1 < B) (i : ℕ) :
    cellProfile Q B i ≤ 2 * (i : ℝ) + Real.logb B 100 := by
  have hB0 : 0 < B := by linarith
  have hρ : 0 < B ^ (-(i : ℝ)) := Real.rpow_pos_of_pos hB0 _
  have hbox := cellCount_le_box Q hρ hQ4
  have hinv : 8 / B ^ (-(i : ℝ)) = 8 * B ^ (i : ℝ) := by
    rw [Real.rpow_neg hB0.le, div_inv_eq_mul]
  rw [hinv] at hbox
  have hge1 : 1 ≤ B ^ (i : ℝ) := Real.one_le_rpow hB.le (Nat.cast_nonneg _)
  have h100 : (8 * B ^ (i : ℝ) + 2) ^ 2 ≤ 100 * B ^ (2 * (i : ℝ)) * 1 := by
    have hsq : B ^ (2 * (i : ℝ)) = (B ^ (i : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; ring_nf
    rw [hsq]
    nlinarith
  have hpos : (0 : ℝ) < cellCount Q (B ^ (-(i : ℝ))) := by exact_mod_cast cellCount_pos hQ _
  have := logb_le_of_le_mul_rpow hB hpos (by norm_num) (by norm_num) (hbox.trans h100)
  unfold cellProfile
  rw [Real.logb_one] at this
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellCount_mono_ratio, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Profiles.lean:50-114, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A `ρ`-square meets at most `(ρ/ρ' + 2)^2` squares of side `ρ'`. -/
theorem cellCount_mono_ratio (Q : Finset E2) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    (cellCount Q ρ' : ℝ) ≤ (ρ / ρ' + 2) ^ 2 * cellCount Q ρ := by
  classical
  unfold cellCount
  -- fibers of the coarse cell map on the fine cells
  set Cf := Q.image (cellOf ρ') with hCf
  set Cc := Q.image (cellOf ρ) with hCc
  -- each fine cell is witnessed by a point; map it to the coarse cell of that point
  have hwit : ∀ c ∈ Cf, ∃ x ∈ Q, cellOf ρ' x = c := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨x, hx, rfl⟩
  choose! wit hwitQ hwitc using hwit
  have hmaps : ∀ c ∈ Cf, cellOf ρ (wit c) ∈ Cc := fun c hc =>
    Finset.mem_image.mpr ⟨wit c, hwitQ c hc, rfl⟩
  have hsum : (Cf.card : ℝ) = ∑ d ∈ Cc, ((Cf.filter (fun c => cellOf ρ (wit c) = d)).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun c => cellOf ρ (wit c)) (s := Cf) (t := Cc)
      hmaps
    rw [this]; push_cast; rfl
  rw [hsum]
  have hfib : ∀ d ∈ Cc, ((Cf.filter (fun c => cellOf ρ (wit c) = d)).card : ℝ) ≤ (ρ / ρ' + 2) ^ 2 := by
    intro d hd
    -- fine cells whose witness lies in the coarse square `d`
    have hsub : Cf.filter (fun c => cellOf ρ (wit c) = d) ⊆
        Finset.Icc ⌊((d.1 : ℝ) * ρ) / ρ'⌋ ⌊((d.1 : ℝ) * ρ + ρ) / ρ'⌋ ×ˢ
          Finset.Icc ⌊((d.2 : ℝ) * ρ) / ρ'⌋ ⌊((d.2 : ℝ) * ρ + ρ) / ρ'⌋ := by
      intro c hc
      obtain ⟨hcf, hcd⟩ := Finset.mem_filter.mp hc
      have hwc := hwitc c hcf
      set x := wit c
      have hd1 : ⌊x 0 / ρ⌋ = d.1 := by rw [← hcd]; rfl
      have hd2 : ⌊x 1 / ρ⌋ = d.2 := by rw [← hcd]; rfl
      have hc1 : ⌊x 0 / ρ'⌋ = c.1 := by rw [← hwc]; rfl
      have hc2 : ⌊x 1 / ρ'⌋ = c.2 := by rw [← hwc]; rfl
      have bounds : ∀ (t : ℝ) (k : ℤ), ⌊t / ρ⌋ = k →
          ⌊((k : ℝ) * ρ) / ρ'⌋ ≤ ⌊t / ρ'⌋ ∧ ⌊t / ρ'⌋ ≤ ⌊((k : ℝ) * ρ + ρ) / ρ'⌋ := by
        intro t k hk
        have h1 := Int.floor_le (t / ρ)
        have h2 := Int.lt_floor_add_one (t / ρ)
        rw [hk] at h1 h2
        have ht1 : (k : ℝ) * ρ ≤ t := by rw [le_div_iff₀ hρ] at h1; linarith
        have ht2 : t ≤ (k : ℝ) * ρ + ρ := by
          rw [div_lt_iff₀ hρ] at h2; linarith
        exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right ht1 hρ'.le),
          Int.floor_le_floor (div_le_div_of_nonneg_right ht2 hρ'.le)⟩
      obtain ⟨b1, b2⟩ := bounds (x 0) d.1 hd1
      obtain ⟨b3, b4⟩ := bounds (x 1) d.2 hd2
      rw [hc1] at b1 b2
      rw [hc2] at b3 b4
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨b1, b2⟩, Finset.mem_Icc.mpr ⟨b3, b4⟩⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product] at h1
    have h2 := floor_range_card (a := (d.1 : ℝ) * ρ) hρ' hρ
    have h3 := floor_range_card (a := (d.2 : ℝ) * ρ) hρ' hρ
    calc ((Cf.filter (fun c => cellOf ρ (wit c) = d)).card : ℝ)
        ≤ ((Finset.Icc ⌊((d.1 : ℝ) * ρ) / ρ'⌋ ⌊((d.1 : ℝ) * ρ + ρ) / ρ'⌋).card : ℝ) *
          ((Finset.Icc ⌊((d.2 : ℝ) * ρ) / ρ'⌋ ⌊((d.2 : ℝ) * ρ + ρ) / ρ'⌋).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ (ρ / ρ' + 2) * (ρ / ρ' + 2) :=
          mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity)
      _ = (ρ / ρ' + 2) ^ 2 := by ring
  calc ∑ d ∈ Cc, ((Cf.filter (fun c => cellOf ρ (wit c) = d)).card : ℝ)
      ≤ ∑ _d ∈ Cc, (ρ / ρ' + 2) ^ 2 := Finset.sum_le_sum hfib
    _ = (ρ / ρ' + 2) ^ 2 * Cc.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellProfile_lip, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Profiles.lean:194-220, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `halving_select`'s Lipschitz hypothesis: `G j - G i ≤ 2 (j - i) + log_B 9`. -/
theorem cellProfile_lip {Q : Finset E2} (hQ : Q.Nonempty) {B : ℝ} (hB : 1 < B) {i j : ℕ}
    (hij : i ≤ j) :
    cellProfile Q B j - cellProfile Q B i ≤ 2 * ((j : ℝ) - i) + Real.logb B 9 := by
  have hB0 : 0 < B := by linarith
  have hρi : 0 < B ^ (-(i : ℝ)) := Real.rpow_pos_of_pos hB0 _
  have hρj : 0 < B ^ (-(j : ℝ)) := Real.rpow_pos_of_pos hB0 _
  have hmono := cellCount_mono_ratio Q hρi hρj
  have hratio : B ^ (-(i : ℝ)) / B ^ (-(j : ℝ)) = B ^ ((j : ℝ) - i) := by
    rw [← Real.rpow_sub hB0]; ring_nf
  rw [hratio] at hmono
  have hge1 : 1 ≤ B ^ ((j : ℝ) - i) := Real.one_le_rpow hB.le (by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith)
  have h9 : (B ^ ((j : ℝ) - i) + 2) ^ 2 ≤ 9 * B ^ (2 * ((j : ℝ) - i)) := by
    have hsq : B ^ (2 * ((j : ℝ) - i)) = (B ^ ((j : ℝ) - i)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; ring_nf
    rw [hsq]
    nlinarith
  have hpos_i : (0 : ℝ) < cellCount Q (B ^ (-(i : ℝ))) := by exact_mod_cast cellCount_pos hQ _
  have hpos_j : (0 : ℝ) < cellCount Q (B ^ (-(j : ℝ))) := by exact_mod_cast cellCount_pos hQ _
  have hle : (cellCount Q (B ^ (-(j : ℝ))) : ℝ) ≤ 9 * B ^ (2 * ((j : ℝ) - i)) *
      cellCount Q (B ^ (-(i : ℝ))) :=
    hmono.trans (mul_le_mul_of_nonneg_right h9 hpos_i.le)
  have := logb_le_of_le_mul_rpow hB hpos_j hpos_i (by norm_num) hle
  unfold cellProfile
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellCount_coarse_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Profiles.lean:278-348, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Coarse cells are at most four times the fine ones (`ρ' ≤ ρ`): the points of one fine
square lie in at most `2 × 2` coarse squares. -/
theorem cellCount_coarse_le (Q : Finset E2) {ρ ρ' : ℝ} (hρ' : 0 < ρ') (hρρ : ρ' ≤ ρ) :
    (cellCount Q ρ : ℝ) ≤ 4 * cellCount Q ρ' := by
  classical
  have hρ : 0 < ρ := hρ'.trans_le hρρ
  unfold cellCount
  set Cf := Q.image (cellOf ρ') with hCf
  set Cc := Q.image (cellOf ρ) with hCc
  -- every coarse cell contains a point whose fine cell is in Cf; count coarse cells per fine cell
  have hmaps : ∀ c ∈ Cc, ∃ x ∈ Q, cellOf ρ x = c := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨x, hx, rfl⟩
  choose! wit hwitQ hwitc using hmaps
  have hmapsto : ∀ c ∈ Cc, cellOf ρ' (wit c) ∈ Cf := fun c hc =>
    Finset.mem_image.mpr ⟨wit c, hwitQ c hc, rfl⟩
  have hsum : (Cc.card : ℝ) = ∑ d ∈ Cf, ((Cc.filter (fun c => cellOf ρ' (wit c) = d)).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun c => cellOf ρ' (wit c)) (s := Cc) (t := Cf)
      hmapsto
    rw [this]; push_cast; rfl
  rw [hsum]
  have hfib : ∀ d ∈ Cf, ((Cc.filter (fun c => cellOf ρ' (wit c) = d)).card : ℝ) ≤ 4 := by
    intro d hd
    -- coarse cells whose witness lies in the fine square `d`
    have hsub : Cc.filter (fun c => cellOf ρ' (wit c) = d) ⊆
        Finset.Icc ⌊((d.1 : ℝ) * ρ') / ρ⌋ (⌊((d.1 : ℝ) * ρ') / ρ⌋ + 1) ×ˢ
          Finset.Icc ⌊((d.2 : ℝ) * ρ') / ρ⌋ (⌊((d.2 : ℝ) * ρ') / ρ⌋ + 1) := by
      intro c hc
      obtain ⟨hcC, hcd⟩ := Finset.mem_filter.mp hc
      have hwc := hwitc c hcC
      set x := wit c
      have hd1 : ⌊x 0 / ρ'⌋ = d.1 := by rw [← hcd]; rfl
      have hd2 : ⌊x 1 / ρ'⌋ = d.2 := by rw [← hcd]; rfl
      have hc1 : ⌊x 0 / ρ⌋ = c.1 := by rw [← hwc]; rfl
      have hc2 : ⌊x 1 / ρ⌋ = c.2 := by rw [← hwc]; rfl
      have bounds : ∀ (t : ℝ) (k : ℤ), ⌊t / ρ'⌋ = k →
          ⌊((k : ℝ) * ρ') / ρ⌋ ≤ ⌊t / ρ⌋ ∧ ⌊t / ρ⌋ ≤ ⌊((k : ℝ) * ρ') / ρ⌋ + 1 := by
        intro t k hk
        have h1 := Int.floor_le (t / ρ')
        have h2 := Int.lt_floor_add_one (t / ρ')
        rw [hk] at h1 h2
        have ht1 : (k : ℝ) * ρ' ≤ t := by rw [le_div_iff₀ hρ'] at h1; linarith
        have ht2 : t < (k : ℝ) * ρ' + ρ' := by rw [div_lt_iff₀ hρ'] at h2; linarith
        refine ⟨Int.floor_le_floor (div_le_div_of_nonneg_right ht1 hρ.le), ?_⟩
        -- t / ρ < k ρ' / ρ + 1
        have h3 : t / ρ < (k : ℝ) * ρ' / ρ + 1 := by
          rw [div_lt_iff₀ hρ]
          have : (k : ℝ) * ρ' / ρ * ρ = (k : ℝ) * ρ' := by field_simp
          nlinarith
        have h4 := Int.floor_le ((k : ℝ) * ρ' / ρ)
        have h5 : ⌊t / ρ⌋ < ⌊((k : ℝ) * ρ') / ρ⌋ + 2 := by
          have := Int.floor_le (t / ρ)
          have h6 := Int.lt_floor_add_one ((k : ℝ) * ρ' / ρ)
          have : (⌊t / ρ⌋ : ℝ) < (⌊((k : ℝ) * ρ') / ρ⌋ : ℝ) + 2 := by linarith
          exact_mod_cast this
        omega
      obtain ⟨b1, b2⟩ := bounds (x 0) d.1 hd1
      obtain ⟨b3, b4⟩ := bounds (x 1) d.2 hd2
      rw [hc1] at b1 b2
      rw [hc2] at b3 b4
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨b1, b2⟩, Finset.mem_Icc.mpr ⟨b3, b4⟩⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at h1
    have h2 : (⌊((d.1 : ℝ) * ρ') / ρ⌋ + 1 + 1 - ⌊((d.1 : ℝ) * ρ') / ρ⌋).toNat = 2 := by omega
    have h3 : (⌊((d.2 : ℝ) * ρ') / ρ⌋ + 1 + 1 - ⌊((d.2 : ℝ) * ρ') / ρ⌋).toNat = 2 := by omega
    rw [h2, h3] at h1
    exact_mod_cast h1
  calc ∑ d ∈ Cf, ((Cc.filter (fun c => cellOf ρ' (wit c) = d)).card : ℝ)
      ≤ ∑ _d ∈ Cf, (4 : ℝ) := Finset.sum_le_sum hfib
    _ = 4 * Cf.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellProfile_mono', obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/BushProfile.lean:284-301, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `F i ≤ F j + log_B 4` for `i ≤ j`. -/
theorem cellProfile_mono' {Q : Finset E2} (hQ : Q.Nonempty) {B : ℝ} (hB : 1 < B) {i j : ℕ}
    (hij : i ≤ j) : cellProfile Q B i ≤ cellProfile Q B j + Real.logb B 4 := by
  have hB0 : 0 < B := by linarith
  have hρi : 0 < B ^ (-(i : ℝ)) := Real.rpow_pos_of_pos hB0 _
  have hρj : 0 < B ^ (-(j : ℝ)) := Real.rpow_pos_of_pos hB0 _
  have hle : B ^ (-(j : ℝ)) ≤ B ^ (-(i : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hB.le (by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith)
  have h := cellCount_coarse_le Q hρj hle
  have hpos_i : (0 : ℝ) < cellCount Q (B ^ (-(i : ℝ))) := by exact_mod_cast cellCount_pos hQ _
  have hpos_j : (0 : ℝ) < cellCount Q (B ^ (-(j : ℝ))) := by exact_mod_cast cellCount_pos hQ _
  have h' : (cellCount Q (B ^ (-(i : ℝ))) : ℝ) ≤ 4 * B ^ (0 : ℝ) *
      cellCount Q (B ^ (-(j : ℝ))) := by rw [Real.rpow_zero, mul_one]; exact h
  have := logb_le_of_le_mul_rpow hB hpos_i hpos_j (by norm_num) h'
  unfold cellProfile
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.failData_of_not, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/FailData.lean:46-89, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit c7aca52cd124.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The failure of `KatzTaoFurstenbergAt r s ε₀ η` gives `FailData`. -/
theorem failData_of_not {r s ε₀ η : ℝ} (hr : 0 < r)
    (h : ¬ KatzTaoFurstenbergAt r s ε₀ η) :
    ∃ (P : Finset E2) (D : Finset (E2 × E2)), FailData r s ε₀ η P D := by
  classical
  unfold KatzTaoFurstenbergAt at h
  push Not at h
  obtain ⟨P, D, hPfin, hPne, hDfin, hP4, hPsep, hPcard, hPkt, hDmem, hDcard, hDsep, hDkt,
    hfail⟩ := h
  refine ⟨hPfin.toFinset, hDfin.toFinset, ?_⟩
  have hbush : ∀ p : E2, ((bushOf hDfin.toFinset p : Finset E2) : Set E2) =
      {e | (p, e) ∈ D} := by
    intro p
    ext e
    simp [mem_bushOf]
  refine ⟨hr, by simpa using hPne, fun p hp => hP4 p (by simpa using hp),
    fun p hp p' hp' hne => hPsep p (by simpa using hp) p' (by simpa using hp') hne, ?_, ?_,
    fun q hq => by simpa using hDmem q (by simpa using hq), ?_, ?_, ?_, ?_⟩
  · rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hPcard
  · intro x ρ hρ
    have h1 := hPkt x ρ hρ
    have heq : ((hPfin.toFinset.filter (fun p => dist p x ≤ ρ)) : Set E2) =
        P ∩ Metric.closedBall x ρ := by
      ext y; simp [Metric.mem_closedBall]
    rw [← Set.ncard_coe_finset, heq]
    exact h1
  · intro p hp
    have h1 := hDcard p (by simpa using hp)
    rw [← Set.ncard_coe_finset, hbush]
    exact h1
  · intro p e e' he he' hne
    exact hDsep p e e' (by simpa using he) (by simpa using he') hne
  · intro p hp u hu ρ hρ
    have h1 := hDkt p (by simpa using hp) u hu ρ hρ
    rw [← Set.ncard_coe_finset, bushOf_filter_eq]
    simpa using h1
  · intro J hJ hsep
    have hJsub : (↑J : Set (E2 × E2)) ⊆ D := fun q hq => by simpa using hJ hq
    have hJsep : ∀ q ∈ (↑J : Set (E2 × E2)), ∀ q' ∈ (↑J : Set (E2 × E2)), q ≠ q' →
        (r ≤ dist q.2 q'.2 ∧ r ≤ dist q.2 (-q'.2)) ∨ r ≤ |inner ℝ (q.1 - q'.1) q.2| :=
      fun q hq q' hq' hne => hsep q hq q' hq' hne
    have h1 := hfail _ hJsub hJsep
    rwa [Set.ncard_coe_finset] at h1

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.halving_step, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Halving.lean:22-41, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **One halving step.** If no `h ∈ [m, 2m - w]` is a right-minimum of `G i - s i` on `[h, 2m]`,
then `G m ≥ G (2m) - s m - (2 - s) w - E`. -/
theorem halving_step (G : ℕ → ℝ) {m w : ℕ} {s E : ℝ} (hs : s ≤ 2)
    (hlip : ∀ i j, i ≤ j → G j - G i ≤ 2 * ((j : ℝ) - i) + E)
    (hnot : ¬ ∃ h, m ≤ h ∧ h + w ≤ 2 * m ∧
      ∀ i, h ≤ i → i ≤ 2 * m → G h - s * h ≤ G i - s * i) :
    G (2 * m) - s * m - (2 - s) * w - E ≤ G m := by
  obtain ⟨h, hhS, hmin⟩ := (Finset.Icc m (2 * m)).exists_min_image
    (fun i => G i - s * i) ⟨m, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hmh : m ≤ h := (Finset.mem_Icc.mp hhS).1
  have hh2 : h ≤ 2 * m := (Finset.mem_Icc.mp hhS).2
  have hclose : 2 * m < h + w := by
    by_contra hle
    exact hnot ⟨h, hmh, by omega, fun i hi hi2 =>
      hmin i (Finset.mem_Icc.mpr ⟨le_trans hmh hi, hi2⟩)⟩
  have hm := hmin m (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hl := hlip h (2 * m) hh2
  have hcast : ((2 * m : ℕ) : ℝ) < (h : ℝ) + w := by exact_mod_cast hclose
  push_cast at hl hcast
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.halving_select, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Halving.lean:43-104, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Halving selection.** Levels `n_j = 2 ^ j M`, `j ≤ K`, with margins `w (j + 1)` at the level
`n_(j+1)`. If the margins and the error are small against `(1 - s) n_j / 2` and `K` is large
enough, some level `n_(j+1)` (`j < K`) has a case-A window: a cell scale
`h ∈ [n_j, n_(j+1) - w (j+1)]` with `G h - s h ≤ G i - s i` for every `i ∈ [h, n_(j+1)]`. -/
theorem halving_select (G : ℕ → ℝ) {K M : ℕ} {s E : ℝ} (hs1 : s < 1)
    (w : ℕ → ℕ)
    (hlip : ∀ i j, i ≤ j → G j - G i ≤ 2 * ((j : ℝ) - i) + E)
    (htop : ((2 ^ K * M : ℕ) : ℝ) - E ≤ G (2 ^ K * M))
    (hbot : G M ≤ 2 * M + E)
    (hw : ∀ j, (2 - s) * (w (j + 1) : ℝ) + E ≤ (1 - s) / 2 * ((2 ^ j * M : ℕ) : ℝ))
    (hK : (M : ℝ) + 2 * E < (1 - s) / 2 * ((2 ^ K - 1 : ℕ) * M : ℝ)) :
    ∃ j, j < K ∧ ∃ h, 2 ^ j * M ≤ h ∧ h + w (j + 1) ≤ 2 ^ (j + 1) * M ∧
      ∀ i, h ≤ i → i ≤ 2 ^ (j + 1) * M → G h - s * h ≤ G i - s * i := by
  by_contra hno
  push Not at hno
  -- the excess `u j = G (n_j) - n_j` grows by `(1 - s) n_j / 2` at each halving
  have hstep : ∀ j, j < K →
      G (2 ^ (j + 1) * M) - ((2 ^ (j + 1) * M : ℕ) : ℝ) + (1 - s) / 2 * ((2 ^ j * M : ℕ) : ℝ) ≤
        G (2 ^ j * M) - ((2 ^ j * M : ℕ) : ℝ) := by
    intro j hj
    have hnot : ¬ ∃ h, 2 ^ j * M ≤ h ∧ h + w (j + 1) ≤ 2 * (2 ^ j * M) ∧
        ∀ i, h ≤ i → i ≤ 2 * (2 ^ j * M) → G h - s * h ≤ G i - s * i := by
      rintro ⟨h, h1, h2, h3⟩
      obtain ⟨i, hi1, hi2, hi3⟩ := hno j hj h h1 (by rw [pow_succ]; linarith)
      exact (not_le.mpr hi3) (h3 i hi1 (by rw [pow_succ] at hi2; linarith))
    have h1 := halving_step G (m := 2 ^ j * M) (w := w (j + 1)) (by linarith) hlip hnot
    have h2 := hw j
    have he : 2 ^ (j + 1) * M = 2 * (2 ^ j * M) := by ring
    rw [he]
    push_cast at h1 h2 ⊢
    nlinarith
  -- sum the steps from the top level `K` down to `0`
  have hsum : ∀ k, k ≤ K →
      G (2 ^ K * M) - ((2 ^ K * M : ℕ) : ℝ) +
          (1 - s) / 2 * (((2 ^ K - 2 ^ (K - k) : ℕ) : ℝ) * M) ≤
        G (2 ^ (K - k) * M) - ((2 ^ (K - k) * M : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k ≤ K := by omega
      have hih := ih hk'
      have hj : K - (k + 1) < K := by omega
      have hs := hstep (K - (k + 1)) hj
      have hidx : K - (k + 1) + 1 = K - k := by omega
      rw [hidx] at hs
      have hle1 : 2 ^ (K - (k + 1)) ≤ 2 ^ (K - k) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle2 : 2 ^ (K - k) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow : (2 : ℕ) ^ (K - k) = 2 * 2 ^ (K - (k + 1)) := by
        rw [← pow_succ']; congr 1; omega
      have hc1 : ((2 ^ K - 2 ^ (K - (k + 1)) : ℕ) : ℝ) =
          ((2 ^ K - 2 ^ (K - k) : ℕ) : ℝ) + ((2 ^ (K - (k + 1)) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_trans hle1 hle2), Nat.cast_sub hle2, hpow]
        push_cast; ring
      rw [hc1]
      push_cast at hs hih ⊢
      nlinarith
  have hfin := hsum K le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hfin
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.halving_window, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/TopLevel.lean:180-250, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- x0672's `halving_select` with the window fraction `c = (1 - s) / (8 (2 - s))`: some level
`a = 2 ^ (j + 1) M ≤ n = 2 ^ K M` has a right-min `h ∈ [a / 2, (1 - c) a]` of `G - s·id`. -/
theorem halving_window (G : ℕ → ℝ) {s E : ℝ} {K M : ℕ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hKs : (2 : ℝ) / (1 - s) + 3 ≤ 2 ^ K) (hM1 : 1 ≤ M) (hMs : 2 ≤ (1 - s) / 16 * M)
    (hEM : E ≤ 3 * (1 - s) / 32 * M)
    (hlip : ∀ i j : ℕ, i ≤ j → G j - G i ≤ 2 * ((j : ℝ) - i) + E)
    (htop : ((2 ^ K * M : ℕ) : ℝ) - E ≤ G (2 ^ K * M))
    (hbot : G M ≤ 2 * M + E) :
    ∃ h a : ℕ, a ≤ 2 ^ K * M ∧ ((2 ^ K * M : ℕ) : ℝ) ≤ 2 ^ K * (a : ℝ) ∧ (a : ℝ) ≤ 2 * h ∧
      (h : ℝ) + (1 - s) / (8 * (2 - s)) * a ≤ a ∧
      ∀ i : ℕ, h ≤ i → i ≤ a → G h - s * h ≤ G i - s * i := by
  have h1s : 0 < 1 - s := by linarith
  have h2s : 0 < 2 - s := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 - s) / (8 * (2 - s)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcs : (2 - s) * c = (1 - s) / 8 := by rw [hc]; field_simp
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  let w : ℕ → ℕ := fun k => ⌈c * ((2 ^ k * M : ℕ) : ℝ)⌉₊
  have hwle : ∀ k : ℕ, (w k : ℝ) < c * ((2 ^ k * M : ℕ) : ℝ) + 1 := fun k =>
    Nat.ceil_lt_add_one (by positivity)
  have hw : ∀ j : ℕ, (2 - s) * (w (j + 1) : ℝ) + E ≤ (1 - s) / 2 * ((2 ^ j * M : ℕ) : ℝ) := by
    intro j
    have h1 := hwle (j + 1)
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((2 ^ j * M : ℕ) : ℝ) := ⟨_, rfl⟩
    have hXM : (M : ℝ) ≤ X := by
      rw [hX]; push_cast
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have h2 : ((2 ^ (j + 1) * M : ℕ) : ℝ) = 2 * X := by rw [hX]; push_cast; ring
    rw [h2] at h1
    rw [← hX]
    have h3 : (2 - s) * (w (j + 1) : ℝ) ≤ (2 - s) * (c * (2 * X) + 1) :=
      mul_le_mul_of_nonneg_left h1.le h2s.le
    have h4 : (2 - s) * (c * (2 * X) + 1) = (1 - s) / 4 * X + (2 - s) := by
      have : (2 - s) * (c * (2 * X)) = 2 * ((2 - s) * c) * X := by ring
      rw [mul_add, this, hcs]; ring
    have h5 : (1 - s) / 4 * (M : ℝ) ≤ (1 - s) / 4 * X :=
      mul_le_mul_of_nonneg_left hXM (by positivity)
    have h6 : (1 - s) / 16 * (M : ℝ) + 3 * (1 - s) / 32 * M ≤ (1 - s) / 4 * M := by
      have : (0 : ℝ) ≤ (1 - s) * M := by positivity
      linarith
    linarith
  have hK : (M : ℝ) + 2 * E < (1 - s) / 2 * (((2 ^ K - 1 : ℕ) : ℝ) * M) := by
    have hcast : (((2 ^ K - 1 : ℕ) : ℝ)) = 2 ^ K - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]; norm_num
    rw [hcast]
    have h1 : (2 / (1 - s) + 2) * (M : ℝ) ≤ (2 ^ K - 1) * M :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (1 - s) / 2 * ((2 / (1 - s) + 2) * (M : ℝ)) = M + (1 - s) * M := by
      field_simp
    have h3 : (1 - s) / 2 * ((2 / (1 - s) + 2) * (M : ℝ)) ≤ (1 - s) / 2 * ((2 ^ K - 1) * M) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 0 < (1 - s) * (M : ℝ) := by positivity
    linarith
  obtain ⟨j, hjK, h, hh1, hh2, hmin⟩ := halving_select G (K := K) (M := M) (s := s) (E := E)
    hs1 w hlip htop hbot hw hK
  refine ⟨h, 2 ^ (j + 1) * M, ?_, ?_, ?_, ?_, hmin⟩
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hjK)
  · push_cast
    have h1 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
    have h0 : (0 : ℝ) ≤ 2 ^ K * M := by positivity
    nlinarith
  · have : ((2 ^ j * M : ℕ) : ℝ) ≤ h := by exact_mod_cast hh1
    push_cast at this ⊢
    rw [pow_succ]
    linarith
  · have h1 : c * ((2 ^ (j + 1) * M : ℕ) : ℝ) ≤ w (j + 1) := Nat.le_ceil _
    have h2 : ((h + w (j + 1) : ℕ) : ℝ) ≤ ((2 ^ (j + 1) * M : ℕ) : ℝ) := by exact_mod_cast hh2
    push_cast at h2 h1 ⊢
    rw [← hc]
    linarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.logb_le_logb_900, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteArithmetic.lean:94-96, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section Palette
variable {r : ℝ} {n : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem logb_le_logb_900 {B X : ℝ} (hB : 1 < B) (hX : 0 < X) (hX9 : X ≤ 900) :
    Real.logb B X ≤ Real.logb B 900 :=
  Real.logb_le_logb_of_le hB hX hX9

end Palette
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.logb_palBase_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteArithmetic.lean:74-92, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section Palette
variable {r : ℝ} {n : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- `log_B X ≤ θ n` once `r ≤ exp (-(log X) / θ)`. -/
theorem logb_palBase_le (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n) {X θ : ℝ} (hX : 1 ≤ X)
    (hθ : 0 < θ) (hrθ : r ≤ Real.exp (-(Real.log X / θ))) :
    Real.logb (palBase r n) X ≤ θ * n := by
  have hlogr : Real.log r ≤ -(Real.log X / θ) := by
    have := Real.log_le_log hr hrθ
    rwa [Real.log_exp] at this
  have hlogB : Real.log (palBase r n) = -(1 / (n : ℝ)) * Real.log r := by
    unfold palBase; rw [Real.log_rpow hr]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogBpos : 0 < Real.log (palBase r n) := Real.log_pos (palBase_gt_one hr hr1 hn)
  unfold Real.logb
  rw [div_le_iff₀ hlogBpos, hlogB]
  have h1 : θ * n * (-(1 / (n : ℝ)) * Real.log r) = θ * (-Real.log r) := by
    field_simp
  rw [h1]
  have h2 : Real.log X / θ ≤ -Real.log r := by linarith
  calc Real.log X = θ * (Real.log X / θ) := by field_simp
    _ ≤ θ * (-Real.log r) := mul_le_mul_of_nonneg_left h2 hθ.le

end Palette
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.cellProfile_ge, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Profiles.lean:244-276, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Lower bound from normalized Frostman: if every ball of radius `2 B ^ (-i)` around a pin holds
at most `C · 2 B ^ (-i) · #Q` pins, then `G i ≥ i - log_B (2 C)`. -/
theorem cellProfile_ge {Q : Finset E2} (hQ : Q.Nonempty) {B C : ℝ} (hB : 1 < B) (hC : 0 < C)
    (i : ℕ)
    (hfr : ∀ x ∈ Q, ((Q.filter (fun z => dist z x ≤ 2 * B ^ (-(i : ℝ)))).card : ℝ) ≤
      C * (2 * B ^ (-(i : ℝ))) * Q.card) :
    (i : ℝ) - Real.logb B (2 * C) ≤ cellProfile Q B i := by
  have hB0 : 0 < B := by linarith
  have hρ : 0 < B ^ (-(i : ℝ)) := Real.rpow_pos_of_pos hB0 _
  have hQpos : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hcnt := card_le_cellCount_mul Q hρ hfr
  have hpos : (0 : ℝ) < cellCount Q (B ^ (-(i : ℝ))) := by exact_mod_cast cellCount_pos hQ _
  -- #Q ≤ C 2 B^-i #Q cellCount, so 1 ≤ 2 C B^-i cellCount, i.e. B^i ≤ 2C cellCount
  have h1 : (1 : ℝ) ≤ 2 * C * B ^ (-(i : ℝ)) * cellCount Q (B ^ (-(i : ℝ))) := by
    have : (Q.card : ℝ) * 1 ≤ Q.card * (2 * C * B ^ (-(i : ℝ)) * cellCount Q (B ^ (-(i : ℝ)))) := by
      calc (Q.card : ℝ) * 1 = Q.card := by ring
        _ ≤ C * (2 * B ^ (-(i : ℝ))) * Q.card * cellCount Q (B ^ (-(i : ℝ))) := hcnt
        _ = Q.card * (2 * C * B ^ (-(i : ℝ)) * cellCount Q (B ^ (-(i : ℝ)))) := by ring
    exact le_of_mul_le_mul_left this hQpos
  have h2 : B ^ (i : ℝ) ≤ 2 * C * cellCount Q (B ^ (-(i : ℝ))) := by
    have hBi : B ^ (i : ℝ) * B ^ (-(i : ℝ)) = 1 := by
      rw [← Real.rpow_add hB0]; simp
    have hBi0 : 0 < B ^ (i : ℝ) := Real.rpow_pos_of_pos hB0 _
    calc B ^ (i : ℝ) = B ^ (i : ℝ) * 1 := by ring
      _ ≤ B ^ (i : ℝ) * (2 * C * B ^ (-(i : ℝ)) * cellCount Q (B ^ (-(i : ℝ)))) :=
          mul_le_mul_of_nonneg_left h1 hBi0.le
      _ = (B ^ (i : ℝ) * B ^ (-(i : ℝ))) * (2 * C * cellCount Q (B ^ (-(i : ℝ)))) := by ring
      _ = 2 * C * cellCount Q (B ^ (-(i : ℝ))) := by rw [hBi, one_mul]
  have h3 : Real.logb B (B ^ (i : ℝ)) ≤ Real.logb B (2 * C * cellCount Q (B ^ (-(i : ℝ)))) :=
    Real.logb_le_logb_of_le hB (Real.rpow_pos_of_pos hB0 _) h2
  rw [Real.logb_rpow hB0 (by linarith), Real.logb_mul (by positivity) hpos.ne'] at h3
  unfold cellProfile
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.logb_palBase_rpow, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/PaletteArithmetic.lean:30-33, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
section Palette
variable {r : ℝ} {n : ℕ}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem logb_palBase_rpow (hr : 0 < r) (hr1 : r < 1) (hn : 0 < n) (x : ℝ) :
    Real.logb (palBase r n) (r ^ x) = -(n : ℝ) * x := by
  rw [rpow_eq_palBase hr hn x, Real.logb_rpow (palBase_pos hr)
    (palBase_gt_one hr hr1 hn).ne']

end Palette
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
