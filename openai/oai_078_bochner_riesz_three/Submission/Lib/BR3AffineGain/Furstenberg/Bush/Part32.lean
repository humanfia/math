-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part32.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part31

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
--   Submission.Obl.wz_nsp_full_counted_hierarchy.constant_power_cutoff, obligation o058, Submission/Obl/wz_nsp_full_counted_hierarchy/Budgets.lean:7-17, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Absorb any fixed positive constant into a prescribed negative power. -/
theorem constant_power_cutoff {C u : ℝ} (hC : 0 < C) (hu : 0 < u) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d → C ≤ δ ^ (-u) := by
  refine ⟨C ^ (-1 / u), Real.rpow_pos_of_pos hC _, ?_⟩
  intro δ hδ hδd
  have he : (C ^ (-1 / u)) ^ (-u) = C := by
    rw [← Real.rpow_mul hC.le]
    have hx : (-1 / u) * (-u) = 1 := by field_simp
    rw [hx, Real.rpow_one]
  rw [← he]
  exact Real.rpow_le_rpow_of_nonpos hδ hδd (by linarith)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nsp_full_counted_hierarchy.log_count_power_bound, obligation o058, Submission/Obl/wz_nsp_full_counted_hierarchy/Arithmetic.lean:51-74, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
open scoped BigOperators
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A polynomial bound on the number of parents costs an arbitrarily small
power in the logarithmic factor of the single-scale theorem. -/
theorem log_count_power_bound {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ K : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ K →
      K ≤ δ ^ (-p) → Real.log (2 + K) ≤ C * δ ^ (-θ) := by
  let q := θ / p
  have hq : 0 < q := div_pos hθ hp
  refine ⟨3 ^ q / q, by positivity, ?_⟩
  intro δ K hδ hδ1 hK hbound
  have hpow : 1 ≤ δ ^ (-p) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -p ≤ 0 by linarith)
  have hsum : 2 + K ≤ 3 * δ ^ (-p) := by linarith
  have hexp : -p * q = -θ := by dsimp [q]; field_simp
  calc
    Real.log (2 + K) ≤ (2 + K) ^ q / q :=
      Real.log_le_rpow_div (by linarith) hq
    _ ≤ (3 * δ ^ (-p)) ^ q / q := by
      apply div_le_div_of_nonneg_right _ hq.le
      exact Real.rpow_le_rpow (by linarith) hsum hq.le
    _ = (3 ^ q / q) * δ ^ (-θ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ.le _),
        ← Real.rpow_mul hδ.le, hexp]
      ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_tower_balanced_refinement.exists_size_color, obligation o036, Submission/Obl/wz_tower_balanced_refinement/Regularize.lean:118-142, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped ENNReal
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A polynomial cardinality bound gives a bounded number of multiplicative size classes. -/
theorem exists_size_color (n q : ℕ) (R : ℝ) (hq : 0 < q) (hR : 1 < R)
    (hn : (n : ℝ) < R ^ q) :
    ∃ color : ℕ → Fin q, ∀ a b : ℕ, 0 < a → a ≤ n → 0 < b → b ≤ n →
      color a = color b → (a : ℝ) ≤ R * b := by
  classical
  have hex (a : ℕ) := exists_nat_pow_near (le_max_right (a : ℝ) 1) hR
  let k : ℕ → ℕ := fun a => Nat.find (hex a)
  have hspec (a : ℕ) (ha : 0 < a) : R ^ k a ≤ (a : ℝ) ∧ (a : ℝ) < R ^ (k a + 1) := by
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    simpa only [k, max_eq_left h1] using Nat.find_spec (hex a)
  have hk (a : ℕ) (ha : 0 < a) (han : a ≤ n) : k a < q := by
    apply (pow_lt_pow_iff_right₀ hR).mp
    exact (hspec a ha).1.trans_lt ((Nat.cast_le.mpr han).trans_lt hn)
  let color : ℕ → Fin q := fun a =>
    if h : 0 < a ∧ a ≤ n then ⟨k a, hk a h.1 h.2⟩ else ⟨0, hq⟩
  refine ⟨color, ?_⟩
  intro a b ha han hb hbn heq
  have heq' : k a = k b := by
    have h := congrArg Fin.val heq
    simpa [color, ha, han, hb, hbn] using h
  calc
    (a : ℝ) ≤ R ^ (k a + 1) := (hspec a ha).2.le
    _ = R * R ^ k b := by rw [heq', pow_succ, mul_comm]
    _ ≤ R * b := mul_le_mul_of_nonneg_left (hspec b hb).1 (by linarith)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nsp_full_counted_hierarchy.size_color_power, obligation o058, Submission/Obl/wz_nsp_full_counted_hierarchy/ColorBudget.lean:6-38, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A fixed multiplicative ratio needs only logarithmically many size colors;
the color count costs an arbitrarily small power of the scale. -/
theorem size_color_power {p θ R : ℝ} (hp : 0 < p) (hθ : 0 < θ) (hR : 1 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (n : ℕ), 0 < δ → δ ≤ 1 → 0 < n →
      (n : ℝ) ≤ δ ^ (-p) → ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C * δ ^ (-θ) ∧
        ∃ color : ℕ → Fin q, ∀ a b : ℕ, 0 < a → a ≤ n → 0 < b → b ≤ n →
          color a = color b → (a : ℝ) ≤ R * b := by
  obtain ⟨C, hC, hlog⟩ := log_count_power_bound hp hθ
  have hlogR : 0 < Real.log R := Real.log_pos hR
  refine ⟨C / Real.log R + 1, by positivity, ?_⟩
  intro δ n hδ hδ1 hn hbound
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near hn1 hR
  have hklog : (k : ℝ) * Real.log R ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_pow] using
      Real.log_le_log (pow_pos (by linarith : 0 < R) k) hlo
  have hnlog : Real.log (n : ℝ) ≤ C * δ ^ (-θ) := by
    apply le_trans (Real.log_le_log (by exact_mod_cast hn) (by linarith))
      (hlog δ n hδ hδ1 (Nat.cast_nonneg _) hbound)
  have hk : (k : ℝ) ≤ (C / Real.log R) * δ ^ (-θ) := by
    apply (le_div_iff₀ hlogR).mpr at hklog
    calc
      (k : ℝ) ≤ Real.log (n : ℝ) / Real.log R := hklog
      _ ≤ (C * δ ^ (-θ)) / Real.log R := div_le_div_of_nonneg_right hnlog hlogR.le
      _ = _ := by ring
  have hpow : 1 ≤ δ ^ (-θ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -θ ≤ 0 by linarith)
  refine ⟨k + 1, by omega, ?_, ?_⟩
  · push_cast
    nlinarith
  · exact Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement.exists_size_color n (k + 1) R
      (by omega) hR hhi

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_nsp_full_counted_hierarchy.regularization_color_budget, obligation o058, Submission/Obl/wz_nsp_full_counted_hierarchy/ColorBudget.lean:40-70, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A bounded number of fixed-ratio regularizations costs at most a prescribed
small power, uniformly for polynomially bounded original family sizes. -/
theorem regularization_color_budget {u : ℝ} (hu : 0 < u) (B : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ (δ : ℝ) (n : ℕ), 0 < δ → δ ≤ 1 → δ ≤ d →
      0 < n → (n : ℝ) ≤ δ ^ (-7 : ℝ) →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ^ B ≤ δ ^ (-u) ∧
        ∃ color : ℕ → Fin q, ∀ a b : ℕ, 0 < a → a ≤ n → 0 < b → b ≤ n →
          color a = color b → (a : ℝ) ≤ (4 / 3 : ℝ) * b := by
  let θ := u / (2 * ((B : ℝ) + 1))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨C, hC, hcolor⟩ := size_color_power (show (0 : ℝ) < 7 by norm_num) hθ
    (show (1 : ℝ) < 4 / 3 by norm_num)
  obtain ⟨d, hd, hconstant⟩ := constant_power_cutoff hC hθ
  refine ⟨d, hd, ?_⟩
  intro δ n hδ hδ1 hδd hn hbound
  obtain ⟨q, hq, hqbound, color, hc⟩ := hcolor δ n hδ hδ1 hn hbound
  have hq' : (q : ℝ) ≤ δ ^ (-2 * θ) := by
    calc
      (q : ℝ) ≤ C * δ ^ (-θ) := hqbound
      _ ≤ δ ^ (-θ) * δ ^ (-θ) :=
        mul_le_mul_of_nonneg_right (hconstant δ hδ hδd) (Real.rpow_nonneg hδ.le _)
      _ = δ ^ (-2 * θ) := by rw [← Real.rpow_add hδ]; congr 1; ring
  refine ⟨q, hq, ?_, color, hc⟩
  calc
    (q : ℝ) ^ B ≤ (δ ^ (-2 * θ)) ^ B := pow_le_pow_left₀ (Nat.cast_nonneg _) hq' B
    _ = δ ^ ((-2 * θ) * B) := (Real.rpow_mul_natCast hδ.le _ _).symm
    _ ≤ δ ^ (-u) := by
      apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      have hden : 0 < (B : ℝ) + 1 := by positivity
      have he : 2 * θ * ((B : ℝ) + 1) = u := by dsimp [θ]; field_simp
      nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.Multiscale.regularize_finite_partitions_power, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/Multiscale/PowerRegularization.lean:10-72, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A bounded number of arbitrary incidence partitions can be balanced with
an arbitrarily small power loss, uniformly over polynomially sized families. -/
theorem regularize_finite_partitions_power (ε : ℝ) (hε : 0 < ε) (B : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ {α I : Type*} [DecidableEq α] [Fintype I] [DecidableEq I] [Nonempty I]
        {Y : I → Type*} [∀ i, DecidableEq (Y i)],
        Fintype.card I ≤ B →
        ∀ (H : Finset α), H.Nonempty → (H.card : ℝ) ≤ δ ^ (-7 : ℝ) →
        ∀ f : ∀ i, α → Y i,
        ∃ S ⊆ H, S.Nonempty ∧ δ ^ ε * (H.card : ℝ) ≤ S.card ∧
          ∀ i, Balanced S (f i) (δ ^ (-ε)) := by
  classical
  obtain ⟨d₁, hd₁, hcolors⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy.regularization_color_budget
      (show 0 < ε / 2 by linarith) B
  obtain ⟨d₂, hd₂, hd₂1, hconst⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound
      (8 * ((B : ℝ) + 1)) (show 0 < ε / 2 by linarith)
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, (min_le_right _ _).trans hd₂1, ?_⟩
  intro δ hδ hδsmall α I _ _ _ _ Y _ hIB H hH hHbound f
  have hδ1 : δ ≤ 1 := (hδsmall.trans (min_le_right _ _)).trans hd₂1
  obtain ⟨q, hq, hqB, color, hc⟩ := hcolors δ H.card hδ hδ1
    (hδsmall.trans (min_le_left _ _)) (Finset.card_pos.mpr hH) hHbound
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqI : (q : ℝ) ^ Fintype.card I ≤ δ ^ (-(ε / 2)) :=
    (pow_le_pow_right₀ hq1 hIB).trans hqB
  have hconstant := hconst δ hδ (hδsmall.trans (min_le_right _ _))
  have hpow : δ ^ (-(ε / 2)) * δ ^ (-(ε / 2)) = δ ^ (-ε) := by
    rw [← Real.rpow_add hδ]
    congr 1
    ring
  have hIBR : (Fintype.card I : ℝ) ≤ B := by exact_mod_cast hIB
  have hmassloss : 2 * (q : ℝ) ^ Fintype.card I ≤ δ ^ (-ε) := by
    calc
      _ ≤ (8 * ((B : ℝ) + 1)) * δ ^ (-(ε / 2)) := by
        apply mul_le_mul (by have hb0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _; linarith) hqI (by positivity) (by positivity)
      _ ≤ δ ^ (-(ε / 2)) * δ ^ (-(ε / 2)) :=
        mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg hδ.le _)
      _ = _ := hpow
  have hballoss : 8 * (Fintype.card I : ℝ) * (q : ℝ) ^ Fintype.card I ≤ δ ^ (-ε) := by
    calc
      _ ≤ (8 * ((B : ℝ) + 1)) * δ ^ (-(ε / 2)) := by
        apply mul_le_mul (by linarith) hqI (by positivity) (by positivity)
      _ ≤ δ ^ (-(ε / 2)) * δ ^ (-(ε / 2)) :=
        mul_le_mul_of_nonneg_right hconstant (Real.rpow_nonneg hδ.le _)
      _ = _ := hpow
  obtain ⟨S, hSH, hSne, hmass, hbal⟩ := regularize_finite_partitions H hH f hq color (by
    intro a b ha han hb hbn hab
    have hh := hc a b ha han hb hbn hab
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    linarith)
  refine ⟨S, hSH, hSne, ?_, ?_⟩
  · calc
      δ ^ ε * (H.card : ℝ) ≤ δ ^ ε * ((2 * (q : ℝ) ^ Fintype.card I) * S.card) :=
        mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hδ.le _)
      _ ≤ δ ^ ε * (δ ^ (-ε) * S.card) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hδ.le _)
        exact mul_le_mul_of_nonneg_right hmassloss (Nat.cast_nonneg _)
      _ = S.card := by rw [← mul_assoc, ← Real.rpow_add hδ]; simp
  · intro i x hx y hy
    exact (hbal i x hx y hy).trans
      (mul_le_mul_of_nonneg_right hballoss (Nat.cast_nonneg _))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.FailData.regularize, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Regularize.lean:56-255, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit c7aca52cd124.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem FailData.regularize (s ε : ℝ) (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 < ε) (B : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ ∀ r ε₀ η : ℝ, r ≤ r₀ → 0 ≤ η → η ≤ 1 →
      ∀ (P : Finset E2) (D : Finset (E2 × E2)), FailData r s ε₀ η P D →
      ∀ {I : Type} [Fintype I] [DecidableEq I] {Y : I → Type} [∀ i, DecidableEq (Y i)],
        Fintype.card I ≤ B → ∀ f : ∀ i, E2 × E2 → Y i,
        ∃ S ⊆ D, r ^ ε * (D.card : ℝ) ≤ S.card ∧
          FailData r s ε₀ (3 * η + 2 * ε) (S.image Prod.fst) S ∧
          Balanced S Prod.fst (r ^ (-ε)) ∧ ∀ i, Balanced S (f i) (r ^ (-ε)) := by
  classical
  obtain ⟨δ₀, hδ₀, hδ₀1, hreg⟩ := regularize_finite_partitions_power ε hε (B + 1)
  obtain ⟨r₁, hr₁, hr₁spec⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
    (a := ε) (B := 1 / 2) hε (by norm_num)
  refine ⟨min (min δ₀ r₁) (1 / 2), lt_min (lt_min hδ₀ hr₁) (by norm_num),
    min_le_right _ _, ?_⟩
  intro r ε₀ η hrr₀ hη0 hη1 P D h I _ _ Y _ hIB f
  have hr : 0 < r := h.r_pos
  have hrδ : r ≤ δ₀ := hrr₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrr₁ : r ≤ r₁ := hrr₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrhalf : r ≤ 1 / 2 := hrr₀.trans (min_le_right _ _)
  have hr1 : r ≤ 1 := by linarith
  have hrε : r ^ ε ≤ 1 / 2 := hr₁spec r hr hrr₁
  -- sizes of `D`
  have hbushD : ∀ p ∈ P, ((bushOf D p).card : ℝ) ≤ r ^ (-η) * (2 / r) ^ s :=
    fun p hp => h.bush_le (by linarith) hp
  have hDsum := card_eq_sum_bushOf (fun q hq => (h.D_mem q hq).1)
  have hPcard := h.P_card_le (by linarith)
  have hrη : r ^ (-η) ≤ r⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have h2rs : (2 / r) ^ s ≤ 2 / r :=
    Real.rpow_le_self_of_one_le (by rw [le_div_iff₀ hr]; linarith) hs1
  have hDle : (D.card : ℝ) ≤ r ^ (-7 : ℝ) := by
    have h1 : (D.card : ℝ) ≤ P.card * (r ^ (-η) * (2 / r) ^ s) := by
      rw [hDsum]
      calc ∑ p ∈ P, ((bushOf D p).card : ℝ) ≤ ∑ _p ∈ P, r ^ (-η) * (2 / r) ^ s :=
            Finset.sum_le_sum hbushD
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (P.card : ℝ) * (r ^ (-η) * (2 / r) ^ s) ≤ (r⁻¹ * (4 / r)) * (r⁻¹ * (2 / r)) := by
      apply mul_le_mul (hPcard.trans (mul_le_mul_of_nonneg_right hrη (by positivity)))
        (mul_le_mul hrη h2rs (by positivity) (by positivity)) (by positivity) (by positivity)
    have h3 : (r⁻¹ * (4 / r)) * (r⁻¹ * (2 / r)) = 8 * r⁻¹ ^ 4 := by
      field_simp; ring
    have h4 : (8 : ℝ) * r⁻¹ ^ 4 ≤ r ^ (-7 : ℝ) := by
      have hr3 : r ^ 3 ≤ 1 / 8 := by
        calc r ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hr.le hrhalf 3
          _ = 1 / 8 := by norm_num
      have h7 : r ^ (-7 : ℝ) = r⁻¹ ^ 7 := by
        rw [Real.rpow_neg hr.le, inv_pow]
        norm_num
      rw [h7]
      have hri : (1 : ℝ) ≤ r⁻¹ := one_le_inv_iff₀.mpr ⟨hr, hr1⟩
      have : r⁻¹ ^ 7 = r⁻¹ ^ 4 * (r⁻¹) ^ 3 := by ring
      rw [this]
      have h8 : (8 : ℝ) ≤ r⁻¹ ^ 3 := by
        rw [inv_pow, le_inv_comm₀ (by norm_num) (by positivity)]
        linarith
      nlinarith [pow_pos (inv_pos.mpr hr) 4]
    linarith
  have hDne : D.Nonempty := by
    obtain ⟨p, hp⟩ := h.P_ne
    have hb := h.D_card p hp
    have hpos : (0 : ℝ) < ((bushOf D p).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hr _) hb
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
    exact ⟨(p, e), mem_bushOf.mp he⟩
  -- regularize
  have hcard : Fintype.card (Option I) ≤ B + 1 := by
    rw [Fintype.card_option]; omega
  obtain ⟨S, hSD, hSne, hmass, hbal⟩ :=
    hreg r hr hrδ (α := E2 × E2) (I := Option I) (Y := withFst Y) hcard D hDne hDle (addFst f)
  have hbalfst : Balanced S Prod.fst (r ^ (-ε)) := hbal none
  refine ⟨S, hSD, hmass, ?_, hbalfst, fun i => hbal (some i)⟩
  -- the regularized family is again `FailData`
  set Q := S.image Prod.fst with hQ
  have hQP : Q ⊆ P := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (h.D_mem q (hSD hq)).1
  have hQne : Q.Nonempty := hSne.image _
  have hη' : η ≤ 3 * η + 2 * ε := by linarith
  have hrpow_mono : ∀ a b : ℝ, a ≤ b → r ^ b ≤ r ^ a :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_ge hr hr1 hab
  have hSsum := card_eq_sum_bushOf (P := Q) (D := S)
    (fun q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hPlow : r ^ (η - s) * (P.card : ℝ) ≤ D.card := by
    rw [hDsum]
    calc r ^ (η - s) * (P.card : ℝ) = ∑ _p ∈ P, r ^ (η - s) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun p hp => h.D_card p hp)
  have hQcardP : (Q.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hQP
  have hQpos : (0 : ℝ) < Q.card := by exact_mod_cast hQne.card_pos
  -- every bush of `S` is large
  have hbushS : ∀ p ∈ Q, r ^ (2 * ε + η - s) ≤ ((bushOf S p).card : ℝ) := by
    intro p hp
    have hsum_le : (S.card : ℝ) ≤ Q.card * (r ^ (-ε) * (bushOf S p).card) := by
      rw [hSsum]
      calc ∑ p' ∈ Q, ((bushOf S p').card : ℝ) ≤ ∑ _p' ∈ Q, r ^ (-ε) * (bushOf S p).card :=
            Finset.sum_le_sum (fun p' hp' => bush_le_of_balanced hbalfst hp' hp)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hchain : r ^ ε * (r ^ (η - s) * (P.card : ℝ)) ≤ Q.card * (r ^ (-ε) * (bushOf S p).card) :=
      (mul_le_mul_of_nonneg_left hPlow (Real.rpow_nonneg hr.le _)).trans (hmass.trans hsum_le)
    have hrε2 : r ^ ε * r ^ ε = r ^ (2 * ε) := by rw [← Real.rpow_add hr]; ring_nf
    have hrεinv : r ^ ε * r ^ (-ε) = 1 := by rw [← Real.rpow_add hr]; simp
    have hkey : r ^ (2 * ε) * r ^ (η - s) * (P.card : ℝ) ≤ Q.card * (bushOf S p).card := by
      have := mul_le_mul_of_nonneg_left hchain (Real.rpow_nonneg hr.le ε)
      calc r ^ (2 * ε) * r ^ (η - s) * (P.card : ℝ)
          = r ^ ε * (r ^ ε * (r ^ (η - s) * (P.card : ℝ))) := by rw [← hrε2]; ring
        _ ≤ r ^ ε * (Q.card * (r ^ (-ε) * (bushOf S p).card)) := this
        _ = (r ^ ε * r ^ (-ε)) * (Q.card * (bushOf S p).card) := by ring
        _ = Q.card * (bushOf S p).card := by rw [hrεinv, one_mul]
    have hsplit : r ^ (2 * ε + η - s) = r ^ (2 * ε) * r ^ (η - s) := by
      rw [← Real.rpow_add hr]; ring_nf
    rw [hsplit]
    have hPpos : (0 : ℝ) < P.card := lt_of_lt_of_le hQpos hQcardP
    have : r ^ (2 * ε) * r ^ (η - s) * (Q.card : ℝ) ≤ Q.card * (bushOf S p).card := by
      calc r ^ (2 * ε) * r ^ (η - s) * (Q.card : ℝ)
          ≤ r ^ (2 * ε) * r ^ (η - s) * (P.card : ℝ) :=
            mul_le_mul_of_nonneg_left hQcardP (by positivity)
        _ ≤ _ := hkey
    nlinarith [this, hQpos]
  refine ⟨hr, hQne, fun p hp => h.P_norm p (hQP hp),
    fun p hp p' hp' hne => h.P_sep p (hQP hp) p' (hQP hp') hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- number of pins
    have hbushSle : ∀ p ∈ Q, ((bushOf S p).card : ℝ) ≤ r ^ (-η) * (2 / r) ^ s := by
      intro p hp
      have hsub : bushOf S p ⊆ bushOf D p := by
        intro e he
        exact mem_bushOf.mpr (hSD (mem_bushOf.mp he))
      exact (by exact_mod_cast Finset.card_le_card hsub : ((bushOf S p).card : ℝ) ≤ _).trans
        (hbushD p (hQP hp))
    have hSle : (S.card : ℝ) ≤ Q.card * (r ^ (-η) * (2 / r) ^ s) := by
      rw [hSsum]
      calc ∑ p ∈ Q, ((bushOf S p).card : ℝ) ≤ ∑ _p ∈ Q, r ^ (-η) * (2 / r) ^ s :=
            Finset.sum_le_sum hbushSle
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2s : (2 / r) ^ s = 2 ^ s * r ^ (-s) := by
      rw [Real.div_rpow (by norm_num) hr.le, Real.rpow_neg hr.le]; ring
    have h2s2 : (2 : ℝ) ^ s ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) hs1
    have hlow : r ^ ε * (r ^ (η - s) * r ^ (η - 1)) ≤ Q.card * (r ^ (-η) * (2 * r ^ (-s))) := by
      calc r ^ ε * (r ^ (η - s) * r ^ (η - 1))
          ≤ r ^ ε * (r ^ (η - s) * P.card) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
            exact mul_le_mul_of_nonneg_left h.P_card (Real.rpow_nonneg hr.le _)
        _ ≤ r ^ ε * D.card := mul_le_mul_of_nonneg_left hPlow (Real.rpow_nonneg hr.le _)
        _ ≤ S.card := hmass
        _ ≤ Q.card * (r ^ (-η) * (2 / r) ^ s) := hSle
        _ ≤ Q.card * (r ^ (-η) * (2 * r ^ (-s))) := by
            rw [h2s]
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
            exact mul_le_mul_of_nonneg_right h2s2 (Real.rpow_nonneg hr.le _)
    -- rearrange: Q ≥ r^(ε + 3η - 1) / 2 ≥ r^(2ε + 3η - 1)
    have hA : r ^ ε * (r ^ (η - s) * r ^ (η - 1)) =
        (r ^ (ε + 3 * η - 1)) * (r ^ (-η) * r ^ (-s)) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
      ring_nf
    rw [hA] at hlow
    have hpos : 0 < r ^ (-η) * r ^ (-s) := by positivity
    have hQge : r ^ (ε + 3 * η - 1) ≤ 2 * Q.card := by
      have : r ^ (ε + 3 * η - 1) * (r ^ (-η) * r ^ (-s)) ≤
          (2 * Q.card) * (r ^ (-η) * r ^ (-s)) := by nlinarith [hlow]
      exact le_of_mul_le_mul_right this hpos
    have hsplit : r ^ (3 * η + 2 * ε - 1) = r ^ ε * r ^ (ε + 3 * η - 1) := by
      rw [← Real.rpow_add hr]; ring_nf
    rw [hsplit]
    have hnn : 0 ≤ r ^ (ε + 3 * η - 1) := Real.rpow_nonneg hr.le _
    nlinarith [hrε, hQge, hnn]
  · -- Katz--Tao bound for the pins
    intro x ρ hρ
    have hsub : Q.filter (fun p => dist p x ≤ ρ) ⊆ P.filter (fun p => dist p x ≤ ρ) :=
      Finset.filter_subset_filter _ hQP
    have h1 := (by exact_mod_cast Finset.card_le_card hsub :
      ((Q.filter (fun p => dist p x ≤ ρ)).card : ℝ) ≤ (P.filter (fun p => dist p x ≤ ρ)).card)
    have hρr : 0 ≤ ρ / r := div_nonneg (hr.le.trans hρ) hr.le
    calc _ ≤ _ := h1
      _ ≤ r ^ (-η) * (ρ / r) := h.P_kt x ρ hρ
      _ ≤ r ^ (-(3 * η + 2 * ε)) * (ρ / r) :=
        mul_le_mul_of_nonneg_right (hrpow_mono _ _ (by linarith)) hρr
  · intro q hq
    exact ⟨Finset.mem_image.mpr ⟨q, hq, rfl⟩, (h.D_mem q (hSD hq)).2⟩
  · intro p hp
    exact (hrpow_mono _ _ (by linarith)).trans (hbushS p hp)
  · intro p e e' he he' hne
    exact h.D_sep p e e' (hSD he) (hSD he') hne
  · intro p hp u hu ρ hρ
    have hsub : (bushOf S p).filter (fun e => dist e u ≤ ρ) ⊆
        (bushOf D p).filter (fun e => dist e u ≤ ρ) := by
      apply Finset.filter_subset_filter
      intro e he
      exact mem_bushOf.mpr (hSD (mem_bushOf.mp he))
    have h1 := (by exact_mod_cast Finset.card_le_card hsub :
      (((bushOf S p).filter (fun e => dist e u ≤ ρ)).card : ℝ) ≤
        ((bushOf D p).filter (fun e => dist e u ≤ ρ)).card)
    have hρr : 0 ≤ (ρ / r) ^ s := Real.rpow_nonneg (div_nonneg (hr.le.trans hρ) hr.le) _
    calc _ ≤ _ := h1
      _ ≤ r ^ (-η) * (ρ / r) ^ s := h.D_kt p (hQP hp) u hu ρ hρ
      _ ≤ r ^ (-(3 * η + 2 * ε)) * (ρ / r) ^ s :=
        mul_le_mul_of_nonneg_right (hrpow_mono _ _ (by linarith)) hρr
  · intro J hJ hsep
    exact h.few_lines J (hJ.trans hSD) hsep

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.classSize, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/LinePins.lean:35-37, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The labels of the class of `q`. -/
def classSize (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (q : E2 × E2) : ℕ :=
  (D.filter (fun q' => cls q' = cls q)).card

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.nearClass, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/LinePins.lean:30-33, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The labels of the class of `q` whose point is within `c` of the point of `q`. -/
def nearClass (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (q : E2 × E2) (c : ℝ) :
    Finset (E2 × E2) :=
  D.filter (fun q' => cls q' = cls q ∧ dist q.1 q'.1 < c)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.badLabels, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Config.lean:71-76, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The labels whose class has more than `Bt (r 2 ^ k) ^ (1 - s)` times its size within
`r 2 ^ k` of their point, at some `k ≤ K₀`. -/
def badLabels (S : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (r s Bt : ℝ) (K₀ : ℕ) :
    Finset (E2 × E2) :=
  S.filter (fun q => ∃ k ≤ K₀, Bt * (r * 2 ^ k) ^ (1 - s) * (classSize S cls q : ℝ) <
    ((nearClass S cls q (r * 2 ^ k)).card : ℝ))

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.sum_nearClass, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/LinePins.lean:39-71, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Summing the near-class counts over the labels counts the near same-class pairs. -/
theorem sum_nearClass (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) (c : ℝ) :
    ∑ q ∈ D, ((nearClass D cls q c).card : ℝ) =
      (((sameClass D cls).filter (fun qq => dist qq.1.1 qq.2.1 < c)).card : ℝ) := by
  classical
  have hmaps : Set.MapsTo (fun qq : (E2 × E2) × (E2 × E2) => qq.1)
      (((sameClass D cls).filter (fun qq => dist qq.1.1 qq.2.1 < c)) :
        Set ((E2 × E2) × (E2 × E2))) (D : Set (E2 × E2)) := by
    intro qq hqq
    rw [Finset.mem_coe] at hqq
    simp only [sameClass, Finset.mem_filter, Finset.mem_product] at hqq
    exact hqq.1.1.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  apply Finset.card_bij (fun q' _ => (q, q'))
  · intro q' hq'
    simp only [nearClass, Finset.mem_filter] at hq'
    obtain ⟨hq'D, hcl, hd⟩ := hq'
    simp only [sameClass, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨⟨hq, hq'D⟩, hcl.symm⟩, hd⟩, trivial⟩
  · intro a _ b _ heq
    exact (Prod.ext_iff.mp heq).2
  · intro qq hqq
    simp only [sameClass, Finset.mem_filter, Finset.mem_product] at hqq
    obtain ⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, h5⟩ := hqq
    refine ⟨qq.2, ?_, ?_⟩
    · simp only [nearClass, Finset.mem_filter]
      rw [← h5]
      exact ⟨h2, h3.symm, h4⟩
    · rw [← h5]

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bad_labels_weight_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/LinePins.lean:73-116, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Markov's inequality over the dyadic scales: the labels that are bad at some scale
`k ≤ K₀` carry class-size weight at most `∑ k ≤ K₀, E k / T k`. -/
theorem bad_labels_weight_le (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    {r : ℝ} (K₀ : ℕ) (E T : ℕ → ℝ) (hT : ∀ k, 0 < T k)
    (henergy : ∀ k ≤ K₀,
      (((sameClass D cls).filter (fun qq => dist qq.1.1 qq.2.1 < r * 2 ^ k)).card : ℝ) ≤
        E k) :
    ∑ q ∈ D.filter (fun q => ∃ k ≤ K₀,
        T k * (classSize D cls q : ℝ) < ((nearClass D cls q (r * 2 ^ k)).card : ℝ)),
      (classSize D cls q : ℝ) ≤ ∑ k ∈ Finset.range (K₀ + 1), E k / T k := by
  classical
  set Bad := D.filter (fun q => ∃ k ≤ K₀,
    T k * (classSize D cls q : ℝ) < ((nearClass D cls q (r * 2 ^ k)).card : ℝ)) with hBad
  have hpt : ∀ q ∈ Bad, (classSize D cls q : ℝ) ≤
      ∑ k ∈ Finset.range (K₀ + 1), ((nearClass D cls q (r * 2 ^ k)).card : ℝ) / T k := by
    intro q hq
    obtain ⟨-, k, hk, hlt⟩ := Finset.mem_filter.mp hq
    have hk' : k ∈ Finset.range (K₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have h1 : (classSize D cls q : ℝ) ≤ ((nearClass D cls q (r * 2 ^ k)).card : ℝ) / T k := by
      rw [le_div_iff₀ (hT k)]
      linarith
    refine h1.trans ?_
    exact Finset.single_le_sum (f := fun k => ((nearClass D cls q (r * 2 ^ k)).card : ℝ) / T k)
      (fun k _ => div_nonneg (Nat.cast_nonneg _) (hT k).le) hk'
  calc ∑ q ∈ Bad, (classSize D cls q : ℝ)
      ≤ ∑ q ∈ Bad, ∑ k ∈ Finset.range (K₀ + 1),
          ((nearClass D cls q (r * 2 ^ k)).card : ℝ) / T k := Finset.sum_le_sum hpt
    _ ≤ ∑ q ∈ D, ∑ k ∈ Finset.range (K₀ + 1),
          ((nearClass D cls q (r * 2 ^ k)).card : ℝ) / T k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro q _ _
        exact Finset.sum_nonneg (fun k _ => div_nonneg (Nat.cast_nonneg _) (hT k).le)
    _ = ∑ k ∈ Finset.range (K₀ + 1), (∑ q ∈ D,
          ((nearClass D cls q (r * 2 ^ k)).card : ℝ)) / T k := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_div]
    _ ≤ ∑ k ∈ Finset.range (K₀ + 1), E k / T k := by
        apply Finset.sum_le_sum
        intro k hk
        rw [sum_nearClass]
        exact div_le_div_of_nonneg_right
          (henergy k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (hT k).le

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.card_le_balanced, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigTools.lean:76-101, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Balance: `|S| ≤ K · #classes · (size of any class)`. -/
theorem card_le_balanced {S : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {K : ℝ}
    (hbal : Balanced S cls K) {q : E2 × E2} (hq : q ∈ S) :
    (S.card : ℝ) ≤ K * (S.image cls).card * (classSize S cls q : ℝ) := by
  classical
  have hsum : (S.card : ℝ) = ∑ ℓ ∈ S.image cls, ((S.filter (fun q' => cls q' = ℓ)).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := cls) (s := S) (t := S.image cls)
      (fun q' hq' => Finset.mem_image_of_mem cls hq')
    rw [this]; push_cast; rfl
  rw [hsum]
  have hfib : ∀ ℓ ∈ S.image cls,
      ((S.filter (fun q' => cls q' = ℓ)).card : ℝ) ≤ K * (classSize S cls q : ℝ) := by
    intro ℓ hℓ
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hℓ
    have hb := hbal q' hq' q hq
    have e1 : leafFiber S cls q' = S.filter (fun a => cls a = cls q') := by
      ext a; rw [mem_leafFiber', Finset.mem_filter]
    have e2 : leafFiber S cls q = S.filter (fun a => cls a = cls q) := by
      ext a; rw [mem_leafFiber', Finset.mem_filter]
    rw [e1, e2] at hb
    unfold classSize
    exact hb
  calc ∑ ℓ ∈ S.image cls, ((S.filter (fun q' => cls q' = ℓ)).card : ℝ)
      ≤ ∑ _ℓ ∈ S.image cls, K * (classSize S cls q : ℝ) := Finset.sum_le_sum hfib
    _ = K * (S.image cls).card * (classSize S cls q : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_card_P, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:213-222, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem fcls_card_P {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hr8 : r ≤ 8) : (P.card : ℝ) ≤ r ^ (-η) * (8 / r) := by
  have h1 := h.P_kt 0 8 hr8
  have h2 : P.filter (fun p => dist p 0 ≤ 8) = P := by
    apply Finset.filter_true_of_mem
    intro p hp
    rw [dist_zero_right]
    linarith [h.P_norm p hp]
  rw [h2] at h1
  exact h1

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_numeric, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:388-460, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
section Upper
variable {r s ε₀ η d : ℝ} {P : Finset E2} {D : Finset (E2 × E2)} {G : Finset ((E2 × E2) × (E2 × E2))}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem fcls_numeric {r s d X : ℝ} (hr : 0 < r) (hrd : r ≤ d) (hX : 1 ≤ X)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    X * (8 / r) * (4 * X * (X * (2 / r) ^ s +
        2 * X * ((52 : ℝ) ^ s * ((X / r) * d * (d / 2) ^ (-s) /
          (1 - (1 / 2 : ℝ) ^ (1 - s)))))) ≤
      10 ^ 4 / (1 - (1 / 2 : ℝ) ^ (1 - s)) * (X ^ 4 / r ^ 2) * d ^ (1 - s) := by
  have hd : 0 < d := lt_of_lt_of_le hr hrd
  have hq : (1 / 2 : ℝ) ^ (1 - s) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hq0 : 0 ≤ (1 / 2 : ℝ) ^ (1 - s) := Real.rpow_nonneg (by norm_num) _
  set q := (1 / 2 : ℝ) ^ (1 - s) with hqdef
  have hden : 0 < 1 - q := by linarith
  have hX0 : 0 < X := by linarith
  -- the pieces
  have h2s : (2 : ℝ) ^ s ≤ 2 := fcls_two_rpow_le hs0 hs1.le
  have h52s : (52 : ℝ) ^ s ≤ 52 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 52) hs1.le
  have h2s0 : 0 ≤ (2 : ℝ) ^ s := Real.rpow_nonneg (by norm_num) _
  have h52s0 : 0 ≤ (52 : ℝ) ^ s := Real.rpow_nonneg (by norm_num) _
  have hds : d * (d / 2) ^ (-s) = (2 : ℝ) ^ s * d ^ (1 - s) := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow hd.le (by norm_num),
      Real.rpow_sub hd, Real.rpow_one]
    field_simp
  have hrs : (2 / r) ^ s = (2 : ℝ) ^ s * r ^ (-s) := by
    rw [Real.div_rpow (by norm_num) hr.le, Real.rpow_neg hr.le, div_eq_mul_inv]
  -- r ^ (-s) * r ≤ d ^ (1 - s)
  have hr1s : r ^ (1 - s) ≤ d ^ (1 - s) := Real.rpow_le_rpow hr.le hrd (by linarith)
  have hrr : r ^ (-s) = r ^ (1 - s) / r := by
    rw [Real.rpow_sub hr, Real.rpow_one, Real.rpow_neg hr.le]
    field_simp
  have hd1s : 0 ≤ d ^ (1 - s) := Real.rpow_nonneg hd.le _
  have hX34 : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have hX3 : 0 ≤ X ^ 3 := by positivity
  rw [hrs, hrr]
  have hrew : X * (8 / r) * (4 * X * (X * ((2 : ℝ) ^ s * (r ^ (1 - s) / r)) +
        2 * X * ((52 : ℝ) ^ s * ((X / r) * d * (d / 2) ^ (-s) / (1 - q))))) =
      (32 * X ^ 3 * (2 : ℝ) ^ s * r ^ (1 - s) +
        64 * X ^ 4 * (52 : ℝ) ^ s * (d * (d / 2) ^ (-s)) / (1 - q)) / r ^ 2 := by
    field_simp
    ring
  rw [hrew, hds]
  have hrhs : 10 ^ 4 / (1 - q) * (X ^ 4 / r ^ 2) * d ^ (1 - s) =
      (10 ^ 4 * X ^ 4 * d ^ (1 - s) / (1 - q)) / r ^ 2 := by
    field_simp
  rw [hrhs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  -- first term
  have hq1 : 1 ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ hden]; linarith
  have ht1 : 32 * X ^ 3 * (2 : ℝ) ^ s * r ^ (1 - s) ≤ 64 * X ^ 4 * d ^ (1 - s) / (1 - q) := by
    have hA : 32 * X ^ 3 * (2 : ℝ) ^ s * r ^ (1 - s) ≤ 64 * X ^ 4 * d ^ (1 - s) := by
      have : X ^ 3 * (2 : ℝ) ^ s * r ^ (1 - s) ≤ X ^ 4 * 2 * d ^ (1 - s) := by
        apply mul_le_mul _ hr1s (Real.rpow_nonneg hr.le _) (by positivity)
        exact mul_le_mul hX34 h2s h2s0 (by positivity)
      nlinarith
    calc 32 * X ^ 3 * (2 : ℝ) ^ s * r ^ (1 - s) ≤ 64 * X ^ 4 * d ^ (1 - s) := hA
      _ = 64 * X ^ 4 * d ^ (1 - s) * 1 := by ring
      _ ≤ 64 * X ^ 4 * d ^ (1 - s) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left hq1 (by positivity)
      _ = 64 * X ^ 4 * d ^ (1 - s) / (1 - q) := by ring
  have ht2 : 64 * X ^ 4 * (52 : ℝ) ^ s * ((2 : ℝ) ^ s * d ^ (1 - s)) / (1 - q) ≤
      6656 * X ^ 4 * d ^ (1 - s) / (1 - q) := by
    apply div_le_div_of_nonneg_right _ hden.le
    have h1 : (52 : ℝ) ^ s * (2 : ℝ) ^ s ≤ 104 := by nlinarith
    have hX4 : 0 ≤ X ^ 4 * d ^ (1 - s) := by positivity
    nlinarith
  have hsum : 64 * X ^ 4 * d ^ (1 - s) / (1 - q) + 6656 * X ^ 4 * d ^ (1 - s) / (1 - q) ≤
      10 ^ 4 * X ^ 4 * d ^ (1 - s) / (1 - q) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hden.le
    have hX4 : 0 ≤ X ^ 4 * d ^ (1 - s) := by positivity
    nlinarith
  linarith

end Upper
end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_card_bush, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:158-169, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem fcls_card_bush {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hr : r ≤ 1 / 100) {p : E2} (hp : p ∈ P) :
    ((bushOf D p).card : ℝ) ≤ r ^ (-η) * (2 / r) ^ s := by
  have h1 := h.D_kt p hp ax0 norm_ax0 2 (by linarith)
  have hsub : (bushOf D p).filter (fun e => dist e ax0 ≤ 2) = bushOf D p := by
    apply Finset.filter_true_of_mem
    intro e he
    have he1 : ‖e‖ = 1 := (h.D_mem _ (mem_bushOf.mp he)).2
    calc dist e ax0 ≤ ‖e‖ + ‖ax0‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ = 2 := by rw [he1, norm_ax0]; norm_num
  rw [hsub] at h1
  exact h1

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_cell, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:283-332, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
section Upper
variable {r s ε₀ η d : ℝ} {P : Finset E2} {D : Finset (E2 × E2)} {G : Finset ((E2 × E2) × (E2 × E2))}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pairs of a fixed pair of points `(p, p')`. -/
theorem fcls_cell (h : FailData r s ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hG : ∀ qq ∈ G, qq.1 ∈ D ∧ qq.2 ∈ D ∧ dist qq.1.1 qq.2.1 < d ∧
      |inner ℝ (qq.2.1 - qq.1.1) qq.1.2| < 26 * r ∧
      (dist qq.2.2 qq.1.2 ≤ 2 * r ∨ dist qq.2.2 (-qq.1.2) ≤ 2 * r))
    {p p' : E2} (hp' : p' ∈ P) :
    (((G.filter (fun qq => qq.1.1 = p)).filter (fun qq => qq.2.1 = p')).card : ℝ) ≤
      4 * r ^ (-η) *
        (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ) := by
  have h1 : (((G.filter (fun qq => qq.1.1 = p)).filter (fun qq => qq.2.1 = p')).card : ℝ) ≤
      ∑ _e ∈ (bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r), 4 * r ^ (-η) := by
    apply cls_card_le_sum (g := fun qq => qq.1.2)
    · intro qq hqq
      simp only [Finset.mem_filter] at hqq
      obtain ⟨⟨hqG, hqp⟩, hqp'⟩ := hqq
      obtain ⟨hq1, -, -, hin, -⟩ := hG qq hqG
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [mem_bushOf, ← hqp]
        exact hq1
      · rw [← hqp, ← hqp']
        exact hin
    · intro e he
      have he1 : ‖e‖ = 1 := (h.D_mem _ (mem_bushOf.mp (Finset.mem_filter.mp he).1)).2
      refine le_trans ?_ (fcls_card_B h hs0 hs1 hp' he1)
      have hcard : ((((G.filter (fun qq => qq.1.1 = p)).filter
            (fun qq => qq.2.1 = p')).filter (fun qq => qq.1.2 = e)).card) ≤
          ((bushOf D p').filter
            (fun e' => dist e' e ≤ 2 * r ∨ dist e' (-e) ≤ 2 * r)).card := by
        apply Finset.card_le_card_of_injOn (fun qq => qq.2.2)
        · intro qq hqq
          rw [Finset.mem_coe] at hqq
          simp only [Finset.mem_filter] at hqq
          obtain ⟨⟨⟨hqG, hqp⟩, hqp'⟩, hqe⟩ := hqq
          obtain ⟨-, hq2, -, -, hcl⟩ := hG qq hqG
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [mem_bushOf, ← hqp']
            exact hq2
          · rw [← hqe]
            exact hcl
        · intro qq hqq qq' hqq' heq
          rw [Finset.mem_coe] at hqq hqq'
          simp only [Finset.mem_filter] at hqq hqq'
          obtain ⟨⟨⟨-, hqp⟩, hqp'⟩, hqe⟩ := hqq
          obtain ⟨⟨⟨-, hqp2⟩, hqp2'⟩, hqe2⟩ := hqq'
          exact Prod.ext (Prod.ext (hqp.trans hqp2.symm) (hqe.trans hqe2.symm))
            (Prod.ext (hqp'.trans hqp2'.symm) heq)
      exact_mod_cast hcard
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

end Upper
end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_energy, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:226-274, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem fcls_energy {r s ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s < 1) {p : E2} (hp : p ∈ P) {d : ℝ}
    (hd : r ≤ d) :
    ∑ p' ∈ (P.filter (fun p' => dist p p' < d)).erase p, (dist p' p) ^ (-s) ≤
      (r ^ (-η) / r) * d * (d / 2) ^ (-s) / (1 - (1 / 2 : ℝ) ^ (1 - s)) := by
  have hr := h.r_pos
  set S := (P.filter (fun p' => dist p p' < d)).erase p with hS
  have hd0 : 0 < d := lt_of_lt_of_le hr hd
  have hA : 0 ≤ r ^ (-η) / r := by positivity
  have hmemS : ∀ x ∈ S, x ≠ p ∧ x ∈ P ∧ dist p x < d := by
    intro x hx
    rw [hS, Finset.mem_erase, Finset.mem_filter] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2⟩
  have key := SP.sum_rpow_neg_le_of_count (X := S) (fun x => dist x.1 p)
    (A := r ^ (-η) / r) (R := d) (γ := s) hA hd0 hs0 hs1 ?_ ?_
  · have hsum : ∑ x : S, dist x.1 p ^ (-s) = ∑ x ∈ S, dist x p ^ (-s) :=
      Finset.sum_coe_sort S (fun x => dist x p ^ (-s))
    rw [hsum] at key
    exact key
  · intro x
    obtain ⟨hx1, -, hx3⟩ := hmemS x.1 x.2
    refine ⟨dist_pos.mpr hx1, ?_⟩
    rw [dist_comm]
    exact hx3.le
  · intro t ht
    by_cases htr : r ≤ t
    · have hkt := h.P_kt p t htr
      have hcard : (Finset.univ.filter (fun x : S => dist x.1 p ≤ t)).card ≤
          (P.filter (fun p' => dist p' p ≤ t)).card := by
        apply Finset.card_le_card_of_injOn (fun x : S => (x : E2))
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨(hmemS x.1 x.2).2.1, hx.2⟩
        · intro x _ y _ hxy
          exact Subtype.ext hxy
      calc ((Finset.univ.filter (fun x : S => dist x.1 p ≤ t)).card : ℝ)
          ≤ ((P.filter (fun p' => dist p' p ≤ t)).card : ℝ) := by exact_mod_cast hcard
        _ ≤ r ^ (-η) * (t / r) := hkt
        _ = r ^ (-η) / r * t := by ring
    · have hempty : Finset.univ.filter (fun x : S => dist x.1 p ≤ t) = ∅ := by
        apply Finset.filter_false_of_mem
        intro x _
        obtain ⟨hx1, hx2, -⟩ := hmemS x.1 x.2
        have hsep := h.P_sep x.1 hx2 p hp hx1
        intro hle
        exact htr (hsep.trans hle)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_row, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:334-386, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
section Upper
variable {r s ε₀ η d : ℝ} {P : Finset E2} {D : Finset (E2 × E2)} {G : Finset ((E2 × E2) × (E2 × E2))}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The pairs whose first point is `p`. -/
theorem fcls_row (h : FailData r s ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s < 1) (hr : r ≤ 1 / 100)
    (hd : r ≤ d)
    (hG : ∀ qq ∈ G, qq.1 ∈ D ∧ qq.2 ∈ D ∧ dist qq.1.1 qq.2.1 < d ∧
      |inner ℝ (qq.2.1 - qq.1.1) qq.1.2| < 26 * r ∧
      (dist qq.2.2 qq.1.2 ≤ 2 * r ∨ dist qq.2.2 (-qq.1.2) ≤ 2 * r))
    {p : E2} (hp : p ∈ P) :
    ((G.filter (fun qq => qq.1.1 = p)).card : ℝ) ≤
      4 * r ^ (-η) * (r ^ (-η) * (2 / r) ^ s +
        2 * r ^ (-η) * ((52 : ℝ) ^ s *
          ((r ^ (-η) / r) * d * (d / 2) ^ (-s) / (1 - (1 / 2 : ℝ) ^ (1 - s))))) := by
  have hr0 := h.r_pos
  have hX : 0 ≤ r ^ (-η) := Real.rpow_nonneg hr0.le _
  have hb : 0 ≤ (52 : ℝ) ^ s := Real.rpow_nonneg (by norm_num) _
  set N := P.filter (fun p' => dist p p' < d) with hN
  have hpN : p ∈ N := Finset.mem_filter.mpr ⟨hp, by rw [dist_self]; linarith⟩
  have h1 : ((G.filter (fun qq => qq.1.1 = p)).card : ℝ) ≤
      ∑ p' ∈ N, 4 * r ^ (-η) *
        (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ) := by
    apply cls_card_le_sum (g := fun qq => qq.2.1)
    · intro qq hqq
      rw [Finset.mem_filter] at hqq
      obtain ⟨-, hq2, hdist, -, -⟩ := hG qq hqq.1
      refine Finset.mem_filter.mpr ⟨(h.D_mem _ hq2).1, ?_⟩
      rw [← hqq.2]
      exact hdist
    · intro p' hp'
      exact fcls_cell h hs0 hs1.le hG (Finset.mem_filter.mp hp').1
  rw [← Finset.add_sum_erase N _ hpN] at h1
  have hdiag : 4 * r ^ (-η) *
      (((bushOf D p).filter (fun e => |inner ℝ (p - p) e| < 26 * r)).card : ℝ) ≤
      4 * r ^ (-η) * (r ^ (-η) * (2 / r) ^ s) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (fcls_card_bush h hr hp)
  have hoff : ∑ p' ∈ N.erase p, 4 * r ^ (-η) *
        (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ) ≤
      4 * r ^ (-η) * (2 * r ^ (-η) * ((52 : ℝ) ^ s *
        ∑ p' ∈ N.erase p, (dist p' p) ^ (-s))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p' hp'
    have hp'P : p' ∈ P := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp')).1
    exact mul_le_mul_of_nonneg_left (fcls_card_strip h hp hp'P (Finset.ne_of_mem_erase hp'))
      (by positivity)
  have hen := fcls_energy h hs0 hs1 hp hd
  have hen' : 4 * r ^ (-η) * (2 * r ^ (-η) * ((52 : ℝ) ^ s *
        ∑ p' ∈ N.erase p, (dist p' p) ^ (-s))) ≤
      4 * r ^ (-η) * (2 * r ^ (-η) * ((52 : ℝ) ^ s *
        ((r ^ (-η) / r) * d * (d / 2) ^ (-s) / (1 - (1 / 2 : ℝ) ^ (1 - s))))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hen hb
  linarith

end Upper
end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.fcls_upper, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Classes.lean:462-492, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Adapted from local obligation o157, branch x0675, commit dfe14ebd23a4.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
section Upper
variable {r s ε₀ η d : ℝ} {P : Finset E2} {D : Finset (E2 × E2)} {G : Finset ((E2 × E2) × (E2 × E2))}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem fcls_upper (h : FailData r s ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s < 1) (hr : r ≤ 1 / 100)
    (hη : 0 < η) (hd : r ≤ d)
    (hG : ∀ qq ∈ G, qq.1 ∈ D ∧ qq.2 ∈ D ∧ dist qq.1.1 qq.2.1 < d ∧
      |inner ℝ (qq.2.1 - qq.1.1) qq.1.2| < 26 * r ∧
      (dist qq.2.2 qq.1.2 ≤ 2 * r ∨ dist qq.2.2 (-qq.1.2) ≤ 2 * r)) :
    (G.card : ℝ) ≤
      10 ^ 4 / (1 - (1 / 2 : ℝ) ^ (1 - s)) * r ^ (-2 - 4 * η) * d ^ (1 - s) := by
  have hr0 := h.r_pos
  have hd0 : 0 < d := lt_of_lt_of_le hr0 hd
  have hX1 : 1 ≤ r ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 (by linarith) (by linarith)
  have hX0 : 0 ≤ r ^ (-η) := by linarith
  have hq : (1 / 2 : ℝ) ^ (1 - s) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hb : 0 ≤ (52 : ℝ) ^ s := Real.rpow_nonneg (by norm_num) _
  set K := 4 * r ^ (-η) * (r ^ (-η) * (2 / r) ^ s +
    2 * r ^ (-η) * ((52 : ℝ) ^ s *
      ((r ^ (-η) / r) * d * (d / 2) ^ (-s) / (1 - (1 / 2 : ℝ) ^ (1 - s))))) with hK
  have h1 : (G.card : ℝ) ≤ ∑ _p ∈ P, K := by
    apply cls_card_le_sum (g := fun qq => qq.1.1) (fun qq hqq => (h.D_mem _ (hG qq hqq).1).1)
    intro p hp
    exact fcls_row h hs0 hs1 hr hd hG hp
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hP := fcls_card_P h (by linarith)
  have hden : 0 < 1 - (1 / 2 : ℝ) ^ (1 - s) := by linarith
  have hK0 : 0 ≤ K := by positivity
  rw [cls_rpow_split hr0]
  calc (G.card : ℝ) ≤ (P.card : ℝ) * K := h1
    _ ≤ r ^ (-η) * (8 / r) * K := mul_le_mul_of_nonneg_right hP hK0
    _ ≤ 10 ^ 4 / (1 - (1 / 2 : ℝ) ^ (1 - s)) * ((r ^ (-η)) ^ 4 / r ^ 2) * d ^ (1 - s) :=
        fcls_numeric hr0 hd hX1 hs0 hs1

end Upper
end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.badLabels_card, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/Config.lean:78-135, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem badLabels_card {r s ε₀ η K Bt : ℝ} {P : Finset E2} {D S₁ : Finset (E2 × E2)}
    (h : FailData r s ε₀ η P D) (hs0 : 0 ≤ s) (hs1 : s < 1) (hr : r ≤ 1 / 100) (hη : 0 < η)
    {cls : E2 × E2 → E2 × E2}
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    (hS₁ : S₁ ⊆ D) (hbal : Balanced S₁ cls K) (hK : 0 ≤ K) (hBt : 0 < Bt) (K₀ : ℕ) :
    ((badLabels S₁ cls r s Bt K₀).card : ℝ) * S₁.card ≤
      (K₀ + 1) * (10 ^ 4 / (1 - (1 / 2 : ℝ) ^ (1 - s)) * r ^ (-2 - 4 * η)) / Bt *
        (K * (S₁.image cls).card) := by
  have hr0 := h.r_pos
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 10 ^ 4 / (1 - (1 / 2 : ℝ) ^ (1 - s)) * r ^ (-2 - 4 * η) :=
    ⟨_, rfl⟩
  rw [← hA]
  have hT : ∀ k : ℕ, 0 < Bt * (r * 2 ^ k) ^ (1 - s) := fun k => by positivity
  have hS4 : ∀ q ∈ S₁, ‖q.1‖ ≤ 4 := fun q hq => h.P_norm _ (h.D_mem q (hS₁ hq)).1
  have hgeo' : ∀ q ∈ S₁, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r) := fun q hq => hgeo q (hS₁ hq)
  have henergy : ∀ k ≤ K₀, (((sameClass S₁ cls).filter
      (fun qq => dist qq.1.1 qq.2.1 < r * 2 ^ k)).card : ℝ) ≤ A * (r * 2 ^ k) ^ (1 - s) := by
    intro k _
    have hk : r ≤ r * 2 ^ k := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    rw [hA]
    apply fcls_upper h hs0 hs1 hr hη hk
    intro qq hqq
    obtain ⟨h1, h2, h3, h4, h5⟩ := cls_mem_pairs hS4 hgeo' hqq
    exact ⟨hS₁ h1, hS₁ h2, h3, h4, h5⟩
  have hw := bad_labels_weight_le S₁ cls (r := r) K₀ (fun k => A * (r * 2 ^ k) ^ (1 - s))
    (fun k => Bt * (r * 2 ^ k) ^ (1 - s)) hT henergy
  have hterm : ∀ k : ℕ, A * (r * 2 ^ k) ^ (1 - s) / (Bt * (r * 2 ^ k) ^ (1 - s)) = A / Bt := by
    intro k
    have hpos : 0 < (r * 2 ^ k) ^ (1 - s) := by positivity
    field_simp
  have hsum : ∑ k ∈ Finset.range (K₀ + 1), A * (r * 2 ^ k) ^ (1 - s) /
      (Bt * (r * 2 ^ k) ^ (1 - s)) = (K₀ + 1) * (A / Bt) := by
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast; ring
  have hw' : ∑ q ∈ badLabels S₁ cls r s Bt K₀, (classSize S₁ cls q : ℝ) ≤
      (K₀ + 1) * (A / Bt) := by
    rw [← hsum]
    exact hw
  -- each bad label has class size at least `|S₁| / (K #classes)`
  have hlow : ∀ q ∈ badLabels S₁ cls r s Bt K₀,
      (S₁.card : ℝ) ≤ K * (S₁.image cls).card * (classSize S₁ cls q : ℝ) :=
    fun q hq => card_le_balanced hbal (Finset.mem_filter.mp hq).1
  calc ((badLabels S₁ cls r s Bt K₀).card : ℝ) * S₁.card
      = ∑ _q ∈ badLabels S₁ cls r s Bt K₀, (S₁.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ badLabels S₁ cls r s Bt K₀, K * (S₁.image cls).card * (classSize S₁ cls q : ℝ) :=
        Finset.sum_le_sum hlow
    _ = K * (S₁.image cls).card * ∑ q ∈ badLabels S₁ cls r s Bt K₀, (classSize S₁ cls q : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ K * (S₁.image cls).card * ((K₀ + 1) * (A / Bt)) := by
        apply mul_le_mul_of_nonneg_left hw'
        positivity
    _ = (K₀ + 1) * A / Bt * (K * (S₁.image cls).card) := by ring

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.bad_arith, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/ConfigLeaf.lean:30-59, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The arithmetic of the bad-label bound: `4 · weight ≤ |S₁|²`. -/
theorem bad_arith {r δ η ε₀ s A S1 N K₀ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hη : η ≤ δ)
    (hε₀ : ε₀ ≤ δ) (hA : 0 ≤ A) (hK₀ : 0 ≤ K₀) (hN0 : 0 ≤ N)
    (hS1 : r ^ δ * r ^ (2 * η - 1 - s) ≤ S1) (hN : N ≤ r ^ (-(2 * s) - ε₀))
    (hlog : 4 * A * K₀ ≤ r ^ (-(13 * δ))) :
    4 * (K₀ * (A * r ^ (-2 - 4 * η)) / r ^ (-(25 * δ)) * (r ^ (-δ) * N)) ≤ S1 * S1 := by
  have hS1' : 0 ≤ r ^ δ * r ^ (2 * η - 1 - s) := by positivity
  have hRHS : r ^ (2 * δ + 4 * η - 2 - 2 * s) ≤ S1 * S1 := by
    have e : r ^ (2 * δ + 4 * η - 2 - 2 * s) =
        (r ^ δ * r ^ (2 * η - 1 - s)) * (r ^ δ * r ^ (2 * η - 1 - s)) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
    rw [e]
    exact mul_le_mul hS1 hS1 hS1' (hS1'.trans hS1)
  have e1 : 4 * (K₀ * (A * r ^ (-2 - 4 * η)) / r ^ (-(25 * δ)) * (r ^ (-δ) * N)) =
      (4 * A * K₀) * r ^ (-2 - 4 * η + 24 * δ) * N := by
    have h1 : r ^ (-2 - 4 * η + 24 * δ) = r ^ (-2 - 4 * η) / r ^ (-(25 * δ)) * r ^ (-δ) := by
      rw [← Real.rpow_sub hr, ← Real.rpow_add hr]; ring_nf
    rw [h1]; ring
  have hpow0 : 0 ≤ r ^ (-2 - 4 * η + 24 * δ) := (Real.rpow_pos_of_pos hr _).le
  have h2 : (4 * A * K₀) * r ^ (-2 - 4 * η + 24 * δ) * N ≤
      r ^ (-(13 * δ)) * r ^ (-2 - 4 * η + 24 * δ) * r ^ (-(2 * s) - ε₀) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hlog hpow0) hN hN0
    exact mul_nonneg (Real.rpow_pos_of_pos hr _).le hpow0
  have e2 : r ^ (-(13 * δ)) * r ^ (-2 - 4 * η + 24 * δ) * r ^ (-(2 * s) - ε₀) =
      r ^ (-2 - 4 * η + 11 * δ - 2 * s - ε₀) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
  have h3 : r ^ (-2 - 4 * η + 11 * δ - 2 * s - ε₀) ≤ r ^ (2 * δ + 4 * η - 2 - 2 * s) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  rw [e1]
  linarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

end WZAdaptation
