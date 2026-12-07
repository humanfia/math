-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part13.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part12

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
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.tparam_mem, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameCore.lean:112-125, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

theorem tparam_mem {h h₁ h₂ : ℝ} (hgap : 0 < |h₂ - h₁|) (hbet : 0 ≤ (h - h₁) * (h₂ - h))
    (hcl : |h - h₁| ≤ |h₂ - h|) : (h - h₁) / (h₂ - h) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, b2, _⟩ := between_bounds hbet hcl
  have hd : 0 < |h₂ - h| := by linarith
  have hne : h₂ - h ≠ 0 := abs_pos.mp hd
  constructor
  · have e : (h - h₁) / (h₂ - h) = (h - h₁) * (h₂ - h) / (h₂ - h) ^ 2 := by
      field_simp
    rw [e]
    positivity
  · have h1 : |(h - h₁) / (h₂ - h)| ≤ 1 := by
      rw [abs_div, div_le_one hd]
      exact hcl
    exact (le_abs_self _).trans h1

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.tparam_sub, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameCore.lean:87-110, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

/-- The time parameter of a pin on `ℓ₀` and its inverse Lipschitz bound. -/
theorem tparam_sub {h h' h₁ h₂ : ℝ} (hgap : 0 < |h₂ - h₁|)
    (hbet : 0 ≤ (h - h₁) * (h₂ - h)) (hcl : |h - h₁| ≤ |h₂ - h|)
    (hbet' : 0 ≤ (h' - h₁) * (h₂ - h')) (hcl' : |h' - h₁| ≤ |h₂ - h'|)
    (h16 : |h₂ - h₁| ≤ 16) :
    |h - h'| ≤ 16 * |(h - h₁) / (h₂ - h) - (h' - h₁) / (h₂ - h')| := by
  obtain ⟨b1, b2, _⟩ := between_bounds hbet hcl
  obtain ⟨b1', b2', _⟩ := between_bounds hbet' hcl'
  have hd : 0 < |h₂ - h| := by linarith
  have hd' : 0 < |h₂ - h'| := by linarith
  have hne : h₂ - h ≠ 0 := abs_pos.mp hd
  have hne' : h₂ - h' ≠ 0 := abs_pos.mp hd'
  have e : (h - h₁) / (h₂ - h) - (h' - h₁) / (h₂ - h') =
      (h - h') * (h₂ - h₁) / ((h₂ - h) * (h₂ - h')) := by
    field_simp
    ring
  rw [e, abs_div, abs_mul, abs_mul]
  have hle : |h₂ - h| * |h₂ - h'| ≤ |h₂ - h₁| * 16 := by
    have h3 : |h₂ - h| * |h₂ - h'| ≤ |h₂ - h₁| * |h₂ - h₁| :=
      mul_le_mul b1 b1' hd'.le hgap.le
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ (mul_pos hd hd')]
  have := abs_nonneg (h - h')
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.snap_sep, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameCore.lean:46-57, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem snap_sep {δ : ℝ} (hδ : 0 < δ) {x y : ℝ} (h : snap δ x ≠ snap δ y) :
    δ ≤ dist (snap δ x) (snap δ y) := by
  unfold snap at *
  have hk : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ x ≠ Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ y := fun e => h (by rw [e])
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hδ]
  have h1 : (1 : ℤ) ≤ |Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ x - Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ y| :=
    Int.one_le_abs (sub_ne_zero.mpr hk)
  have h2 : (1 : ℝ) ≤ |((Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ x : ℝ) - (Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex δ y : ℝ))| := by
    have := (Int.cast_le (R := ℝ)).mpr h1
    push_cast at this
    exact this
  nlinarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.half_endgame_core, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEndgameCore.lean:128-613, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

set_option maxHeartbeats 4000000 in
/-- **The parallel-projection endgame**, with explicit numeric side conditions. -/
theorem half_endgame_core {κ' δ₀' : ℝ} (hfam : FamilyExpansionAt (1 / 4) κ' δ₀')
    {r K c δ M Kb Lg La CA : ℝ} {n p₀ p₁ p₂ : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} {H Q : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane}
    {D Qh : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane}
    (hcfg : HalfConfig r K c n p₀ p₁ p₂ H Q D Qh)
    (hr : 0 < r) (hc : 0 < c) (hc1 : c ≤ 1) (hrc : 64 * r ≤ c / 8) (hK : 1 ≤ K)
    (hδ : δ = 16384 * r / c ^ 2) (hM : M = 225 * (6600 * δ / (c ^ 2 * r)) ^ 2)
    (hKb : Kb = K * (2 / r) ^ (1 / 2 : ℝ)) (hLg : Lg = (K * K * r * M)⁻¹)
    (hLa : La = Lg / Kb) (hCA : CA = 2 * K * (4 / (c / 64 * r)) ^ (1 / 2 : ℝ) / La)
    (hδ₀ : δ ≤ δ₀') (hC : CA ≤ δ ^ (-κ')) (hCS : 6 * K ≤ δ ^ (-κ'))
    (hKbd : Kb ≤ δ ^ (-(1 / 2) - κ')) (hdens : δ ^ κ' * Kb ^ 2 ≤ Lg)
    (hcov : 4 * Kb < δ ^ (-κ') * La) : False := by
  classical
  have hn := hcfg.unit_normal
  have hc16 : c ≤ 16 := by linarith
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hrδ : r ≤ δ := by
    rw [hδ, le_div_iff₀ (by positivity)]
    nlinarith
  have hr2 : r ≤ 2 := by linarith
  have hc' : 0 < c / 64 := by positivity
  have hK0 : 0 < K := by linarith
  have hKb0 : 0 < Kb := by rw [hKb]; positivity
  have hM0 : 0 < M := by rw [hM]; positivity
  have hLg0 : 0 < Lg := by rw [hLg]; positivity
  have hLa0 : 0 < La := by rw [hLa]; positivity
  -- positions
  have hb₁ : ‖p₁ - p₀‖ ≤ 8 := hcfg.line_bounded p₁ (Finset.mem_insert_self _ _)
  have hb₂ : ‖p₂ - p₀‖ ≤ 8 :=
    hcfg.line_bounded p₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hbH : ∀ p ∈ H, ‖p - p₀‖ ≤ 8 := fun p hp =>
    hcfg.line_bounded p (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
  have hdist : ∀ q ∈ Q, ∀ p : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane, ‖p - p₀‖ ≤ 8 → ‖q - p‖ ≤ 16 := by
    intro q hq p hp
    calc ‖q - p‖ = ‖(q - p₀) - (p - p₀)‖ := by congr 1; abel
      _ ≤ ‖q - p₀‖ + ‖p - p₀‖ := norm_sub_le _ _
      _ ≤ 16 := by linarith [hcfg.pins_bounded q hq]
  set h₁ := alongCoord n p₀ p₁ with hh₁def
  set h₂ := alongCoord n p₀ p₂ with hh₂def
  have hh₁ : |h₁| ≤ 8 := abs_alongCoord_le hn hb₁
  have hh₂ : |h₂| ≤ 8 := abs_alongCoord_le hn hb₂
  have hgap : c ≤ |h₂ - h₁| := hcfg.base_gap
  have hgap' : 0 < |h₂ - h₁| := hc.trans_le hgap
  have h16 : |h₂ - h₁| ≤ 16 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hh₁, abs_le.mp hh₂]
  have hfarQ : ∀ q ∈ Q, c ≤ |acrossCoord n p₀ q| := fun q hq =>
    (hcfg.pins_far q hq).trans (le_abs_self _)
  -- bushes
  have hbush₁ : HalfBush r K (D p₁) := hcfg.bush p₁ (Finset.mem_insert_self _ _)
  have hbush₂ : HalfBush r K (D p₂) :=
    hcfg.bush p₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hbushH : ∀ p ∈ H, HalfBush r K (D p) := fun p hp =>
    hcfg.bush p (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ hp)))
  -- joined normals
  choose! e₁ he₁D he₁r using hcfg.join₁
  choose! e₂ he₂D he₂r using hcfg.join₂
  have hjh : ∀ p ∈ H, ∀ q ∈ Qh p, ∃ e ∈ D p, |inner ℝ (q - p) e| ≤ 64 * r :=
    fun p hp => (hcfg.line_dense p hp).2.2
  choose! eh hehD hehr using hjh
  have hQh : ∀ p ∈ H, Qh p ⊆ Q := fun p hp => (hcfg.line_dense p hp).1
  -- normals are not parallel to `ℓ₀`
  have hw₁ : ∀ q ∈ Q, c / 64 ≤ |inner ℝ (e₁ q) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| := fun q hq =>
    normal_along_lower hn (hbush₁.1 _ (he₁D q hq)) hc hc16 hrc (he₁r q hq)
      hcfg.base_on_line.1 (hfarQ q hq) (hdist q hq p₁ hb₁)
  have hw₂ : ∀ q ∈ Q, c / 64 ≤ |inner ℝ (e₂ q) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| := fun q hq =>
    normal_along_lower hn (hbush₂.1 _ (he₂D q hq)) hc hc16 hrc (he₂r q hq)
      hcfg.base_on_line.2 (hfarQ q hq) (hdist q hq p₂ hb₂)
  have hwh : ∀ p ∈ H, ∀ q ∈ Qh p, c / 64 ≤ |inner ℝ (eh p q) (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| := fun p hp q hq =>
    normal_along_lower hn ((hbushH p hp).1 _ (hehD p hp q hq)) hc hc16 hrc (hehr p hp q hq)
      (hcfg.line_pins p hp).1 (hfarQ q (hQh p hp hq)) (hdist q (hQh p hp hq) p (hbH p hp))
  -- cotangent errors
  have herr : 2 * (64 * r) / (c * (c / 64)) = δ / 2 := by
    rw [hδ]
    field_simp
    ring
  have hcot₁ : ∀ q ∈ Q, |cotNormal n (e₁ q) -
      (alongCoord n p₀ q - h₁) / acrossCoord n p₀ q| ≤ δ / 2 := by
    intro q hq
    have h := joined_cot hn (hbush₁.1 _ (he₁D q hq)) hc hc' (he₁r q hq) hcfg.base_on_line.1
      (hfarQ q hq) (hw₁ q hq)
    rwa [herr] at h
  have hcot₂ : ∀ q ∈ Q, |cotNormal n (e₂ q) -
      (alongCoord n p₀ q - h₂) / acrossCoord n p₀ q| ≤ δ / 2 := by
    intro q hq
    have h := joined_cot hn (hbush₂.1 _ (he₂D q hq)) hc hc' (he₂r q hq) hcfg.base_on_line.2
      (hfarQ q hq) (hw₂ q hq)
    rwa [herr] at h
  have hcoth : ∀ p ∈ H, ∀ q ∈ Qh p, |cotNormal n (eh p q) -
      (alongCoord n p₀ q - alongCoord n p₀ p) / acrossCoord n p₀ q| ≤ δ / 2 := by
    intro p hp q hq
    have h := joined_cot hn ((hbushH p hp).1 _ (hehD p hp q hq)) hc hc' (hehr p hp q hq)
      (hcfg.line_pins p hp).1 (hfarQ q (hQh p hp hq)) (hwh p hp q hq)
    rwa [herr] at h
  -- the cotangent sets
  set E₁ := (D p₁).filter (fun e => c / 64 ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)|) with hE₁
  set E₂ := (D p₂).filter (fun e => c / 64 ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)|) with hE₂
  set A := (E₁.image (cotNormal n)).image (snap δ) with hA
  set B := (E₂.image (cotNormal n)).image (snap δ) with hB
  have hAsep : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a' := by
    intro a ha a' ha' hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha'
    exact snap_sep hδpos hne
  have hBsep : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → δ ≤ dist b b' := by
    intro a ha a' ha' hne
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha'
    exact snap_sep hδpos hne
  have hAcard : (A.card : ℝ) ≤ Kb := by
    have h1 : A.card ≤ (D p₁).card :=
      Finset.card_image_le.trans (Finset.card_image_le.trans (Finset.card_filter_le _ _))
    have h2 := bush_card_le hbush₁ hr hr2
    rw [hKb]
    exact (by exact_mod_cast h1 : (A.card : ℝ) ≤ (D p₁).card).trans h2
  have hBcard : (B.card : ℝ) ≤ Kb := by
    have h1 : B.card ≤ (D p₂).card :=
      Finset.card_image_le.trans (Finset.card_image_le.trans (Finset.card_filter_le _ _))
    have h2 := bush_card_le hbush₂ hr hr2
    rw [hKb]
    exact (by exact_mod_cast h1 : (B.card : ℝ) ≤ (D p₂).card).trans h2
  -- the scalars
  let tf : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → ℝ := fun p => (alongCoord n p₀ p - h₁) / (h₂ - alongCoord n p₀ p)
  set S := H.image tf with hS
  have hpin : ∀ t ∈ S, ∃ p ∈ H, tf p = t := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨p, hp, rfl⟩
  choose! pin hpinH hpint using hpin
  -- the dense sets
  let φ : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane → ℝ × ℝ := fun q => (snap δ (cotNormal n (e₁ q)), snap δ (cotNormal n (e₂ q)))
  let G : ℝ → Finset (ℝ × ℝ) := fun t => (Qh (pin t)).image φ
  have hφA : ∀ q ∈ Q, (φ q).1 ∈ A := by
    intro q hq
    exact Finset.mem_image.mpr ⟨cotNormal n (e₁ q), Finset.mem_image.mpr ⟨e₁ q,
      Finset.mem_filter.mpr ⟨he₁D q hq, hw₁ q hq⟩, rfl⟩, rfl⟩
  have hφB : ∀ q ∈ Q, (φ q).2 ∈ B := by
    intro q hq
    exact Finset.mem_image.mpr ⟨cotNormal n (e₂ q), Finset.mem_image.mpr ⟨e₂ q,
      Finset.mem_filter.mpr ⟨he₂D q hq, hw₂ q hq⟩, rfl⟩, rfl⟩
  have hGsub : ∀ t ∈ S, G t ⊆ A ×ˢ B := by
    intro t ht v hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    have hqQ := hQh (pin t) (hpinH t ht) hq
    exact Finset.mem_product.mpr ⟨hφA q hqQ, hφB q hqQ⟩
  -- fibers of `φ`
  have hfiber : ∀ q ∈ Q, ∀ q' ∈ Q, φ q = φ q' → dist q q' ≤ 6600 * δ / c ^ 2 := by
    intro q hq q' hq' heq
    have ha : snap δ (cotNormal n (e₁ q)) = snap δ (cotNormal n (e₁ q')) :=
      congrArg Prod.fst heq
    have hb : snap δ (cotNormal n (e₂ q)) = snap δ (cotNormal n (e₂ q')) :=
      congrArg Prod.snd heq
    have hα : |(alongCoord n p₀ q - h₁) / acrossCoord n p₀ q -
        (alongCoord n p₀ q' - h₁) / acrossCoord n p₀ q'| ≤ 3 * δ := by
      have e1 := abs_le.mp (snap_error hδpos (cotNormal n (e₁ q)))
      have e2 := abs_le.mp (snap_error hδpos (cotNormal n (e₁ q')))
      have c1 := abs_le.mp (hcot₁ q hq)
      have c2 := abs_le.mp (hcot₁ q' hq')
      rw [ha] at e1
      rw [abs_le]
      constructor <;> linarith
    have hβ : |(alongCoord n p₀ q - h₂) / acrossCoord n p₀ q -
        (alongCoord n p₀ q' - h₂) / acrossCoord n p₀ q'| ≤ 3 * δ := by
      have e1 := abs_le.mp (snap_error hδpos (cotNormal n (e₂ q)))
      have e2 := abs_le.mp (snap_error hδpos (cotNormal n (e₂ q')))
      have c1 := abs_le.mp (hcot₂ q hq)
      have c2 := abs_le.mp (hcot₂ q' hq')
      rw [hb] at e1
      rw [abs_le]
      constructor <;> linarith
    have h := pin_dist_le_of_cots hn hc hc1 hgap hh₁ (hcfg.pins_far q hq) (hcfg.pins_far q' hq')
      (hcfg.pins_bounded q hq) (hcfg.pins_bounded q' hq')
    calc dist q q' ≤ 1100 / c ^ 2 * (3 * δ + 3 * δ) := h.trans (by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = 6600 * δ / c ^ 2 := by ring
  have hRr : r ≤ 6600 * δ / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  -- the dense sets are large
  have hGcard : ∀ t ∈ S, Lg ≤ ((G t).card : ℝ) := by
    intro t ht
    have hp := hpinH t ht
    obtain ⟨hQhQ, hQhcard, _⟩ := hcfg.line_dense (pin t) hp
    have hfib : ∀ v ∈ (Qh (pin t)).image φ,
        (((Qh (pin t)).filter (fun q => φ q = v)).card : ℝ) ≤ M := by
      intro v hv
      obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hv
      have h := separated_card_le_ball hr hRr ((Qh (pin t)).filter (fun q => φ q = φ q₀)) q₀
        (fun x hx => hfiber x (hQhQ (Finset.mem_filter.mp hx).1) q₀ (hQhQ hq₀)
          (Finset.mem_filter.mp hx).2)
        (fun x hx y hy hne => hcfg.pins_sep x (hQhQ (Finset.mem_filter.mp hx).1) y
          (hQhQ (Finset.mem_filter.mp hy).1) hne)
      rw [hM]
      have e : 6600 * δ / c ^ 2 / r = 6600 * δ / (c ^ 2 * r) := by
        field_simp
      rwa [e] at h
    have hsum : ((Qh (pin t)).card : ℝ) ≤ M * ((G t).card : ℝ) := by
      have h := Finset.card_eq_sum_card_image φ (Qh (pin t))
      have h' : ((Qh (pin t)).card : ℝ) = ∑ v ∈ (Qh (pin t)).image φ,
          (((Qh (pin t)).filter (fun q => φ q = v)).card : ℝ) := by
        exact_mod_cast h
      rw [h']
      calc ∑ v ∈ (Qh (pin t)).image φ, (((Qh (pin t)).filter (fun q => φ q = v)).card : ℝ)
          ≤ ∑ v ∈ (Qh (pin t)).image φ, M := Finset.sum_le_sum hfib
        _ = M * ((G t).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hQlow : K⁻¹ * (K⁻¹ * r⁻¹) ≤ ((Qh (pin t)).card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hcfg.pins_many (by positivity)) hQhcard
    rw [hLg]
    have e : (K * K * r * M)⁻¹ = K⁻¹ * (K⁻¹ * r⁻¹) / M := by
      field_simp
    rw [e, div_le_iff₀ hM0]
    linarith
  -- the scalars are in the unit interval, nonempty, Frostman
  have hSunit : ∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨_, hl, hh⟩ := hcfg.line_pins p hp
    exact tparam_mem hgap' hl hh
  have hSne : S.Nonempty := hcfg.line_nonempty.image _
  have hScard : S.card = H.card := by
    apply Finset.card_image_of_injOn
    intro p hp p' hp' heq
    by_contra hne
    have hsep := hcfg.line_sep p hp p' hp' hne
    obtain ⟨_, hl, hh⟩ := hcfg.line_pins p hp
    obtain ⟨_, hl', hh'⟩ := hcfg.line_pins p' hp'
    have h := tparam_sub hgap' hl hh hl' hh' h16
    have heq' : tf p = tf p' := heq
    simp only [tf] at heq'
    rw [heq', sub_self, abs_zero, mul_zero] at h
    linarith
  have hSF : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ (6 * K) (1 / 2) S := by
    intro x ρ hρ
    have hρr : r ≤ ρ := hrδ.trans hρ
    rcases (S.filter (fun s => dist s x ≤ ρ)).eq_empty_or_nonempty with h0 | ⟨s₀, hs₀⟩
    · rw [h0, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
        (Nat.cast_nonneg _)
    · obtain ⟨hs₀S, hs₀x⟩ := Finset.mem_filter.mp hs₀
      obtain ⟨p₀', hp₀', rfl⟩ := Finset.mem_image.mp hs₀S
      have hsub : S.filter (fun s => dist s x ≤ ρ) ⊆
          (H.filter (fun p => |alongCoord n p₀ p - alongCoord n p₀ p₀'| ≤ 32 * ρ)).image tf := by
        intro s hs
        obtain ⟨hsS, hsx⟩ := Finset.mem_filter.mp hs
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hsS
        refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
        obtain ⟨_, hl, hh⟩ := hcfg.line_pins p hp
        obtain ⟨_, hl', hh'⟩ := hcfg.line_pins p₀' hp₀'
        have h := tparam_sub hgap' hl hh hl' hh' h16
        have hd : |tf p - tf p₀'| ≤ 2 * ρ := by
          rw [Real.dist_eq] at hsx hs₀x
          calc |tf p - tf p₀'| ≤ |tf p - x| + |x - tf p₀'| := abs_sub_le _ _ _
            _ ≤ 2 * ρ := by rw [abs_sub_comm x]; linarith
        calc |alongCoord n p₀ p - alongCoord n p₀ p₀'| ≤ 16 * |tf p - tf p₀'| := h
          _ ≤ 32 * ρ := by linarith
      have hcount := hcfg.line_frostman (alongCoord n p₀ p₀') (32 * ρ) (by linarith)
      have h1 : ((S.filter (fun s => dist s x ≤ ρ)).card : ℝ) ≤
          ((H.filter (fun p => |alongCoord n p₀ p - alongCoord n p₀ p₀'| ≤ 32 * ρ)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
      have h32 : (32 * ρ) ^ (1 / 2 : ℝ) ≤ 6 * ρ ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
        rw [show (32 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 32 by rw [Real.sqrt_eq_rpow]]
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      rw [hScard]
      calc ((S.filter (fun s => dist s x ≤ ρ)).card : ℝ) ≤ K * (32 * ρ) ^ (1 / 2 : ℝ) * (H.card : ℝ) :=
            h1.trans hcount
        _ ≤ K * (6 * ρ ^ (1 / 2 : ℝ)) * (H.card : ℝ) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h32 hK0.le)
              (Nat.cast_nonneg _)
        _ = 6 * K * ρ ^ (1 / 2 : ℝ) * (H.card : ℝ) := by ring
  -- lower bounds for `#A` and `#B`
  obtain ⟨t₀, ht₀⟩ := hSne
  have hGAB : ((G t₀).card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
    have := Finset.card_le_card (hGsub t₀ ht₀)
    rw [Finset.card_product] at this
    exact_mod_cast this
  have hAlow : La ≤ (A.card : ℝ) := by
    rw [hLa, div_le_iff₀ hKb0]
    have h1 := hGcard t₀ ht₀
    have h2 : (A.card : ℝ) * (B.card : ℝ) ≤ (A.card : ℝ) * Kb :=
      mul_le_mul_of_nonneg_left hBcard (Nat.cast_nonneg _)
    linarith
  have hBlow : La ≤ (B.card : ℝ) := by
    rw [hLa, div_le_iff₀ hKb0]
    have h1 := hGcard t₀ ht₀
    have h2 : (A.card : ℝ) * (B.card : ℝ) ≤ Kb * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_right hAcard (Nat.cast_nonneg _)
    linarith
  have hAne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hLa0.trans_le hAlow)
  have hBne : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hLa0.trans_le hBlow)
  -- Frostman of the cotangent sets
  have hcotF : ∀ (E : Finset Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane) (Z : Finset ℝ), HalfBush r K E →
      Z = ((E.filter (fun e => c / 64 ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)|)).image (cotNormal n)).image
        (snap δ) → La ≤ (Z.card : ℝ) → Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ CA (1 / 2) Z := by
    intro E Z hE hZ hZlow x ρ hρ
    have hsub : Z.filter (fun a => dist a x ≤ ρ) ⊆
        (E.filter (fun e => c / 64 ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| ∧ |cotNormal n e - x| ≤ ρ + δ)).image
          (fun e => snap δ (cotNormal n e)) := by
      intro a ha
      obtain ⟨haZ, hax⟩ := Finset.mem_filter.mp ha
      rw [hZ] at haZ
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp haZ
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨heE, hew⟩ := Finset.mem_filter.mp he
      refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, hew, ?_⟩, rfl⟩
      have hs := abs_le.mp (snap_error hδpos (cotNormal n e))
      rw [Real.dist_eq] at hax
      have hax' := abs_le.mp hax
      rw [abs_le]
      constructor <;> linarith
    have hcount := cot_value_count (x := x) (R := ρ + δ) hn hr hc' hK0.le hE (by nlinarith)
    have h0 : ((Z.filter (fun a => dist a x ≤ ρ)).card : ℝ) ≤
        ((E.filter (fun e => c / 64 ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)| ∧
          |cotNormal n e - x| ≤ ρ + δ)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    have h1 : ((Z.filter (fun a => dist a x ≤ ρ)).card : ℝ) ≤
        2 * K * (2 * (ρ + δ) / (c / 64 * r)) ^ (1 / 2 : ℝ) := h0.trans hcount
    have hc'r : 0 < c / 64 * r := by positivity
    have h2 : (2 * (ρ + δ) / (c / 64 * r)) ^ (1 / 2 : ℝ) ≤
        (4 / (c / 64 * r)) ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) := by
      have hρ0 : 0 ≤ ρ := by linarith
      have e : 4 / (c / 64 * r) * ρ = 4 * ρ / (c / 64 * r) := by ring
      rw [← Real.mul_rpow (div_nonneg (by norm_num) hc'r.le) hρ0, e]
      apply Real.rpow_le_rpow (div_nonneg (by linarith) hc'r.le) _ (by norm_num)
      exact div_le_div_of_nonneg_right (by linarith) hc'r.le
    have hCAeq : CA * La = 2 * K * (4 / (c / 64 * r)) ^ (1 / 2 : ℝ) := by
      rw [hCA]
      field_simp
    have hρp : 0 ≤ ρ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ((Z.filter (fun a => dist a x ≤ ρ)).card : ℝ)
        ≤ 2 * K * ((4 / (c / 64 * r)) ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = CA * La * ρ ^ (1 / 2 : ℝ) := by rw [hCAeq]; ring
      _ ≤ CA * (Z.card : ℝ) * ρ ^ (1 / 2 : ℝ) := by
          have hCA0 : 0 ≤ CA := by rw [hCA]; positivity
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZlow hCA0) hρp
      _ = CA * ρ ^ (1 / 2 : ℝ) * (Z.card : ℝ) := by ring
  have hAF : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ CA (1 / 2) A := hcotF (D p₁) A hbush₁ rfl hAlow
  have hBF : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ CA (1 / 2) B := hcotF (D p₂) B hbush₂ rfl hBlow
  -- apply the family expansion
  set C := max CA (6 * K) with hCdef
  have hC1 : 1 ≤ C := le_trans (by linarith) (le_max_right _ _)
  have hCle : C ≤ δ ^ (-κ') := max_le hC hCS
  have hAF' : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C (1 / 2) A :=
    RealFiniteFrostman.weaken (C := CA) hAF hδpos (le_max_left _ _)
  have hBF' : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C (1 / 2) B :=
    RealFiniteFrostman.weaken (C := CA) hBF hδpos (le_max_left _ _)
  have hSF' : Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C (1 / 2) S :=
    RealFiniteFrostman.weaken (C := 6 * K) hSF hδpos (le_max_right _ _)
  have hAc' : (A.card : ℝ) ≤ δ ^ (-(1 / 2) - κ') := hAcard.trans hKbd
  have hBc' : (B.card : ℝ) ≤ δ ^ (-(1 / 2) - κ') := hBcard.trans hKbd
  have hGdense : ∀ t ∈ S, δ ^ κ' * (A.card : ℝ) * (B.card : ℝ) ≤ ((G t).card : ℝ) := by
    intro t ht
    have h1 : (A.card : ℝ) * (B.card : ℝ) ≤ Kb ^ 2 := by
      rw [pow_two]
      exact mul_le_mul hAcard hBcard (Nat.cast_nonneg _) hKb0.le
    have h2 : δ ^ κ' * ((A.card : ℝ) * (B.card : ℝ)) ≤ δ ^ κ' * Kb ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hδpos.le _)
    rw [mul_assoc]
    linarith [hGcard t ht]
  obtain ⟨t, htS, hlower⟩ := hfam δ (1 / 2) C hδpos hδ₀ le_rfl (by norm_num) hC1 hCle A B S
    hAne hBne ⟨t₀, ht₀⟩ hSunit hAF' hBF' hSF' hAsep hBsep hAc' hBc' G hGsub hGdense
  -- an explicit small cover of the projection
  set p := pin t with hpdef
  have hp := hpinH t htS
  have htp : tf p = t := hpint t htS
  set h := alongCoord n p₀ p with hhdef
  obtain ⟨hYp, hbet, hcl⟩ := hcfg.line_pins p hp
  obtain ⟨b1, b2, b3⟩ := between_bounds hbet hcl
  have hdabs : 0 < |h₂ - h| := by linarith
  have hd : h₂ - h ≠ 0 := abs_pos.mp hdabs
  set lam := (h₂ - h₁) / (h₂ - h) with hlam
  have hlam2 : lam ≤ 2 := by
    rw [hlam]
    calc (h₂ - h₁) / (h₂ - h) ≤ |(h₂ - h₁) / (h₂ - h)| := le_abs_self _
      _ = |h₂ - h₁| / |h₂ - h| := abs_div _ _
      _ ≤ 2 := by rw [div_le_iff₀ hdabs]; linarith
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    have e : (h₂ - h₁) / (h₂ - h) = (h₂ - h₁) * (h₂ - h) / (h₂ - h) ^ 2 := by
      field_simp
    rw [e]
    exact div_nonneg b3 (sq_nonneg _)
  have ht01 := hSunit t htS
  set Ep := (D p).filter (fun e => c / 64 ≤ |inner ℝ e (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp n)|) with hEp
  set Cset := (Ep.image (fun e => lam * cotNormal n e)).biUnion
    (fun v => ({v - 3 * δ, v - δ, v + δ, v + 3 * δ} : Finset ℝ)) with hCset
  have hCcard : (Cset.card : ℝ) ≤ 4 * Kb := by
    have h1 : Cset.card ≤ (Ep.image (fun e => lam * cotNormal n e)).card * 4 := by
      apply Finset.card_biUnion_le_card_mul
      intro v _
      exact Finset.card_le_four
    have h2 : (Ep.image (fun e => lam * cotNormal n e)).card ≤ (D p).card :=
      Finset.card_image_le.trans (Finset.card_filter_le _ _)
    have h3 := bush_card_le (hbushH p hp) hr hr2
    have h4 : (Cset.card : ℝ) ≤ ((D p).card : ℝ) * 4 := by
      exact_mod_cast h1.trans (Nat.mul_le_mul_right 4 h2)
    rw [hKb]
    linarith
  have hcover : ∀ x ∈ (fun v : ℝ × ℝ => v.1 + t * v.2) '' (↑(G t) : Set (ℝ × ℝ)),
      ∃ y ∈ Cset, dist x y ≤ δ := by
    rintro x ⟨v, hv, rfl⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hqQ : q ∈ Q := hQh p hp hq
    set e := eh p q
    have heEp : e ∈ Ep := Finset.mem_filter.mpr ⟨hehD p hp q hq, hwh p hp q hq⟩
    -- the key estimate
    have hY : acrossCoord n p₀ q ≠ 0 := by
      have := hcfg.pins_far q hqQ
      intro h0
      rw [h0] at this
      linarith
    have hident : (alongCoord n p₀ q - h₁) / acrossCoord n p₀ q +
        t * ((alongCoord n p₀ q - h₂) / acrossCoord n p₀ q) =
          lam * ((alongCoord n p₀ q - h) / acrossCoord n p₀ q) := by
      rw [← htp, hlam]
      simp only [tf]
      have hd' : h₂ - alongCoord n p₀ p ≠ 0 := hd
      have hg : h₂ - h₁ ≠ 0 := abs_pos.mp hgap'
      field_simp
      ring
    have hkey : |(φ q).1 + t * (φ q).2 - lam * cotNormal n e| ≤ 4 * δ := by
      have e1 := abs_le.mp (snap_error hδpos (cotNormal n (e₁ q)))
      have e2 := abs_le.mp (snap_error hδpos (cotNormal n (e₂ q)))
      have c1 := abs_le.mp (hcot₁ q hqQ)
      have c2 := abs_le.mp (hcot₂ q hqQ)
      have c3 := abs_le.mp (hcoth p hp q hq)
      have hdecomp : (φ q).1 + t * (φ q).2 - lam * cotNormal n e =
          ((φ q).1 - (alongCoord n p₀ q - h₁) / acrossCoord n p₀ q) +
            t * ((φ q).2 - (alongCoord n p₀ q - h₂) / acrossCoord n p₀ q) +
              lam * ((alongCoord n p₀ q - h) / acrossCoord n p₀ q - cotNormal n e) := by
        rw [mul_sub, mul_sub, ← hident]
        ring
      rw [hdecomp]
      have ht0 := ht01.1
      have ht1 := ht01.2
      set u := (φ q).1 - (alongCoord n p₀ q - h₁) / acrossCoord n p₀ q
      set w := (φ q).2 - (alongCoord n p₀ q - h₂) / acrossCoord n p₀ q
      set z := (alongCoord n p₀ q - h) / acrossCoord n p₀ q - cotNormal n e
      have hu : |u| ≤ 3 * δ / 2 := by
        simp only [u, φ]
        rw [abs_le]
        constructor <;> linarith
      have hw : |w| ≤ 3 * δ / 2 := by
        simp only [w, φ]
        rw [abs_le]
        constructor <;> linarith
      have hz : |z| ≤ δ / 2 := by
        simp only [z]
        rw [abs_le]
        constructor <;> linarith
      calc |u + t * w + lam * z| ≤ |u| + |t * w| + |lam * z| := abs_add_three _ _ _
        _ = |u| + t * |w| + lam * |z| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg hlam0]
        _ ≤ 3 * δ / 2 + 1 * (3 * δ / 2) + 2 * (δ / 2) := by
            gcongr
        _ = 4 * δ := by ring
    set v0 := lam * cotNormal n e
    have hv0 : v0 ∈ Ep.image (fun e => lam * cotNormal n e) := Finset.mem_image_of_mem _ heEp
    set x := (φ q).1 + t * (φ q).2
    have hx := abs_le.mp hkey
    by_cases h1 : x - v0 ≤ -2 * δ
    · refine ⟨v0 - 3 * δ, Finset.mem_biUnion.mpr ⟨v0, hv0, by simp⟩, ?_⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    by_cases h2 : x - v0 ≤ 0
    · refine ⟨v0 - δ, Finset.mem_biUnion.mpr ⟨v0, hv0, by simp⟩, ?_⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    by_cases h3 : x - v0 ≤ 2 * δ
    · refine ⟨v0 + δ, Finset.mem_biUnion.mpr ⟨v0, hv0, by simp⟩, ?_⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    · refine ⟨v0 + 3 * δ, Finset.mem_biUnion.mpr ⟨v0, hv0, by simp⟩, ?_⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
  obtain ⟨m, cc, hcc, hm⟩ := cover_of_centers Cset _ hcover
  have hlow := hlower m cc hcc
  have hA' : δ ^ (-κ') * La ≤ δ ^ (-κ') * (A.card : ℝ) :=
    mul_le_mul_of_nonneg_left hAlow (Real.rpow_nonneg hδpos.le _)
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.half_endgame, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfEndgame.lean:16-138, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem half_endgame : HalfEndgame := by
  obtain ⟨κ', δ₀', hκ', hδ₀', _, hfam⟩ := exists_familyExpansionAt (1 / 4) (by norm_num)
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min (κ' / 100) (1 / 100) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact lt_min (by positivity) (by norm_num)
  have hκκ' : 100 * κ ≤ κ' := by
    have := min_le_left (κ' / 100) (1 / 100)
    rw [hκdef]
    linarith
  have hκ1 : κ ≤ 1 / 100 := by rw [hκdef]; exact min_le_right _ _
  set C₀ : ℝ := 225 * (6600 * 16384) ^ 2 with hC₀
  set s2 : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ) with hs2
  have hC₀p : 0 < C₀ := by rw [hC₀]; positivity
  have hs2p : 0 < s2 := by rw [hs2]; positivity
  have hs2sq : s2 ^ 2 = 2 := by
    rw [hs2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hprod : (1 - 2 * κ) * κ' > 12 * κ + κ := by nlinarith
  -- the monomial bounds
  obtain ⟨d1, hd1, _, hb1⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.exists_monomial_bound 512 (a := 1) (b := κ) (by linarith)
  obtain ⟨d2, hd2, _, hb2⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.exists_monomial_bound (16384 / δ₀') (a := 1 - 2 * κ) (b := 0) (by linarith)
  obtain ⟨d3, hd3, _, hb3⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.exists_monomial_bound (32 * (C₀ * s2) * (16384 : ℝ) ^ κ')
    (a := -(25 / 2 * κ)) (b := (1 - 2 * κ) * (-κ')) (by nlinarith)
  obtain ⟨d4, hd4, _, hb4⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.exists_monomial_bound (6 * (16384 : ℝ) ^ κ')
    (a := -κ) (b := (1 - 2 * κ) * (-κ')) (by nlinarith)
  obtain ⟨d5, hd5, _, hb5⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.exists_monomial_bound (s2 * (16384 : ℝ) ^ (1 / 2 + κ'))
    (a := -κ - 1 / 2) (b := (1 - 2 * κ) * (-(1 / 2) - κ')) (by nlinarith)
  obtain ⟨d6, hd6, _, hb6⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.exists_monomial_bound ((16384 : ℝ) ^ κ' * 2 * C₀)
    (a := (1 - 2 * κ) * κ' + (-(2 * κ) - 1)) (b := 10 * κ - 1) (by nlinarith)
  obtain ⟨d7, hd7, _, hb7⟩ := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP.exists_monomial_bound (4 * s2 * (16384 : ℝ) ^ κ' * (C₀ * s2) + 1)
    (a := -κ - 1 / 2) (b := (1 - 2 * κ) * (-κ') + (11 * κ - 1 / 2)) (by nlinarith)
  refine ⟨κ, min (min (min d1 d2) (min d3 d4)) (min (min d5 d6) (min d7 1)), hκ,
    by positivity, ?_⟩
  intro r hr hrr n p₀ p₁ p₂ H Q D Qh hcfg
  have hr1 : r ≤ d1 := hrr.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hr2 : r ≤ d2 := hrr.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hr3 : r ≤ d3 := hrr.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr4 : r ≤ d4 := hrr.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr5 : r ≤ d5 := hrr.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hr6 : r ≤ d6 := hrr.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hr7 : r ≤ d7 := hrr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrone : r ≤ 1 := hrr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h256 : ∀ a : ℝ, (16384 : ℝ) ^ a * (16384 : ℝ) ^ (-a) = 1 := by
    intro a
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hrp : ∀ a : ℝ, 0 < r ^ a := fun a => Real.rpow_pos_of_pos hr a
  have h256p : ∀ a : ℝ, 0 < (16384 : ℝ) ^ a := fun a => by positivity
  refine half_endgame_core hfam hcfg hr (hrp κ) (Real.rpow_le_one hr.le hrone hκ.le) ?_
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hrone (by linarith))
    rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
  · -- 64 r ≤ c / 8
    have h := hb1 r hr hr1
    rw [Real.rpow_one] at h
    linarith
  · -- δ ≤ δ₀'
    rw [cf_delta hr]
    have h := hb2 r hr hr2
    rw [Real.rpow_zero, div_mul_eq_mul_div, div_le_one hδ₀'] at h
    exact h
  · -- CA ≤ δ ^ (-κ')
    rw [cf_M hr, cf_Lg hr, cf_Kb hr, cf_La hr, cf_CA hr, cf_delta hr, cf_delta_rpow hr]
    have h := hb3 r hr hr3
    have h' := mul_le_mul_of_nonneg_left h (h256p (-κ')).le
    calc 32 * (C₀ * s2) * r ^ (-(25 / 2 * κ)) =
        (16384 : ℝ) ^ (-κ') * (32 * (C₀ * s2) * (16384 : ℝ) ^ κ' * r ^ (-(25 / 2 * κ))) := by
          have := h256 κ'
          rw [mul_comm ((16384 : ℝ) ^ κ') _] at this
          linear_combination (-(32 * (C₀ * s2) * r ^ (-(25 / 2 * κ)))) * this
      _ ≤ (16384 : ℝ) ^ (-κ') * r ^ ((1 - 2 * κ) * -κ') := h'
  · -- 6 K ≤ δ ^ (-κ')
    rw [cf_delta hr, cf_delta_rpow hr]
    have h := hb4 r hr hr4
    have h' := mul_le_mul_of_nonneg_left h (h256p (-κ')).le
    calc 6 * r ^ (-κ) = (16384 : ℝ) ^ (-κ') * (6 * (16384 : ℝ) ^ κ' * r ^ (-κ)) := by
          have := h256 κ'
          rw [mul_comm ((16384 : ℝ) ^ κ') _] at this
          linear_combination (-(6 * r ^ (-κ))) * this
      _ ≤ (16384 : ℝ) ^ (-κ') * r ^ ((1 - 2 * κ) * -κ') := h'
  · -- Kb ≤ δ ^ (-(1/2) - κ')
    rw [cf_Kb hr, cf_delta hr, cf_delta_rpow hr]
    have h := hb5 r hr hr5
    have h' := mul_le_mul_of_nonneg_left h (h256p (-(1 / 2) - κ')).le
    have e : (16384 : ℝ) ^ (1 / 2 + κ') * (16384 : ℝ) ^ (-(1 / 2) - κ') = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    calc s2 * r ^ (-κ - 1 / 2) =
        (16384 : ℝ) ^ (-(1 / 2) - κ') * (s2 * (16384 : ℝ) ^ (1 / 2 + κ') * r ^ (-κ - 1 / 2)) := by
          rw [mul_comm ((16384 : ℝ) ^ (1 / 2 + κ')) _] at e
          linear_combination (-(s2 * r ^ (-κ - 1 / 2))) * e
      _ ≤ (16384 : ℝ) ^ (-(1 / 2) - κ') * r ^ ((1 - 2 * κ) * (-(1 / 2) - κ')) := h'
  · -- δ ^ κ' * Kb ^ 2 ≤ Lg
    rw [cf_M hr, cf_Lg hr, cf_Kb hr, cf_delta hr, cf_delta_rpow hr]
    have h := hb6 r hr hr6
    have hKb2 : (s2 * r ^ (-κ - 1 / 2)) ^ 2 = 2 * r ^ (-(2 * κ) - 1) := by
      rw [mul_pow, hs2sq, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      congr 2
      push_cast
      ring
    rw [hKb2, le_div_iff₀ hC₀p]
    have e : (16384 : ℝ) ^ κ' * r ^ ((1 - 2 * κ) * κ') * (2 * r ^ (-(2 * κ) - 1)) * C₀ =
        (16384 : ℝ) ^ κ' * 2 * C₀ * r ^ ((1 - 2 * κ) * κ' + (-(2 * κ) - 1)) := by
      rw [Real.rpow_add hr]
      ring
    rw [e]
    exact h
  · -- 4 Kb < δ ^ (-κ') * La
    rw [cf_M hr, cf_Lg hr, cf_Kb hr, cf_La hr, cf_delta hr, cf_delta_rpow hr]
    have h := hb7 r hr hr7
    have hpos := hrp (-κ - 1 / 2)
    have hlt : (4 * s2 * (16384 : ℝ) ^ κ' * (C₀ * s2)) * r ^ (-κ - 1 / 2) <
        r ^ ((1 - 2 * κ) * -κ' + (11 * κ - 1 / 2)) := by
      linarith
    rw [Real.rpow_add hr] at hlt
    have hCs : 0 < C₀ * s2 := mul_pos hC₀p hs2p
    rw [mul_div_assoc', lt_div_iff₀ hCs]
    have e1 : (16384 : ℝ) ^ (-κ') * (16384 : ℝ) ^ κ' = 1 := by
      rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    have h' := mul_lt_mul_of_pos_left hlt (h256p (-κ'))
    calc 4 * (s2 * r ^ (-κ - 1 / 2)) * (C₀ * s2) =
        (16384 : ℝ) ^ (-κ') * (4 * s2 * (16384 : ℝ) ^ κ' * (C₀ * s2) * r ^ (-κ - 1 / 2)) := by
          linear_combination (-(4 * (s2 * r ^ (-κ - 1 / 2)) * (C₀ * s2))) * e1
      _ < (16384 : ℝ) ^ (-κ') * (r ^ ((1 - 2 * κ) * -κ') * r ^ (11 * κ - 1 / 2)) := h'
      _ = (16384 : ℝ) ^ (-κ') * r ^ ((1 - 2 * κ) * -κ') * r ^ (11 * κ - 1 / 2) := by ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.half_core_of_extraction, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfEndgame.lean:140-144, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open SP
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The fixed-exponent bush estimate at `s = 1/2`, given the extraction. -/
theorem half_core_of_extraction (hE : HalfExtraction) :
    ∃ ε₀ η r₀ : ℝ, 0 < ε₀ ∧ 0 < η ∧ 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → KatzTaoFurstenbergAt r (1 / 2) ε₀ η :=
  half_core hE half_endgame

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.half_fixed_of_extraction, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfFixed.lean:13-14, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem half_fixed_of_extraction (hE : HalfExtraction) : FixedKatzTaoAt (1 / 2) :=
  half_core_of_extraction hE

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.half_fixed_of_richClass, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Final.lean:17-18, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem half_fixed_of_richClass (hR : RichClassStep) : FixedKatzTaoAt (1 / 2) :=
  half_fixed_of_extraction (halfExtraction_of_richClass hR)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.inner_lt_of_close, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Bushes.lean:74-83, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_lt_of_close {v e e' : E2} {w ρ : ℝ} (hv : ‖v‖ ≤ 8) (h : |inner ℝ v e| < w)
    (hee : ‖e - e'‖ ≤ ρ) : |inner ℝ v e'| < w + 8 * ρ := by
  have h1 : inner ℝ v e' = inner ℝ v e - inner ℝ v (e - e') := by
    rw [inner_sub_right]; ring
  have h2 : |inner ℝ v (e - e')| ≤ 8 * ρ := by
    calc |inner ℝ v (e - e')| ≤ ‖v‖ * ‖e - e'‖ := abs_real_inner_le_norm _ _
      _ ≤ 8 * ρ := mul_le_mul hv hee (norm_nonneg _) (by norm_num)
  rw [h1]
  calc |inner ℝ v e - inner ℝ v (e - e')| ≤ |inner ℝ v e| + |inner ℝ v (e - e')| := abs_sub _ _
    _ < w + 8 * ρ := by linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.near_of_not_stripSep, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/LowRangeGeom.lean:61-95, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma near_of_not_stripSep {q j : E2 × E2} {r : ℝ} (hq4 : ‖q.1‖ ≤ 4) (hj4 : ‖j.1‖ ≤ 4)
    (h : q = j ∨ ¬ StripSep r q j ∨ ¬ StripSep r j q) (hr : 0 < r) :
    |inner ℝ (q.1 - j.1) j.2| < 9 * r ∧ (dist q.2 j.2 < r ∨ dist q.2 (-j.2) < r) := by
  have h8 : ‖q.1 - j.1‖ ≤ 8 := norm_le_eight_of_norm_le_four hq4 hj4
  rcases h with rfl | h | h
  · refine ⟨by simp; linarith, Or.inl (by simp; linarith)⟩
  · unfold StripSep at h
    push Not at h
    obtain ⟨hn, hoff⟩ := h
    have hn' : dist q.2 j.2 < r ∨ dist q.2 (-j.2) < r := by
      by_cases h1 : r ≤ dist q.2 j.2
      · exact Or.inr (hn h1)
      · exact Or.inl (not_le.mp h1)
    refine ⟨?_, hn'⟩
    rcases hn' with h2 | h2
    · have h2' : ‖q.2 - j.2‖ ≤ r := by simpa [dist_eq_norm] using h2.le
      have := inner_lt_of_close (e' := j.2) h8 hoff h2'
      linarith
    · have h2' : ‖q.2 - -j.2‖ ≤ r := by simpa [dist_eq_norm] using h2.le
      have := inner_lt_of_close (e' := -j.2) h8 hoff h2'
      rw [inner_neg_right, abs_neg] at this
      linarith
  · unfold StripSep at h
    push Not at h
    obtain ⟨hn, hoff⟩ := h
    refine ⟨?_, ?_⟩
    · rw [show q.1 - j.1 = -(j.1 - q.1) by abel, inner_neg_left, abs_neg]
      linarith
    · by_cases h1 : r ≤ dist j.2 q.2
      · right
        have := hn h1
        have heq : dist q.2 (-j.2) = dist j.2 (-q.2) := by
          rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
        rw [heq]; exact this
      · left; rw [dist_comm]; exact not_le.mp h1

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_exists, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:52-75, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_exists {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) :
    ∃ (J₀ : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2),
      J₀ ⊆ D ∧ (J₀.card : ℝ) < r ^ (-1 - ε₀) ∧
      (∀ q ∈ D, cls q ∈ J₀) ∧
      (∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
        (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r)) := by
  obtain ⟨J, hJD, hJpair, hJmax⟩ := exists_maximal_pairwise D (StripSep r)
  have hch : ∀ q : E2 × E2, ∃ j : E2 × E2,
      q ∈ D → j ∈ J ∧ (q = j ∨ ¬ StripSep r q j ∨ ¬ StripSep r j q) := by
    intro q
    by_cases hq : q ∈ D
    · by_cases hqJ : q ∈ J
      · exact ⟨q, fun _ => ⟨hqJ, Or.inl rfl⟩⟩
      · obtain ⟨j, hj, hj'⟩ := hJmax q hq hqJ
        exact ⟨j, fun _ => ⟨hj, Or.inr hj'⟩⟩
    · exact ⟨q, fun h' => absurd h' hq⟩
  choose cls hcls using hch
  refine ⟨J, cls, hJD, h.few_lines J hJD hJpair, fun q hq => (hcls q hq).1, ?_⟩
  intro q hq
  have hj := hcls q hq
  have hq4 : ‖q.1‖ ≤ 4 := h.P_norm _ (h.D_mem q hq).1
  have hj4 : ‖(cls q).1‖ ≤ 4 := h.P_norm _ (h.D_mem _ (hJD hj.1)).1
  exact near_of_not_stripSep hq4 hj4 hj.2 h.r_pos

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_card_le_sum, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:34-41, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Counting by fibres, with a real bound on every fibre. -/
theorem cls_card_le_sum {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {g : α → β} (hg : ∀ a ∈ s, g a ∈ t) (w : β → ℝ)
    (hw : ∀ b ∈ t, ((s.filter (fun a => g a = b)).card : ℝ) ≤ w b) :
    (s.card : ℝ) ≤ ∑ b ∈ t, w b := by
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (fun a ha => hg a ha)]
  push_cast
  exact Finset.sum_le_sum hw

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_card_D_ge, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:79-102, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_card_D_ge {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) : r ^ (2 * η - 3 / 2) ≤ (D.card : ℝ) := by
  have hr := h.r_pos
  have h1 : (D.card : ℝ) ≤ ∑ p ∈ P, ((D.filter (fun q => q.1 = p)).card : ℝ) := by
    apply cls_card_le_sum (g := fun q => q.1) (fun q hq => (h.D_mem q hq).1)
    intro p _
    exact le_refl _
  have h2 : (D.card : ℝ) = ∑ p ∈ P, ((D.filter (fun q => q.1 = p)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q => q.1) (fun q hq => (h.D_mem q hq).1)]
    push_cast
    rfl
  have hle : ∀ p ∈ P, ((bushOf D p).card : ℝ) ≤ ((D.filter (fun q => q.1 = p)).card : ℝ) := by
    intro p _
    unfold bushOf
    exact_mod_cast Finset.card_image_le
  have h3 : ∑ _p ∈ P, r ^ (η - 1 / 2) ≤ ∑ p ∈ P, ((D.filter (fun q => q.1 = p)).card : ℝ) :=
    Finset.sum_le_sum (fun p hp => (h.D_card p hp).trans (hle p hp))
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  have h4 : r ^ (η - 1) * r ^ (η - 1 / 2) ≤ (P.card : ℝ) * r ^ (η - 1 / 2) :=
    mul_le_mul_of_nonneg_right h.P_card (Real.rpow_nonneg hr.le _)
  have h5 : r ^ (2 * η - 3 / 2) = r ^ (η - 1) * r ^ (η - 1 / 2) := by
    rw [← Real.rpow_add hr]; ring_nf
  rw [h5, h2]
  linarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.sameClass, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:27-30, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Same-class pairs of labels. -/
def sameClass (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2) :
    Finset ((E2 × E2) × (E2 × E2)) :=
  (D ×ˢ D).filter (fun qq => cls qq.1 = cls qq.2)

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_sameClass_card, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:104-127, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_sameClass_card (D : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (J₀ : Finset (E2 × E2)) (hcls : ∀ q ∈ D, cls q ∈ J₀) :
    ((sameClass D cls).card : ℝ) = ∑ j ∈ J₀, ((D.filter (fun q => cls q = j)).card : ℝ) ^ 2 := by
  have hmaps : Set.MapsTo (fun qq : (E2 × E2) × (E2 × E2) => cls qq.1)
      (sameClass D cls : Set ((E2 × E2) × (E2 × E2))) (J₀ : Set (E2 × E2)) := by
    intro qq hqq
    rw [Finset.mem_coe] at hqq
    simp only [sameClass, Finset.mem_filter, Finset.mem_product] at hqq
    exact hcls _ hqq.1.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hset : (sameClass D cls).filter (fun qq => cls qq.1 = j) =
      (D.filter (fun q => cls q = j)) ×ˢ (D.filter (fun q => cls q = j)) := by
    ext qq
    simp only [sameClass, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
    · rintro ⟨⟨h1, h4⟩, h2, h5⟩
      exact ⟨⟨⟨h1, h2⟩, h4.trans h5.symm⟩, h4⟩
  rw [hset, Finset.card_product]
  push_cast
  ring

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_lower, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:129-170, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_lower {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (J₀ : Finset (E2 × E2)) (cls : E2 × E2 → E2 × E2)
    (hJ : (J₀.card : ℝ) < r ^ (-1 - ε₀)) (hcls : ∀ q ∈ D, cls q ∈ J₀) :
    r ^ (4 * η + ε₀ - 2) ≤ ((sameClass D cls).card : ℝ) := by
  have hr := h.r_pos
  have hD := cls_card_D_ge h
  have hS := cls_sameClass_card D cls J₀ hcls
  have hDsum : (D.card : ℝ) = ∑ j ∈ J₀, ((D.filter (fun q => cls q = j)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cls) (fun q hq => hcls q hq)]
    push_cast
    rfl
  have hCS := sq_sum_le_card_mul_sum_sq (s := J₀)
    (f := fun j => ((D.filter (fun q => cls q = j)).card : ℝ))
  rw [← hDsum, ← hS] at hCS
  have hpos1 : 0 < r ^ (2 * η - 3 / 2) := Real.rpow_pos_of_pos hr _
  have hD2 : r ^ (4 * η - 3) ≤ (D.card : ℝ) ^ 2 := by
    have h1 : r ^ (4 * η - 3) = (r ^ (2 * η - 3 / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      congr 1
      push_cast
      ring
    rw [h1]
    exact pow_le_pow_left₀ hpos1.le hD 2
  have hSnn : 0 ≤ ((sameClass D cls).card : ℝ) := Nat.cast_nonneg _
  have key : r ^ (4 * η - 3) ≤ r ^ (-1 - ε₀) * ((sameClass D cls).card : ℝ) := by
    calc r ^ (4 * η - 3) ≤ (D.card : ℝ) ^ 2 := hD2
      _ ≤ (J₀.card : ℝ) * ((sameClass D cls).card : ℝ) := hCS
      _ ≤ r ^ (-1 - ε₀) * ((sameClass D cls).card : ℝ) :=
          mul_le_mul_of_nonneg_right hJ.le hSnn
  have hmul : r ^ (4 * η + ε₀ - 2) = r ^ (4 * η - 3) * r ^ (1 + ε₀) := by
    rw [← Real.rpow_add hr]; ring_nf
  have hone : r ^ (-1 - ε₀) * r ^ (1 + ε₀) = 1 := by
    rw [← Real.rpow_add hr]
    have : -1 - ε₀ + (1 + ε₀) = 0 := by ring
    rw [this, Real.rpow_zero]
  rw [hmul]
  have hpos2 : 0 ≤ r ^ (1 + ε₀) := Real.rpow_nonneg hr.le _
  calc r ^ (4 * η - 3) * r ^ (1 + ε₀)
      ≤ (r ^ (-1 - ε₀) * ((sameClass D cls).card : ℝ)) * r ^ (1 + ε₀) :=
        mul_le_mul_of_nonneg_right key hpos2
    _ = ((sameClass D cls).card : ℝ) := by
        rw [mul_comm (r ^ (-1 - ε₀)), mul_assoc, hone, mul_one]

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_pair_geom, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:174-214, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_pair_geom {p e p' e' j1 j2 : E2} {r : ℝ} (hp : ‖p‖ ≤ 4) (hp' : ‖p'‖ ≤ 4)
    (h1 : |inner ℝ (p - j1) j2| < 9 * r) (h2 : dist e j2 < r ∨ dist e (-j2) < r)
    (h3 : |inner ℝ (p' - j1) j2| < 9 * r) (h4 : dist e' j2 < r ∨ dist e' (-j2) < r) :
    |inner ℝ (p' - p) e| < 26 * r ∧ (dist e' e ≤ 2 * r ∨ dist e' (-e) ≤ 2 * r) := by
  have h8 : ‖p' - p‖ ≤ 8 := norm_le_eight_of_norm_le_four hp' hp
  have h18 : |inner ℝ (p' - p) j2| < 18 * r := by
    have hsplit : inner ℝ (p' - p) j2 = inner ℝ (p' - j1) j2 - inner ℝ (p - j1) j2 := by
      rw [← inner_sub_left]
      congr 1
      abel
    rw [hsplit]
    calc |inner ℝ (p' - j1) j2 - inner ℝ (p - j1) j2|
        ≤ |inner ℝ (p' - j1) j2| + |inner ℝ (p - j1) j2| := abs_sub _ _
      _ < 9 * r + 9 * r := add_lt_add h3 h1
      _ = 18 * r := by ring
  constructor
  · rcases h2 with h2 | h2
    · have hee : ‖j2 - e‖ ≤ r := by rw [← dist_eq_norm, dist_comm]; exact h2.le
      have := inner_lt_of_close h8 h18 hee
      linarith
    · have h18' : |inner ℝ (p' - p) (-j2)| < 18 * r := by
        rw [inner_neg_right, abs_neg]; exact h18
      have hee : ‖-j2 - e‖ ≤ r := by rw [← dist_eq_norm, dist_comm]; exact h2.le
      have := inner_lt_of_close h8 h18' hee
      linarith
  · rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
    · left
      calc dist e' e ≤ dist e' j2 + dist j2 e := dist_triangle _ _ _
        _ ≤ 2 * r := by rw [dist_comm j2]; linarith
    · right
      calc dist e' (-e) ≤ dist e' (-j2) + dist (-j2) (-e) := dist_triangle _ _ _
        _ = dist e' (-j2) + dist e j2 := by rw [dist_neg_neg, dist_comm j2 e]
        _ ≤ 2 * r := by linarith
    · right
      calc dist e' (-e) ≤ dist e' j2 + dist j2 (-e) := dist_triangle _ _ _
        _ = dist e' j2 + dist e (-j2) := by
            rw [← dist_neg_neg j2 (-e), neg_neg, dist_comm (-j2) e]
        _ ≤ 2 * r := by linarith
    · left
      calc dist e' e ≤ dist e' (-j2) + dist (-j2) e := dist_triangle _ _ _
        _ ≤ 2 * r := by rw [dist_comm (-j2)]; linarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_mem_pairs, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:216-230, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_mem_pairs {D : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {r d : ℝ}
    (hP4 : ∀ q ∈ D, ‖q.1‖ ≤ 4)
    (hgeo : ∀ q ∈ D, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
        (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r))
    {qq : (E2 × E2) × (E2 × E2)}
    (hqq : qq ∈ (sameClass D cls).filter (fun qq => dist qq.1.1 qq.2.1 < d)) :
    qq.1 ∈ D ∧ qq.2 ∈ D ∧ dist qq.1.1 qq.2.1 < d ∧
      |inner ℝ (qq.2.1 - qq.1.1) qq.1.2| < 26 * r ∧
      (dist qq.2.2 qq.1.2 ≤ 2 * r ∨ dist qq.2.2 (-qq.1.2) ≤ 2 * r) := by
  simp only [sameClass, Finset.mem_filter, Finset.mem_product] at hqq
  obtain ⟨⟨⟨hq1, hq2⟩, hc⟩, hd⟩ := hqq
  obtain ⟨g1, g2⟩ := hgeo _ hq1
  obtain ⟨g3, g4⟩ := hgeo _ hq2
  rw [← hc] at g3 g4
  exact ⟨hq1, hq2, hd, cls_pair_geom (hP4 _ hq1) (hP4 _ hq2) g1 g2 g3 g4⟩

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_card_P, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:313-322, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_card_P {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (hr8 : r ≤ 8) : (P.card : ℝ) ≤ r ^ (-η) * (8 / r) := by
  have h1 := h.P_kt 0 8 hr8
  have h2 : P.filter (fun p => dist p 0 ≤ 8) = P := by
    apply Finset.filter_true_of_mem
    intro p hp
    rw [dist_zero_right]
    linarith [h.P_norm p hp]
  rw [h2] at h1
  exact h1

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_rpow_half_sq, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:43-44, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx]

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_numeric, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:510-555, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
section Upper
variable {r ε₀ η d : ℝ} {P : Finset E2} {D : Finset (E2 × E2)} {G : Finset ((E2 × E2) × (E2 × E2))}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_numeric {r d X : ℝ} (hr : 0 < r) (hrd : r ≤ d) (hX : 1 ≤ X) :
    X * (8 / r) * (3 * X * (X * (2 / r) ^ (1 / 2 : ℝ) +
        2 * X * ((52 : ℝ) ^ (1 / 2 : ℝ) * (10 * (X / r) * d ^ (1 / 2 : ℝ))))) ≤
      10 ^ 6 * (X ^ 4 / r ^ 2) * d ^ (1 / 2 : ℝ) := by
  have hd : 0 < d := lt_of_lt_of_le hr hrd
  have hu0 : 0 < r ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hr _
  have hus : r ^ (1 / 2 : ℝ) ≤ d ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hr.le hrd (by norm_num)
  have hu2 := cls_rpow_half_sq hr.le
  have ha2 := cls_rpow_half_sq (x := 2) (by norm_num)
  have hb2 := cls_rpow_half_sq (x := 52) (by norm_num)
  have ha0 : 0 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hb0 : 0 ≤ (52 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have h2r : (2 / r) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) / r ^ (1 / 2 : ℝ) :=
    Real.div_rpow (by norm_num) hr.le _
  rw [h2r]
  set u := r ^ (1 / 2 : ℝ) with hu
  set s := d ^ (1 / 2 : ℝ) with hs
  set a := (2 : ℝ) ^ (1 / 2 : ℝ) with ha
  set b := (52 : ℝ) ^ (1 / 2 : ℝ) with hb
  have ha1 : a ≤ 3 / 2 := by nlinarith
  have hb1 : b ≤ 8 := by nlinarith
  have hX0 : 0 < X := by linarith
  have hX34 : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have hlhs : X * (8 / r) * (3 * X * (X * (a / u) + 2 * X * (b * (10 * (X / r) * s)))) =
      (24 * X ^ 3 * a * u + 480 * X ^ 4 * b * s) / u ^ 4 := by
    rw [← hu2]
    field_simp
    ring
  have hrhs : 10 ^ 6 * (X ^ 4 / r ^ 2) * s = (10 ^ 6 * X ^ 4 * s) / u ^ 4 := by
    rw [← hu2]
    field_simp
  rw [hlhs, hrhs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs0 : 0 ≤ s := hu0.le.trans hus
  have hX4 : 0 ≤ X ^ 4 := by positivity
  have hau : a * u ≤ 3 / 2 * s := mul_le_mul ha1 hus hu0.le (by norm_num)
  have ht1 : 24 * X ^ 3 * a * u ≤ 36 * X ^ 4 * s := by
    have h3 : 0 ≤ X ^ 3 := by positivity
    have : X ^ 3 * (a * u) ≤ X ^ 4 * (3 / 2 * s) :=
      mul_le_mul hX34 hau (mul_nonneg ha0 hu0.le) hX4
    nlinarith
  have ht2 : 480 * X ^ 4 * b * s ≤ 3840 * X ^ 4 * s := by
    have : X ^ 4 * s * b ≤ X ^ 4 * s * 8 := mul_le_mul_of_nonneg_left hb1 (by positivity)
    nlinarith
  have hXs : 0 ≤ X ^ 4 * s := by positivity
  nlinarith

end Upper
end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_card_bush, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:257-268, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_card_bush {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (hr : r ≤ 1 / 100) {p : E2} (hp : p ∈ P) :
    ((bushOf D p).card : ℝ) ≤ r ^ (-η) * (2 / r) ^ (1 / 2 : ℝ) := by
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
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_card_strip, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:270-311, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_card_strip {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) {p p' : E2} (hp : p ∈ P) (hp' : p' ∈ P) (hne : p' ≠ p) :
    (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ) ≤
      2 * r ^ (-η) * ((52 : ℝ) ^ (1 / 2 : ℝ) * (dist p' p) ^ (-(1 / 2 : ℝ))) := by
  have hr := h.r_pos
  have hv0 : p' - p ≠ 0 := sub_ne_zero.mpr hne
  have hvpos : 0 < ‖p' - p‖ := norm_pos_iff.mpr hv0
  have hv8 : ‖p' - p‖ ≤ 8 := norm_le_eight_of_norm_le_four (h.P_norm _ hp') (h.P_norm _ hp)
  obtain ⟨e₀, he₀, hball⟩ := SP.unit_circle_strip_two_balls hv0 (s := 26 * r)
  set ρ := 2 * (26 * r) / ‖p' - p‖ with hρ
  have hρr : r ≤ ρ := by
    rw [hρ, le_div_iff₀ hvpos]
    nlinarith
  have hsub : (bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r) ⊆
      (bushOf D p).filter (fun e => dist e e₀ ≤ ρ) ∪
        (bushOf D p).filter (fun e => dist e (-e₀) ≤ ρ) := by
    intro e he
    rw [Finset.mem_filter] at he
    have he1 : ‖e‖ = 1 := (h.D_mem _ (mem_bushOf.mp he.1)).2
    have hin : |inner ℝ e (p' - p)| ≤ 26 * r := by rw [real_inner_comm]; exact he.2.le
    rcases hball e he1 hin with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he.1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he.1, h1⟩)
  have hne₀ : ‖-e₀‖ = 1 := by rw [norm_neg, he₀]
  have h1 := h.D_kt p hp e₀ he₀ ρ hρr
  have h2 := h.D_kt p hp (-e₀) hne₀ ρ hρr
  have hρ' : (ρ / r) ^ (1 / 2 : ℝ) =
      (52 : ℝ) ^ (1 / 2 : ℝ) * (dist p' p) ^ (-(1 / 2 : ℝ)) := by
    have h52 : ρ / r = 52 / ‖p' - p‖ := by
      rw [hρ]; field_simp; ring
    rw [h52, Real.div_rpow (by norm_num) hvpos.le, dist_eq_norm, Real.rpow_neg hvpos.le,
      div_eq_mul_inv]
  calc (((bushOf D p).filter (fun e => |inner ℝ (p' - p) e| < 26 * r)).card : ℝ)
      ≤ (((bushOf D p).filter (fun e => dist e e₀ ≤ ρ) ∪
          (bushOf D p).filter (fun e => dist e (-e₀) ≤ ρ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (((bushOf D p).filter (fun e => dist e e₀ ≤ ρ)).card : ℝ) +
          (((bushOf D p).filter (fun e => dist e (-e₀) ≤ ρ)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ r ^ (-η) * (ρ / r) ^ (1 / 2 : ℝ) + r ^ (-η) * (ρ / r) ^ (1 / 2 : ℝ) := add_le_add h1 h2
    _ = 2 * r ^ (-η) * ((52 : ℝ) ^ (1 / 2 : ℝ) * (dist p' p) ^ (-(1 / 2 : ℝ))) := by
        rw [hρ']; ring

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.cls_card_B, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Classes.lean:234-255, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem cls_card_B {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) {p' e : E2} (hp' : p' ∈ P) (he : ‖e‖ = 1) :
    (((bushOf D p').filter (fun e' => dist e' e ≤ 2 * r ∨ dist e' (-e) ≤ 2 * r)).card : ℝ) ≤
      3 * r ^ (-η) := by
  have hr := h.r_pos
  have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
  have h1 := h.D_kt p' hp' e he (2 * r) (by linarith)
  have h2 := h.D_kt p' hp' (-e) hne (2 * r) (by linarith)
  have h2r : 2 * r / r = 2 := by field_simp
  rw [h2r] at h1 h2
  have ha2 := cls_rpow_half_sq (x := 2) (by norm_num)
  have ha0 : 0 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have ha1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by nlinarith
  have hX : 0 ≤ r ^ (-η) := Real.rpow_nonneg hr.le _
  rw [Finset.filter_or]
  calc (((bushOf D p').filter (fun e' => dist e' e ≤ 2 * r) ∪
        (bushOf D p').filter (fun e' => dist e' (-e) ≤ 2 * r)).card : ℝ)
      ≤ (((bushOf D p').filter (fun e' => dist e' e ≤ 2 * r)).card : ℝ) +
        (((bushOf D p').filter (fun e' => dist e' (-e) ≤ 2 * r)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ r ^ (-η) * (2 : ℝ) ^ (1 / 2 : ℝ) + r ^ (-η) * (2 : ℝ) ^ (1 / 2 : ℝ) := add_le_add h1 h2
    _ ≤ 3 * r ^ (-η) := by nlinarith

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half

end WZAdaptation
