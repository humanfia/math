-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/WindowHelpers.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part26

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
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_pin_degree, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAObjects.lean:120-239, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open scoped Classical

/-- **Pin degree at the window.** With the (pin, composed tube) map balanced (ratio `K`) and at
least `Marc / K` normals in every (pin, `ρ`-arc), every pin of the coarse tube `T` lies on many
of its `δ`-lines: `Marc / (K² C) ≤ 2 r^-ε (3 δ / r)^s · #lines through x`. -/
theorem window_pin_degree {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2}
    {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    (hrδ : r ≤ palScale r n a) (h30 : 10 * (3 * palScale r n a) ≤ palScale r n h)
    (h142 : 142 * palScale r n h ≤ 1 / 2) {K Marc : ℝ} (hK : 0 < K)
    (hbal2 : Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement.Balanced S
      (fun q => (q.1, tb h (tb a (cls q)))) K)
    (harc : ∀ p ∈ S.image Prod.fst, ∀ e ∈ bushOf S p,
      Marc ≤ K * ((arcNormals (palScale r n h) S p e).card : ℝ))
    (T : E2 × E2) {x : E2} (hx : x ∈ windowPins S cls tb a h T) :
    Marc / (K ^ 2 * arcTubeConst) ≤
      2 * (r ^ (-ε) * (3 * palScale r n a / r) ^ s) *
        (((windowLines S cls tb a h T).filter
          (fun j => windowPin S cls tb a h T j x)).card : ℝ) := by
  set δ := palScale r n a with hδ
  set ρ := palScale r n h with hρ
  have hr0 : 0 < r := hC.fail.r_pos
  have hδ0 : 0 < δ := lt_of_lt_of_le hr0 hrδ
  have hDn : ∀ q ∈ D, ‖q.1‖ ≤ 4 ∧ ‖q.2‖ = 1 := fun q hq =>
    ⟨hC.fail.P_norm _ (hC.fail.D_mem q hq).1, (hC.fail.D_mem q hq).2⟩
  have hJ₀n : ∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4 ∧ ‖ℓ.2‖ = 1 := fun ℓ hℓ => hDn ℓ (hC.lines_sub hℓ)
  have hclsJ : ∀ q ∈ S, cls q ∈ J₀ := fun q hq => hC.cls_mem q (hC.sub hq)
  have hlineJ : ∀ q ∈ S, tb a (cls q) ∈ J₀ := fun q hq =>
    hC.tubes_sub a (hC.tube_mem a ha (cls q) (hclsJ q hq))
  have htubeJ : ∀ q ∈ S, tb h (tb a (cls q)) ∈ J₁ h := fun q hq =>
    hC.tube_mem h hh (tb a (cls q)) (hlineJ q hq)
  -- the composed line geometry `27 δ / 3 δ`
  have hgeo3 : ∀ q ∈ S, |inner ℝ (q.1 - (tb a (cls q)).1) (tb a (cls q)).2| < 9 * (3 * δ) ∧
      (dist q.2 (tb a (cls q)).2 < 3 * δ ∨ dist q.2 (-(tb a (cls q)).2) < 3 * δ) := by
    intro q hq
    exact coarse_cls_geom hr0.le hrδ (hDn q (hC.sub hq)).1 (hJ₀n _ (hclsJ q hq)).1
      (hJ₀n _ (hclsJ q hq)).2 (hJ₀n _ (hlineJ q hq)).2 (hC.cls_geo q (hC.sub hq))
      (hC.tube_geo a ha (cls q) (hclsJ q hq))
  obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hq₀S, hq₀T⟩ := mem_windowLabels.mp hq₀
  -- labels of the pin in the tube
  set Lx := S.filter (fun a' => a'.1 = q₀.1 ∧ tb h (tb a (cls a')) = tb h (tb a (cls q₀)))
    with hLx
  have hL : Marc / (K ^ 2 * arcTubeConst) ≤ (Lx.card : ℝ) := by
    refine pin_tube_labels_ge (r := 3 * δ) (ρ := ρ) (by positivity) h30 h142 hK
      (Q := S.image Prod.fst) (S := S) (cls := fun q => tb a (cls q)) (tb := tb h)
      (fun q hq => ⟨Finset.mem_image_of_mem _ hq, (hDn q (hC.sub hq)).2⟩)
      (fun p hp => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact (hDn q (hC.sub hq)).1)
      harc (fun q hq => (hJ₀n _ (hlineJ q hq)).1) hgeo3
      (fun q hq => hJ₀n _ (hC.tubes_sub h (htubeJ q hq)))
      (fun q hq => hC.tube_geo h hh (tb a (cls q)) (hlineJ q hq))
      (fun y hy z hz hne => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hz
        exact hC.tubes_sep h hh _ (htubeJ q hq) _ (htubeJ q' hq') hne)
      hbal2 hq₀S
  -- the lines through the pin
  have hsub : Lx.image (fun q => tb a (cls q)) ⊆
      (windowLines S cls tb a h T).filter (fun j => windowPin S cls tb a h T j q₀.1) := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hqS, hq1, hqT⟩ := Finset.mem_filter.mp hq
    have hqW : q ∈ windowLabels S cls tb a h T :=
      mem_windowLabels.mpr ⟨hqS, hqT.trans hq₀T⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hqW, q, hqW, hq1, rfl⟩
  -- each line holds few labels of the pin
  have hfib : ∀ j ∈ Lx.image (fun q => tb a (cls q)),
      ((Lx.filter (fun q => tb a (cls q) = j)).card : ℝ) ≤
        2 * (r ^ (-ε) * (3 * δ / r) ^ s) := by
    intro j hj
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hj
    have hq₁S := (Finset.mem_filter.mp hq₁).1
    have hj1 : ‖(tb a (cls q₁)).2‖ = 1 := (hJ₀n _ (hlineJ q₁ hq₁S)).2
    have hjn : ‖-(tb a (cls q₁)).2‖ = 1 := by rw [norm_neg, hj1]
    have hp₀ : q₀.1 ∈ S.image Prod.fst := Finset.mem_image_of_mem _ hq₀S
    have hinj : Set.InjOn Prod.snd
        ((Lx.filter (fun q => tb a (cls q) = tb a (cls q₁)) : Finset (E2 × E2)) : Set (E2 × E2)) := by
      intro y hy z hz hyz
      have hy1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.1
      have hz1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
      exact Prod.ext (hy1.trans hz1.symm) hyz
    have himg : (Lx.filter (fun q => tb a (cls q) = tb a (cls q₁))).image Prod.snd ⊆
        (bushOf S q₀.1).filter (fun f => dist f (tb a (cls q₁)).2 ≤ 3 * δ) ∪
          (bushOf S q₀.1).filter (fun f => dist f (-(tb a (cls q₁))).2 ≤ 3 * δ) := by
      intro f hf
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨hqL, hqj⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqS, hq1, -⟩ := Finset.mem_filter.mp hqL
      have hb : q.2 ∈ bushOf S q₀.1 := by
        rw [mem_bushOf, ← hq1]; exact hqS
      have hg := (hgeo3 q hqS).2
      rw [hqj] at hg
      rcases hg with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h1.le⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h1.le⟩)
    have h3 : r ≤ 3 * δ := by linarith
    have hk1 := hC.failS.D_kt q₀.1 hp₀ _ hj1 (3 * δ) h3
    have hk2 := hC.failS.D_kt q₀.1 hp₀ _ hjn (3 * δ) h3
    calc ((Lx.filter (fun q => tb a (cls q) = tb a (cls q₁))).card : ℝ)
        = (((Lx.filter (fun q => tb a (cls q) = tb a (cls q₁))).image Prod.snd).card : ℝ) := by
          rw [Finset.card_image_of_injOn hinj]
      _ ≤ (((bushOf S q₀.1).filter (fun f => dist f (tb a (cls q₁)).2 ≤ 3 * δ) ∪
          (bushOf S q₀.1).filter (fun f => dist f (-(tb a (cls q₁))).2 ≤ 3 * δ)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card himg
      _ ≤ (((bushOf S q₀.1).filter (fun f => dist f (tb a (cls q₁)).2 ≤ 3 * δ)).card : ℝ) +
          (((bushOf S q₀.1).filter (fun f => dist f (-(tb a (cls q₁))).2 ≤ 3 * δ)).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ 2 * (r ^ (-ε) * (3 * δ / r) ^ s) := by
          refine (add_le_add hk1 hk2).trans (le_of_eq (by ring))
  have hsum := cls_card_le_sum (s := Lx) (t := Lx.image (fun q => tb a (cls q)))
    (g := fun q => tb a (cls q)) (fun q hq => Finset.mem_image_of_mem _ hq)
    (fun _ => 2 * (r ^ (-ε) * (3 * δ / r) ^ s)) hfib
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
  have hc0 : 0 ≤ 2 * (r ^ (-ε) * (3 * δ / r) ^ s) := by positivity
  calc Marc / (K ^ 2 * arcTubeConst) ≤ (Lx.card : ℝ) := hL
    _ ≤ ((Lx.image (fun q => tb a (cls q))).card : ℝ) * (2 * (r ^ (-ε) * (3 * δ / r) ^ s)) :=
        hsum
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard hc0

end
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.plain_tubes_le_composed, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowJCount.lean:20-80, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped Classical

/-- **Plain tubes against composed tubes** (packing; adapted from x0688's `composed_tubes_le`
in `High/TubeDictionary.lean`). -/
theorem plain_tubes_le_composed {δ ρ : ℝ} (hδ : 0 < δ) (hδρ : 2 * δ ≤ ρ) (hρ2 : 67 * ρ ≤ 1 / 2)
    {S J₀ J₁ : Finset (E2 × E2)} {cls tbA tbH : E2 × E2 → E2 × E2}
    (hcls : ∀ q ∈ S, cls q ∈ J₀) (hJ₀4 : ∀ ℓ ∈ J₀, ‖ℓ.1‖ ≤ 4)
    (htbA : ∀ ℓ ∈ J₀, tbA ℓ ∈ J₀)
    (htbAgeo : ∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tbA ℓ).1) (tbA ℓ).2| < 9 * δ ∧
      (dist ℓ.2 (tbA ℓ).2 < δ ∨ dist ℓ.2 (-(tbA ℓ).2) < δ))
    (htbH : ∀ ℓ ∈ J₀, tbH ℓ ∈ J₁)
    (htbHgeo : ∀ ℓ ∈ J₀, |inner ℝ (ℓ.1 - (tbH ℓ).1) (tbH ℓ).2| < 9 * ρ ∧
      (dist ℓ.2 (tbH ℓ).2 < ρ ∨ dist ℓ.2 (-(tbH ℓ).2) < ρ))
    (hJ₁ : ∀ j ∈ J₁, ‖j.1‖ ≤ 4 ∧ ‖j.2‖ = 1)
    (hJ₁sep : ∀ x ∈ J₁, ∀ y ∈ J₁, x ≠ y → StripSep ρ x y) :
    ((S.image (fun q => tbH (cls q))).card : ℝ) ≤
      nearTubeConst * (S.image (fun q => tbH (tbA (cls q)))).card := by
  classical
  have hρ : 0 < ρ := by linarith
  set Near : E2 × E2 → Finset (E2 × E2) := fun k =>
    J₁.filter (fun j => ¬ StripSep (67 * ρ) j k ∨ ¬ StripSep (67 * ρ) k j)
    with hNear
  have hsub : S.image (fun q => tbH (cls q)) ⊆
      (S.image (fun q => tbH (tbA (cls q)))).biUnion Near := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    have hℓ := hcls q hq
    have hℓa := htbA _ hℓ
    have hclose : |inner ℝ ((tbA (cls q)).1 - (cls q).1) (cls q).2| < 9 * (δ + δ) ∧
        (dist (tbA (cls q)).2 (cls q).2 < δ + δ ∨ dist (tbA (cls q)).2 (-(cls q).2) < δ + δ) := by
      obtain ⟨g1, g2⟩ := htbAgeo _ hℓ
      have hn' := normal_close_symm g2
      have hv : ‖(tbA (cls q)).1 - (cls q).1‖ ≤ 8 := by
        calc ‖(tbA (cls q)).1 - (cls q).1‖ ≤ ‖(tbA (cls q)).1‖ + ‖(cls q).1‖ := norm_sub_le _ _
          _ ≤ 8 := by linarith [hJ₀4 _ hℓa, hJ₀4 _ hℓ]
      have hA : |inner ℝ ((tbA (cls q)).1 - (cls q).1) (tbA (cls q)).2| < 9 * δ := by
        rw [show (tbA (cls q)).1 - (cls q).1 = -((cls q).1 - (tbA (cls q)).1) by abel,
          inner_neg_left, abs_neg]
        exact g1
      have hb := inner_le_of_close hv hA (normal_close_symm hn')
      refine ⟨by linarith, ?_⟩
      rcases hn' with h | h
      · left; linarith
      · right; linarith
    have hnot := tubes_close_of_lines_close (hJ₀4 _ hℓa) (hJ₀4 _ hℓ) (hJ₁ _ (htbH _ hℓa)).1
      (hJ₁ _ (htbH _ hℓ)).1 hclose (htbHgeo _ hℓa) (htbHgeo _ hℓ)
    refine Finset.mem_biUnion.mpr ⟨tbH (tbA (cls q)), Finset.mem_image_of_mem _ hq, ?_⟩
    refine Finset.mem_filter.mpr ⟨htbH _ hℓ, Or.inr ?_⟩
    intro hs
    exact hnot (stripSep_mono (by linarith) hs)
  have hNearle : ∀ k ∈ S.image (fun q => tbH (tbA (cls q))), ((Near k).card : ℝ) ≤
      nearTubeConst := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
    exact near_tubes_le (W := 67 * ρ) hρ hρ2 le_rfl hJ₁ hJ₁sep (htbH _ (htbA _ (hcls q hq)))
  calc ((S.image (fun q => tbH (cls q))).card : ℝ)
      ≤ ((S.image (fun q => tbH (tbA (cls q)))).biUnion Near).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ k ∈ S.image (fun q => tbH (tbA (cls q))), ((Near k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ S.image (fun q => tbH (tbA (cls q))), nearTubeConst := Finset.sum_le_sum hNearle
    _ = nearTubeConst * (S.image (fun q => tbH (tbA (cls q)))).card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_lines_card_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowJCount.lean:82-153, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped Classical

/-- **The `δ`-lines of a window tube**: `#J(T) ≤ K² #(δ-lines) / #(composed tubes)`. -/
theorem window_lines_card_le {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2}
    {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    {T : E2 × E2} (hT : T ∈ S.image (fun q => tb h (tb a (cls q)))) :
    ((windowLines S cls tb a h T).card : ℝ) *
        (S.image (fun q => tb h (tb a (cls q)))).card ≤
      (r ^ (-ε)) ^ 2 * (S.image (fun q => tb a (cls q))).card := by
  classical
  set K := r ^ (-ε) with hK
  have hr0 : 0 < r := hC.fail.r_pos
  have hK0 : 0 < K := Real.rpow_pos_of_pos hr0 _
  obtain ⟨qT, hqT, hqTT⟩ := Finset.mem_image.mp hT
  set FT := S.filter (fun q => tb h (tb a (cls q)) = T) with hFT
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr ⟨qT, hqT⟩
  -- the composed tube holds at most `K |S| / #composed` labels
  have hup := fiber_le_of_balanced (hC.bal_tube2 h hh a ha) hqT
  rw [hqTT] at hup
  -- each `δ`-line holds at least `|S| / (K #δ-lines)` labels
  have hlow : ∀ j ∈ windowLines S cls tb a h T,
      (S.card : ℝ) ≤ K * (S.image (fun q => tb a (cls q))).card *
        (S.filter (fun q => tb a (cls q) = j)).card := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact fiber_ge_of_balanced (hC.bal_tube a ha) (mem_windowLabels.mp hq).1
  -- the `δ`-lines of `T` hold disjoint sets of labels of `T`
  have hdisj : ((windowLines S cls tb a h T : Finset (E2 × E2)) : Set (E2 × E2)).PairwiseDisjoint
      (fun j => S.filter (fun q => tb a (cls q) = j)) := by
    intro j _ j' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq hq'
    exact hne ((Finset.mem_filter.mp hq).2.symm.trans (Finset.mem_filter.mp hq').2)
  have hsub : (windowLines S cls tb a h T).biUnion (fun j => S.filter (fun q => tb a (cls q) = j))
      ⊆ FT := by
    intro q hq
    obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqS, hqj'⟩ := Finset.mem_filter.mp hqj
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hj
    refine Finset.mem_filter.mpr ⟨hqS, ?_⟩
    rw [hqj']; exact (mem_windowLabels.mp hq').2
  have hsum := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
  rw [Finset.card_biUnion hdisj] at hsum
  push_cast at hsum
  set NA := ((S.image (fun q => tb a (cls q))).card : ℝ) with hNA
  set NC := ((S.image (fun q => tb h (tb a (cls q)))).card : ℝ) with hNC
  have hNA0 : 0 < NA := by
    rw [hNA]; exact_mod_cast Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hqT⟩
  have hlow' : ∀ j ∈ windowLines S cls tb a h T,
      (S.card : ℝ) / (K * NA) ≤ ((S.filter (fun q => tb a (cls q) = j)).card : ℝ) := by
    intro j hj
    rw [div_le_iff₀ (by positivity)]
    have := hlow j hj
    linarith
  have hsumlow : ((windowLines S cls tb a h T).card : ℝ) * ((S.card : ℝ) / (K * NA)) ≤
      ∑ j ∈ windowLines S cls tb a h T, ((S.filter (fun q => tb a (cls q) = j)).card : ℝ) := by
    have := Finset.sum_le_sum hlow'
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  -- combine
  have h1 : ((windowLines S cls tb a h T).card : ℝ) * ((S.card : ℝ) / (K * NA)) * NC ≤ K * S.card :=
    calc ((windowLines S cls tb a h T).card : ℝ) * ((S.card : ℝ) / (K * NA)) * NC
        ≤ (FT.card : ℝ) * NC := mul_le_mul_of_nonneg_right (hsumlow.trans hsum) (Nat.cast_nonneg _)
      _ ≤ K * S.card := by rw [hFT]; exact hup
  have h2 : ((windowLines S cls tb a h T).card : ℝ) * NC * S.card ≤ K ^ 2 * NA * S.card := by
    have e : ((windowLines S cls tb a h T).card : ℝ) * ((S.card : ℝ) / (K * NA)) * NC =
        ((windowLines S cls tb a h T).card : ℝ) * NC * S.card / (K * NA) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at h1
    nlinarith
  have := le_of_mul_le_mul_right h2 hS0
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_lines_card_le_avg, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowJCount.lean:155-225, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped Classical

/-- **`#J(T)` against the arc averages.** With `K = r^-ε`, `avg_j = arcAvg (palScale r n j) S p₀`:
`#J(T) · (avg_a / (K² C))² · (r^(ε-s) / (2·49·K·avg_h))² ≤ K² · quadConst · #lines ·
nearTubeConst · pinConst`. -/
theorem window_lines_card_le_avg {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2}
    {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : HighConfig r s ε₀ ε κ n P D S J₀ cls J₁ tb) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    (hrδ : 10 * r ≤ palScale r n a) (hδρ : 2 * palScale r n a ≤ palScale r n h)
    (hρ2 : 142 * palScale r n h ≤ 1 / 2)
    {T : E2 × E2} (hT : T ∈ S.image (fun q => tb h (tb a (cls q))))
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {c : ℝ} (hrc : r ≤ c)
    (hcfar : r ^ (-κ) * c ^ (1 - s) ≤ 1 / 2) (KY : ℕ)
    (hKY : ((S.image Prod.fst).card : ℝ) ≤ 2 ^ KY) :
    ((windowLines S cls tb a h T).card : ℝ) *
        ((arcAvg (palScale r n a) S p₀ / ((r ^ (-ε)) ^ 2 * arcTubeConst)) ^ 2 *
          (r ^ (ε - s) / (2 * (49 * (r ^ (-ε) * arcAvg (palScale r n h) S p₀)))) ^ 2) ≤
      (r ^ (-ε)) ^ 2 * (quadConst r s ε (r ^ (-ε)) c * (S.image cls).card) *
        (nearTubeConst * pinConst (palScale r n h)
          (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY) := by
  classical
  have hr0 : 0 < r := hC.fail.r_pos
  set δ := palScale r n a with hδ
  set ρ := palScale r n h with hρ
  have hδ0 : 0 < δ := by linarith
  set NA := ((S.image (fun q => tb a (cls q))).card : ℝ) with hNA
  set NC := ((S.image (fun q => tb h (tb a (cls q)))).card : ℝ) with hNC
  set NP := ((S.image (fun q => tb h (cls q))).card : ℝ) with hNP
  set X := (arcAvg δ S p₀ / ((r ^ (-ε)) ^ 2 * arcTubeConst)) ^ 2 with hX
  set Y := (r ^ (ε - s) / (2 * (49 * (r ^ (-ε) * arcAvg ρ S p₀)))) ^ 2 with hY
  set Q := quadConst r s ε (r ^ (-ε)) c * (S.image cls).card with hQ
  set PC := pinConst ρ (r ^ (-ε) / r / ((S.image Prod.fst).card : ℝ)) KY with hPC
  have h1 := window_lines_card_le hC ha hh hT
  have h2 : NA * X ≤ Q := hC.tubes_upper hs0 hs1 ha hrδ (by linarith) hp₀ hrc hcfar
  have h3 : Y ≤ PC * NP := hC.tubes_lower hh (by linarith) (by linarith) hp₀ KY hKY
  -- plain tubes against composed tubes
  have h4 : NP ≤ nearTubeConst * NC := by
    refine plain_tubes_le_composed hδ0 hδρ (by linarith) (J₀ := J₀) (J₁ := J₁ h)
      (fun q hq => hC.cls_mem q (hC.sub hq))
      (fun ℓ hℓ => (hC.fail.P_norm _ (hC.fail.D_mem ℓ (hC.lines_sub hℓ)).1))
      (fun ℓ hℓ => hC.tubes_sub a (hC.tube_mem a ha ℓ hℓ))
      (fun ℓ hℓ => hC.tube_geo a ha ℓ hℓ)
      (fun ℓ hℓ => hC.tube_mem h hh ℓ hℓ)
      (fun ℓ hℓ => hC.tube_geo h hh ℓ hℓ)
      (fun j hj => ⟨hC.fail.P_norm _ (hC.fail.D_mem j (hC.lines_sub (hC.tubes_sub h hj))).1,
        (hC.fail.D_mem j (hC.lines_sub (hC.tubes_sub h hj))).2⟩)
      (fun x hx y hy hne => hC.tubes_sep h hh x hx y hy hne)
  have hX0 : 0 ≤ X := sq_nonneg _
  have hY0 : 0 ≤ Y := sq_nonneg _
  have hK2 : 0 ≤ (r ^ (-ε)) ^ 2 := sq_nonneg _
  have hJ0 : (0 : ℝ) ≤ (windowLines S cls tb a h T).card := Nat.cast_nonneg _
  have hNC0 : 0 ≤ NC := Nat.cast_nonneg _
  have hNP0 : 0 ≤ NP := Nat.cast_nonneg _
  have hPC0 : 0 ≤ PC := pinConst_nonneg' (by linarith) (by linarith) (by positivity)
  have hnTC : 0 ≤ nearTubeConst := nearTubeConst_pos.le
  have hY' : Y ≤ PC * (nearTubeConst * NC) :=
    h3.trans (mul_le_mul_of_nonneg_left h4 hPC0)
  have h1' : ((windowLines S cls tb a h T).card : ℝ) * NC ≤ (r ^ (-ε)) ^ 2 * NA := by
    rw [hNC, hNA]; exact h1
  calc ((windowLines S cls tb a h T).card : ℝ) * (X * Y)
      ≤ ((windowLines S cls tb a h T).card : ℝ) * (X * (PC * (nearTubeConst * NC))) := by
        apply mul_le_mul_of_nonneg_left _ hJ0
        exact mul_le_mul_of_nonneg_left hY' hX0
    _ = (((windowLines S cls tb a h T).card : ℝ) * NC) * X * (nearTubeConst * PC) := by ring
    _ ≤ ((r ^ (-ε)) ^ 2 * NA) * X * (nearTubeConst * PC) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hnTC hPC0)
        exact mul_le_mul_of_nonneg_right h1' hX0
    _ = (r ^ (-ε)) ^ 2 * (NA * X) * (nearTubeConst * PC) := by ring
    _ ≤ (r ^ (-ε)) ^ 2 * Q * (nearTubeConst * PC) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hnTC hPC0)
        exact mul_le_mul_of_nonneg_left h2 hK2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.quad_algebra, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseANumerics.lean:120-147, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High

/-- **Algebra of the quadratic bound.** From `Jc (a/Kc)² (Rm/t)² ≤ Z` with `t = 98 K H` and
`a ≥ u v`: `64 Jc ≤ K₀ M²` for `M = H / (Kc q u)` and `K₀ = 64 Z Kc⁴ (98 K)² q² / (v² Rm²)`. -/
theorem quad_algebra {Jc Z a H Kc K Rm u v q : ℝ} (hZ : 0 ≤ Z) (hKc : 0 < Kc) (hK : 0 < K)
    (hH : 0 < H) (hRm : 0 < Rm) (hu : 0 < u) (hv : 0 < v) (hq : 0 < q)
    (hcount : Jc * ((a / Kc) ^ 2 * (Rm / (2 * (49 * (K * H)))) ^ 2) ≤ Z) (ha : u * v ≤ a) :
    64 * Jc ≤ (64 * Z * Kc ^ 4 * (2 * (49 * K)) ^ 2 * q ^ 2 / (v ^ 2 * Rm ^ 2)) *
      (H / (Kc * (q * u))) ^ 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos hu hv) ha
  set t := 2 * (49 * (K * H)) with ht
  have ht0 : 0 < t := by positivity
  have h1 : Jc * (a ^ 2 * Rm ^ 2) ≤ Z * (Kc ^ 2 * t ^ 2) := by
    have e : (a / Kc) ^ 2 * (Rm / t) ^ 2 = a ^ 2 * Rm ^ 2 / (Kc ^ 2 * t ^ 2) := by
      field_simp
    rw [e, mul_div_assoc', div_le_iff₀ (by positivity)] at hcount
    exact hcount
  have h2 : (u * v) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  have hR : (64 * Z * Kc ^ 4 * (2 * (49 * K)) ^ 2 * q ^ 2 / (v ^ 2 * Rm ^ 2)) *
      (H / (Kc * (q * u))) ^ 2 = 64 * (Z * (Kc ^ 2 * t ^ 2)) / ((u * v) ^ 2 * Rm ^ 2) := by
    rw [ht]; field_simp
  rw [hR, le_div_iff₀ (by positivity)]
  rcases le_or_gt Jc 0 with hJ | hJ
  · have : 64 * Jc * ((u * v) ^ 2 * Rm ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have : 0 ≤ 64 * (Z * (Kc ^ 2 * t ^ 2)) := by positivity
    linarith
  · have h3 : Jc * ((u * v) ^ 2 * Rm ^ 2) ≤ Jc * (a ^ 2 * Rm ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) hJ.le
    nlinarith
end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High


end WZAdaptation
