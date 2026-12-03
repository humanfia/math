-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushWindowSpread.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushLineUniform

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high

/-! Spatial spread of actual window columns at exponent theta-s. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.deltaLine_frostman, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowTwoEnded.lean:31-87, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section
open scoped Classical

/-- **The labels of a `δ`-line are `(θ - s)`-Frostman along it.** -/
theorem deltaLine_frostman {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2}
    {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) (a : ℕ) (j : E2 × E2)
    (q₀ : E2 × E2) {R : ℝ} (hR : r ≤ R) :
    (((S.filter (fun q => tb a (cls q) = j)).filter (fun q => dist q.1 q₀.1 ≤ R)).card : ℝ) ≤
      r ^ (-κ) * (3 * R) ^ (θ - s) * (S.filter (fun q => tb a (cls q) = j)).card := by
  classical
  set Lj := S.filter (fun q => tb a (cls q) = j) with hLj
  have hr0 : 0 < r := hC.fail.r_pos
  have hR0 : 0 < R := lt_of_lt_of_le hr0 hR
  set W := r ^ (-κ) * (3 * R) ^ (θ - s) with hW
  have hW0 : 0 ≤ W := by positivity
  -- fibrewise over the fine classes
  have hcls_full : ∀ ℓ ∈ Lj.image cls, S.filter (fun q => cls q = ℓ) = Lj.filter (fun q => cls q = ℓ) := by
    intro ℓ hℓ
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hℓ
    ext q
    simp only [hLj, Finset.mem_filter]
    constructor
    · rintro ⟨hqS, hqc⟩
      exact ⟨⟨hqS, by rw [hqc]; exact (Finset.mem_filter.mp hq₁).2⟩, hqc⟩
    · rintro ⟨⟨hqS, -⟩, hqc⟩
      exact ⟨hqS, hqc⟩
  have hsum : ((Lj.filter (fun q => dist q.1 q₀.1 ≤ R)).card : ℝ) ≤
      ∑ ℓ ∈ Lj.image cls, W * ((Lj.filter (fun q => cls q = ℓ)).card : ℝ) := by
    apply cls_card_le_sum' (g := cls) (fun q hq => Finset.mem_image_of_mem cls (Finset.mem_filter.mp hq).1)
    intro ℓ hℓ
    rcases ((Lj.filter (fun q => dist q.1 q₀.1 ≤ R)).filter (fun q => cls q = ℓ)).eq_empty_or_nonempty
      with h0 | ⟨q₁, hq₁⟩
    · rw [h0, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨hq₁a, hq₁c⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₁L, hq₁d⟩ := Finset.mem_filter.mp hq₁a
    have hq₁S : q₁ ∈ S := (Finset.mem_filter.mp hq₁L).1
    have hsub : (Lj.filter (fun q => dist q.1 q₀.1 ≤ R)).filter (fun q => cls q = ℓ) ⊆
        (S.filter (fun q' => cls q' = cls q₁)).filter (fun q' => dist q'.1 q₁.1 < 3 * R) := by
      intro q hq
      obtain ⟨hqa, hqc⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hqd⟩ := Finset.mem_filter.mp hqa
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqL).1,
        hqc.trans hq₁c.symm⟩, ?_⟩
      calc dist q.1 q₁.1 ≤ dist q.1 q₀.1 + dist q₀.1 q₁.1 := dist_triangle _ _ _
        _ ≤ R + R := by rw [dist_comm q₀.1]; linarith
        _ < 3 * R := by linarith
    have h1 := hC.line_frostman q₁ hq₁S (3 * R) (by linarith)
    rw [hq₁c, hcls_full ℓ hℓ] at h1
    have h2 := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
    rw [hq₁c, hcls_full ℓ hℓ] at h2
    exact h2.trans h1
  rw [← Finset.mul_sum] at hsum
  have hfib : ∑ ℓ ∈ Lj.image cls, ((Lj.filter (fun q => cls q = ℓ)).card : ℝ) = Lj.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cls) (s := Lj) (t := Lj.image cls)
      (fun q hq => Finset.mem_image_of_mem cls hq)]
    push_cast; rfl
  rw [hfib] at hsum
  exact hsum

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_two_ended, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowTwoEnded.lean:176-427, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
section
open scoped Classical

/-- **The `δ`-lines of a window tube are two-ended in column form** (the hypothesis `htwo` of
`caseA_window_two_ends_false`). -/
theorem window_two_ended {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2}
    {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsθ : s ≤ θ) (hθ : θ ≤ 1)
    (hrδ : r ≤ palScale r n a) (hρ12 : palScale r n h ≤ 1 / 2)
    (hδρ : 2 * palScale r n a ≤ palScale r n h) (hρδ : palScale r n h ^ 2 ≤ palScale r n a)
    (T : E2 × E2) (hT2 : ‖T.2‖ = 1) :
    ∀ j ∈ windowLines S cls tb a h T, ∀ z ρ' : ℝ,
      Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData.tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2) ≤ ρ' →
      ((((windowPins S cls tb a h T).image
          (tubeCol (tubeAxis T) (palScale r n h / 2))).filter
        (fun y => (∃ x ∈ windowPins S cls tb a h T, windowPin S cls tb a h T j x ∧
          tubeCol (tubeAxis T) (palScale r n h / 2) x = y) ∧
          |y - z| ≤ ρ')).card : ℝ) ≤
      twoEndedConst r κ ε * ρ' ^ (θ - s) *
        ((((windowPins S cls tb a h T).image
          (tubeCol (tubeAxis T) (palScale r n h / 2))).filter
        (fun y => ∃ x ∈ windowPins S cls tb a h T, windowPin S cls tb a h T j x ∧
          tubeCol (tubeAxis T) (palScale r n h / 2) x = y)).card :
          ℝ) := by
  intro j hj z ρ' hρ'
  set δ := palScale r n a with hδ
  set ρ := palScale r n h with hρ
  set v := tubeAxis T with hv
  set w := ρ / 2 with hw
  set col := tubeCol v w with hcol
  set U := windowPins S cls tb a h T with hU
  set Lj := S.filter (fun q => tb a (cls q) = j) with hLj
  have hr0 : 0 < r := hC.fail.r_pos
  have hδ0 : 0 < δ := lt_of_lt_of_le hr0 hrδ
  have hρ0 : 0 < ρ := by
    rw [hρ]; unfold palScale; exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr0 _) _
  have hw0 : 0 < w := by positivity
  set c := ρ with hc
  have hc0 : 0 < c := hρ0
  have hwc : w = 1 / 2 * c := by rw [hw]; ring
  have hδc : δ ≤ c / 2 := by linarith
  have hcρ' : c ≤ ρ' := by
    rw [tubeTol_half hρ0] at hρ'
    have h1 : c ≤ (108 * δ + 8 * ρ ^ 2) / (64 * ρ) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  -- facts about the window
  obtain ⟨hgeoJ, -, hpinW, -⟩ := window_geometry hC ha hh hrδ T
  have hjT : tb h j = T := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    exact (mem_windowLabels.mp hq).2
  obtain ⟨-, -, -, hang⟩ := hgeoJ j hj
  -- labels of `j` are labels of the window
  have hLjW : ∀ q ∈ Lj, q ∈ windowLabels S cls tb a h T := by
    intro q hq
    obtain ⟨hqS, hqj⟩ := Finset.mem_filter.mp hq
    exact mem_windowLabels.mpr ⟨hqS, by rw [hqj, hjT]⟩
  have hLjpin : ∀ q ∈ Lj, |inner ℝ (q.1 - j.1) j.2| ≤ 27 * δ := by
    intro q hq
    have hqW := hLjW q hq
    exact hpinW j hj q.1 (Finset.mem_image_of_mem _ hqW)
      ⟨q, hqW, rfl, (Finset.mem_filter.mp hq).2⟩
  -- the columns of `j` among the window pins are the columns of its labels
  have hcols : ((U.image col).filter (fun y => ∃ x ∈ U, windowPin S cls tb a h T j x ∧
      col x = y)) = Lj.image (fun q => col q.1) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, x, -, ⟨q, hqW, rfl, hqj⟩, rfl⟩
      exact ⟨q, Finset.mem_filter.mpr ⟨(mem_windowLabels.mp hqW).1, hqj⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hqW := hLjW q hq
      exact ⟨⟨q.1, Finset.mem_image_of_mem _ hqW, rfl⟩, q.1, Finset.mem_image_of_mem _ hqW,
        ⟨q, hqW, rfl, (Finset.mem_filter.mp hq).2⟩, rfl⟩
  have hcolsz : ((U.image col).filter (fun y => (∃ x ∈ U, windowPin S cls tb a h T j x ∧
      col x = y) ∧ |y - z| ≤ ρ')) = (Lj.image (fun q => col q.1)).filter (fun y => |y - z| ≤ ρ') := by
    rw [← hcols]
    ext y
    simp only [Finset.mem_filter]
    tauto
  rw [hcols, hcolsz]
  set K := r ^ (-ε) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos hr0 _
  -- a label of `j`
  obtain ⟨q₀, hq₀W, hq₀j⟩ : ∃ q₀ ∈ windowLabels S cls tb a h T, tb a (cls q₀) = j := by
    obtain ⟨q, hq, hqj⟩ := Finset.mem_image.mp hj
    exact ⟨q, hq, hqj⟩
  have hq₀L : q₀ ∈ Lj := Finset.mem_filter.mpr ⟨(mem_windowLabels.mp hq₀W).1, hq₀j⟩
  -- fibres of the (cell, line) map on `Lj`
  have hbal := hC.bal_cell_tube h hh a ha
  have hfib : ∀ q ∈ Lj, Lj.filter (fun q' => cellOf c q'.1 = cellOf c q.1) =
      Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement.leafFiber S
        (fun q => (cellOf (palScale r n h) q.1, tb a (cls q))) q := by
    intro q hq
    have hqj := (Finset.mem_filter.mp hq).2
    ext q'
    simp only [Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement.leafFiber, hLj, Finset.mem_filter,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hq'S, hq'j⟩, hcell⟩; exact ⟨hq'S, hcell, hq'j.trans hqj.symm⟩
    · rintro ⟨hq'S, hcell, hq'j⟩; exact ⟨⟨hq'S, hq'j.trans hqj⟩, hcell⟩
  set Nst := ((Lj.filter (fun q' => cellOf c q'.1 = cellOf c q₀.1)).card : ℝ) with hNst
  have hNst0 : 0 < Nst := by
    have hmem : q₀ ∈ Lj.filter (fun q' => cellOf c q'.1 = cellOf c q₀.1) :=
      Finset.mem_filter.mpr ⟨hq₀L, rfl⟩
    rw [hNst]; exact_mod_cast Finset.card_pos.mpr ⟨q₀, hmem⟩
  have hlo : ∀ q ∈ Lj, Nst / K ≤ ((Lj.filter (fun q' => cellOf c q'.1 = cellOf c q.1)).card : ℝ) := by
    intro q hq
    have h1 := hbal q₀ (Finset.mem_filter.mp hq₀L).1 q (Finset.mem_filter.mp hq).1
    rw [← hfib q₀ hq₀L, ← hfib q hq] at h1
    rw [div_le_iff₀ hK0]; linarith [h1]
  have hhi : ∀ q ∈ Lj, ((Lj.filter (fun q' => cellOf c q'.1 = cellOf c q.1)).card : ℝ) ≤ K * Nst := by
    intro q hq
    have h1 := hbal q (Finset.mem_filter.mp hq).1 q₀ (Finset.mem_filter.mp hq₀L).1
    rw [← hfib q₀ hq₀L, ← hfib q hq] at h1
    exact h1
  -- pins of `j` with close columns are close
  have hcl : ∀ q ∈ Lj, ∀ q' ∈ Lj, ∀ D : ℝ, |col q.1 - col q'.1| ≤ D →
      dist q.1 q'.1 ≤ 2 * D + (4 * w + 108 * δ) := by
    intro q hq q' hq' D hD
    exact window_pins_close hT2 hρ12 hw0 hang (hLjpin q hq) (hLjpin q' hq') hD
  -- a grid cell meets few columns
  have hcells_col : ∀ q ∈ Lj, (((Lj.filter (fun q' => cellOf c q'.1 = cellOf c q.1)).image
      (fun q' => col q'.1)).card : ℝ) ≤ 2 * (2 * c + w) / w + 1 := by
    intro q _
    have himg : (Lj.filter (fun q' => cellOf c q'.1 = cellOf c q.1)).image (fun q' => col q'.1) =
        ((Lj.filter (fun q' => cellOf c q'.1 = cellOf c q.1)).image
          (fun q' => inner ℝ q'.1 v)).image (roundZero w) := by
      rw [Finset.image_image]; rfl
    rw [himg]
    apply roundZero_image_card_le hw0 (by positivity) (t₀ := inner ℝ q.1 v)
    intro t ht
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp ht
    have hd := dist_le_of_cellOf_eq hc0 (Finset.mem_filter.mp hq').2
    have hv1 : ‖v‖ = 1 := tubeAxis_norm hT2
    have h1 : |inner ℝ (q'.1 - q.1) v| ≤ ‖q'.1 - q.1‖ := by
      have := abs_real_inner_le_norm (q'.1 - q.1) v
      rwa [hv1, mul_one] at this
    rw [← inner_sub_left]
    rw [← dist_eq_norm] at h1
    linarith
  -- a column meets few grid cells
  have hcol_cells : ∀ q ∈ Lj, (((Lj.filter (fun q' => col q'.1 = col q.1)).image
      (fun q' => cellOf c q'.1)).card : ℝ) ≤ (2 * ((4 * w + 108 * δ) + c) / c + 1) ^ 2 := by
    intro q hq
    have himg : (Lj.filter (fun q' => col q'.1 = col q.1)).image (fun q' => cellOf c q'.1) =
        ((Lj.filter (fun q' => col q'.1 = col q.1)).image Prod.fst).image (cellOf c) := by
      rw [Finset.image_image]; rfl
    rw [himg]
    apply cellOf_image_card_le hc0 (by positivity) q.1
    intro x hx
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hq'L, hq'c⟩ := Finset.mem_filter.mp hq'
    have h := hcl q' hq'L q hq 0 (by rw [hq'c, sub_self, abs_zero])
    linarith
  -- labels in one cell have close columns
  have hext : ∀ q ∈ Lj, ∀ q' ∈ Lj, cellOf c q.1 = cellOf c q'.1 →
      |col q.1 - col q'.1| ≤ 2 * c + 2 * w := by
    intro q _ q' _ hcell
    have hd := dist_le_of_cellOf_eq hc0 hcell
    have hv1 : ‖v‖ = 1 := tubeAxis_norm hT2
    have h1 := tubeCol_close v hw0 q.1
    have h2 := tubeCol_close v hw0 q'.1
    simp only [pointChart] at h1 h2
    have h3 : |inner ℝ q.1 v - inner ℝ q'.1 v| ≤ 2 * c := by
      rw [← inner_sub_left]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hv1, mul_one, ← dist_eq_norm]; exact hd
    calc |col q.1 - col q'.1|
        = |(tubeCol v w q.1 - inner ℝ q.1 v) + (inner ℝ q.1 v - inner ℝ q'.1 v) +
            (inner ℝ q'.1 v - tubeCol v w q'.1)| := by rw [hcol]; ring_nf
      _ ≤ |tubeCol v w q.1 - inner ℝ q.1 v| + |inner ℝ q.1 v - inner ℝ q'.1 v| +
            |inner ℝ q'.1 v - tubeCol v w q'.1| := abs_add_three _ _ _
      _ ≤ w + 2 * c + w := by rw [abs_sub_comm (inner ℝ q'.1 v)]; linarith
      _ = 2 * c + 2 * w := by ring
  -- the line Frostman bound
  have hFr : ∀ q₁ ∈ Lj, ∀ R : ℝ, r ≤ R →
      ((Lj.filter (fun q => dist q.1 q₁.1 ≤ R)).card : ℝ) ≤
        (r ^ (-κ) * 3 ^ (θ - s)) * R ^ (θ - s) * Lj.card := by
    intro q₁ _ R hR
    have h := deltaLine_frostman hC a j q₁ hR
    have hR0 : 0 ≤ R := hr0.le.trans hR
    rw [Real.mul_rpow (by norm_num) hR0] at h
    linarith
  have hmain := columns_two_ended Lj col (cellOf c) (z := z) (ρ := ρ') (R₀ := r)
    (α := 2) (α' := 4 * w + 108 * δ) (Nlo := Nst / K) (Nhi := K * Nst)
    (B := r ^ (-κ) * 3 ^ (θ - s)) (β := θ - s)
    (A₁ := 2 * (2 * c + w) / w + 1) (A₂ := (2 * ((4 * w + 108 * δ) + c) / c + 1) ^ 2)
    (E := 2 * c + 2 * w) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hr0.le (by nlinarith) hFr hcl hlo hhi hcells_col hcol_cells hext
  refine hmain.trans ?_
  -- the constants
  have hA₁ : 2 * (2 * c + w) / w + 1 ≤ 11 := by
    have he : 2 * (2 * c + 1 / 2 * c) / (1 / 2 * c) + 1 = 11 := by
      field_simp; ring
    rw [hwc, he]
  have hA₂ : (2 * ((4 * w + 108 * δ) + c) / c + 1) ^ 2 ≤ 13225 := by
    have hb : 2 * ((4 * w + 108 * δ) + c) / c + 1 ≤ 115 := by
      rw [div_add_one hc0.ne', div_le_iff₀ hc0]; rw [hwc]; linarith
    have hb0 : 0 ≤ 2 * ((4 * w + 108 * δ) + c) / c + 1 := by positivity
    nlinarith
  have hB : r ^ (-κ) * 3 ^ (θ - s) ≤ 3 * r ^ (-κ) := by
    have h3 : (3 : ℝ) ^ (θ - s) ≤ 3 := by
      calc (3 : ℝ) ^ (θ - s) ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 3 := Real.rpow_one 3
    have hr' := Real.rpow_nonneg hr0.le (-κ)
    calc r ^ (-κ) * 3 ^ (θ - s) ≤ r ^ (-κ) * 3 := mul_le_mul_of_nonneg_left h3 hr'
      _ = 3 * r ^ (-κ) := by ring
  have hX : (2 * (2 * (ρ' + (2 * c + 2 * w))) + (4 * w + 108 * δ)) ^ (θ - s) ≤ 72 * ρ' ^ (θ - s) := by
    have hρ'0 : 0 ≤ ρ' := hc0.le.trans hcρ'
    have hle : 2 * (2 * (ρ' + (2 * c + 2 * w))) + (4 * w + 108 * δ) ≤ 72 * ρ' := by
      rw [hwc]; linarith
    calc (2 * (2 * (ρ' + (2 * c + 2 * w))) + (4 * w + 108 * δ)) ^ (θ - s)
        ≤ (72 * ρ') ^ (θ - s) := Real.rpow_le_rpow (by positivity) hle (by linarith)
      _ = 72 ^ (θ - s) * ρ' ^ (θ - s) := Real.mul_rpow (by norm_num) hρ'0
      _ ≤ 72 * ρ' ^ (θ - s) := by
          have h72 : (72 : ℝ) ^ (θ - s) ≤ 72 := by
            calc (72 : ℝ) ^ (θ - s) ≤ 72 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 72 := Real.rpow_one 72
          exact mul_le_mul_of_nonneg_right h72 (Real.rpow_nonneg hρ'0 _)
  have hNK : K * Nst / (Nst / K) = K ^ 2 := by field_simp
  rw [hNK]
  have hcard0 : (0 : ℝ) ≤ ((Lj.image (fun q => col q.1)).card : ℝ) := Nat.cast_nonneg _
  have hρβ : 0 ≤ ρ' ^ (θ - s) := Real.rpow_nonneg (hc0.le.trans hcρ') _
  have hrκ : 0 ≤ r ^ (-κ) := Real.rpow_nonneg hr0.le _
  unfold twoEndedConst
  rw [← hK]
  have hρ'0 : 0 ≤ ρ' := hc0.le.trans hcρ'
  have hXnn : 0 ≤ (2 * (2 * (ρ' + (2 * c + 2 * w))) + (4 * w + 108 * δ)) ^ (θ - s) :=
    Real.rpow_nonneg (by linarith) _
  have hBnn : 0 ≤ r ^ (-κ) * 3 ^ (θ - s) := mul_nonneg hrκ (Real.rpow_nonneg (by norm_num) _)
  have hA₂nn : 0 ≤ (2 * ((4 * w + 108 * δ) + c) / c + 1) ^ 2 := sq_nonneg _
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  have hfac1 : 0 ≤ r ^ (-κ) * 3 ^ (θ - s) *
      (2 * (2 * (ρ' + (2 * c + 2 * w))) + (4 * w + 108 * δ)) ^ (θ - s) * K ^ 2 *
        (2 * ((4 * w + 108 * δ) + c) / c + 1) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hBnn hXnn) hK2) hA₂nn
  have hfac2 : 0 ≤ 3 * r ^ (-κ) * (72 * ρ' ^ (θ - s)) * K ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hK2
  calc (2 * (2 * c + w) / w + 1) * (r ^ (-κ) * 3 ^ (θ - s) *
        (2 * (2 * (ρ' + (2 * c + 2 * w))) + (4 * w + 108 * δ)) ^ (θ - s) * K ^ 2 *
          (2 * ((4 * w + 108 * δ) + c) / c + 1) ^ 2) * ((Lj.image (fun q => col q.1)).card : ℝ)
      ≤ 11 * (3 * r ^ (-κ) * (72 * ρ' ^ (θ - s)) * K ^ 2 * 13225) *
          ((Lj.image (fun q => col q.1)).card : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hcard0
        apply mul_le_mul hA₁ _ hfac1 (by norm_num)
        apply mul_le_mul _ hA₂ hA₂nn hfac2
        apply mul_le_mul_of_nonneg_right _ hK2
        exact mul_le_mul hB hX hXnn (by linarith)
    _ = 11 * (3 * r ^ (-κ) * 72 * K ^ 2 * 13225) * ρ' ^ (θ - s) *
          ((Lj.image (fun q => col q.1)).card : ℝ) := by ring

end
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.window_pin_degree, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/CaseAObjects.lean:120-239, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
section
open scoped Classical

/-- **Pin degree at the window.** With the (pin, composed tube) map balanced (ratio `K`) and at
least `Marc / K` normals in every (pin, `ρ`-arc), every pin of the coarse tube `T` lies on many
of its `δ`-lines: `Marc / (K² C) ≤ 2 r^-ε (3 δ / r)^s · #lines through x`. -/
theorem window_pin_degree {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2}
    {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb) {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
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
end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
