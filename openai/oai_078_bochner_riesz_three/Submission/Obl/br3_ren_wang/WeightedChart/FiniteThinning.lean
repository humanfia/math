-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/FiniteThinning.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FiniteGraph
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Thin

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (res far_of_same_res)

/-- A finite palette has a genuine heavy source fibre, including when
some palette labels have empty fibres. -/
theorem exists_heavy_fiber {X B : Type*} [DecidableEq X] [DecidableEq B]
    (H : Finset X) (f : X → B) (C : Finset B) (hC : C.Nonempty)
    (hf : ∀ x ∈ H, f x ∈ C) :
    ∃ b ∈ C, H.card ≤ C.card * (H.filter (fun x => f x = b)).card := by
  obtain ⟨b, hb, hmax⟩ := exists_max_image C
    (fun b => (H.filter (fun x => f x = b)).card) hC
  refine ⟨b, hb, ?_⟩
  calc
    _ = ∑ b ∈ C, (H.filter (fun x => f x = b)).card := card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _b ∈ C, (H.filter (fun x => f x = b)).card := sum_le_sum hmax
    _ = _ := by simp

/-- One point residue class and an independently heavy line class in
EVERY surviving old point fibre. Both separations increase eightfold;
only an absolute fraction of total atoms and of each original row is lost. -/
theorem exists_eight_separated_atoms {X : Type} [DecidableEq X]
    (H : Finset X) (pt ln : X → Plane) {σ : ℝ} (hσ : 0 < σ) (hH : H.Nonempty)
    (hsep : ∀ y ∈ H.image pt, ∀ y' ∈ H.image pt, y ≠ y' → σ ≤ dist y y')
    (hlsep : ∀ y ∈ H.image pt,
      ∀ l ∈ row (H.image (fun x => (pt x, ln x))) y,
      ∀ l' ∈ row (H.image (fun x => (pt x, ln x))) y,
      l ≠ l' → σ ≤ dist l l') :
    ∃ A ⊆ H, A.Nonempty ∧ H.card ≤ 83521 * A.card ∧
      (∀ y ∈ A.image pt,
        (H.filter (fun x => pt x = y)).card ≤ 289 * (A.filter (fun x => pt x = y)).card) ∧
      (∀ y ∈ A.image pt, ∀ y' ∈ A.image pt, y ≠ y' → 8 * σ ≤ dist y y') ∧
      (∀ y ∈ A.image pt,
        ∀ l ∈ row (A.image (fun x => (pt x, ln x))) y,
        ∀ l' ∈ row (A.image (fun x => (pt x, ln x))) y,
        l ≠ l' → 8 * σ ≤ dist l l') := by
  classical
  let C := Ico (0 : ℤ) 17 ×ˢ Ico (0 : ℤ) 17
  have hC : C.Nonempty := by exact ⟨(0, 0), by norm_num [C]⟩
  have hCcard : C.card = 289 := by norm_num [C]
  have hcolor (y : Plane) : res (σ / 2) 17 y ∈ C := by
    dsimp [C, res]
    simp only [mem_product, mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩,
      ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩⟩
  obtain ⟨c, hc, hpoint⟩ := exists_heavy_fiber H (fun x => res (σ / 2) 17 (pt x)) C hC
    (fun x hx => hcolor (pt x))
  rw [hCcard] at hpoint
  have hchoose (y : Plane) : ∃ b : ℤ × ℤ,
      (H.filter (fun x => pt x = y)).card ≤
        289 * ((H.filter (fun x => pt x = y)).filter
          (fun x => res (σ / 2) 17 (ln x) = b)).card := by
    obtain ⟨b, hb, hh⟩ := exists_heavy_fiber (H.filter (fun x => pt x = y))
      (fun x => res (σ / 2) 17 (ln x)) C hC (fun x hx => hcolor (ln x))
    exact ⟨b, by simpa only [hCcard] using hh⟩
  choose color hline using hchoose
  let U := H.filter (fun x => res (σ / 2) 17 (pt x) = c)
  let A := U.filter (fun x => res (σ / 2) 17 (ln x) = color (pt x))
  have hUH : U ⊆ H := filter_subset _ _
  have hAU : A ⊆ U := filter_subset _ _
  have hAH : A ⊆ H := hAU.trans hUH
  have hpointcolor : ∀ y ∈ A.image pt, res (σ / 2) 17 y = c := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (hAU hx)).2
  have hrows (y : Plane) (hy : res (σ / 2) 17 y = c) :
      A.filter (fun x => pt x = y) =
        (H.filter (fun x => pt x = y)).filter
          (fun x => res (σ / 2) 17 (ln x) = color y) := by
    ext x
    simp only [A, U, mem_filter]
    constructor
    · rintro ⟨⟨⟨hxH, hxC⟩, hxL⟩, hxy⟩
      exact ⟨⟨hxH, hxy⟩, by simpa only [hxy] using hxL⟩
    · rintro ⟨⟨hxH, hxy⟩, hxL⟩
      exact ⟨⟨⟨hxH, by simpa only [hxy] using hy⟩, by simpa only [hxy] using hxL⟩, hxy⟩
  have hlocal (y : Plane) : (U.filter (fun x => pt x = y)).card ≤
      289 * (A.filter (fun x => pt x = y)).card := by
    by_cases hy : res (σ / 2) 17 y = c
    · have he : U.filter (fun x => pt x = y) = H.filter (fun x => pt x = y) := by
        ext x
        simp only [U, mem_filter]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, by simpa only [h.2] using hy⟩, h.2⟩
      rw [he, hrows y hy]
      exact hline y
    · have he : U.filter (fun x => pt x = y) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx hxy
        exact hy (by simpa only [hxy] using (mem_filter.mp hx).2)
      rw [he, card_empty]
      exact Nat.zero_le _
  have hmassU : U.card ≤ 289 * A.card := by
    have hsumU := card_eq_sum_card_fiberwise (s := U) (t := H.image pt) (f := pt)
      (fun x hx => mem_image_of_mem pt (hUH hx))
    have hsumA := card_eq_sum_card_fiberwise (s := A) (t := H.image pt) (f := pt)
      (fun x hx => mem_image_of_mem pt (hAH hx))
    rw [hsumU, hsumA, mul_sum]
    exact sum_le_sum (fun y hy => hlocal y)
  have hmass : H.card ≤ 83521 * A.card := by
    calc
      H.card ≤ 289 * U.card := hpoint
      _ ≤ 289 * (289 * A.card) := Nat.mul_le_mul_left 289 hmassU
      _ = 83521 * A.card := by ring
  have hA : A.Nonempty := card_pos.mp (by
    by_contra h
    have he : A.card = 0 := by omega
    rw [he, Nat.mul_zero] at hmass
    exact (Nat.not_le_of_gt hH.card_pos) hmass)
  have hpointsub : A.image pt ⊆ H.image pt := image_subset_image hAH
  refine ⟨A, hAH, hA, hmass, ?_, ?_, ?_⟩
  · intro y hy
    rw [hrows y (hpointcolor y hy)]
    exact hline y
  · intro y hy y' hy' hne
    exact far_of_same_res hσ (M := 17) (K := 8) (by norm_num; linarith)
      (hsep y (hpointsub hy) y' (hpointsub hy') hne)
      ((hpointcolor y hy).trans (hpointcolor y' hy').symm)
  · intro y hy l hl l' hl' hne
    have hlH : (y, l) ∈ H.image (fun x => (pt x, ln x)) :=
      image_subset_image hAH ((mem_row _ _ _).mp hl)
    have hl'H : (y, l') ∈ H.image (fun x => (pt x, ln x)) :=
      image_subset_image hAH ((mem_row _ _ _).mp hl')
    have hlncolor (L : Plane) (hL : L ∈ row (A.image (fun x => (pt x, ln x))) y) :
        res (σ / 2) 17 L = color y := by
      obtain ⟨x, hx, he⟩ := mem_image.mp ((mem_row _ _ _).mp hL)
      have hxpt : pt x = y := congrArg Prod.fst he
      have hxln : ln x = L := congrArg Prod.snd he
      simpa only [hxpt, hxln] using (mem_filter.mp hx).2
    exact far_of_same_res hσ (M := 17) (K := 8) (by norm_num; linarith)
      (hlsep y (hpointsub hy) l ((mem_row _ _ _).mpr hlH) l' ((mem_row _ _ _).mpr hl'H) hne)
      ((hlncolor l hl).trans (hlncolor l' hl').symm)

end Submission.Obl.br3_ren_wang.WeightedChart
