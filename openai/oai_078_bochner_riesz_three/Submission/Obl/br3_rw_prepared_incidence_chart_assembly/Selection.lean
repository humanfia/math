import Submission.Obl.br3_rw_prepared_incidence_chart_assembly.Geometry
import Submission.Obl.br3_rw_prepared_incidence_chart_assembly.Finite

namespace Submission.Obl.br3_rw_prepared_incidence_chart_assembly

open Finset
attribute [local instance] Classical.propDecidable

/-- The line populations after all restrictions, before taking the graph union. -/
structure Retained (a d ε θ r : ℝ) (P : Finset Plane) (m : ℕ)
    (T V W : Plane → Finset Plane) where
  σ : ℝ
  sign : σ = 1 ∨ σ = -1
  Q : Finset Plane
  point : Points d ε r σ P Q
  J : Finset Plane
  lines : J ⊆ P.biUnion T
  S : Plane → Finset Plane
  strip : Plane → ℤ
  subset : ∀ l ∈ J, S l ⊆ Q
  pencil : ∀ l ∈ J, ∀ x ∈ S l, l ∈ V x ∧ l ∈ W x
  slope_sign : ∀ l ∈ J, σ * l 0 = |l 0|
  rich : ∀ l ∈ J, ((pins P W l).card : ℝ) ≤ 900 * (S l).card
  in_strip : ∀ l ∈ J, ∀ x ∈ S l,
    ⌊(vertex σ x 1 - slope (r * r) (tag (r * r) l) * vertex σ x 0) / r⌋ = strip l
  total : (P.card : ℝ) * m / 100 ≤ ∑ l ∈ J, ((S l).card : ℝ)
  good : ∀ l ∈ J,
    9 * (((P.biUnion T).filter (fun l' => tag (r * r) l' = tag (r * r) l)).card : ℝ) ≤
      (r * r) ^ (-a - θ)

lemma exists_retained {s d a b ε θ η ξ r : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (P : Finset Plane) (m : ℕ) (T V W : Plane → Finset Plane)
    (hC : Source (r * r) η s d P m T)
    (hcount : ((P.biUnion T).card : ℝ) < (r * r) ^ (-(a + ξ)) * m)
    (hP : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ Q, Points d ε r σ P Q)
    (hV : ∀ x ∈ P, Angles s ε r (T x) (V x))
    (hW : Lines b ε r P m T W)
    (hsmall : 900000 * (r * r) ^ (θ - ξ) ≤ 1) :
    Nonempty (Retained a d ε θ r P m T V W) := by
  classical
  rcases hC with ⟨hPne, hbox, hsep, hupper, hm, hT⟩
  have hPm : 0 < (P.card : ℝ) * m := mul_pos (Nat.cast_pos.mpr hPne.card_pos)
    (Nat.cast_pos.mpr hm)
  have hδ : 0 < r * r := mul_pos hr hr
  let L := P.biUnion T
  let H := pins P (fun x => W x ∩ V x)
  have hH (l : Plane) : H l ⊆ P := filter_subset _ _
  have hHmem (x l : Plane) : x ∈ H l ↔ x ∈ P ∧ l ∈ W x ∧ l ∈ V x := by
    simp only [H, pins, mem_filter, mem_inter]
  have hI (x : Plane) (hx : x ∈ P) : W x ∩ V x ⊆ T x :=
    inter_subset_left.trans (hW.1 x hx)
  have hsumH : (49 / 100 : ℝ) * P.card * m ≤ ∑ l ∈ L, ((H l).card : ℝ) := by
    rw [sum_pins P L (fun x => W x ∩ V x)
      (fun x hx => (hI x hx).trans (subset_biUnion_of_mem T hx))]
    have hrow (x : Plane) (hx : x ∈ P) :
        ((W x).card : ℝ) ≤ ((W x ∩ V x).card : ℝ) + (m : ℝ) / 100 := by
      have hu : W x ∪ V x ⊆ T x := union_subset (hW.1 x hx) (hV x hx).1
      have hc : ((W x ∪ V x).card : ℝ) ≤ m := by
        exact_mod_cast (card_le_card hu).trans_eq (hT x hx).1
      have he : ((W x ∩ V x).card : ℝ) + (W x ∪ V x).card =
          (W x).card + ((V x).card : ℝ) := by exact_mod_cast card_inter_add_card_union (W x) (V x)
      have hv := (hV x hx).2.1
      rw [(hT x hx).1] at hv
      linarith
    have hh := sum_le_sum hrow
    rw [sum_add_distrib] at hh
    simp only [sum_const, nsmul_eq_mul] at hh
    have hw := hW.2.1
    linarith
  obtain ⟨σ, hσ, A, hAL, hsignmass, hsign⟩ := choose_sign L (fun l => ((H l).card : ℝ))
  obtain ⟨Q, hQ⟩ := hP σ hσ
  let Hq := fun l => H l ∩ Q
  have hHq (l : Plane) : Hq l ⊆ P := inter_subset_left.trans (hH l)
  have hHqQ (l : Plane) : Hq l ⊆ Q := inter_subset_right
  have hrow (A' : Finset Plane) (x : Plane) (hx : x ∈ P) :
      ((A'.filter (fun l => x ∈ H l)).card : ℝ) ≤ m := by
    have hs : A'.filter (fun l => x ∈ H l) ⊆ T x := by
      intro l hl
      exact hW.1 x hx (hHmem x l |>.mp (mem_filter.mp hl).2).2.1
    exact_mod_cast (card_le_card hs).trans_eq (hT x hx).1
  have hqmass : (23 / 100 : ℝ) * P.card * m ≤ ∑ l ∈ A, ((Hq l).card : ℝ) := by
    have hloss := restrict_pins_loss P Q A H (m : ℝ) (fun l hl => hH l) (hrow A)
    have hdiff : ((P \ Q).card : ℝ) + Q.card = P.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hQ.1
    have hdel : ((P \ Q).card : ℝ) * m ≤ (P.card : ℝ) * m / 100 := by
      have h := hQ.2.1
      have hh : ((P \ Q).card : ℝ) ≤ P.card / 100 := by linarith
      have hc := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) m)
      linarith
    change _ ≤ ∑ l ∈ A, ((H l ∩ Q).card : ℝ)
    nlinarith
  let B := L.image (tag (r * r))
  let C := (r * r) ^ (-a - θ)
  have hCpos : 0 < C := Real.rpow_pos_of_pos hδ _
  let bad := B.filter (fun k => C < 9 * ((L.filter (fun l => tag (r * r) l = k)).card : ℝ))
  have hbad : C * bad.card ≤ 9 * L.card := by
    calc
      _ = ∑ _k ∈ bad, C := by simp [mul_comm]
      _ ≤ ∑ k ∈ bad, 9 * ((L.filter (fun l => tag (r * r) l = k)).card : ℝ) :=
        sum_le_sum fun k hk => (mem_filter.mp hk).2.le
      _ ≤ ∑ k ∈ B, 9 * ((L.filter (fun l => tag (r * r) l = k)).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k hk _ => by positivity)
      _ = _ := by
        rw [← mul_sum]
        congr 1
        exact_mod_cast (card_eq_sum_card_image (tag (r * r)) L).symm
  have hbadbudget : 1000 * (bad.card : ℝ) ≤ (m : ℝ) / 100 := by
    have he : C * (r * r) ^ (θ - ξ) = (r * r) ^ (-(a + ξ)) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    have hbound : 900000 * (r * r) ^ (-(a + ξ)) ≤ C := by
      calc
        _ = C * (900000 * (r * r) ^ (θ - ξ)) := by rw [← he]; ring
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hsmall hCpos.le
        _ = C := mul_one _
    have hc : C * bad.card < 9 * (r * r) ^ (-(a + ξ)) * m :=
      hbad.trans_lt (by dsimp only [L] at *; nlinarith [hcount])
    apply (mul_le_mul_iff_left₀ hCpos).mp
    nlinarith [mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg (α := ℝ) m)]
  let Abad := A.filter (fun l => tag (r * r) l ∈ bad)
  let A₀ := A.filter (fun l => tag (r * r) l ∉ bad)
  have hbadloss : (∑ l ∈ Abad, ((Hq l).card : ℝ)) ≤ (P.card : ℝ) * m / 100 := by
    rw [sum_sets_on P Abad Hq (fun l hl => hHq l)]
    calc
      _ ≤ ∑ x ∈ P, (1000 * (bad.card : ℝ)) := by
        apply sum_le_sum
        intro x hx
        apply pencil_tags_card hδ x (T x) _ (hbox x hx).1 (hT x hx).2.2.1
          (hT x hx).2.2.2.2 bad
        · intro l hl
          have hxH : x ∈ H l := (mem_inter.mp (mem_filter.mp hl).2).1
          exact hW.1 x hx (hHmem x l |>.mp hxH).2.1
        · intro l hl
          exact (mem_filter.mp (mem_filter.mp hl).1).2
      _ = (P.card : ℝ) * (1000 * bad.card) := by simp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hbadbudget (Nat.cast_nonneg (α := ℝ) P.card)]
  have hgoodmass : (22 / 100 : ℝ) * P.card * m ≤ ∑ l ∈ A₀, ((Hq l).card : ℝ) := by
    have he := sum_filter_add_sum_filter_not (s := A)
      (f := fun l => ((Hq l).card : ℝ)) (p := fun l => tag (r * r) l ∈ bad)
    change (∑ l ∈ Abad, ((Hq l).card : ℝ)) + ∑ l ∈ A₀, ((Hq l).card : ℝ) = _ at he
    linarith
  let J := A₀.filter (fun l => ((pins P W l).card : ℝ) ≤ 100 * (Hq l).card)
  have hJsub : J ⊆ L := (filter_subset _ _).trans ((filter_subset _ _).trans hAL)
  have hWsum : (∑ l ∈ L, ((pins P W l).card : ℝ)) ≤ (P.card : ℝ) * m := by
    rw [sum_pins P L W (fun x hx => (hW.1 x hx).trans (subset_biUnion_of_mem T hx))]
    calc
      _ ≤ ∑ _x ∈ P, (m : ℝ) := sum_le_sum fun x hx => by
        exact_mod_cast (card_le_card (hW.1 x hx)).trans_eq (hT x hx).1
      _ = _ := by simp
  have hrichmass : (P.card : ℝ) * m / 5 ≤ ∑ l ∈ J, ((Hq l).card : ℝ) := by
    have hrowloss (l : Plane) (hl : l ∈ A₀) :
        ((Hq l).card : ℝ) ≤ (if l ∈ J then ((Hq l).card : ℝ) else 0) +
          (pins P W l).card / 100 := by
      by_cases hj : l ∈ J
      · rw [if_pos hj]
        exact le_add_of_nonneg_right (by positivity)
      · rw [if_neg hj, zero_add]
        have hh : ¬((pins P W l).card : ℝ) ≤ 100 * (Hq l).card := by
          exact fun hh => hj (mem_filter.mpr ⟨hl, hh⟩)
        linarith
    have hh := sum_le_sum hrowloss
    rw [sum_add_distrib, ← sum_filter] at hh
    have he : A₀.filter (fun l => l ∈ J) = J := filter_mem_eq_of_subset (filter_subset _ _)
    rw [he, ← sum_div] at hh
    have hw : (∑ l ∈ A₀, ((pins P W l).card : ℝ)) ≤ (P.card : ℝ) * m :=
      (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hAL)
        (fun l hl _ => Nat.cast_nonneg _)).trans hWsum
    linarith
  have hstrip (l : Plane) (hl : l ∈ J) : ∃ i : ℤ,
      ((Hq l).card : ℝ) ≤ 9 * ((Hq l).filter (fun x =>
        ⌊(vertex σ x 1 - slope (r * r) (tag (r * r) l) * vertex σ x 0) / r⌋ = i)).card := by
    apply choose_strip
    apply line_bins hδ (by nlinarith : r * r ≤ r) hσ l (Hq l)
      (hsign l ((filter_subset _ _).trans (filter_subset _ _) hl))
    · intro x hx
      exact (hbox x (hHq l hx)).1
    · intro x hx
      have hh := (hHmem x l).mp (mem_inter.mp hx).1
      exact (hT x hh.1).2.2.2.2 l ((hV x hh.1).1 hh.2.2)
  let strip := fun l => if hl : l ∈ J then Classical.choose (hstrip l hl) else 0
  let S := fun l => (Hq l).filter (fun x =>
    ⌊(vertex σ x 1 - slope (r * r) (tag (r * r) l) * vertex σ x 0) / r⌋ = strip l)
  have hScard (l : Plane) (hl : l ∈ J) : ((Hq l).card : ℝ) ≤ 9 * (S l).card := by
    simpa only [S, strip, dif_pos hl] using Classical.choose_spec (hstrip l hl)
  refine ⟨⟨σ, hσ, Q, hQ, J, hJsub, S, strip, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro l hl
    exact (filter_subset _ _).trans (hHqQ l)
  · intro l hl x hx
    have hh := (hHmem x l).mp (mem_inter.mp (mem_filter.mp hx).1).1
    exact ⟨hh.2.2, hh.2.1⟩
  · intro l hl
    exact hsign l ((filter_subset _ _).trans (filter_subset _ _) hl)
  · intro l hl
    have hh := (mem_filter.mp hl).2
    have hc := hScard l hl
    linarith
  · intro l hl x hx
    exact (mem_filter.mp hx).2
  · have hh := sum_le_sum hScard
    rw [← mul_sum] at hh
    nlinarith
  · intro l hl
    have hn : tag (r * r) l ∉ bad := (mem_filter.mp (mem_filter.mp hl).1).2
    have hb : tag (r * r) l ∈ B := mem_image_of_mem _ (hJsub hl)
    exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hb, h⟩))

end Submission.Obl.br3_rw_prepared_incidence_chart_assembly
