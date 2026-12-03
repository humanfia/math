import Submission.Obl.br3_rw_prepared_incidence_chart_assembly.Definitions

namespace Submission.Obl.br3_rw_prepared_incidence_chart_assembly

open Finset

lemma vertex_zero (σ : ℝ) (x : Plane) : vertex σ x 0 = (σ * x 0 + 1) / 2 := rfl
lemma vertex_one (σ : ℝ) (x : Plane) : vertex σ x 1 = (x 1 + 1) / 2 := rfl

lemma vertex_injective {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Function.Injective (vertex σ) := by
  have hs : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  intro x y h
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  rw [vertex_zero, vertex_zero] at h0
  rw [vertex_one, vertex_one] at h1
  apply PiLp.ext
  intro i
  fin_cases i
  · exact mul_left_cancel₀ hs (by linarith : σ * x 0 = σ * y 0)
  · change x 1 = y 1
    linarith

lemma vertex_unit {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : Plane}
    (hx : |x 0| ≤ 1 ∧ |x 1| ≤ 1) :
    vertex σ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ vertex σ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := abs_le.mp hx.1
  have h1 := abs_le.mp hx.2
  rcases hσ with rfl | rfl <;> simp only [vertex_zero, vertex_one, Set.mem_Icc]
    <;> constructor <;> constructor <;> linarith

lemma tag_cast {δ : ℝ} (hδ : 0 < δ) (l : Plane) :
    (tag δ l : ℝ) = (⌊|l 0| / δ⌋ : ℤ) := by
  have hz : (0 : ℤ) ≤ ⌊|l 0| / δ⌋ := Int.floor_nonneg.mpr (by positivity)
  dsimp only [tag]
  exact_mod_cast Int.toNat_of_nonneg hz

lemma slope_round {δ : ℝ} (hδ : 0 < δ) (l : Plane) :
    slope δ (tag δ l) ≤ |l 0| ∧ |l 0| < slope δ (tag δ l) + δ := by
  have h1 := Int.floor_le (|l 0| / δ)
  have h2 := Int.lt_floor_add_one (|l 0| / δ)
  rw [← tag_cast hδ l] at h1 h2
  constructor
  · exact (mul_le_mul_of_nonneg_left h1 hδ.le).trans_eq (by field_simp)
  · have hh := mul_lt_mul_of_pos_left h2 hδ
    dsimp only [slope]
    field_simp at hh
    nlinarith

lemma slope_unit {δ : ℝ} (hδ : 0 < δ) {l : Plane} (hl : |l 0| ≤ 1) :
    slope δ (tag δ l) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by dsimp [slope]; positivity, (slope_round hδ l).1.trans hl⟩

lemma tag_sign_error {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1)
    {l : Plane} (hsg : σ * l 0 = |l 0|) :
    |l 0 - σ * slope δ (tag δ l)| ≤ δ := by
  have hr := slope_round hδ l
  rcases hσ with rfl | rfl
  · simp only [one_mul] at *
    rw [hsg, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith
  · simp only [neg_one_mul] at *
    have hh : l 0 - -slope δ (tag δ l) = -(|l 0| - slope δ (tag δ l)) := by
      linarith
    rw [hh, abs_neg, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    linarith

lemma projection_close {δ σ : ℝ} (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1)
    {l x : Plane} (hsg : σ * l 0 = |l 0|) (hx : |x 0| ≤ 1)
    (hi : |x 1 - l 0 * x 0 - l 1| ≤ δ) :
    |(vertex σ x 1 - slope δ (tag δ l) * vertex σ x 0) -
      (l 1 + 1 - slope δ (tag δ l)) / 2| ≤ δ := by
  have he := tag_sign_error hδ hσ hsg
  have hb : |(l 0 - σ * slope δ (tag δ l)) * x 0| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_mul he hx (abs_nonneg _) hδ.le).trans_eq (mul_one δ)
  have hs := (abs_add_le (x 1 - l 0 * x 0 - l 1)
    ((l 0 - σ * slope δ (tag δ l)) * x 0)).trans (add_le_add hi hb)
  have heq : (vertex σ x 1 - slope δ (tag δ l) * vertex σ x 0) -
      (l 1 + 1 - slope δ (tag δ l)) / 2 =
      ((x 1 - l 0 * x 0 - l 1) + (l 0 - σ * slope δ (tag δ l)) * x 0) / 2 := by
    rw [vertex_zero, vertex_one]
    ring
  rw [heq, abs_div]
  norm_num
  linarith

lemma line_bins {δ ρ σ : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ)
    (hσ : σ = 1 ∨ σ = -1) (l : Plane) (S : Finset Plane)
    (hsg : σ * l 0 = |l 0|)
    (hx : ∀ x ∈ S, |x 0| ≤ 1)
    (hi : ∀ x ∈ S, |x 1 - l 0 * x 0 - l 1| ≤ δ) :
    ((S.image (fun x => ⌊(vertex σ x 1 - slope δ (tag δ l) *
      vertex σ x 0) / ρ⌋)).card : ℝ) ≤ 9 := by
  have hρp := hδ.trans_le hρ
  apply (br3_rw_two_scale_projection_exclusion.floor_image_card_of_diameter S
    (fun x => (vertex σ x 1 - slope δ (tag δ l) * vertex σ x 0) / ρ)
    (R := 2) (by norm_num) ?_).trans (by norm_num)
  intro x hxS y hyS
  have h1 := projection_close hδ hσ hsg (hx x hxS) (hi x hxS)
  have h2 := projection_close hδ hσ hsg (hx y hyS) (hi y hyS)
  rw [← sub_div, abs_div, abs_of_pos hρp, div_le_iff₀ hρp]
  have ha := abs_sub
    ((vertex σ x 1 - slope δ (tag δ l) * vertex σ x 0) -
      (l 1 + 1 - slope δ (tag δ l)) / 2)
    ((vertex σ y 1 - slope δ (tag δ l) * vertex σ y 0) -
      (l 1 + 1 - slope δ (tag δ l)) / 2)
  rw [sub_sub_sub_cancel_right] at ha
  linarith

/-- A folded fine tag has bounded multiplicity in one separated incident pencil. -/
lemma pencil_tag_card {δ : ℝ} (hδ : 0 < δ) (x : Plane) (T : Finset Plane)
    (hx : |x 0| ≤ 1)
    (hsep : ∀ l ∈ T, ∀ l' ∈ T, l ≠ l' → δ ≤ dist l l')
    (hi : ∀ l ∈ T, |x 1 - l 0 * x 0 - l 1| ≤ δ) (k : ℕ) :
    ((T.filter (fun l => tag δ l = k)).card : ℝ) ≤ 1000 := by
  classical
  let S := T.filter (fun l => tag δ l = k)
  let Sp := S.filter (fun l => 0 ≤ l 0)
  let Sm := S.filter (fun l => ¬0 ≤ l 0)
  let w := slope δ k
  have hpart : (S.card : ℝ) = (Sp.card : ℝ) + Sm.card := by
    have hh := card_filter_add_card_filter_not (s := S) (fun l : Plane => (0 : ℝ) ≤ l 0)
    change Sp.card + Sm.card = S.card at hh
    exact_mod_cast hh.symm
  have hbound (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (U : Finset Plane) (hUT : U ⊆ T)
      (hsg : ∀ l ∈ U, σ * l 0 = |l 0|)
      (htg : ∀ l ∈ U, tag δ l = k) : (U.card : ℝ) ≤ 180 := by
    have hbox : ∀ l ∈ U, σ * w - δ ≤ l 0 ∧ l 0 ≤ σ * w + δ ∧
        x 1 - σ * w * x 0 - 2 * δ ≤ l 1 ∧
        l 1 ≤ x 1 - σ * w * x 0 + 2 * δ := by
      intro l hl
      have he := tag_sign_error hδ hσ (hsg l hl)
      rw [htg l hl] at he
      change |l 0 - σ * w| ≤ δ at he
      have hi' := hi l (hUT hl)
      have hm : |(l 0 - σ * w) * x 0| ≤ δ := by
        rw [abs_mul]
        exact (mul_le_mul he hx (abs_nonneg _) hδ.le).trans_eq (mul_one _)
      have hb := (abs_add_le (x 1 - l 0 * x 0 - l 1)
        ((l 0 - σ * w) * x 0)).trans (add_le_add hi' hm)
      have he' := abs_le.mp he
      have hb' : |x 1 - σ * w * x 0 - l 1| ≤ 2 * δ := by
        convert hb using 1 <;> ring
      have hb'' := abs_le.mp hb'
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hh := br3_discrete_high_low.separated_rectangle_card hδ
      (a := σ * w - δ) (b := σ * w + δ)
      (c := x 1 - σ * w * x 0 - 2 * δ) (d := x 1 - σ * w * x 0 + 2 * δ)
      (by linarith) (by linarith) U
      (fun l hl l' hl' hne => hsep l (hUT hl) l' (hUT hl') hne) hbox
    have heq : (4 * (σ * w + δ - (σ * w - δ)) / δ + 2) *
        (4 * (x 1 - σ * w * x 0 + 2 * δ -
          (x 1 - σ * w * x 0 - 2 * δ)) / δ + 2) = 180 := by
      field_simp
      <;> ring
    rw [heq] at hh
    exact hh
  have hp := hbound 1 (Or.inl rfl) Sp
    ((filter_subset _ _).trans (filter_subset _ _))
    (fun l hl => by simp only [one_mul]; exact (abs_of_nonneg (mem_filter.mp hl).2).symm)
    (fun l hl => (mem_filter.mp (mem_filter.mp hl).1).2)
  have hn := hbound (-1) (Or.inr rfl) Sm
    ((filter_subset _ _).trans (filter_subset _ _))
    (fun l hl => by
      rw [neg_one_mul, abs_of_neg (not_le.mp (mem_filter.mp hl).2)])
    (fun l hl => (mem_filter.mp (mem_filter.mp hl).1).2)
  change (S.card : ℝ) ≤ 1000
  linarith

lemma pencil_tags_card {δ : ℝ} (hδ : 0 < δ) (x : Plane) (T A : Finset Plane)
    (hx : |x 0| ≤ 1)
    (hsep : ∀ l ∈ T, ∀ l' ∈ T, l ≠ l' → δ ≤ dist l l')
    (hi : ∀ l ∈ T, |x 1 - l 0 * x 0 - l 1| ≤ δ)
    (D : Finset ℕ) (hAT : A ⊆ T) (hD : ∀ l ∈ A, tag δ l ∈ D) :
    (A.card : ℝ) ≤ 1000 * D.card := by
  classical
  have hsub : A ⊆ D.biUnion (fun k => T.filter (fun l => tag δ l = k)) := by
    intro l hl
    exact mem_biUnion.mpr ⟨tag δ l, hD l hl, mem_filter.mpr ⟨hAT hl, rfl⟩⟩
  calc
    _ ≤ ((D.biUnion (fun k => T.filter (fun l => tag δ l = k))).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ∑ k ∈ D, ((T.filter (fun l => tag δ l = k)).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _k ∈ D, (1000 : ℝ) := sum_le_sum fun k hk => pencil_tag_card hδ x T hx hsep hi k
    _ = _ := by simp [mul_comm]

/-- Folding and rounding costs at most three tags per original signed bin. -/
lemma folded_support_card {δ : ℝ} (hδ : 0 < δ) (L : Finset Plane) :
    ((L.image (tag δ)).card : ℝ) ≤
      3 * (L.image (fun l => ⌊l 0 / δ⌋)).card := by
  classical
  let A := L.image (fun l => ⌊l 0 / δ⌋)
  have hsub : L.image (tag δ) ⊆
      (A.image Int.toNat ∪ A.image (fun n => (-n).toNat)) ∪
        A.image (fun n => (-n - 1).toNat) := by
    intro k hk
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
    have hn : ⌊l 0 / δ⌋ ∈ A := mem_image_of_mem _ hl
    by_cases hz : 0 ≤ l 0
    · apply mem_union_left
      apply mem_union_left
      exact mem_image.mpr ⟨_, hn, by simp only [tag, abs_of_nonneg hz]⟩
    · have hz' : l 0 < 0 := not_le.mp hz
      have habs : |l 0| / δ = -(l 0 / δ) := by rw [abs_of_neg hz', neg_div]
      have hlow : -⌊l 0 / δ⌋ - 1 ≤ ⌊-(l 0 / δ)⌋ := by
        apply Int.le_floor.mpr
        push_cast
        have := Int.lt_floor_add_one (l 0 / δ)
        linarith
      have hhigh : ⌊-(l 0 / δ)⌋ ≤ -⌊l 0 / δ⌋ := by
        apply Int.floor_le_iff.mpr
        push_cast
        have := Int.floor_le (l 0 / δ)
        linarith
      have hor : ⌊-(l 0 / δ)⌋ = -⌊l 0 / δ⌋ ∨
          ⌊-(l 0 / δ)⌋ = -⌊l 0 / δ⌋ - 1 := by omega
      rcases hor with he | he
      · apply mem_union_left
        apply mem_union_right
        exact mem_image.mpr ⟨_, hn, by simp only [tag, habs, he]⟩
      · apply mem_union_right
        exact mem_image.mpr ⟨_, hn, by simp only [tag, habs, he]⟩
  have hc := card_le_card hsub
  have hu := card_union_le (A.image Int.toNat ∪ A.image (fun n => (-n).toNat))
    (A.image (fun n => (-n - 1).toNat))
  have hu' := card_union_le (A.image Int.toNat) (A.image (fun n => (-n).toNat))
  have h1 := card_image_le (s := A) (f := Int.toNat)
  have h2 := card_image_le (s := A) (f := fun n : ℤ => (-n).toNat)
  have h3 := card_image_le (s := A) (f := fun n : ℤ => (-n - 1).toNat)
  have hc' : (L.image (tag δ)).card ≤ 3 * A.card := by omega
  exact_mod_cast hc'

end Submission.Obl.br3_rw_prepared_incidence_chart_assembly
