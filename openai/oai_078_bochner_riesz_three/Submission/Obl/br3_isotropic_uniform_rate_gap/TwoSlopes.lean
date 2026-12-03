import Submission.Obl.br3_discrete_high_low.Packing

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset

/-- Two distinct slope intercepts control both coordinates of a point. -/
theorem two_slopes_coordinate_bounds {v₁ v₂ t x : ℝ}
    (hv₁ : |v₁| ≤ 2) (hv₂ : |v₂| ≤ 2) (hD : 0 < |v₁ - v₂|)
    (h₁ : |x - v₁ * t| ≤ 1) (h₂ : |x - v₂ * t| ≤ 1) :
    |t| ≤ 2 / |v₁ - v₂| ∧ |x| ≤ 8 / |v₁ - v₂| := by
  have hD4 : |v₁ - v₂| ≤ 4 := (abs_sub v₁ v₂).trans (by linarith)
  have ht : |v₁ - v₂| * |t| ≤ 2 := by
    calc
      _ = |(x - v₂ * t) - (x - v₁ * t)| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |x - v₂ * t| + |x - v₁ * t| := abs_sub _ _
      _ ≤ 2 := by linarith
  have ht' : |t| ≤ 2 / |v₁ - v₂| := (le_div_iff₀ hD).mpr (by nlinarith only [ht])
  refine ⟨ht', ?_⟩
  have hx : |x| ≤ 1 + 2 * |t| := by
    calc
      |x| = |(x - v₁ * t) + v₁ * t| := by congr 1; ring
      _ ≤ |x - v₁ * t| + |v₁ * t| := abs_add_le _ _
      _ = |x - v₁ * t| + |v₁| * |t| := by rw [abs_mul]
      _ ≤ 1 + 2 * |t| := by nlinarith only [h₁, hv₁, abs_nonneg t]
  calc
    |x| ≤ 1 + 2 * (2 / |v₁ - v₂|) := hx.trans (by linarith only [ht'])
    _ ≤ 8 / |v₁ - v₂| := by
      apply (le_div_iff₀ hD).mpr
      field_simp
      linarith only [hD4]

/-- A real square contains only quadratically many integer points. -/
theorem integer_square_card (S : Finset (ℤ × ℤ)) (z : ℤ × ℤ) {R : ℝ}
    (hR : 0 ≤ R)
    (hbox : ∀ x ∈ S, |(x.1 : ℝ) - z.1| ≤ R ∧ |(x.2 : ℝ) - z.2| ≤ R) :
    (S.card : ℝ) ≤ (2 * R + 2) ^ 2 := by
  let A := Finset.Icc ⌊(z.1 : ℝ) - R⌋ ⌊(z.1 : ℝ) + R⌋
  let B := Finset.Icc ⌊(z.2 : ℝ) - R⌋ ⌊(z.2 : ℝ) + R⌋
  have hmem (y c : ℤ) (h : |(y : ℝ) - c| ≤ R) :
      y ∈ Finset.Icc ⌊(c : ℝ) - R⌋ ⌊(c : ℝ) + R⌋ := by
    obtain ⟨hl, hu⟩ := abs_le.mp h
    apply mem_Icc.mpr
    constructor
    · have hle : (c : ℝ) - R ≤ y := by linarith
      simpa only [Int.floor_intCast] using Int.floor_mono hle
    · exact Int.le_floor.mpr (by linarith)
  have hsub : S ⊆ A ×ˢ B := by
    intro x hx
    exact mem_product.mpr ⟨hmem x.1 z.1 (hbox x hx).1, hmem x.2 z.2 (hbox x hx).2⟩
  have hA : (A.card : ℝ) ≤ 2 * R + 2 := by
    have hh := Submission.Obl.br3_discrete_high_low.cast_card_Icc_floor_le
      (show (z.1 : ℝ) - R ≤ z.1 + R by linarith)
    change (A.card : ℝ) ≤ _ at hh
    linarith
  have hB : (B.card : ℝ) ≤ 2 * R + 2 := by
    have hh := Submission.Obl.br3_discrete_high_low.cast_card_Icc_floor_le
      (show (z.2 : ℝ) - R ≤ z.2 + R by linarith)
    change (B.card : ℝ) ≤ _ at hh
    linarith
  calc
    (S.card : ℝ) ≤ ((A ×ˢ B).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ = (A.card : ℝ) * (B.card : ℝ) := by rw [card_product, Nat.cast_mul]
    _ ≤ (2 * R + 2) * (2 * R + 2) :=
      mul_le_mul hA hB (Nat.cast_nonneg _) (by linarith)
    _ = _ := by ring

/-- Intercept cells for two bounded scalar slopes control a planar integer
population, with a quantitative determinant loss. -/
theorem two_slopes_grid_card (E : Finset (ℤ × ℤ)) {v₁ v₂ : ℝ}
    (hv₁ : |v₁| ≤ 2) (hv₂ : |v₂| ≤ 2) (hD : 0 < |v₁ - v₂|) :
    (E.card : ℝ) ≤ (16 / |v₁ - v₂| + 2) ^ 2 *
      ((E.image (fun x => ⌊(x.2 : ℝ) - v₁ * x.1⌋)).card : ℝ) *
      ((E.image (fun x => ⌊(x.2 : ℝ) - v₂ * x.1⌋)).card : ℝ) := by
  classical
  let f (x : ℤ × ℤ) : ℤ × ℤ :=
    (⌊(x.2 : ℝ) - v₁ * x.1⌋, ⌊(x.2 : ℝ) - v₂ * x.1⌋)
  have hfiber (b : ℤ × ℤ) :
      ((E.filter (fun x => f x = b)).card : ℝ) ≤ (16 / |v₁ - v₂| + 2) ^ 2 := by
    by_cases hb : (E.filter (fun x => f x = b)).Nonempty
    · obtain ⟨z, hz⟩ := hb
      rw [show 16 / |v₁ - v₂| + 2 = 2 * (8 / |v₁ - v₂|) + 2 by ring]
      apply integer_square_card _ z (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hD.le)
      intro x hx
      have hcell : f x = f z := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
      have he₁ := (Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst hcell)).le
      have he₂ := (Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd hcell)).le
      have hh := two_slopes_coordinate_bounds hv₁ hv₂ hD
        (t := (x.1 : ℝ) - z.1) (x := (x.2 : ℝ) - z.2)
        (by convert he₁ using 1 <;> congr 1 <;> ring)
        (by convert he₂ using 1 <;> congr 1 <;> ring)
      refine ⟨hh.1.trans ?_, hh.2⟩
      exact div_le_div_of_nonneg_right (by norm_num) hD.le
    · rw [not_nonempty_iff_eq_empty.mp hb, card_empty, Nat.cast_zero]
      positivity
  have himage : E.image f ⊆
      (E.image (fun x => ⌊(x.2 : ℝ) - v₁ * x.1⌋)) ×ˢ
        (E.image (fun x => ⌊(x.2 : ℝ) - v₂ * x.1⌋)) := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact mem_product.mpr ⟨mem_image.mpr ⟨x, hx, rfl⟩, mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hcount : (E.card : ℝ) ≤ (16 / |v₁ - v₂| + 2) ^ 2 * (E.image f).card := by
    rw [card_eq_sum_card_image f E, Nat.cast_sum]
    have hh := sum_le_sum (s := E.image f) (fun b _ => hfiber b)
    simpa only [sum_const, nsmul_eq_mul, mul_comm] using hh
  have hcard := Nat.cast_le (α := ℝ).mpr (card_le_card himage)
  rw [card_product, Nat.cast_mul] at hcard
  nlinarith only [hcount, mul_le_mul_of_nonneg_left hcard (sq_nonneg (16 / |v₁ - v₂| + 2))]

/-- The weaker inverse-sixth determinant loss matches the common projection
count in one and two transverse dimensions. -/
theorem two_slopes_grid_card_inverse_six (E : Finset (ℤ × ℤ)) {v₁ v₂ : ℝ}
    (hv₁ : |v₁| ≤ 2) (hv₂ : |v₂| ≤ 2) (hD : 0 < |v₁ - v₂|) :
    (E.card : ℝ) ≤ (147456 / |v₁ - v₂| ^ 6) *
      ((E.image (fun x => ⌊(x.2 : ℝ) - v₁ * x.1⌋)).card : ℝ) *
      ((E.image (fun x => ⌊(x.2 : ℝ) - v₂ * x.1⌋)).card : ℝ) := by
  have hD4 : |v₁ - v₂| ≤ 4 := (abs_sub v₁ v₂).trans (by linarith)
  have hp4 : |v₁ - v₂| ^ 4 ≤ (4 : ℝ) ^ 4 := by gcongr
  have hw : 16 / |v₁ - v₂| + 2 ≤ 24 / |v₁ - v₂| := by
    apply (le_div_iff₀ hD).mpr
    field_simp
    linarith
  have hs : (16 / |v₁ - v₂| + 2) ^ 2 ≤ 147456 / |v₁ - v₂| ^ 6 := by
    calc
      _ ≤ (24 / |v₁ - v₂|) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr hw
      _ = 576 * |v₁ - v₂| ^ 4 / |v₁ - v₂| ^ 6 := by
        field_simp
        ring
      _ ≤ 147456 / |v₁ - v₂| ^ 6 :=
        div_le_div_of_nonneg_right (by norm_num at hp4; nlinarith only [hp4])
          (pow_nonneg hD.le _)
  have hh := two_slopes_grid_card E hv₁ hv₂ hD
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

end Submission.Obl.br3_isotropic_uniform_rate_gap
