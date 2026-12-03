import Submission.Obl.br3_cartesian_projection_chart.Basic

namespace Submission.Obl.br3_cartesian_projection_chart

open Finset

/-- A square contains only quadratically many separated points. -/
theorem card_le_of_separated_box {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≤ v)
    (P : Finset Plane) (z : Plane)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → u ≤ dist x y)
    (hbox : ∀ x ∈ P, ∀ i : Fin 2, |x i - z i| ≤ v) :
    (P.card : ℝ) ≤ 64 * v ^ 2 / u ^ 2 := by
  classical
  let f : Plane → Plane := fun x => v⁻¹ • (x - z)
  have hf : Function.Injective f := by
    intro x y hxy
    have h := congrArg (fun w : Plane => v • w) hxy
    simpa [f, smul_smul, hv.ne'] using h
  have hd (x y : Plane) : dist (f x) (f y) = v⁻¹ * dist x y := by
    simp [f, dist_smul₀, Real.norm_eq_abs, abs_of_pos hv]
  have hinj : Set.InjOn
      (Submission.Obl.br3_weighted_projection_of_ren_wang.pointCell (u / (2 * v)))
      (↑(P.image f) : Set Plane) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    by_contra hab
    have hab' : a ≠ b := fun h => hab (congrArg f h)
    have hclose :=
      Submission.Obl.br3_weighted_projection_of_ren_wang.pointCell_close
        (show 0 < u / (2 * v) by positivity) hxy
    rw [hd] at hclose
    have hlarge := mul_le_mul_of_nonneg_left (hsep a ha b hb hab') (inv_nonneg.mpr hv.le)
    have heq : 2 * (u / (2 * v)) = v⁻¹ * u := by ring
    linarith
  have hb : ∀ x ∈ P.image f, |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have hh (i : Fin 2) : |f a i| ≤ 1 := by
      simp only [f, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, abs_mul,
        abs_inv, abs_of_pos hv]
      exact (inv_mul_le_one₀ hv).mpr (hbox a ha i)
    exact ⟨hh 0, hh 1⟩
  have hcard := Submission.Obl.br3_weighted_projection_of_ren_wang.pointCell_card
    (show 0 < u / (2 * v) by positivity)
    (show u / (2 * v) ≤ 1 by apply (div_le_one (by positivity)).mpr; linarith)
    (P.image f) hb
  rw [card_image_of_injOn hinj, card_image_of_injective _ hf] at hcard
  calc
    (P.card : ℝ) ≤ 16 / (u / (2 * v)) ^ 2 := hcard
    _ = 64 * v ^ 2 / u ^ 2 := by field_simp; ring

theorem proj_close_of_bin_eq {δ a : ℝ} (hδ : 0 < δ) {x y : Plane}
    (hbin : bin δ a x = bin δ a y) : |proj a x - proj a y| < δ := by
  apply Submission.Obl.br3_weighted_projection_of_ren_wang.scalarCell_close hδ
  change ⌊proj a x / δ⌋ = ⌊proj a y / δ⌋
  unfold bin at hbin
  exact_mod_cast (mul_left_cancel₀ hδ.ne' hbin)

/-- Transverse anchor bins put every fiber in a small square. -/
theorem grid_fiber_box {δ s a₀ a₁ : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1) (htrans : s ≤ |a₁ - a₀|)
    {x z : Plane} (hgrid : gridMap δ a₀ a₁ x = gridMap δ a₀ a₁ z) :
    ∀ i : Fin 2, |x i - z i| ≤ 4 * δ / s := by
  have h₀ := proj_close_of_bin_eq hδ (congrArg Prod.fst hgrid)
  have h₁ := proj_close_of_bin_eq hδ (congrArg Prod.snd hgrid)
  have hid : (a₁ - a₀) * (x 0 - z 0) =
      (proj a₀ x - proj a₀ z) - (proj a₁ x - proj a₁ z) := by
    simp only [proj]
    ring
  have hx₀ : s * |x 0 - z 0| ≤ 2 * δ := calc
    s * |x 0 - z 0| ≤ |a₁ - a₀| * |x 0 - z 0| :=
      mul_le_mul_of_nonneg_right htrans (abs_nonneg _)
    _ = |(a₁ - a₀) * (x 0 - z 0)| := (abs_mul _ _).symm
    _ ≤ |proj a₀ x - proj a₀ z| + |proj a₁ x - proj a₁ z| := by
      rw [hid]
      exact abs_sub _ _
    _ ≤ 2 * δ := by linarith
  have hx₁ : |x 1 - z 1| ≤ δ + |x 0 - z 0| := calc
    |x 1 - z 1| = |(proj a₀ x - proj a₀ z) + a₀ * (x 0 - z 0)| := by
      congr 1
      simp only [proj]
      ring
    _ ≤ |proj a₀ x - proj a₀ z| + |a₀ * (x 0 - z 0)| := abs_add_le _ _
    _ ≤ δ + |x 0 - z 0| := by
      rw [abs_mul, abs_of_nonneg ha₀.1]
      exact add_le_add h₀.le (mul_le_of_le_one_left (abs_nonneg _) ha₀.2)
  intro i
  fin_cases i
  · apply (le_div_iff₀ hs).mpr
    change |x 0 - z 0| * s ≤ 4 * δ
    nlinarith
  · apply (le_div_iff₀ hs).mpr
    change |x 1 - z 1| * s ≤ 4 * δ
    have hh := mul_le_mul_of_nonneg_left hx₁ hs.le
    nlinarith

theorem grid_fiber_card_le {δ s a₀ a₁ : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1) (htrans : s ≤ |a₁ - a₀|)
    (Q : Finset Plane) (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ dist x y)
    (b : ℝ × ℝ) :
    ((Q.filter (fun x => gridMap δ a₀ a₁ x = b)).card : ℝ) ≤ 1024 / s ^ 2 := by
  classical
  let H := Q.filter (fun x => gridMap δ a₀ a₁ x = b)
  by_cases hne : H.Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hz' := (mem_filter.mp hz).2
    have hb (x : Plane) (hx : x ∈ H) : ∀ i : Fin 2, |x i - z i| ≤ 4 * δ / s := by
      apply grid_fiber_box hδ hs hs1 ha₀ htrans
      exact (mem_filter.mp hx).2.trans hz'.symm
    have hp := card_le_of_separated_box hδ (show 0 < 4 * δ / s by positivity)
      (show δ ≤ 4 * δ / s by apply (le_div_iff₀ hs).mpr; nlinarith)
      H z (fun x hx y hy hxy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy) hb
    calc
      (H.card : ℝ) ≤ 64 * (4 * δ / s) ^ 2 / δ ^ 2 := hp
      _ = 1024 / s ^ 2 := by field_simp; ring
  · change (H.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hne]
    simp only [card_empty, Nat.cast_zero]
    positivity

/-- The pair of anchor-bin maps loses at most a quadratic transversality factor. -/
theorem card_le_grid_image {δ s a₀ a₁ : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha₀ : a₀ ∈ Set.Icc (0 : ℝ) 1) (htrans : s ≤ |a₁ - a₀|)
    (Q : Finset Plane) (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ dist x y) :
    (Q.card : ℝ) ≤ (1024 / s ^ 2) * (Q.image (gridMap δ a₀ a₁)).card := by
  classical
  calc
    (Q.card : ℝ) = ∑ b ∈ Q.image (gridMap δ a₀ a₁),
        ((Q.filter (fun x => gridMap δ a₀ a₁ x = b)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_image (gridMap δ a₀ a₁) Q
    _ ≤ ∑ _b ∈ Q.image (gridMap δ a₀ a₁), 1024 / s ^ 2 := by
      apply sum_le_sum
      intro b _hb
      exact grid_fiber_card_le hδ hs hs1 ha₀ htrans Q hsep b
    _ = (1024 / s ^ 2) * (Q.image (gridMap δ a₀ a₁)).card := by
      simp only [sum_const, nsmul_eq_mul]
      ring

end Submission.Obl.br3_cartesian_projection_chart
