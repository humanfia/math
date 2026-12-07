import Submission.Obl.br3_rw_degree_controlled_collision_localization.PencilGeometry
import Submission.Obl.br3_rw_degree_controlled_collision_localization.GridCounts
import Submission.Lib.BR3AffineGain.Affine.SamplingGeometry

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open Submission.Lib.BR3TwoSided (cells Upper Lower)

/-- Original centered lower populations cap the number of zoom classes in
one pencil. The floor grid need not contain a centered source ball. -/
theorem pencil_class_count {ρ η s a : ℝ} {i : Fin 2 → ℤ} {x : Plane}
    {T : Finset Plane} (hρ : 0 < ρ) (ha : 0 < a)
    (hρh : ρ ≤ ρ / a) (hh1 : ρ / a ≤ 1)
    (hx : pointTag a x = i) (hT : T.Nonempty) (hL : Lower ρ η s T)
    (hinc : ∀ l ∈ T, |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    ((T.image (klass a (ρ / (8 * a)) i)).card : ℝ) *
      (ρ ^ η * (ρ / a) ^ s) ≤ 50000 := by
  classical
  let h : ℝ := ρ / a
  let w : ℝ := ρ / (8 * a)
  have hh : 0 < h := div_pos hρ ha
  have hw : 0 < w := by dsimp [w]; positivity
  have he : 4 * h = 32 * w := by dsimp [h, w]; field_simp; ring
  have hb := occupied_mapped_cells (lineZoom a i) (lineZoom a i)
    (by positivity : 0 < 4 * h) hρ hρh hh1 hT hL (Finset.Subset.refl T) (by
      intro l hl l' hl' hdist
      have hd := lineZoom_dist_le ha hx (hinc l hl) (hinc l' hl')
      have hehalf : ρ / (2 * a) = h / 2 := by dsimp [h]; field_simp
      rw [hehalf] at hd
      linarith)
  have hc := cells_compare hw (by positivity : 0 < 4 * h)
    (by norm_num : (0 : ℝ) ≤ 32) he.le (T.image (lineZoom a i))
  have hklass : (T.image (lineZoom a i)).image (cells w) =
      T.image (klass a w i) := by
    rw [Finset.image_image]
    rfl
  rw [hklass] at hc
  norm_num at hc
  have hp : 0 ≤ ρ ^ η * h ^ s := by positivity
  calc
    _ ≤ (4761 * ((T.image (lineZoom a i)).image (cells (4 * h))).card) *
        (ρ ^ η * h ^ s) := mul_le_mul_of_nonneg_right hc hp
    _ = 4761 * (((T.image (fun l => cells (4 * h) (lineZoom a i l))).card : ℝ) *
        (ρ ^ η * h ^ s)) := by
      rw [Finset.image_image]
      simp only [Function.comp_def]
      ring
    _ ≤ 4761 * 9 := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ ≤ _ := by norm_num

/-- Arbitrarily chosen representatives in the same zoom class retain the
source covering exponent. -/
theorem pencil_representative_cover {ρ η s a : ℝ} {i : Fin 2 → ℤ} {x : Plane}
    {T S : Finset Plane} (F : Plane → Plane)
    (hρ : 0 < ρ) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hx : pointTag a x = i) (hT : T.Nonempty) (hL : Lower ρ η s T)
    (hinc : ∀ l ∈ T, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hclose : ∀ l ∈ T, dist (F l) (lineZoom a i l) ≤ ρ / (4 * a))
    (hS : S ⊆ T.image F) :
    ∀ r : ℝ, ρ / (2 * a) ≤ r → r ≤ 1 →
      ((S.image (cells r)).card : ℝ) * (ρ ^ η * r ^ s) ≤ 1521 := by
  have hδ : 0 < ρ / (2 * a) := by positivity
  have hρδ : ρ ≤ ρ / (2 * a) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * a)).mpr
    nlinarith
  apply approximate_image_cover F (lineZoom a i) hρ hδ hρδ hT hL hS
  intro r hδr hr1 l hl l' hl' hdist
  have hd := lineZoom_dist_le ha hx (hinc l hl) (hinc l' hl')
  have hc := hclose l hl
  have hquarter : ρ / (4 * a) = (ρ / (2 * a)) / 2 := by field_simp; ring
  have ht := dist_triangle (F l) (lineZoom a i l) (lineZoom a i l')
  rw [hquarter] at hc
  linarith

/-- Separation turns the same cover bound into a total population cap. -/
theorem pencil_representative_card {ρ η s a : ℝ} {i : Fin 2 → ℤ} {x : Plane}
    {T S : Finset Plane} (F : Plane → Plane)
    (hρ : 0 < ρ) (ha : 0 < a) (ha2 : a ≤ 1 / 2) (hδ1 : ρ / (2 * a) ≤ 1)
    (hx : pointTag a x = i) (hT : T.Nonempty) (hL : Lower ρ η s T)
    (hinc : ∀ l ∈ T, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hclose : ∀ l ∈ T, dist (F l) (lineZoom a i l) ≤ ρ / (4 * a))
    (hS : S ⊆ T.image F)
    (hsep : ∀ l ∈ S, ∀ l' ∈ S, l ≠ l' → ρ / (2 * a) ≤ dist l l') :
    (S.card : ℝ) * (ρ ^ η * (ρ / (2 * a)) ^ s) ≤ 608400 := by
  have hδ : 0 < ρ / (2 * a) := by positivity
  have hb := pencil_representative_cover F hρ ha ha2 hx hT hL hinc hclose hS
    (ρ / (2 * a)) le_rfl hδ1
  have hc := separated_card_le_cells hδ S hsep
  calc
    _ ≤ (400 * (S.image (cells (ρ / (2 * a)))).card) *
        (ρ ^ η * (ρ / (2 * a)) ^ s) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 400 * (((S.image (cells (ρ / (2 * a)))).card : ℝ) *
        (ρ ^ η * (ρ / (2 * a)) ^ s)) := by ring
    _ ≤ 400 * 1521 := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by norm_num

/-- An individual zoom class has at most the original angular atom cap. -/
theorem pencil_class_mass_upper {ρ η s a : ℝ} {i : Fin 2 → ℤ} {x : Plane}
    {T : Finset Plane} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : 0 < a)
    (ha1 : a ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hη : 0 ≤ η)
    (hx0 : |x 0| ≤ 1) (hU : Upper ρ η s T)
    (hinc : ∀ l ∈ T, |x 1 - l 0 * x 0 - l 1| ≤ ρ) (c : ℤ × ℤ) :
    ((T.filter (fun l => klass a (ρ / (8 * a)) i l = c)).card : ℝ) ≤
      4 * ρ ^ (-η) * (ρ / a) ^ s * T.card := by
  classical
  let h : ℝ := ρ / a
  have hh : 0 < h := div_pos hρ ha
  have hw : 0 < ρ / (8 * a) := by positivity
  have hsub : T.filter (fun l => klass a (ρ / (8 * a)) i l = c) ⊆
      T.filter (fun l => (c.1 : ℝ) * (h / 4) ≤ l 0 ∧
        l 0 ≤ ((c.1 : ℝ) + 1) * (h / 4)) := by
    intro l hl
    obtain ⟨hlT, hlc⟩ := Finset.mem_filter.mp hl
    have he : ⌊l 0 / (h / 4)⌋ = c.1 := by
      have hc := congrArg Prod.fst hlc
      change ⌊(l 0 / 2) / (ρ / (8 * a))⌋ = c.1 at hc
      convert hc using 2 <;> dsimp [h] <;> field_simp
      <;> ring
    have hlo := Int.floor_le (l 0 / (h / 4))
    have hhi := Int.lt_floor_add_one (l 0 / (h / 4))
    rw [he] at hlo hhi
    exact Finset.mem_filter.mpr ⟨hlT,
      (le_div_iff₀ (by positivity : 0 < h / 4)).mp hlo,
      ((div_lt_iff₀ (by positivity : 0 < h / 4)).mp hhi).le⟩
  have hC : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have hb := Submission.Lib.BR3AffineGain.Affine.Sampling.slope_interval_count_le
    hρ hs hC hx0 hinc hU ((c.1 : ℝ) * (h / 4)) (((c.1 : ℝ) + 1) * (h / 4))
  have hwid : |((c.1 : ℝ) + 1) * (h / 4) - (c.1 : ℝ) * (h / 4)| = h / 4 := by
    rw [show ((c.1 : ℝ) + 1) * (h / 4) - (c.1 : ℝ) * (h / 4) = h / 4 by ring,
      abs_of_pos (by positivity : 0 < h / 4)]
  rw [hwid] at hb
  have hρh : ρ ≤ h := by
    apply (le_div_iff₀ ha).mpr
    nlinarith
  have hmax : max ρ (h / 4) ≤ h := max_le hρh (by linarith)
  have hfour : (4 * max ρ (h / 4)) ^ s ≤ 4 * h ^ s := by
    calc
      _ ≤ (4 * h) ^ s := Real.rpow_le_rpow (by positivity) (by linarith) hs
      _ = (4 : ℝ) ^ s * h ^ s := Real.mul_rpow (by norm_num) hh.le
      _ ≤ 4 * h ^ s := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hs1)
        (Real.rpow_nonneg hh.le s)
  calc
    _ ≤ ((T.filter (fun l => (c.1 : ℝ) * (h / 4) ≤ l 0 ∧
        l 0 ≤ ((c.1 : ℝ) + 1) * (h / 4))).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ρ ^ (-η) * (4 * max ρ (h / 4)) ^ s * T.card := hb
    _ ≤ ρ ^ (-η) * (4 * h ^ s) * T.card := by gcongr
    _ = _ := by ring

end Submission.Obl.br3_rw_degree_controlled_collision_localization
