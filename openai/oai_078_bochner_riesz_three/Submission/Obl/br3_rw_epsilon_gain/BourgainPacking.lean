-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/BourgainPacking.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.BourgainLineChart

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence
open scoped Classical

noncomputable def projectionShear (a : ℝ) (x : Plane) : Plane := !₂[x 0, x 1 - a * x 0]

theorem projectionShear_inverse_dist {a : ℝ} (ha : |a| ≤ 1) (x y : Plane) :
    dist x y ≤ 3 * dist (projectionShear a x) (projectionShear a y) := by
  have h0 := Submission.Lib.BR3AffineGain.Affine.NormalChart.coord_sub_le_dist
    (projectionShear a x) (projectionShear a y) 0
  have h1 := Submission.Lib.BR3AffineGain.Affine.NormalChart.coord_sub_le_dist
    (projectionShear a x) (projectionShear a y) 1
  change |x 0 - y 0| ≤ _ at h0
  change |(x 1 - a * x 0) - (y 1 - a * y 0)| ≤ _ at h1
  have hab := abs_add_le ((x 1 - a * x 0) - (y 1 - a * y 0)) (a * (x 0 - y 0))
  rw [show (x 1 - a * x 0 - (y 1 - a * y 0)) + a * (x 0 - y 0) = x 1 - y 1 by ring,
    abs_mul] at hab
  have hm := mul_le_mul_of_nonneg_right ha (abs_nonneg (x 0 - y 0))
  have hd := plane_dist_le x y
  nlinarith

theorem projectionShear_injective (a : ℝ) : Function.Injective (projectionShear a) := by
  intro x y h
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  change x 0 = y 0 at h0
  change x 1 - a * x 0 = y 1 - a * y 0 at h1
  ext i
  fin_cases i
  · exact h0
  · change x 1 = y 1
    rw [h0] at h1
    linarith

/-- A separated unit-width planar population has at most `196/rho` points
in one projection bin. This is rectangle packing after a bounded shear. -/
theorem projection_bin_fiber_card {ρ a : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha : |a| ≤ 1) (P : Finset Plane)
    (hbox : ∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) (b : ℤ) :
    ((P.filter (fun x => ⌊(x 1 - a * x 0) / ρ⌋ = b)).card : ℝ) ≤ 196 / ρ := by
  classical
  let F := P.filter (fun x => ⌊(x 1 - a * x 0) / ρ⌋ = b)
  have hF : F ⊆ P := Finset.filter_subset _ _
  have hsepF : ∀ x ∈ F.image (projectionShear a), ∀ y ∈ F.image (projectionShear a),
      x ≠ y → ρ / 3 ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p ≠ q := fun h => hxy (congrArg (projectionShear a) h)
    have hh := hsep p (hF hp) q (hF hq) hpq
    have hd := projectionShear_inverse_dist ha p q
    linarith
  have hfbox : ∀ x ∈ F.image (projectionShear a),
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ ρ * b ≤ x 1 ∧ x 1 ≤ ρ * ((b : ℝ) + 1) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hb := (Finset.mem_filter.mp hp).2
    have hlo := Int.floor_le ((p 1 - a * p 0) / ρ)
    have hhi := Int.lt_floor_add_one ((p 1 - a * p 0) / ρ)
    rw [hb] at hlo hhi
    have hlo' := (le_div_iff₀ hρ).mp hlo
    have hhi' := (div_lt_iff₀ hρ).mp hhi
    change 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ ρ * b ≤ p 1 - a * p 0 ∧
      p 1 - a * p 0 ≤ ρ * ((b : ℝ) + 1)
    exact ⟨(hbox p (hF hp)).1, (hbox p (hF hp)).2, by linarith, by linarith⟩
  have hh := Submission.Obl.br3_discrete_high_low.separated_rectangle_card
    (div_pos hρ (by norm_num)) (by norm_num : (0 : ℝ) ≤ 1)
    (show ρ * (b : ℝ) ≤ ρ * ((b : ℝ) + 1) by linarith)
    (F.image (projectionShear a)) hsepF hfbox
  rw [Finset.card_image_of_injective F (projectionShear_injective a)] at hh
  change (F.card : ℝ) ≤ _
  refine hh.trans ?_
  have heq : (4 * (1 - 0) / (ρ / 3) + 2) *
      (4 * (ρ * ((b : ℝ) + 1) - ρ * b) / (ρ / 3) + 2) = (168 + 28 * ρ) / ρ := by
    field_simp
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) hρ.le

theorem population_le_projection_bins {ρ a : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha : |a| ≤ 1) (P : Finset Plane)
    (hbox : ∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) :
    (P.card : ℝ) ≤ (196 / ρ) * (P.image (fun x => ⌊(x 1 - a * x 0) / ρ⌋)).card :=
  Submission.Obl.br3_isotropic_grid_projections.card_le_of_fibers P _
    (projection_bin_fiber_card hρ hρ1 ha P hbox hsep)

/-- A code approximating projection controls the entire separated parameter
population, with a fixed inverse-mesh factor. -/
theorem tagged_population_le_code_bins {ι : Type*} (F : Finset ι) (z : ι → Plane)
    (code : ι → ℝ) {ρ a : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : |a| ≤ 1)
    (hbox : ∀ x ∈ F.image z, x 0 ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ x ∈ F.image z, ∀ y ∈ F.image z, x ≠ y → ρ ≤ dist x y)
    (hclose : ∀ j ∈ F, |(z j 1 - a * z j 0) - code j| ≤ 2 * ρ) :
    ((F.image z).card : ℝ) ≤ (13916 / ρ) * (F.image (fun j => ⌊code j / ρ⌋)).card := by
  have hp := population_le_projection_bins hρ hρ1 ha (F.image z) hbox hsep
  have hc := GridRounding.bins_card_le_of_close F code
    (fun j => z j 1 - a * z j 0) hρ hρ (by linarith) hclose
  simp only [Finset.image_image, Function.comp_def] at hp
  have hh := hp.trans (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 196 / ρ))
  convert hh using 1 <;> ring

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
