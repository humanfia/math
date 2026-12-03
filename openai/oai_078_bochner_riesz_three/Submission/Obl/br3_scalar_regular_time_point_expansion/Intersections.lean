import Submission.Obl.br3_isotropic_grid_projections.Counting
import Submission.Obl.br3_isotropic_grid_projections.D1

namespace Submission.Obl.br3_scalar_regular_time_point_expansion

open Finset
open scoped Classical

/-- The scalar part of the grid hypothesis. -/
def ScalarGridBound (C : ℝ) : Prop :=
  ∀ v : Fin 2 → Fin 1 → ℝ, (∀ j k, |v j k| ≤ 2) →
    ∀ D : ℝ, 0 < D →
    D ≤ |Matrix.det (fun i j : Fin 2 => Fin.cases (1 : ℝ) (fun k => v j k) i)| →
    ∀ E : Finset (Fin 2 → ℤ), (E.card : ℝ) ≤ C / D ^ 6 *
      ∏ j : Fin 2, ((E.image
        (fun x => fun k : Fin 1 => ⌊(x k.succ : ℝ) - v j k * (x 0 : ℝ)⌋)).card : ℝ)

/-- A terminal point bin lies in a bounded intercept menu of its particle. -/
theorem rounded_intercept_bound {A V c x ρ K : ℝ}
    (hρ : 0 < ρ) (hV : |V| ≤ 2) (hline : |A + c * V - x| ≤ K * ρ) :
    |((⌊(⌊x / ρ⌋ : ℝ) - V * (⌊c / ρ⌋ : ℝ)⌋ : ℤ) : ℝ) -
      ((⌊A / ρ⌋ : ℤ) : ℝ)| ≤ K + 4 := by
  have hx : |(⌊x / ρ⌋ : ℝ) - x / ρ| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (x / ρ), Int.lt_floor_add_one (x / ρ)]
  have hc : |(⌊c / ρ⌋ : ℝ) - c / ρ| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (c / ρ), Int.lt_floor_add_one (c / ρ)]
  have he : |(x - (A + c * V)) / ρ| ≤ K := by
    rw [abs_div, abs_of_pos hρ, abs_sub_comm]
    exact (div_le_iff₀ hρ).mpr hline
  have hmul : |V * ((⌊c / ρ⌋ : ℝ) - c / ρ)| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hV hc (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hid : (⌊x / ρ⌋ : ℝ) - V * (⌊c / ρ⌋ : ℝ) - A / ρ =
      ((⌊x / ρ⌋ : ℝ) - x / ρ) - V * ((⌊c / ρ⌋ : ℝ) - c / ρ) +
        (x - (A + c * V)) / ρ := by ring
  have hraw : |(⌊x / ρ⌋ : ℝ) - V * (⌊c / ρ⌋ : ℝ) - A / ρ| ≤ K + 3 := by
    rw [hid]
    calc
      _ ≤ |((⌊x / ρ⌋ : ℝ) - x / ρ) - V * ((⌊c / ρ⌋ : ℝ) - c / ρ)| +
          |(x - (A + c * V)) / ρ| := abs_add_le _ _
      _ ≤ (|(⌊x / ρ⌋ : ℝ) - x / ρ| + |V * ((⌊c / ρ⌋ : ℝ) - c / ρ)|) +
          |(x - (A + c * V)) / ρ| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ K + 3 := by linarith
  have hh := Submission.Obl.br3_isotropic_grid_projections.floor_sub_abs_le hraw
  linarith

/-- Convert a pair of integer coordinates into the grid-input convention. -/
def pointVector (z : ℤ × ℤ) : Fin 2 → ℤ := ![z.1, z.2]

theorem pointVector_injective : Function.Injective pointVector := by
  intro z w h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

/-- Two transverse slopes and bounded intercept menus bound the point count. -/
theorem two_slope_grid_count {C D R : ℝ} (hC : 0 ≤ C)
    (hgrid : ScalarGridBound C) (hD : 0 < D) (hR : 0 ≤ R)
    (v a : Fin 2 → ℝ) (hv : ∀ j, |v j| ≤ 2)
    (hsep : D ≤ |v 1 - v 0|) (E : Finset (ℤ × ℤ))
    (hmenu : ∀ j, ∀ z ∈ E,
      |((⌊(z.2 : ℝ) - v j * (z.1 : ℝ)⌋ : ℤ) : ℝ) - ((⌊a j⌋ : ℤ) : ℝ)| ≤ R) :
    (E.card : ℝ) ≤ C / D ^ 6 * (2 * R + 3) ^ 2 := by
  let F := E.image pointVector
  let V : Fin 2 → Fin 1 → ℝ := fun j _ => v j
  have hVF : ∀ j k, |V j k| ≤ 2 := fun j _ => hv j
  have hdet : D ≤ |Matrix.det
      (fun i j : Fin 2 => Fin.cases (1 : ℝ) (fun k => V j k) i)| := by
    rw [Submission.Obl.br3_isotropic_grid_projections.det_two_slopes]
    exact hsep
  have hπ (j : Fin 2) : ((F.image
      (fun x => fun k : Fin 1 => ⌊(x k.succ : ℝ) - V j k * (x 0 : ℝ)⌋)).card : ℝ) ≤
        2 * R + 3 := by
    have hh := Submission.Obl.br3_isotropic_grid_projections.integer_box_card
      (F.image (fun x => fun k : Fin 1 => ⌊(x k.succ : ℝ) - V j k * (x 0 : ℝ)⌋))
      (fun _ : Fin 1 => ⌊a j⌋) hR
    simp only [pow_one] at hh
    apply hh
    intro y hy k
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    fin_cases k
    simpa [V, pointVector] using hmenu j w hw
  have hprod : (∏ j : Fin 2, ((F.image
      (fun x => fun k : Fin 1 => ⌊(x k.succ : ℝ) - V j k * (x 0 : ℝ)⌋)).card : ℝ)) ≤
        (2 * R + 3) ^ 2 := by
    rw [Fin.prod_univ_two, pow_two]
    exact mul_le_mul (hπ 0) (hπ 1) (Nat.cast_nonneg _) (by positivity)
  have hh := (hgrid V hVF D hD hdet F).trans
    (mul_le_mul_of_nonneg_left hprod (div_nonneg hC (pow_nonneg hD.le _)))
  have hcard : F.card = E.card := card_image_of_injective E pointVector_injective
  simpa only [hcard] using hh

end Submission.Obl.br3_scalar_regular_time_point_expansion
