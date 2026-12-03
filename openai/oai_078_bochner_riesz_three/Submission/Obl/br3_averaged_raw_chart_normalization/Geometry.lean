import Submission.Obl.br3_rw_local_strip_abc_exclusion.Bins
import Submission.Obl.br3_weighted_graph_separation.Grid
import Submission.Obl.br3_isotropic_grid_projections.Counting

set_option autoImplicit false

namespace Submission.Obl.br3_averaged_raw_chart_normalization

open Finset

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def cell (r : ℝ) (x : Plane) : Fin 2 → ℤ := fun j => ⌊x j / r⌋
noncomputable def proj (u : ℝ) (x : Plane) : ℝ := x 1 - u * x 0
noncomputable def coarse (r u : ℝ) (x : Plane) : ℤ := ⌊proj u x / r⌋
noncomputable def fine (r u : ℝ) (x : Plane) : ℤ := ⌊proj u x / (r * r)⌋

noncomputable def chart (σ : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![(σ * x 0 + 1) / 2, (x 1 + σ * x 0 + 2) / 32]

noncomputable def chartInv (σ : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![σ * (2 * x 0 - 1), 32 * x 1 - 2 * x 0 - 1]

noncomputable def direction (σ u : ℝ) : ℝ := (σ * u + 1) / 16

@[simp] theorem chart_zero (σ : ℝ) (x : Plane) :
    chart σ x 0 = (σ * x 0 + 1) / 2 := rfl

@[simp] theorem chart_one (σ : ℝ) (x : Plane) :
    chart σ x 1 = (x 1 + σ * x 0 + 2) / 32 := rfl

@[simp] theorem chartInv_chart {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : Plane) :
    chartInv σ (chart σ x) = x := by
  ext j
  fin_cases j <;> rcases hσ with rfl | rfl <;> simp [chartInv, chart] <;> ring

theorem chart_injective {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Function.Injective (chart σ) := by
  intro x y hxy
  simpa only [chartInv_chart hσ] using congrArg (chartInv σ) hxy

theorem chart_box {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : Plane}
    (hx : |x 0| ≤ 1 ∧ |x 1| ≤ 1) :
    chart σ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ chart σ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hx0, hx1⟩ := hx
  rw [abs_le] at hx0 hx1
  rcases hσ with rfl | rfl <;>
    simp only [chart_zero, chart_one, one_mul, neg_one_mul, Set.mem_Icc] <;>
    constructor <;> constructor <;> linarith

theorem direction_box {σ u : ℝ} (hσ : σ = 1 ∨ σ = -1) (hu : |u| ≤ 1) :
    direction σ u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [abs_le] at hu
  rcases hσ with rfl | rfl <;> dsimp [direction] <;> constructor <;> linarith

theorem chart_projection {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : ℝ) (x : Plane) :
    proj (direction σ u) (chart σ x) = (proj u x + 1 - σ * u) / 32 := by
  rcases hσ with rfl | rfl <;> simp [proj, direction] <;> ring

/-- Fixed affine changes of a real coordinate cost a bounded number of floor bins. -/
theorem floor_affine_card {X : Type*} (S : Finset X) (f g : X → ℝ)
    (L c : ℝ) (hL : 0 ≤ L) (heq : ∀ x ∈ S, f x = L * g x + c) :
    ((S.image (fun x => ⌊f x⌋)).card : ℝ) ≤
      (2 * (⌈L⌉₊ : ℝ) + 3) * (S.image (fun x => ⌊g x⌋)).card := by
  classical
  have h := br3_rw_local_strip_abc_exclusion.card_image_floor_le_of_close S f
    (fun x => L * (⌊g x⌋ : ℝ)) c L (by
      intro x hx
      rw [heq x hx]
      have hlo := Int.floor_le (g x)
      have hhi := Int.lt_floor_add_one (g x)
      rw [show L * g x + c - (L * (⌊g x⌋ : ℝ) + c) =
        L * (g x - (⌊g x⌋ : ℝ)) by ring, abs_mul,
        abs_of_nonneg hL, abs_of_nonneg (by linarith : 0 ≤ g x - (⌊g x⌋ : ℝ))]
      nlinarith)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have heq' : S.image (fun x => ⌊L * (⌊g x⌋ : ℝ)⌋) =
      (S.image (fun x => ⌊g x⌋)).image (fun n : ℤ => ⌊L * (n : ℝ)⌋) := by
    rw [image_image]; rfl
  rw [heq']
  exact_mod_cast card_image_le

/-- Fine bins become eight times finer under the chart. -/
theorem fine_chart_upper {σ t u : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t) (S : Finset Plane) :
    ((S.image (fun x => fine (t / 16) (direction σ u) (chart σ x))).card : ℝ) ≤
      19 * (S.image (fine t u)).card := by
  have h := floor_affine_card S
    (fun x => proj (direction σ u) (chart σ x) / ((t/16)*(t/16)))
    (fun x => proj u x / (t*t)) 8 (8 * (1-σ*u)/(t*t)) (by norm_num) (by
      intro x hx
      rw [chart_projection hσ]
      field_simp
      ring)
  norm_num only [show (⌈(8 : ℝ)⌉₊ : ℕ) = 8 by norm_num, Nat.cast_ofNat] at h
  exact h

/-- Conversely a new fine bin meets a bounded number of old fine bins. -/
theorem fine_chart_lower {σ t u : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t) (S : Finset Plane) :
    ((S.image (fine t u)).card : ℝ) ≤
      5 * (S.image (fun x => fine (t / 16) (direction σ u) (chart σ x))).card := by
  have h := floor_affine_card S
    (fun x => proj u x / (t*t))
    (fun x => proj (direction σ u) (chart σ x) / ((t/16)*(t/16)))
    (1/8) (-(1-σ*u)/(t*t)) (by norm_num) (by
      intro x hx
      rw [chart_projection hσ]
      field_simp
      ring)
  norm_num only [show (⌈(1/8 : ℝ)⌉₊ : ℕ) = 1 by norm_num, Nat.cast_one] at h
  exact h


/-- An old coordinate cell meets only an absolute number of chart cells. -/
theorem chart_cell_count {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t)
    (P : Finset Plane) (c : Fin 2 → ℤ) :
    (((P.filter (fun x => cell t x = c)).image (fun x => cell (t/16) (chart σ x))).card : ℝ)
      ≤ 512 := by
  classical
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hr : 0 < t/16 := by positivity
  have hdiam := br3_isotropic_grid_projections.integer_diameter_card
    ((P.filter (fun x => cell t x = c)).image (fun x => cell (t/16) (chart σ x)))
    (R := 9) (by norm_num) (by
      intro a ha b hb j
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      have hcell : cell t x = cell t y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      have hclose (i : Fin 2) : |x i - y i| ≤ t :=
        (br3_weighted_graph_separation.scalarCell_close ht (congrFun hcell i)).le
      have hch : |chart σ x j - chart σ y j| ≤ t/2 := by
        fin_cases j
        · change |chart σ x 0 - chart σ y 0| ≤ t/2
          rw [chart_zero, chart_zero,
            show (σ*x 0+1)/2-(σ*y 0+1)/2 = σ*(x 0-y 0)/2 by ring,
            abs_div, abs_mul, hs]
          norm_num
          linarith [hclose 0]
        · change |chart σ x 1 - chart σ y 1| ≤ t/2
          rw [chart_one, chart_one,
            show (x 1+σ*x 0+2)/32-(y 1+σ*y 0+2)/32 =
              ((x 1-y 1)+σ*(x 0-y 0))/32 by ring, abs_div]
          have hh := abs_add_le (x 1-y 1) (σ*(x 0-y 0))
          rw [abs_mul, hs, one_mul] at hh
          norm_num
          linarith [hclose 0, hclose 1]
      have hch' : |chart σ x j / (t/16) - chart σ y j / (t/16)| ≤ 8 := by
        rw [← sub_div, abs_div, abs_of_pos hr]
        apply (div_le_iff₀ hr).mpr
        linarith
      simpa only [cell, show (8 : ℝ)+1 = 9 by norm_num] using
        br3_isotropic_grid_projections.floor_sub_abs_le hch')
  exact hdiam.trans (by norm_num)

noncomputable def nearCells (t : ℝ) (Y P : Finset Plane) : Finset Plane := by
  classical
  exact P.filter (fun x => cell t x ∈ Y.image (cell t))

/-- Cells meeting the original single strip lie in seven neighboring strips,
including when its slope is signed. -/
theorem near_coarse {t u : ℝ} {i : ℤ} (ht : 0 < t) (hu : |u| ≤ 1)
    (Y P : Finset Plane) (hY : ∀ y ∈ Y, coarse t u y = i)
    {x : Plane} (hx : x ∈ nearCells t Y P) :
    coarse t u x ∈ Icc (i-3) (i+3) := by
  classical
  obtain ⟨hxP, hxcell⟩ := mem_filter.mp hx
  obtain ⟨y, hy, hcy⟩ := mem_image.mp hxcell
  have hclose (j : Fin 2) : |x j-y j| ≤ t :=
    (br3_weighted_graph_separation.scalarCell_close ht (congrFun hcy.symm j)).le
  have hp : |proj u x - proj u y| ≤ 2*t := by
    rw [show proj u x-proj u y = (x 1-y 1)-u*(x 0-y 0) by dsimp [proj]; ring]
    calc
      _ ≤ |x 1-y 1| + |u*(x 0-y 0)| := abs_sub _ _
      _ = |x 1-y 1| + |u| * |x 0-y 0| := by rw [abs_mul]
      _ ≤ t + 1*t := add_le_add (hclose 1) (mul_le_mul hu (hclose 0) (abs_nonneg _) (by norm_num))
      _ = 2*t := by ring
  have hp' : |proj u x/t - proj u y/t| ≤ 2 := by
    rw [← sub_div, abs_div, abs_of_pos ht]
    exact (div_le_iff₀ ht).mpr (by linarith)
  have hh := br3_isotropic_grid_projections.floor_sub_abs_le hp'
  change |(coarse t u x : ℝ)-(coarse t u y : ℝ)| ≤ 2+1 at hh
  rw [hY y hy, abs_le] at hh
  apply mem_Icc.mpr
  constructor
  · exact_mod_cast (show (i : ℝ)-3 ≤ (coarse t u x : ℝ) by linarith [hh.1])
  · exact_mod_cast (show (coarse t u x : ℝ) ≤ (i : ℝ)+3 by linarith [hh.2])

theorem near_chart_coarse_card {σ t u : ℝ} {i : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t) (hu : |u| ≤ 1) (Y P : Finset Plane)
    (hY : ∀ y ∈ Y, coarse t u y = i) :
    (((nearCells t Y P).image (fun x => coarse (t/16) (direction σ u) (chart σ x))).card : ℝ)
      ≤ 64 := by
  classical
  have h := floor_affine_card (nearCells t Y P)
    (fun x => proj (direction σ u) (chart σ x)/(t/16))
    (fun x => proj u x/t) (1/2) ((1-σ*u)/(2*t)) (by norm_num) (by
      intro x hx
      rw [chart_projection hσ]
      field_simp
      ring)
  have hc : (((nearCells t Y P).image (coarse t u)).card : ℝ) ≤ 7 := by
    have hsub : (nearCells t Y P).image (coarse t u) ⊆ Icc (i-3) (i+3) := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      exact near_coarse ht hu Y P hY hx
    have hcard : (Icc (i-3) (i+3)).card = 7 := by rw [Int.card_Icc]; omega
    exact_mod_cast (card_le_card hsub).trans_eq hcard
  norm_num only [show (⌈(1/2 : ℝ)⌉₊ : ℕ) = 1 by norm_num, Nat.cast_one] at h
  change (((nearCells t Y P).image (fun x => coarse (t/16) (direction σ u) (chart σ x))).card : ℝ)
    ≤ 5 * (((nearCells t Y P).image (coarse t u)).card : ℝ) at h
  linarith

/-- Transport a uniform projection cap, on every strip and on the same points. -/
theorem chart_strip_cap {σ t u A : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t)
    (hA : 0 ≤ A) (P : Finset Plane)
    (hcap : ∀ j : ℤ, (((P.filter (fun x => coarse t u x = j)).image (fine t u)).card : ℝ) ≤ A)
    (j : ℤ) :
    ((((P.image (chart σ)).filter (fun x => coarse (t/16) (direction σ u) x = j)).image
      (fine (t/16) (direction σ u))).card : ℝ) ≤ 256*A := by
  classical
  let S := P.filter (fun x => coarse (t/16) (direction σ u) (chart σ x) = j)
  have hScard : ((S.image (fun x => coarse (t/16) (direction σ u) (chart σ x))).card : ℝ) ≤ 1 := by
    have hsub : S.image (fun x => coarse (t/16) (direction σ u) (chart σ x)) ⊆ {j} := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
      exact mem_singleton.mpr (mem_filter.mp hx).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_singleton j)
  have hc := floor_affine_card S (fun x => proj u x/t)
    (fun x => proj (direction σ u) (chart σ x)/(t/16)) 2 (-(1-σ*u)/t)
    (by norm_num) (by
      intro x hx
      rw [chart_projection hσ]
      field_simp
      ring)
  norm_num only [show (⌈(2 : ℝ)⌉₊ : ℕ) = 2 by norm_num, Nat.cast_ofNat] at hc
  have hc' : ((S.image (coarse t u)).card : ℝ) ≤ 7 := by
    change ((S.image (coarse t u)).card : ℝ) ≤
      7 * ((S.image (fun x => coarse (t/16) (direction σ u) (chart σ x))).card : ℝ) at hc
    linarith
  have hf := br3_isotropic_grid_projections.image_card_le_of_fibers S (fine t u) (coarse t u)
    (K := A) (by
      intro n
      exact le_trans (by
        exact_mod_cast card_le_card (image_subset_image
          (filter_subset_filter _ (filter_subset _ _)))) (hcap n))
  have hnew := fine_chart_upper hσ ht (u := u) S
  have heq : ((P.image (chart σ)).filter (fun x => coarse (t/16) (direction σ u) x = j)).image
      (fine (t/16) (direction σ u)) =
      S.image (fun x => fine (t/16) (direction σ u) (chart σ x)) := by
    simp only [S, filter_image, image_image, Function.comp_def]
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left hc' hA]

end Submission.Obl.br3_averaged_raw_chart_normalization
