import Submission.Obl.br3_rw_local_strip_abc_exclusion.Model
import Submission.Obl.br3_weighted_graph_separation.Grid
import Submission.Obl.br3_isotropic_grid_projections.Counting

set_option autoImplicit false

namespace Submission.Obl.br3_rw_local_strip_abc_exclusion

open Finset

/-- Points of `P` in coordinate cells meeting `Y`. -/
noncomputable def nearCells (r : ℝ) (Y P : Finset E2) : Finset E2 := by
  classical
  exact P.filter (fun x => cellOf r x ∈ Y.image (cellOf r))

/-- A cell meeting the anchor strip is contained in five neighboring anchor strips. -/
theorem nearCells_projection {r u : ℝ} {i : ℤ} (hr : 0 < r)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (Y P : Finset E2)
    (hY : ∀ y ∈ Y, ⌊(y 1 - u * y 0) / r⌋ = i)
    {x : E2} (hx : x ∈ nearCells r Y P) :
    (i : ℝ) - 2 ≤ (x 1 - u * x 0) / r ∧
      (x 1 - u * x 0) / r < (i : ℝ) + 3 := by
  classical
  obtain ⟨hxP, hxcell⟩ := mem_filter.mp hx
  obtain ⟨y, hy, hxy⟩ := mem_image.mp hxcell
  have h0 := Submission.Obl.br3_weighted_graph_separation.scalarCell_close hr (congrFun hxy 0)
  have h1 := Submission.Obl.br3_weighted_graph_separation.scalarCell_close hr (congrFun hxy 1)
  have hf := Int.floor_le ((y 1 - u * y 0) / r)
  have hf' := Int.lt_floor_add_one ((y 1 - u * y 0) / r)
  rw [hY y hy] at hf hf'
  rw [abs_lt] at h0 h1
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 := hu.2
  have hm := mul_le_mul_of_nonneg_left (le_of_lt h0.2) hu0
  have hm' := mul_le_mul_of_nonneg_left (le_of_lt h0.1) hu0
  have hur : u*r ≤ r := by nlinarith only [mul_le_mul_of_nonneg_right hu1 hr.le]
  have hproj : -2 * r < (x 1 - u * x 0) - (y 1 - u * y 0) ∧
      (x 1 - u * x 0) - (y 1 - u * y 0) < 2 * r := by
    constructor <;> nlinarith only [h1.1, h1.2, hm, hm', hur]
  constructor
  · rw [le_div_iff₀ hr]
    have hf := (le_div_iff₀ hr).mp hf
    nlinarith [hproj.1]
  · rw [div_lt_iff₀ hr]
    have hf' := (div_lt_iff₀ hr).mp hf'
    nlinarith [hproj.2]

theorem nearCells_coarse {r u : ℝ} {i : ℤ} (hr : 0 < r)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (Y P : Finset E2)
    (hY : ∀ y ∈ Y, ⌊(y 1 - u * y 0) / r⌋ = i)
    {x : E2} (hx : x ∈ nearCells r Y P) :
    ⌊(x 1 - u * x 0) / r⌋ ∈ Icc (i - 2) (i + 2) := by
  have h := nearCells_projection hr hu Y P hY hx
  rw [mem_Icc]
  constructor
  · apply Int.le_floor.mpr
    push_cast
    exact h.1
  · apply Int.floor_le_iff.mpr
    push_cast
    linarith [h.2]

/-- Nearby lower directions meet six neighboring coarse strips. -/
theorem nearCells_coarse_near {r u v : ℝ} {i : ℤ} (hr : 0 < r)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (u-r) u)
    (Y P : Finset E2) (hP : ∀ x ∈ P, x 0 ∈ Set.Icc (0 : ℝ) 1)
    (hY : ∀ y ∈ Y, ⌊(y 1 - u * y 0) / r⌋ = i)
    {x : E2} (hx : x ∈ nearCells r Y P) :
    ⌊(x 1 - v * x 0) / r⌋ ∈ Icc (i - 2) (i + 3) := by
  have h := nearCells_projection hr hu Y P hY hx
  have hbox := hP x (mem_filter.mp hx).1
  have hdiff : 0 ≤ (u - v) * x 0 ∧ (u - v) * x 0 ≤ r := by
    constructor
    · exact mul_nonneg (sub_nonneg.mpr hv.2) hbox.1
    · have h := mul_le_mul (show u-v ≤ r by linarith [hv.1]) hbox.2 hbox.1 hr.le
      simpa only [mul_one] using h
  have hid : x 1 - v * x 0 = x 1 - u * x 0 + (u-v)*x 0 := by ring
  rw [mem_Icc]
  constructor
  · apply Int.le_floor.mpr
    rw [le_div_iff₀ hr, hid]
    have hlo := (le_div_iff₀ hr).mp h.1
    push_cast
    nlinarith [hdiff.1]
  · apply Int.floor_le_iff.mpr
    rw [div_lt_iff₀ hr, hid]
    have hhi := (div_lt_iff₀ hr).mp h.2
    push_cast
    nlinarith [hdiff.2]

/-- Sum the uniform fine-bin bound over a fixed finite set of coarse strips. -/
theorem fine_card_le_strips (S P : Finset E2) (hSP : S ⊆ P) (r u T : ℝ)
    (J : Finset ℤ)
    (hJ : ∀ x ∈ S, ⌊(x 1-u*x 0)/r⌋ ∈ J)
    (hP : ∀ j : ℤ, (((P.filter (fun x => ⌊(x 1-u*x 0)/r⌋ = j)).image
      (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ) ≤ T) (hT : 0 ≤ T) :
    ((S.image (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ) ≤ J.card * T := by
  classical
  have h := Submission.Obl.br3_isotropic_grid_projections.image_card_le_of_fibers S
    (fun x => ⌊(x 1-u*x 0)/(r*r)⌋) (fun x => ⌊(x 1-u*x 0)/r⌋)
    (fun j => le_trans (by
      exact_mod_cast card_le_card (image_subset_image (filter_subset_filter _ hSP))) (hP j))
  have hcard : ((S.image (fun x => ⌊(x 1-u*x 0)/r⌋)).card : ℝ) ≤ J.card := by
    exact_mod_cast card_le_card (image_subset_iff.mpr hJ)
  exact h.trans (by nlinarith)

/-- The larger anchor fine-bin set has at most `15 T` elements. -/
theorem nearCells_abc_card {r u : ℝ} {i : ℤ} (hr : 0 < r)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (Y P : Finset E2) (T : ℝ) (hT : 0 ≤ T)
    (hY : ∀ y ∈ Y, ⌊(y 1-u*y 0)/r⌋ = i)
    (hP : ∀ j : ℤ, (((P.filter (fun x => ⌊(x 1-u*x 0)/r⌋ = j)).image
      (fun x => ⌊(x 1-u*x 0)/(r*r)⌋)).card : ℝ) ≤ T) :
    (((nearCells r Y P).image (abcPoint r u (i-2))).card : ℝ) ≤ 15*T := by
  rw [card_abcPoint_eq hr]
  have h1 := card_pidx_le (w := u) (j := i-2) hr (nearCells r Y P)
  have h2 := fine_card_le_strips (nearCells r Y P) P (filter_subset _ _) r u T
    (Icc (i-2) (i+2)) (fun x hx => nearCells_coarse hr hu Y P hY hx) hP hT
  have hc : (Icc (i-2) (i+2)).card = 5 := by rw [Int.card_Icc]; omega
  rw [hc] at h2
  norm_num at h2
  linarith

/-- All rescaled fine offsets lie in the unit interval. -/
theorem nearCells_abc_mem {r u : ℝ} {i : ℤ} (hr : 0 < r)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (Y P : Finset E2)
    (hY : ∀ y ∈ Y, ⌊(y 1-u*y 0)/r⌋ = i)
    {x : E2} (hx : x ∈ nearCells r Y P) :
    abcPoint r u (i-2) x / 10 ∈ Set.Icc (0 : ℝ) 1 := by
  have h := nearCells_projection hr hu Y P hY hx
  have hoff : 0 ≤ (x 1-u*x 0-((i-2 : ℤ) : ℝ)*r)/r ∧
      (x 1-u*x 0-((i-2 : ℤ) : ℝ)*r)/r < 5 := by
    have hid : (x 1-u*x 0-((i-2 : ℤ) : ℝ)*r)/r = (x 1-u*x 0)/r - (i:ℝ) + 2 := by
      push_cast
      field_simp
      ring
    rw [hid]
    constructor <;> linarith [h.1, h.2]
  have hp0 : 0 ≤ pidx r u (i-2) x :=
    Int.floor_nonneg.mpr (div_nonneg hoff.1 hr.le)
  have hp1 := Int.floor_le ((x 1-u*x 0-((i-2 : ℤ) : ℝ)*r)/r/r)
  have ha0 : 0 ≤ abcPoint r u (i-2) x :=
    mul_nonneg (by exact_mod_cast hp0) hr.le
  have ha1 : abcPoint r u (i-2) x < 5 := by
    unfold abcPoint pidx
    have hid : (x 1-u*x 0-((i-2 : ℤ) : ℝ)*r)/r/r*r = (x 1-u*x 0-((i-2 : ℤ) : ℝ)*r)/r := by field_simp
    have hp1 := mul_le_mul_of_nonneg_right hp1 hr.le
    rw [hid] at hp1
    exact hp1.trans_lt hoff.2
  exact ⟨by positivity, by linarith⟩

end Submission.Obl.br3_rw_local_strip_abc_exclusion
