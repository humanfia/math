/- Adapted from this LOT tree, o151, session x0553, commit e007368,
Submission/Lib/BR3CoarseBudget/Cells.lean. Original attributions are retained below.
This candidate is not yet in lib; replace with its accepted import when admitted. -/

import Mathlib
import Submission.Lib.BR3Incidence

/-!
# Grid cells for coarse incidence configurations

Adapted from: here:o077

The first part is copied from the accepted endpoint obligation o077
(`Submission.Obl.br3_rw_critical_endpoint`, files `Cells.lean` and `Coarse.lean`): grid cells
of side `h`, canonical representatives of occupied cells, and the cell-counting helpers of its
coarse configuration. The second part (x0553, o151 branch x0553) selects cells modulo six, so
that representatives of distinct selected cells are more than `5 h` apart.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane plane_dist_le plane_dist_sq)

/-- The grid cell of side `h` containing a point. -/
noncomputable def cell (h : ℝ) (x : Plane) : ℤ × ℤ := (⌊x 0 / h⌋, ⌊x 1 / h⌋)

lemma abs_sub_lt_of_floor_div_eq {h a b : ℝ} (hh : 0 < h) (hab : ⌊a / h⌋ = ⌊b / h⌋) :
    |a - b| < h := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hab
  have h2 : a - b = h * (a / h - b / h) := by field_simp
  rw [h2, abs_mul, abs_of_pos hh]
  nlinarith [abs_nonneg (a / h - b / h)]

lemma coord_close_of_cell_eq {h : ℝ} (hh : 0 < h) {x y : Plane}
    (hxy : cell h x = cell h y) : |x 0 - y 0| < h ∧ |x 1 - y 1| < h := by
  simp only [cell, Prod.mk.injEq] at hxy
  exact ⟨abs_sub_lt_of_floor_div_eq hh hxy.1, abs_sub_lt_of_floor_div_eq hh hxy.2⟩

lemma dist_lt_of_cell_eq {h : ℝ} (hh : 0 < h) {x y : Plane}
    (hxy : cell h x = cell h y) : dist x y < 2 * h := by
  have hc := coord_close_of_cell_eq hh hxy
  linarith [plane_dist_le x y]

lemma abs_coord0_le_dist (x y : Plane) : |x 0 - y 0| ≤ dist x y := by
  have hsq := plane_dist_sq x y
  apply abs_le_of_sq_le_sq' _ dist_nonneg |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
  nlinarith [sq_nonneg (x 1 - y 1)]

lemma abs_coord1_le_dist (x y : Plane) : |x 1 - y 1| ≤ dist x y := by
  have hsq := plane_dist_sq x y
  apply abs_le_of_sq_le_sq' _ dist_nonneg |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
  nlinarith [sq_nonneg (x 0 - y 0)]

/-- Canonical representative of an occupied cell. -/
noncomputable def cellRep (V : Finset Plane) (h : ℝ) (c : ℤ × ℤ) : Plane := by
  classical
  exact if hc : ∃ l ∈ V, cell h l = c then hc.choose else 0

lemma cellRep_spec {V : Finset Plane} {h : ℝ} {c : ℤ × ℤ}
    (hc : ∃ l ∈ V, cell h l = c) : cellRep V h c ∈ V ∧ cell h (cellRep V h c) = c := by
  classical
  have h1 : cellRep V h c = hc.choose := by simp [cellRep, hc]
  rw [h1]
  exact hc.choose_spec

lemma cellRep_mem_image {V : Finset Plane} {h : ℝ} {c : ℤ × ℤ}
    (hc : c ∈ V.image (cell h)) : cellRep V h c ∈ V ∧ cell h (cellRep V h c) = c := by
  classical
  obtain ⟨l, hl, hlc⟩ := Finset.mem_image.mp hc
  exact cellRep_spec ⟨l, hl, hlc⟩

/-- The population of the cell of `x` in `S`. -/
noncomputable def cellMass (S : Finset Plane) (h : ℝ) (x : Plane) : ℕ := by
  classical
  exact (S.filter (fun y => cell h y = cell h x)).card

lemma cellMass_pos {S : Finset Plane} {h : ℝ} {x : Plane} (hx : x ∈ S) :
    0 < cellMass S h x := by
  classical
  unfold cellMass
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩

lemma cells_near_card {S : Finset Plane} {h : ℝ} (hh : 0 < h) {C : Finset (ℤ × ℤ)} {k : ℕ}
    (hmass : ∀ c ∈ C, 2 ^ k ≤ (S.filter (fun x => cell h x = c)).card)
    (rep : ℤ × ℤ → Plane) (hrep : ∀ c ∈ C, cell h (rep c) = c)
    (z : Plane) {r : ℝ} (hr : 2 * h ≤ r) :
    ((C.filter (fun c => dist (rep c) z ≤ r)).card : ℝ) * 2 ^ k ≤
      ((S.filter (fun x => dist x z ≤ 2 * r)).card : ℝ) := by
  classical
  set D := C.filter (fun c => dist (rep c) z ≤ r)
  have hdisj : ∀ c ∈ D, ∀ c' ∈ D, c ≠ c' →
      Disjoint (S.filter (fun x => cell h x = c)) (S.filter (fun x => cell h x = c')) := by
    intro c _ c' _ hne
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact hne (h1.symm.trans h2)
  have hsub : D.biUnion (fun c => S.filter (fun x => cell h x = c)) ⊆
      S.filter (fun x => dist x z ≤ 2 * r) := by
    intro x hx
    obtain ⟨c, hc, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxS, hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hcC, hcz⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
    have hd := dist_lt_of_cell_eq hh (hxc.trans (hrep c hcC).symm)
    linarith [dist_triangle x (rep c) z]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard
  calc
    (D.card : ℝ) * 2 ^ k = ∑ _c ∈ D, (2 : ℝ) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ D, ((S.filter (fun x => cell h x = c)).card : ℝ) := by
      apply Finset.sum_le_sum
      intro c hc
      exact_mod_cast hmass c (Finset.mem_filter.mp hc).1
    _ ≤ _ := by exact_mod_cast hcard

lemma card_image_rep {h : ℝ} {C : Finset (ℤ × ℤ)} (rep : ℤ × ℤ → Plane)
    (hrep : ∀ c ∈ C, cell h (rep c) = c) : (C.image rep).card = C.card := by
  classical
  apply Finset.card_image_of_injOn
  intro c hc c' hc' hcc
  rw [← hrep c hc, ← hrep c' hc']
  exact congrArg (cell h) hcc

lemma card_filter_image_le {C : Finset (ℤ × ℤ)} (rep : ℤ × ℤ → Plane) (z : Plane) (r : ℝ) :
    (((C.image rep).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
      ((C.filter (fun c => dist (rep c) z ≤ r)).card : ℝ) := by
  classical
  rw [Finset.filter_image]
  exact_mod_cast Finset.card_image_le

lemma two_rpow_le {u : ℝ} (hu : u ≤ 2) : (2 : ℝ) ^ u ≤ 4 := by
  calc (2 : ℝ) ^ u ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
    _ = 4 := by norm_num

lemma two_rpow_le_two {u : ℝ} (hu : u ≤ 1) : (2 : ℝ) ^ u ≤ 2 := by
  calc (2 : ℝ) ^ u ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu
    _ = 2 := by norm_num

lemma far_of_floor_far6 {h a b : ℝ} (hh : 0 < h) (hfar : 6 ≤ |⌊a / h⌋ - ⌊b / h⌋|) :
    5 * h < |a - b| := by
  have ha1 := Int.floor_le (a / h)
  have ha2 := Int.lt_floor_add_one (a / h)
  have hb1 := Int.floor_le (b / h)
  have hb2 := Int.lt_floor_add_one (b / h)
  have hfar' : (6 : ℝ) ≤ |((⌊a / h⌋ : ℤ) : ℝ) - ((⌊b / h⌋ : ℤ) : ℝ)| := by
    exact_mod_cast hfar
  have hq : 5 < |a / h - b / h| := by
    rcases le_abs'.mp hfar' with hc | hc
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  have h2 : a - b = h * (a / h - b / h) := by field_simp
  rw [h2, abs_mul, abs_of_pos hh]
  nlinarith

/-- Equal residues modulo six of two cell labels. -/
def SameRes6 (c c' : ℤ × ℤ) : Prop := c.1 % 6 = c'.1 % 6 ∧ c.2 % 6 = c'.2 % 6

lemma six_le_abs_of_ne_of_emod {a b : ℤ} (hne : a ≠ b) (hres : a % 6 = b % 6) :
    (6 : ℤ) ≤ |a - b| := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [abs_of_neg (by omega)]; omega
  · rw [abs_of_pos (by omega)]; omega

/-- Distinct cells in one residue class modulo six are more than `5 h` apart. -/
lemma five_lt_dist_of_cells {h : ℝ} (hh : 0 < h) {x y : Plane}
    (hne : cell h x ≠ cell h y) (hres : SameRes6 (cell h x) (cell h y)) :
    5 * h < dist x y := by
  have hor : (cell h x).1 ≠ (cell h y).1 ∨ (cell h x).2 ≠ (cell h y).2 := by
    by_contra hc
    push Not at hc
    exact hne (Prod.ext hc.1 hc.2)
  rcases hor with hd | hd
  · exact (far_of_floor_far6 hh (six_le_abs_of_ne_of_emod hd hres.1)).trans_le
      (abs_coord0_le_dist x y)
  · exact (far_of_floor_far6 hh (six_le_abs_of_ne_of_emod hd hres.2)).trans_le
      (abs_coord1_le_dist x y)

/-- Representatives of distinct labels of one residue class modulo six are more
than `5 h` apart. -/
lemma rep_sep6 {h : ℝ} (hh : 0 < h) {C : Finset (ℤ × ℤ)}
    (hres : ∀ c ∈ C, ∀ c' ∈ C, SameRes6 c c')
    (rep : ℤ × ℤ → Plane) (hrep : ∀ c ∈ C, cell h (rep c) = c) :
    ∀ x ∈ C.image rep, ∀ y ∈ C.image rep, x ≠ y → 5 * h ≤ dist x y := by
  classical
  intro x hx y hy hxy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hy
  have hne : cell h (rep c) ≠ cell h (rep c') := by
    rw [hrep c hc, hrep c' hc']
    intro hcc
    exact hxy (by rw [hcc])
  have hr := hres c hc c' hc'
  rw [← hrep c hc, ← hrep c' hc'] at hr
  exact (five_lt_dist_of_cells hh hne hr).le

/-- The residue map of a cell label modulo six lands in a set of 36 classes. -/
lemma res6_mem (c : ℤ × ℤ) :
    (c.1 % 6, c.2 % 6) ∈ Finset.Ico (0 : ℤ) 6 ×ˢ Finset.Ico (0 : ℤ) 6 := by
  simp only [Finset.mem_product, Finset.mem_Ico]
  exact ⟨⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩,
    ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩⟩

/-- One residue class modulo six of a finite set of labels carries a `1/36` share. -/
lemma select_res6 (K : Finset (ℤ × ℤ)) :
    ∃ K' ⊆ K, (∀ c ∈ K', ∀ c' ∈ K', SameRes6 c c') ∧ (K.card : ℝ) ≤ 36 * K'.card := by
  classical
  let f : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 % 6, c.2 % 6)
  let t : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) 6 ×ˢ Finset.Ico (0 : ℤ) 6
  have hf : ∀ c ∈ K, f c ∈ t := fun c _ => res6_mem c
  have ht : t.Nonempty := ⟨(0, 0), by simp [t]⟩
  have htcard : (t.card : ℝ) = 36 := by
    simp only [t, Finset.card_product, Int.card_Ico]
    norm_num
  have hb : t.card • ((K.card : ℝ) / 36) ≤ (K.card : ℝ) := by
    rw [nsmul_eq_mul, htcard]
    linarith
  obtain ⟨v, -, hv⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hf ht hb
  refine ⟨K.filter (fun c => f c = v), Finset.filter_subset _ _, ?_, ?_⟩
  · intro c hc c' hc'
    have h1 : f c = v := (Finset.mem_filter.mp hc).2
    have h2 : f c' = v := (Finset.mem_filter.mp hc').2
    have h12 : f c = f c' := h1.trans h2.symm
    simp only [f, Prod.mk.injEq] at h12
    exact ⟨h12.1, h12.2⟩
  · have := (div_le_iff₀' (by norm_num : (0 : ℝ) < 36)).mp hv
    linarith

/-- Pigeonhole selection of occupied cells: one residue class modulo six and one
dyadic population range, carrying a `1/(36 J)` share of the set
(the modulus-six form of o077's `select_cells`). -/
theorem select_cells6 (S : Finset Plane) {h : ℝ} (J : ℕ) (hS : S.card < 2 ^ J) :
    ∃ (C : Finset (ℤ × ℤ)) (k : ℕ), C ⊆ S.image (cell h) ∧
      (∀ c ∈ C, 2 ^ k ≤ (S.filter (fun x => cell h x = c)).card ∧
        (S.filter (fun x => cell h x = c)).card < 2 ^ (k + 1)) ∧
      (∀ c ∈ C, ∀ c' ∈ C, SameRes6 c c') ∧
      (S.card : ℝ) ≤ 36 * J * 2 ^ (k + 1) * C.card := by
  classical
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    refine ⟨∅, 0, by simp, by simp, by simp, ?_⟩
    simp [hS0]
  let f : Plane → ℤ × ℤ × ℕ := fun x =>
    ((cell h x).1 % 6, (cell h x).2 % 6, Nat.log 2 (cellMass S h x))
  let t : Finset (ℤ × ℤ × ℕ) :=
    Finset.Ico (0 : ℤ) 6 ×ˢ (Finset.Ico (0 : ℤ) 6 ×ˢ Finset.range J)
  have hmass_le : ∀ x ∈ S, cellMass S h x ≤ S.card := fun x _ =>
    Finset.card_le_card (Finset.filter_subset _ _)
  have hf : ∀ x ∈ S, f x ∈ t := by
    intro x hx
    simp only [t, f, Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
    refine ⟨⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩,
      ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩, ?_⟩
    exact Nat.log_lt_of_lt_pow (cellMass_pos hx).ne' ((hmass_le x hx).trans_lt hS)
  have ht : t.Nonempty := ⟨(0, 0, 0), by simp [t, hJ]⟩
  have htcard : (t.card : ℝ) = 36 * J := by
    simp only [t, Finset.card_product, Int.card_Ico, Finset.card_range]
    push_cast
    ring
  have hb : t.card • ((S.card : ℝ) / (36 * J)) ≤ (S.card : ℝ) := by
    rw [nsmul_eq_mul, htcard]
    have : (0 : ℝ) < 36 * J := by positivity
    rw [mul_div_cancel₀ _ this.ne']
  obtain ⟨v, -, hv⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hf ht hb
  let S₀ := S.filter (fun x => f x = v)
  refine ⟨S₀.image (cell h), v.2.2, ?_, ?_, ?_, ?_⟩
  · exact Finset.image_subset_image (Finset.filter_subset _ _)
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hxS := (Finset.mem_filter.mp hx).1
    have hfx : f x = v := (Finset.mem_filter.mp hx).2
    have hk : Nat.log 2 (cellMass S h x) = v.2.2 := by rw [← hfx]
    have hpos := cellMass_pos (h := h) hxS
    have h1 := Nat.pow_log_le_self 2 hpos.ne'
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (cellMass S h x)
    rw [hk] at h1 h2
    exact ⟨h1, h2⟩
  · intro c hc c' hc'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc'
    have hfx : f x = v := (Finset.mem_filter.mp hx).2
    have hfy : f y = v := (Finset.mem_filter.mp hy).2
    have hxy : f x = f y := hfx.trans hfy.symm
    simp only [f, Prod.mk.injEq] at hxy
    exact ⟨hxy.1, hxy.2.1⟩
  · have hfull : ∀ c ∈ S₀.image (cell h),
        (S₀.filter (fun x => cell h x = c)).card < 2 ^ (v.2.2 + 1) := by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      have hfx : f x = v := (Finset.mem_filter.mp hx).2
      have hk : Nat.log 2 (cellMass S h x) = v.2.2 := by rw [← hfx]
      have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (cellMass S h x)
      rw [hk] at h2
      calc
        (S₀.filter (fun y => cell h y = cell h x)).card ≤ cellMass S h x := by
          unfold cellMass
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        _ < _ := h2
    have hS₀ : (S₀.card : ℝ) ≤ 2 ^ (v.2.2 + 1) * (S₀.image (cell h)).card := by
      rw [Finset.card_eq_sum_card_image (cell h) S₀]
      push_cast
      calc
        (∑ c ∈ S₀.image (cell h), ((S₀.filter (fun x => cell h x = c)).card : ℝ)) ≤
            ∑ _c ∈ S₀.image (cell h), (2 : ℝ) ^ (v.2.2 + 1) := by
          apply Finset.sum_le_sum
          intro c hc
          exact_mod_cast (hfull c hc).le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hv' : (S.card : ℝ) ≤ 36 * J * S₀.card := by
      have : (0 : ℝ) < 36 * J := by positivity
      have := (div_le_iff₀' this).mp hv
      linarith
    calc
      (S.card : ℝ) ≤ 36 * J * S₀.card := hv'
      _ ≤ 36 * J * (2 ^ (v.2.2 + 1) * (S₀.image (cell h)).card) :=
        mul_le_mul_of_nonneg_left hS₀ (by positivity)
      _ = _ := by ring

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse
