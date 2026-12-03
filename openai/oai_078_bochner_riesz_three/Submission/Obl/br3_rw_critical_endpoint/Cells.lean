import Mathlib
import Submission.Lib.BR3Incidence

/-!
# Grid cells in the plane

Square cells of side `h`, the separation of cells in one residue class modulo
four, a packing bound for separated sets in the unit box, canonical
representatives of occupied cells, and a pigeonhole selection of occupied cells
of one residue class and one dyadic population.
-/

namespace Submission.Obl.br3_rw_critical_endpoint.Boot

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

lemma far_of_floor_far {h a b : ℝ} (hh : 0 < h) (hfar : 4 ≤ |⌊a / h⌋ - ⌊b / h⌋|) :
    3 * h < |a - b| := by
  have ha1 := Int.floor_le (a / h)
  have ha2 := Int.lt_floor_add_one (a / h)
  have hb1 := Int.floor_le (b / h)
  have hb2 := Int.lt_floor_add_one (b / h)
  have hfar' : (4 : ℝ) ≤ |((⌊a / h⌋ : ℤ) : ℝ) - ((⌊b / h⌋ : ℤ) : ℝ)| := by
    exact_mod_cast hfar
  have hq : 3 < |a / h - b / h| := by
    rcases le_abs'.mp hfar' with hc | hc
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  have h2 : a - b = h * (a / h - b / h) := by field_simp
  rw [h2, abs_mul, abs_of_pos hh]
  nlinarith

/-- Distinct cells in one residue class modulo four are more than `3h` apart. -/
lemma three_lt_dist_of_cells {h : ℝ} (hh : 0 < h) {x y : Plane}
    (hne : cell h x ≠ cell h y)
    (h1 : (cell h x).1 % 4 = (cell h y).1 % 4)
    (h2 : (cell h x).2 % 4 = (cell h y).2 % 4) : 3 * h < dist x y := by
  have hor : (cell h x).1 ≠ (cell h y).1 ∨ (cell h x).2 ≠ (cell h y).2 := by
    by_contra hc
    push Not at hc
    exact hne (Prod.ext hc.1 hc.2)
  rcases hor with hd | hd
  · have hfar : (4 : ℤ) ≤ |(cell h x).1 - (cell h y).1| := by
      rcases lt_or_gt_of_ne hd with hlt | hlt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    exact (far_of_floor_far hh hfar).trans_le (abs_coord0_le_dist x y)
  · have hfar : (4 : ℤ) ≤ |(cell h x).2 - (cell h y).2| := by
      rcases lt_or_gt_of_ne hd with hlt | hlt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    exact (far_of_floor_far hh hfar).trans_le (abs_coord1_le_dist x y)

/-- A residue-class-free form: equal residues of two cells. -/
def SameRes (c c' : ℤ × ℤ) : Prop := c.1 % 4 = c'.1 % 4 ∧ c.2 % 4 = c'.2 % 4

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

/-- Packing: a `δ`-separated set in the box has at most `36/δ^2` points. -/
theorem card_le_of_separated {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (S : Finset Plane)
    (hbox : ∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    (S.card : ℝ) ≤ 36 / δ ^ 2 := by
  classical
  have hh : 0 < δ / 2 := by positivity
  have hinj : Set.InjOn (cell (δ / 2)) S := by
    intro x hx y hy hxy
    by_contra hne
    have := dist_lt_of_cell_eq hh hxy
    have := hsep x hx y hy hne
    linarith
  let a : ℤ := ⌊(-1) / (δ / 2)⌋
  let b : ℤ := ⌊1 / (δ / 2)⌋
  have hsub : S.image (cell (δ / 2)) ⊆ Finset.Icc a b ×ˢ Finset.Icc a b := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hx0 := abs_le.mp (hbox x hx).1
    have hx1 := abs_le.mp (hbox x hx).2
    simp only [Finset.mem_product, Finset.mem_Icc, cell, a, b]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact Int.floor_le_floor (div_le_div_of_nonneg_right hx0.1 hh.le)
    · exact Int.floor_le_floor (div_le_div_of_nonneg_right hx0.2 hh.le)
    · exact Int.floor_le_floor (div_le_div_of_nonneg_right hx1.1 hh.le)
    · exact Int.floor_le_floor (div_le_div_of_nonneg_right hx1.2 hh.le)
  have hcard : S.card ≤ (Finset.Icc a b).card * (Finset.Icc a b).card := by
    rw [← Finset.card_image_of_injOn hinj, ← Finset.card_product]
    exact Finset.card_le_card hsub
  have e1 : (1 : ℝ) / (δ / 2) = 2 / δ := by field_simp
  have e2 : (-1 : ℝ) / (δ / 2) = -(2 / δ) := by field_simp
  have hb' : (b : ℝ) ≤ 2 / δ := by
    simp only [b]; rw [e1]; exact Int.floor_le _
  have ha'' : -(2 / δ) - 1 < (a : ℝ) := by
    simp only [a]; rw [e2]; linarith [Int.lt_floor_add_one (-(2 / δ))]
  have hab : ((Finset.Icc a b).card : ℝ) ≤ 6 / δ := by
    rw [Int.card_Icc]
    have hbnd : ((b + 1 - a : ℤ) : ℝ) ≤ 6 / δ := by
      push_cast
      have : (2 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith
      have : 6 / δ = 2 / δ + 2 / δ + 2 / δ := by ring
      linarith
    rcases le_or_gt 0 (b + 1 - a) with hpos | hneg
    · have : ((b + 1 - a).toNat : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hpos
      rw [this]; exact hbnd
    · have : (b + 1 - a).toNat = 0 := Int.toNat_eq_zero.mpr hneg.le
      rw [this]; simp only [CharP.cast_eq_zero]; positivity
  calc
    (S.card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) * (Finset.Icc a b).card := by
      exact_mod_cast hcard
    _ ≤ (6 / δ) * (6 / δ) := mul_le_mul hab hab (Nat.cast_nonneg _) (by positivity)
    _ = 36 / δ ^ 2 := by ring

/-- The population of the cell of `x` in `S`. -/
noncomputable def cellMass (S : Finset Plane) (h : ℝ) (x : Plane) : ℕ := by
  classical
  exact (S.filter (fun y => cell h y = cell h x)).card

lemma cellMass_pos {S : Finset Plane} {h : ℝ} {x : Plane} (hx : x ∈ S) :
    0 < cellMass S h x := by
  classical
  unfold cellMass
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩

/-- Pigeonhole selection of occupied cells: one residue class modulo four and one
dyadic population range, carrying a `1/(16 J)` share of the set. -/
theorem select_cells (S : Finset Plane) {h : ℝ} (J : ℕ) (hS : S.card < 2 ^ J) :
    ∃ (C : Finset (ℤ × ℤ)) (k : ℕ), C ⊆ S.image (cell h) ∧
      (∀ c ∈ C, 2 ^ k ≤ (S.filter (fun x => cell h x = c)).card ∧
        (S.filter (fun x => cell h x = c)).card < 2 ^ (k + 1)) ∧
      (∀ c ∈ C, ∀ c' ∈ C, SameRes c c') ∧
      (S.card : ℝ) ≤ 16 * J * 2 ^ (k + 1) * C.card := by
  classical
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    refine ⟨∅, 0, by simp, by simp, by simp, ?_⟩
    simp [hS0]
  let f : Plane → ℤ × ℤ × ℕ := fun x =>
    ((cell h x).1 % 4, (cell h x).2 % 4, Nat.log 2 (cellMass S h x))
  let t : Finset (ℤ × ℤ × ℕ) :=
    Finset.Ico (0 : ℤ) 4 ×ˢ (Finset.Ico (0 : ℤ) 4 ×ˢ Finset.range J)
  have hmass_le : ∀ x ∈ S, cellMass S h x ≤ S.card := fun x _ =>
    Finset.card_le_card (Finset.filter_subset _ _)
  have hf : ∀ x ∈ S, f x ∈ t := by
    intro x hx
    simp only [t, f, Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
    refine ⟨⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩,
      ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩, ?_⟩
    exact Nat.log_lt_of_lt_pow (cellMass_pos hx).ne' ((hmass_le x hx).trans_lt hS)
  have ht : t.Nonempty := ⟨(0, 0, 0), by simp [t, hJ]⟩
  have htcard : (t.card : ℝ) = 16 * J := by
    simp only [t, Finset.card_product, Int.card_Ico, Finset.card_range]
    push_cast
    ring
  have hb : t.card • ((S.card : ℝ) / (16 * J)) ≤ (S.card : ℝ) := by
    rw [nsmul_eq_mul, htcard]
    have : (0 : ℝ) < 16 * J := by positivity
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
  · -- every selected fiber is a full cell of `S`
    have hfull : ∀ c ∈ S₀.image (cell h),
        (S₀.filter (fun x => cell h x = c)).card < 2 ^ (v.2.2 + 1) := by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      have hxS := (Finset.mem_filter.mp hx).1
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
    have hv' : (S.card : ℝ) ≤ 16 * J * S₀.card := by
      have : (0 : ℝ) < 16 * J := by positivity
      have := (div_le_iff₀' this).mp hv
      linarith
    calc
      (S.card : ℝ) ≤ 16 * J * S₀.card := hv'
      _ ≤ 16 * J * (2 ^ (v.2.2 + 1) * (S₀.image (cell h)).card) :=
        mul_le_mul_of_nonneg_left hS₀ (by positivity)
      _ = _ := by ring

end Submission.Obl.br3_rw_critical_endpoint.Boot
