import Submission.Obl.br3_rw_critical_endpoint.Coarse
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/Adapted/CoarseCells.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0620; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o151 (br3_rw_ahlfors_preprojection_chart), branch x0553, file Submission/Obl/br3_rw_ahlfors_preprojection_chart/CoarseCells.lean (commit 2754748; own code of session x0553, built on accepted o077). Only the namespace was changed.


/-!
# Cells in one residue class modulo six

The accepted endpoint obligation o077 (`Submission.Obl.br3_rw_critical_endpoint`,
`Cells.lean`) selects grid cells of one residue class modulo four, whose
representatives are more than `3 h` apart. Coarse configurations whose fibres are
realized by *other* points of a cell need incidence width `5 h`, so here the same
selections are made modulo six: distinct cells of one class are more than `5 h`
apart. Also: one residue class of an arbitrary finite set of cell labels.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.Coarse

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_critical_endpoint.Boot
  (cell cellMass cellMass_pos abs_coord0_le_dist abs_coord1_le_dist)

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

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.Coarse
