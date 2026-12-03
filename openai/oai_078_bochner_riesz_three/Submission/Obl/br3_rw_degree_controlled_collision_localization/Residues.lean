import Submission.Obl.br3_rw_degree_controlled_collision_localization.Interfaces

/- Adapted from LOT o151/x0553, CoarseCells.lean (modulo-six cell selection). -/
set_option autoImplicit false
namespace Submission.Obl.br3_rw_degree_controlled_collision_localization
open Submission.Lib.BR3TwoSided (cells)
open Submission.Lib.BR3TwoSided.Cells (abs_coord0_le_dist abs_coord1_le_dist)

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
    (hne : cells h x ≠ cells h y) (hres : SameRes6 (cells h x) (cells h y)) :
    5 * h < dist x y := by
  have hor : (cells h x).1 ≠ (cells h y).1 ∨ (cells h x).2 ≠ (cells h y).2 := by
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
    (rep : ℤ × ℤ → Plane) (hrep : ∀ c ∈ C, cells h (rep c) = c) :
    ∀ x ∈ C.image rep, ∀ y ∈ C.image rep, x ≠ y → 5 * h ≤ dist x y := by
  classical
  intro x hx y hy hxy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hy
  have hne : cells h (rep c) ≠ cells h (rep c') := by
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


end Submission.Obl.br3_rw_degree_controlled_collision_localization
