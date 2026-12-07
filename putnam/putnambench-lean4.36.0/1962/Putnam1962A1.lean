import Mathlib

open MeasureTheory

noncomputable section

open Set

private def std3 (i : Fin 3) : Fin 3 → ℝ := fun j => if i = j then 1 else 0

private def fin3Cycle120 : Equiv.Perm (Fin 3) where
  toFun i := ![(2 : Fin 3), 0, 1] i
  invFun i := ![(1 : Fin 3), 2, 0] i
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

private def fin3Cycle201 : Equiv.Perm (Fin 3) where
  toFun i := ![(1 : Fin 3), 2, 0] i
  invFun i := ![(2 : Fin 3), 0, 1] i
  left_inv := by
    intro i
    fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

private lemma std3_extreme_left_notMem
    {p q : Fin 3 → ℝ} (hp1 : 0 < p 1) (hq1 : 0 < q 1) :
    std3 0 ∉ convexHull ℝ ({std3 2, p, q} : Set (Fin 3 → ℝ)) := by
  classical
  intro h
  let U : Finset (Fin 3 → ℝ) := {std3 2, p, q}
  have hU : std3 0 ∈ convexHull ℝ (U : Set (Fin 3 → ℝ)) := by
    simpa [U] using h
  rw [Finset.mem_convexHull'] at hU
  rcases hU with ⟨w, hw_nonneg, _hw_sum, hw_eq⟩
  have hcoord1 := congr_fun hw_eq (1 : Fin 3)
  have hw_p_nonneg : 0 ≤ w p := hw_nonneg p (by simp [U])
  have hw_q_nonneg : 0 ≤ w q := hw_nonneg q (by simp [U])
  have hsumzero : ∑ x ∈ ({p, q} : Finset (Fin 3 → ℝ)), w x * x 1 = 0 := by
    simpa [U, std3] using hcoord1
  have hterm_zero :
      ∀ x ∈ ({p, q} : Finset (Fin 3 → ℝ)), w x * x 1 = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact mul_nonneg hw_p_nonneg hp1.le
      · exact mul_nonneg hw_q_nonneg hq1.le)).mp hsumzero
  have hwp : w p = 0 := by
    have hpzero := hterm_zero p (by simp)
    exact (mul_eq_zero.mp hpzero).resolve_right (ne_of_gt hp1)
  have hwq : w q = 0 := by
    have hqzero := hterm_zero q (by simp)
    exact (mul_eq_zero.mp hqzero).resolve_right (ne_of_gt hq1)
  have hcoord0 := congr_fun hw_eq (0 : Fin 3)
  simp [U, std3, hwp, hwq] at hcoord0

private lemma std3_extreme_right_notMem
    {p q : Fin 3 → ℝ} (hp1 : 0 < p 1) (hq1 : 0 < q 1) :
    std3 2 ∉ convexHull ℝ ({std3 0, p, q} : Set (Fin 3 → ℝ)) := by
  classical
  intro h
  let U : Finset (Fin 3 → ℝ) := {std3 0, p, q}
  have hU : std3 2 ∈ convexHull ℝ (U : Set (Fin 3 → ℝ)) := by
    simpa [U] using h
  rw [Finset.mem_convexHull'] at hU
  rcases hU with ⟨w, hw_nonneg, _hw_sum, hw_eq⟩
  have hcoord1 := congr_fun hw_eq (1 : Fin 3)
  have hw_p_nonneg : 0 ≤ w p := hw_nonneg p (by simp [U])
  have hw_q_nonneg : 0 ≤ w q := hw_nonneg q (by simp [U])
  have hsumzero : ∑ x ∈ ({p, q} : Finset (Fin 3 → ℝ)), w x * x 1 = 0 := by
    simpa [U, std3] using hcoord1
  have hterm_zero :
      ∀ x ∈ ({p, q} : Finset (Fin 3 → ℝ)), w x * x 1 = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg (by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact mul_nonneg hw_p_nonneg hp1.le
      · exact mul_nonneg hw_q_nonneg hq1.le)).mp hsumzero
  have hwp : w p = 0 := by
    have hpzero := hterm_zero p (by simp)
    exact (mul_eq_zero.mp hpzero).resolve_right (ne_of_gt hp1)
  have hwq : w q = 0 := by
    have hqzero := hterm_zero q (by simp)
    exact (mul_eq_zero.mp hqzero).resolve_right (ne_of_gt hq1)
  have hcoord2 := congr_fun hw_eq (2 : Fin 3)
  simp [U, std3, hwp, hwq] at hcoord2

private lemma std3_middle_point_notMem
    {p q : Fin 3 → ℝ}
    (hq0 : 0 < q 0) (hq1 : 0 < q 1)
    (h01 : p 0 / q 0 < p 1 / q 1) :
    p ∉ convexHull ℝ ({std3 0, std3 2, q} : Set (Fin 3 → ℝ)) := by
  classical
  intro h
  let U : Finset (Fin 3 → ℝ) := {std3 0, std3 2, q}
  have hU : p ∈ convexHull ℝ (U : Set (Fin 3 → ℝ)) := by
    simpa [U] using h
  rw [Finset.mem_convexHull'] at hU
  rcases hU with ⟨w, hw_nonneg, _hw_sum, hw_eq⟩
  have hcoord0 := congr_fun hw_eq (0 : Fin 3)
  have hcoord1 := congr_fun hw_eq (1 : Fin 3)
  have hw0_nonneg : 0 ≤ w (std3 0) := hw_nonneg (std3 0) (by simp [U])
  have h02 : std3 0 ≠ std3 2 := by
    intro h
    have := congr_fun h (0 : Fin 3)
    simp [std3] at this
  have hq_ne0 : q ≠ std3 0 := by
    intro h
    have := congr_fun h (1 : Fin 3)
    simp [std3] at this
    linarith
  have hq_ne2 : q ≠ std3 2 := by
    intro h
    have := congr_fun h (1 : Fin 3)
    simp [std3] at this
    linarith
  have hratio : p 0 * q 1 < p 1 * q 0 := by
    have hq0ne : q 0 ≠ 0 := ne_of_gt hq0
    have hq1ne : q 1 ≠ 0 := ne_of_gt hq1
    field_simp [hq0ne, hq1ne] at h01
    nlinarith
  simp [U, std3, h02, hq_ne0.symm, hq_ne2.symm] at hcoord0 hcoord1
  have hle : p 1 * q 0 ≤ p 0 * q 1 := by
    nlinarith [mul_nonneg hw0_nonneg hq1.le]
  nlinarith

private lemma std3_middle_point_notMem'
    {p q : Fin 3 → ℝ}
    (hp1 : 0 < p 1) (hp2 : 0 < p 2)
    (hq1 : 0 < q 1) (hq2 : 0 < q 2)
    (h12 : p 1 / q 1 < p 2 / q 2) :
    q ∉ convexHull ℝ ({std3 0, std3 2, p} : Set (Fin 3 → ℝ)) := by
  classical
  intro h
  let U : Finset (Fin 3 → ℝ) := {std3 0, std3 2, p}
  have hU : q ∈ convexHull ℝ (U : Set (Fin 3 → ℝ)) := by
    simpa [U] using h
  rw [Finset.mem_convexHull'] at hU
  rcases hU with ⟨w, hw_nonneg, _hw_sum, hw_eq⟩
  have hcoord1 := congr_fun hw_eq (1 : Fin 3)
  have hcoord2 := congr_fun hw_eq (2 : Fin 3)
  have hw2_nonneg : 0 ≤ w (std3 2) := hw_nonneg (std3 2) (by simp [U])
  have h02 : std3 0 ≠ std3 2 := by
    intro h
    have := congr_fun h (0 : Fin 3)
    simp [std3] at this
  have hp_ne0 : p ≠ std3 0 := by
    intro h
    have := congr_fun h (1 : Fin 3)
    simp [std3] at this
    linarith
  have hp_ne2 : p ≠ std3 2 := by
    intro h
    have := congr_fun h (1 : Fin 3)
    simp [std3] at this
    linarith
  have hratio : p 1 * q 2 < p 2 * q 1 := by
    have hq1ne : q 1 ≠ 0 := ne_of_gt hq1
    have hq2ne : q 2 ≠ 0 := ne_of_gt hq2
    field_simp [hq1ne, hq2ne] at h12
    nlinarith
  simp [U, std3, h02, hp_ne0.symm, hp_ne2.symm] at hcoord1 hcoord2
  have hle : p 2 * q 1 ≤ p 1 * q 2 := by
    nlinarith [mul_nonneg hw2_nonneg hp1.le]
  nlinarith

private lemma std3_convexIndependent_of_ratio
    {p q : Fin 3 → ℝ}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp2 : 0 < p 2)
    (hq0 : 0 < q 0) (hq1 : 0 < q 1) (hq2 : 0 < q 2)
    (h01 : p 0 / q 0 < p 1 / q 1)
    (h12 : p 1 / q 1 < p 2 / q 2) :
    ConvexIndependent ℝ
      ((↑) : ({std3 0, std3 2, p, q} : Set (Fin 3 → ℝ)) → (Fin 3 → ℝ)) := by
  classical
  rw [convexIndependent_set_iff_notMem_convexHull_diff]
  intro x hx
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · intro h
    exact std3_extreme_left_notMem hp1 hq1
      (convexHull_mono (by intro y hy; simp at hy ⊢; tauto) h)
  · intro h
    exact std3_extreme_right_notMem hp1 hq1
      (convexHull_mono (by intro y hy; simp at hy ⊢; tauto) h)
  · intro h
    exact std3_middle_point_notMem hq0 hq1 h01
      (convexHull_mono (by intro y hy; simp at hy ⊢; tauto) h)
  · intro h
    exact std3_middle_point_notMem' hp1 hp2 hq1 hq2 h12
      (convexHull_mono (by intro y hy; simp at hy ⊢; tauto) h)

private lemma exists_quad_of_four_extreme
    {S : Set (ℝ × ℝ)}
    (hE4 : 4 ≤ ((convexHull ℝ S).extremePoints ℝ).ncard) :
    ∃ T ⊆ S, T.ncard = 4 ∧ ¬∃ t ∈ T, t ∈ convexHull ℝ (T \ {t}) := by
  classical
  let E : Set (ℝ × ℝ) := (convexHull ℝ S).extremePoints ℝ
  obtain ⟨T, _hempty, hTE, hTcard⟩ :=
    Set.exists_subsuperset_card_eq (s := (∅ : Set (ℝ × ℝ))) (t := E) (n := 4)
      (by simp) (by simp) hE4
  have hEsubS : E ⊆ S := by
    intro x hx
    exact extremePoints_convexHull_subset (𝕜 := ℝ) (A := S) hx
  have hTsubS : T ⊆ S := hTE.trans hEsubS
  have hEci : ConvexIndependent ℝ ((↑) : E → (ℝ × ℝ)) :=
    (convex_convexHull ℝ S).convexIndependent_extremePoints
  have hTci : ConvexIndependent ℝ ((↑) : T → (ℝ × ℝ)) :=
    hEci.mono hTE
  have hTnot : ∀ t ∈ T, t ∉ convexHull ℝ (T \ {t}) :=
    convexIndependent_set_iff_notMem_convexHull_diff.mp hTci
  refine ⟨T, hTsubS, hTcard, ?_⟩
  rintro ⟨t, htT, htconv⟩
  exact hTnot t htT htconv

private lemma subset_convexHull_extremePoints_of_finite
    {S : Set (ℝ × ℝ)} (hSfin : S.Finite) :
    S ⊆ convexHull ℝ ((convexHull ℝ S).extremePoints ℝ) := by
  intro x hx
  have hcompact : IsCompact (convexHull ℝ S) := hSfin.isCompact_convexHull ℝ
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have hEsub : (convexHull ℝ S).extremePoints ℝ ⊆ S := by
    intro y hy
    exact extremePoints_convexHull_subset (𝕜 := ℝ) (A := S) hy
  have hclosed : IsClosed (convexHull ℝ ((convexHull ℝ S).extremePoints ℝ)) :=
    (hSfin.subset hEsub).isClosed_convexHull ℝ
  have hkm := closure_convexHull_extremePoints hcompact hconv
  have hxcl : x ∈ closure (convexHull ℝ ((convexHull ℝ S).extremePoints ℝ)) := by
    rw [hkm]
    exact subset_convexHull ℝ S hx
  simpa [hclosed.closure_eq] using hxcl

private lemma collinear_triple_of_mem_convexHull_pair
    {a b x y z : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ ({a, b} : Set (ℝ × ℝ)))
    (hy : y ∈ convexHull ℝ ({a, b} : Set (ℝ × ℝ)))
    (hz : z ∈ convexHull ℝ ({a, b} : Set (ℝ × ℝ))) :
    Collinear ℝ ({x, y, z} : Set (ℝ × ℝ)) := by
  have hxline : x ∈ line[ℝ, a, b] :=
    convexHull_subset_affineSpan ({a, b} : Set (ℝ × ℝ)) hx
  have hyline : y ∈ line[ℝ, a, b] :=
    convexHull_subset_affineSpan ({a, b} : Set (ℝ × ℝ)) hy
  have hzline : z ∈ line[ℝ, a, b] :=
    convexHull_subset_affineSpan ({a, b} : Set (ℝ × ℝ)) hz
  exact collinear_triple_of_mem_affineSpan_pair hxline hyline hzline

private lemma not_extremePoints_ncard_le_two
    {S : Set (ℝ × ℝ)}
    (hS : S.ncard = 5)
    (hnoncol : ∀ s ⊆ S, s.ncard = 3 → ¬Collinear ℝ s) :
    ¬ ((convexHull ℝ S).extremePoints ℝ).ncard ≤ 2 := by
  classical
  let E : Set (ℝ × ℝ) := (convexHull ℝ S).extremePoints ℝ
  have hSfin : S.Finite := Set.finite_of_ncard_ne_zero (by rw [hS]; norm_num)
  have hEsubS : E ⊆ S := by
    intro x hx
    exact extremePoints_convexHull_subset (𝕜 := ℝ) (A := S) hx
  have hEfin : E.Finite := hSfin.subset hEsubS
  have hSsubHullE : S ⊆ convexHull ℝ E := by
    simpa [E] using subset_convexHull_extremePoints_of_finite hSfin
  obtain ⟨x, hxS, y, hyS, z, hzS, hxy, hxz, hyz⟩ :=
    (Set.two_lt_ncard hSfin).mp (by rw [hS]; norm_num)
  have hxyzsubS : ({x, y, z} : Set (ℝ × ℝ)) ⊆ S := by
    intro w hw
    simp at hw
    rcases hw with rfl | rfl | rfl
    · exact hxS
    · exact hyS
    · exact hzS
  have hxyzcard : ({x, y, z} : Set (ℝ × ℝ)).ncard = 3 := by
    rw [Set.ncard_eq_three]
    exact ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hnotxyz : ¬Collinear ℝ ({x, y, z} : Set (ℝ × ℝ)) :=
    hnoncol ({x, y, z} : Set (ℝ × ℝ)) hxyzsubS hxyzcard
  intro hEle2
  have hEle2E : E.ncard ≤ 2 := by
    simpa [E] using hEle2
  have hcases : E.ncard = 0 ∨ E.ncard = 1 ∨ E.ncard = 2 := by omega
  rcases hcases with hE0 | hE1 | hE2
  · have hEempty : E = ∅ := by
      simpa [Set.ncard_eq_zero hEfin] using hE0
    have hxHull := hSsubHullE hxS
    simp [hEempty] at hxHull
  · obtain ⟨a, hEeq⟩ := Set.ncard_eq_one.mp hE1
    have hxEq : x = a := by
      have hxHull := hSsubHullE hxS
      simpa [hEeq] using hxHull
    have hyEq : y = a := by
      have hyHull := hSsubHullE hyS
      simpa [hEeq] using hyHull
    exact hxy (hxEq.trans hyEq.symm)
  · obtain ⟨a, b, _hab, hEeq⟩ := Set.ncard_eq_two.mp hE2
    have hxHull : x ∈ convexHull ℝ ({a, b} : Set (ℝ × ℝ)) := by
      simpa [hEeq] using hSsubHullE hxS
    have hyHull : y ∈ convexHull ℝ ({a, b} : Set (ℝ × ℝ)) := by
      simpa [hEeq] using hSsubHullE hyS
    have hzHull : z ∈ convexHull ℝ ({a, b} : Set (ℝ × ℝ)) := by
      simpa [hEeq] using hSsubHullE hzS
    exact hnotxyz (collinear_triple_of_mem_convexHull_pair hxHull hyHull hzHull)

private lemma not_collinear_of_mem_distinct
    {S : Set (ℝ × ℝ)}
    (hnoncol : ∀ s ⊆ S, s.ncard = 3 → ¬Collinear ℝ s)
    {a b c : ℝ × ℝ}
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
  have hsub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact haS
    · exact hbS
    · exact hcS
  have hcard : ({a, b, c} : Set (ℝ × ℝ)).ncard = 3 := by
    rw [Set.ncard_eq_three]
    exact ⟨a, b, c, hab, hac, hbc, rfl⟩
  exact hnoncol ({a, b, c} : Set (ℝ × ℝ)) hsub hcard

private lemma affineBasis_convexIndependent_of_ratio
    (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) {p q : ℝ × ℝ}
    (hp0 : 0 < b.coord 0 p) (hp1 : 0 < b.coord 1 p) (hp2 : 0 < b.coord 2 p)
    (hq0 : 0 < b.coord 0 q) (hq1 : 0 < b.coord 1 q) (hq2 : 0 < b.coord 2 q)
    (h01 : b.coord 0 p / b.coord 0 q < b.coord 1 p / b.coord 1 q)
    (h12 : b.coord 1 p / b.coord 1 q < b.coord 2 p / b.coord 2 q) :
    ConvexIndependent ℝ
      ((↑) : ({b 0, b 2, p, q} : Set (ℝ × ℝ)) → (ℝ × ℝ)) := by
  classical
  let f : (ℝ × ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) := b.coords
  let C : Set (Fin 3 → ℝ) := {std3 0, std3 2, f p, f q}
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply b.ext_elem
    intro i
    exact congr_fun hxy i
  have hb0 : f (b 0) = std3 0 := by
    ext i
    fin_cases i <;> simp [f, std3]
  have hb2 : f (b 2) = std3 2 := by
    ext i
    fin_cases i <;> simp [f, std3]
  have hCci : ConvexIndependent ℝ ((↑) : C → (Fin 3 → ℝ)) := by
    subst C
    simpa [f, AffineBasis.coords_apply] using
      (std3_convexIndependent_of_ratio
        (p := f p) (q := f q)
        (by simpa [f, AffineBasis.coords_apply] using hp0)
        (by simpa [f, AffineBasis.coords_apply] using hp1)
        (by simpa [f, AffineBasis.coords_apply] using hp2)
        (by simpa [f, AffineBasis.coords_apply] using hq0)
        (by simpa [f, AffineBasis.coords_apply] using hq1)
        (by simpa [f, AffineBasis.coords_apply] using hq2)
        (by simpa [f, AffineBasis.coords_apply] using h01)
        (by simpa [f, AffineBasis.coords_apply] using h12))
  rw [convexIndependent_set_iff_notMem_convexHull_diff]
  intro x hxT hxconv
  have hxC : f x ∈ C := by
    rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hxT
    rcases hxT with rfl | rfl | rfl | rfl
    · simp [C, hb0]
    · simp [C, hb2]
    · simp [C]
    · simp [C]
  have hxcoord : f x ∈ convexHull ℝ (f '' (({b 0, b 2, p, q} : Set (ℝ × ℝ)) \ {x})) := by
    rw [← f.image_convexHull]
    exact ⟨x, hxconv, rfl⟩
  have himage_subset : f '' (({b 0, b 2, p, q} : Set (ℝ × ℝ)) \ {x}) ⊆ C \ {f x} := by
    rintro y ⟨z, hz, rfl⟩
    rcases hz with ⟨hzT, hzx⟩
    constructor
    · rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hzT
      rcases hzT with rfl | rfl | rfl | rfl
      · simp [C, hb0]
      · simp [C, hb2]
      · simp [C]
      · simp [C]
    · intro hfx
      exact hzx (hf_inj hfx)
  exact (convexIndependent_set_iff_notMem_convexHull_diff.mp hCci)
    (f x) hxC (convexHull_mono himage_subset hxcoord)

private lemma coord_zero_mem_line12
    (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) {p : ℝ × ℝ}
    (h0 : b.coord 0 p = 0) : p ∈ affineSpan ℝ ({b 1, b 2} : Set (ℝ × ℝ)) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨b.coord 2 p, ?_⟩
  apply b.ext_elem
  intro i
  fin_cases i
  · rw [AffineMap.apply_lineMap]
    simp [h0]
  · rw [AffineMap.apply_lineMap]
    have hsum := b.sum_coord_apply_eq_one p
    rw [Fin.sum_univ_three] at hsum
    simp [AffineMap.lineMap_apply_module]
    linarith
  · rw [AffineMap.apply_lineMap]
    simp [AffineMap.lineMap_apply_module]

private lemma coord_zero_mem_line02
    (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) {p : ℝ × ℝ}
    (h1 : b.coord 1 p = 0) : p ∈ affineSpan ℝ ({b 0, b 2} : Set (ℝ × ℝ)) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨b.coord 2 p, ?_⟩
  apply b.ext_elem
  intro i
  fin_cases i
  · rw [AffineMap.apply_lineMap]
    have hsum := b.sum_coord_apply_eq_one p
    rw [Fin.sum_univ_three] at hsum
    simp [AffineMap.lineMap_apply_module]
    linarith
  · rw [AffineMap.apply_lineMap]
    simp [h1]
  · rw [AffineMap.apply_lineMap]
    simp [AffineMap.lineMap_apply_module]

private lemma coord_zero_mem_line01
    (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) {p : ℝ × ℝ}
    (h2 : b.coord 2 p = 0) : p ∈ affineSpan ℝ ({b 0, b 1} : Set (ℝ × ℝ)) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨b.coord 1 p, ?_⟩
  apply b.ext_elem
  intro i
  fin_cases i
  · rw [AffineMap.apply_lineMap]
    have hsum := b.sum_coord_apply_eq_one p
    rw [Fin.sum_univ_three] at hsum
    simp [AffineMap.lineMap_apply_module]
    linarith
  · rw [AffineMap.apply_lineMap]
    simp [AffineMap.lineMap_apply_module]
  · rw [AffineMap.apply_lineMap]
    simp [h2]

private lemma coord0_pos_of_mem_convexHull_of_not_collinear
    (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (Set.range b))
    (hnot : ¬ Collinear ℝ ({p, b 1, b 2} : Set (ℝ × ℝ))) :
    0 < b.coord 0 p := by
  have hpnonneg : ∀ i, 0 ≤ b.coord i p := by
    simpa [AffineBasis.convexHull_eq_nonneg_coord] using hp
  have hne : b.coord 0 p ≠ 0 := by
    intro hzero
    exact hnot (collinear_insert_of_mem_affineSpan_pair (coord_zero_mem_line12 b hzero))
  exact lt_of_le_of_ne (hpnonneg 0) hne.symm

private lemma coord1_pos_of_mem_convexHull_of_not_collinear
    (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (Set.range b))
    (hnot : ¬ Collinear ℝ ({p, b 0, b 2} : Set (ℝ × ℝ))) :
    0 < b.coord 1 p := by
  have hpnonneg : ∀ i, 0 ≤ b.coord i p := by
    simpa [AffineBasis.convexHull_eq_nonneg_coord] using hp
  have hne : b.coord 1 p ≠ 0 := by
    intro hzero
    exact hnot (collinear_insert_of_mem_affineSpan_pair (coord_zero_mem_line02 b hzero))
  exact lt_of_le_of_ne (hpnonneg 1) hne.symm

private lemma coord2_pos_of_mem_convexHull_of_not_collinear
    (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (Set.range b))
    (hnot : ¬ Collinear ℝ ({p, b 0, b 1} : Set (ℝ × ℝ))) :
    0 < b.coord 2 p := by
  have hpnonneg : ∀ i, 0 ≤ b.coord i p := by
    simpa [AffineBasis.convexHull_eq_nonneg_coord] using hp
  have hne : b.coord 2 p ≠ 0 := by
    intro hzero
    exact hnot (collinear_insert_of_mem_affineSpan_pair (coord_zero_mem_line01 b hzero))
  exact lt_of_le_of_ne (hpnonneg 2) hne.symm

private lemma ratio01_ne_of_not_collinear
    (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) {p q : ℝ × ℝ}
    (hp0 : 0 < b.coord 0 p) (_hp1 : 0 < b.coord 1 p)
    (hq0 : 0 < b.coord 0 q) (hq1 : 0 < b.coord 1 q)
    (hnot : ¬ Collinear ℝ ({p, q, b 2} : Set (ℝ × ℝ))) :
    b.coord 0 p / b.coord 0 q ≠ b.coord 1 p / b.coord 1 q := by
  intro hratio
  have hline : p ∈ affineSpan ℝ ({q, b 2} : Set (ℝ × ℝ)) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    let r : ℝ := b.coord 0 p / b.coord 0 q
    have hr0 : r * b.coord 0 q = b.coord 0 p := by
      dsimp [r]
      field_simp [ne_of_gt hq0]
    have hr1 : r * b.coord 1 q = b.coord 1 p := by
      have hq0ne : b.coord 0 q ≠ 0 := ne_of_gt hq0
      have hq1ne : b.coord 1 q ≠ 0 := ne_of_gt hq1
      dsimp [r]
      field_simp [hq0ne, hq1ne] at hratio ⊢
      nlinarith
    refine ⟨1 - r, ?_⟩
    apply b.ext_elem
    intro i
    fin_cases i
    · rw [AffineMap.apply_lineMap]
      simp [AffineMap.lineMap_apply_module, hr0]
    · rw [AffineMap.apply_lineMap]
      simp [AffineMap.lineMap_apply_module, hr1]
    · rw [AffineMap.apply_lineMap]
      have hp_sum := b.sum_coord_apply_eq_one p
      have hq_sum := b.sum_coord_apply_eq_one q
      rw [Fin.sum_univ_three] at hp_sum hq_sum
      simp [AffineMap.lineMap_apply_module]
      nlinarith
  exact hnot (collinear_insert_of_mem_affineSpan_pair hline)

private lemma ratio12_ne_of_not_collinear
    (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) {p q : ℝ × ℝ}
    (hp1 : 0 < b.coord 1 p) (_hp2 : 0 < b.coord 2 p)
    (hq1 : 0 < b.coord 1 q) (hq2 : 0 < b.coord 2 q)
    (hnot : ¬ Collinear ℝ ({p, q, b 0} : Set (ℝ × ℝ))) :
    b.coord 1 p / b.coord 1 q ≠ b.coord 2 p / b.coord 2 q := by
  intro hratio
  have hline : p ∈ affineSpan ℝ ({q, b 0} : Set (ℝ × ℝ)) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    let r : ℝ := b.coord 1 p / b.coord 1 q
    have hr1 : r * b.coord 1 q = b.coord 1 p := by
      dsimp [r]
      field_simp [ne_of_gt hq1]
    have hr2 : r * b.coord 2 q = b.coord 2 p := by
      have hq1ne : b.coord 1 q ≠ 0 := ne_of_gt hq1
      have hq2ne : b.coord 2 q ≠ 0 := ne_of_gt hq2
      dsimp [r]
      field_simp [hq1ne, hq2ne] at hratio ⊢
      nlinarith
    refine ⟨1 - r, ?_⟩
    apply b.ext_elem
    intro i
    fin_cases i
    · rw [AffineMap.apply_lineMap]
      have hp_sum := b.sum_coord_apply_eq_one p
      have hq_sum := b.sum_coord_apply_eq_one q
      rw [Fin.sum_univ_three] at hp_sum hq_sum
      simp [AffineMap.lineMap_apply_module]
      nlinarith
    · rw [AffineMap.apply_lineMap]
      simp [AffineMap.lineMap_apply_module, hr1]
    · rw [AffineMap.apply_lineMap]
      simp [AffineMap.lineMap_apply_module, hr2]
  exact hnot (collinear_insert_of_mem_affineSpan_pair hline)

private lemma ratio02_ne_of_not_collinear
    (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) {p q : ℝ × ℝ}
    (hp0 : 0 < b.coord 0 p) (_hp2 : 0 < b.coord 2 p)
    (hq0 : 0 < b.coord 0 q) (hq2 : 0 < b.coord 2 q)
    (hnot : ¬ Collinear ℝ ({p, q, b 1} : Set (ℝ × ℝ))) :
    b.coord 0 p / b.coord 0 q ≠ b.coord 2 p / b.coord 2 q := by
  intro hratio
  have hline : p ∈ affineSpan ℝ ({q, b 1} : Set (ℝ × ℝ)) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    let r : ℝ := b.coord 0 p / b.coord 0 q
    have hr0 : r * b.coord 0 q = b.coord 0 p := by
      dsimp [r]
      field_simp [ne_of_gt hq0]
    have hr2 : r * b.coord 2 q = b.coord 2 p := by
      have hq0ne : b.coord 0 q ≠ 0 := ne_of_gt hq0
      have hq2ne : b.coord 2 q ≠ 0 := ne_of_gt hq2
      dsimp [r]
      field_simp [hq0ne, hq2ne] at hratio ⊢
      nlinarith
    refine ⟨1 - r, ?_⟩
    apply b.ext_elem
    intro i
    fin_cases i
    · rw [AffineMap.apply_lineMap]
      simp [AffineMap.lineMap_apply_module, hr0]
    · rw [AffineMap.apply_lineMap]
      have hp_sum := b.sum_coord_apply_eq_one p
      have hq_sum := b.sum_coord_apply_eq_one q
      rw [Fin.sum_univ_three] at hp_sum hq_sum
      simp [AffineMap.lineMap_apply_module]
      nlinarith
    · rw [AffineMap.apply_lineMap]
      simp [AffineMap.lineMap_apply_module, hr2]
  exact hnot (collinear_insert_of_mem_affineSpan_pair hline)

private lemma exists_quad_of_ordered_basis
    {S : Set (ℝ × ℝ)} (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) {p q : ℝ × ℝ}
    (hb0S : b 0 ∈ S) (hb2S : b 2 ∈ S) (hpS : p ∈ S) (hqS : q ∈ S)
    (h02 : b 0 ≠ b 2) (h0p : b 0 ≠ p) (h0q : b 0 ≠ q)
    (h2p : b 2 ≠ p) (h2q : b 2 ≠ q) (hpq : p ≠ q)
    (hp0 : 0 < b.coord 0 p) (hp1 : 0 < b.coord 1 p) (hp2 : 0 < b.coord 2 p)
    (hq0 : 0 < b.coord 0 q) (hq1 : 0 < b.coord 1 q) (hq2 : 0 < b.coord 2 q)
    (h01 : b.coord 0 p / b.coord 0 q < b.coord 1 p / b.coord 1 q)
    (h12 : b.coord 1 p / b.coord 1 q < b.coord 2 p / b.coord 2 q) :
    ∃ T ⊆ S, T.ncard = 4 ∧ ¬∃ t ∈ T, t ∈ convexHull ℝ (T \ {t}) := by
  classical
  let T : Set (ℝ × ℝ) := {b 0, b 2, p, q}
  have hTsub : T ⊆ S := by
    intro x hx
    simp [T] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hb0S
    · exact hb2S
    · exact hpS
    · exact hqS
  have hTcard : T.ncard = 4 := by
    rw [Set.ncard_eq_four]
    refine ⟨b 0, b 2, p, q, h02, h0p, h0q, h2p, h2q, hpq, rfl⟩
  have hci : ConvexIndependent ℝ ((↑) : T → (ℝ × ℝ)) := by
    simpa [T] using
      affineBasis_convexIndependent_of_ratio b hp0 hp1 hp2 hq0 hq1 hq2 h01 h12
  have hnot : ∀ t ∈ T, t ∉ convexHull ℝ (T \ {t}) :=
    convexIndependent_set_iff_notMem_convexHull_diff.mp hci
  refine ⟨T, hTsub, hTcard, ?_⟩
  rintro ⟨t, htT, htconv⟩
  exact hnot t htT htconv

private lemma exists_quad_of_ordered_reindex
    {S : Set (ℝ × ℝ)} (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ))
    (e : Equiv.Perm (Fin 3)) {p q : ℝ × ℝ}
    (hb0S : b (e.symm 0) ∈ S) (hb2S : b (e.symm 2) ∈ S)
    (hpS : p ∈ S) (hqS : q ∈ S)
    (h02 : b (e.symm 0) ≠ b (e.symm 2))
    (h0p : b (e.symm 0) ≠ p) (h0q : b (e.symm 0) ≠ q)
    (h2p : b (e.symm 2) ≠ p) (h2q : b (e.symm 2) ≠ q) (hpq : p ≠ q)
    (hp0 : 0 < b.coord (e.symm 0) p)
    (hp1 : 0 < b.coord (e.symm 1) p)
    (hp2 : 0 < b.coord (e.symm 2) p)
    (hq0 : 0 < b.coord (e.symm 0) q)
    (hq1 : 0 < b.coord (e.symm 1) q)
    (hq2 : 0 < b.coord (e.symm 2) q)
    (h01 : b.coord (e.symm 0) p / b.coord (e.symm 0) q <
      b.coord (e.symm 1) p / b.coord (e.symm 1) q)
    (h12 : b.coord (e.symm 1) p / b.coord (e.symm 1) q <
      b.coord (e.symm 2) p / b.coord (e.symm 2) q) :
    ∃ T ⊆ S, T.ncard = 4 ∧ ¬∃ t ∈ T, t ∈ convexHull ℝ (T \ {t}) := by
  exact
    exists_quad_of_ordered_basis (S := S) (b.reindex e)
      (by simpa [AffineBasis.reindex_apply] using hb0S)
      (by simpa [AffineBasis.reindex_apply] using hb2S)
      hpS hqS
      (by simpa [AffineBasis.reindex_apply] using h02)
      (by simpa [AffineBasis.reindex_apply] using h0p)
      (by simpa [AffineBasis.reindex_apply] using h0q)
      (by simpa [AffineBasis.reindex_apply] using h2p)
      (by simpa [AffineBasis.reindex_apply] using h2q)
      hpq
      (by simpa [AffineBasis.coord_reindex] using hp0)
      (by simpa [AffineBasis.coord_reindex] using hp1)
      (by simpa [AffineBasis.coord_reindex] using hp2)
      (by simpa [AffineBasis.coord_reindex] using hq0)
      (by simpa [AffineBasis.coord_reindex] using hq1)
      (by simpa [AffineBasis.coord_reindex] using hq2)
      (by simpa [AffineBasis.coord_reindex] using h01)
      (by simpa [AffineBasis.coord_reindex] using h12)

private lemma exists_quad_of_basis_ratios
    {S : Set (ℝ × ℝ)} (b : AffineBasis (Fin 3) ℝ (ℝ × ℝ)) {p q : ℝ × ℝ}
    (hb0S : b 0 ∈ S) (hb1S : b 1 ∈ S) (hb2S : b 2 ∈ S)
    (hpS : p ∈ S) (hqS : q ∈ S)
    (h01v : b 0 ≠ b 1) (h02v : b 0 ≠ b 2) (h12v : b 1 ≠ b 2)
    (h0p : b 0 ≠ p) (h0q : b 0 ≠ q)
    (h1p : b 1 ≠ p) (h1q : b 1 ≠ q)
    (h2p : b 2 ≠ p) (h2q : b 2 ≠ q) (hpq : p ≠ q)
    (hp0 : 0 < b.coord 0 p) (hp1 : 0 < b.coord 1 p) (hp2 : 0 < b.coord 2 p)
    (hq0 : 0 < b.coord 0 q) (hq1 : 0 < b.coord 1 q) (hq2 : 0 < b.coord 2 q)
    (hr01ne : b.coord 0 p / b.coord 0 q ≠ b.coord 1 p / b.coord 1 q)
    (hr12ne : b.coord 1 p / b.coord 1 q ≠ b.coord 2 p / b.coord 2 q)
    (hr02ne : b.coord 0 p / b.coord 0 q ≠ b.coord 2 p / b.coord 2 q) :
    ∃ T ⊆ S, T.ncard = 4 ∧ ¬∃ t ∈ T, t ∈ convexHull ℝ (T \ {t}) := by
  rcases lt_or_gt_of_ne hr01ne with h01 | h10
  · rcases lt_or_gt_of_ne hr12ne with h12 | h21
    · exact
        exists_quad_of_ordered_reindex (S := S) b (Equiv.refl (Fin 3))
          hb0S hb2S hpS hqS h02v h0p h0q h2p h2q hpq
          hp0 hp1 hp2 hq0 hq1 hq2 h01 h12
    · rcases lt_or_gt_of_ne hr02ne with h02 | h20
      · exact
          exists_quad_of_ordered_reindex (S := S) b (Equiv.swap (1 : Fin 3) (2 : Fin 3))
            (by simpa [Equiv.swap_apply_def] using hb0S) (by simpa [Equiv.swap_apply_def] using hb1S) hpS hqS
            (by simpa [Equiv.swap_apply_def] using h01v) (by simpa [Equiv.swap_apply_def] using h0p) (by simpa [Equiv.swap_apply_def] using h0q)
            (by simpa [Equiv.swap_apply_def] using h1p) (by simpa [Equiv.swap_apply_def] using h1q) hpq
            (by simpa [Equiv.swap_apply_def] using hp0) (by simpa [Equiv.swap_apply_def] using hp2) (by simpa [Equiv.swap_apply_def] using hp1)
            (by simpa [Equiv.swap_apply_def] using hq0) (by simpa [Equiv.swap_apply_def] using hq2) (by simpa [Equiv.swap_apply_def] using hq1)
            (by simpa [Equiv.swap_apply_def] using h02) (by simpa [Equiv.swap_apply_def] using h21)
      · exact
          exists_quad_of_ordered_reindex (S := S) b fin3Cycle201
            (by simpa [fin3Cycle201] using hb2S) (by simpa [fin3Cycle201] using hb1S)
            hpS hqS
            (by simpa [fin3Cycle201] using h12v.symm)
            (by simpa [fin3Cycle201] using h2p) (by simpa [fin3Cycle201] using h2q)
            (by simpa [fin3Cycle201] using h1p) (by simpa [fin3Cycle201] using h1q)
            hpq
            (by simpa [fin3Cycle201] using hp2) (by simpa [fin3Cycle201] using hp0)
            (by simpa [fin3Cycle201] using hp1)
            (by simpa [fin3Cycle201] using hq2) (by simpa [fin3Cycle201] using hq0)
            (by simpa [fin3Cycle201] using hq1)
            (by simpa [fin3Cycle201] using h20) (by simpa [fin3Cycle201] using h01)
  · rcases lt_or_gt_of_ne hr02ne with h02 | h20
    · exact
        exists_quad_of_ordered_reindex (S := S) b (Equiv.swap (0 : Fin 3) (1 : Fin 3))
          (by simpa [Equiv.swap_apply_def] using hb1S) (by simpa [Equiv.swap_apply_def] using hb2S) hpS hqS
          (by simpa [Equiv.swap_apply_def] using h12v) (by simpa [Equiv.swap_apply_def] using h1p) (by simpa [Equiv.swap_apply_def] using h1q)
          (by simpa [Equiv.swap_apply_def] using h2p) (by simpa [Equiv.swap_apply_def] using h2q) hpq
          (by simpa [Equiv.swap_apply_def] using hp1) (by simpa [Equiv.swap_apply_def] using hp0) (by simpa [Equiv.swap_apply_def] using hp2)
          (by simpa [Equiv.swap_apply_def] using hq1) (by simpa [Equiv.swap_apply_def] using hq0) (by simpa [Equiv.swap_apply_def] using hq2)
          (by simpa [Equiv.swap_apply_def] using h10) (by simpa [Equiv.swap_apply_def] using h02)
    · rcases lt_or_gt_of_ne hr12ne with h12 | h21
      · exact
          exists_quad_of_ordered_reindex (S := S) b fin3Cycle120
            (by simpa [fin3Cycle120] using hb1S) (by simpa [fin3Cycle120] using hb0S)
            hpS hqS
            (by simpa [fin3Cycle120] using h01v.symm)
            (by simpa [fin3Cycle120] using h1p) (by simpa [fin3Cycle120] using h1q)
            (by simpa [fin3Cycle120] using h0p) (by simpa [fin3Cycle120] using h0q)
            hpq
            (by simpa [fin3Cycle120] using hp1) (by simpa [fin3Cycle120] using hp2)
            (by simpa [fin3Cycle120] using hp0)
            (by simpa [fin3Cycle120] using hq1) (by simpa [fin3Cycle120] using hq2)
            (by simpa [fin3Cycle120] using hq0)
            (by simpa [fin3Cycle120] using h12) (by simpa [fin3Cycle120] using h20)
      · exact
          exists_quad_of_ordered_reindex (S := S) b (Equiv.swap (0 : Fin 3) (2 : Fin 3))
            (by simpa [Equiv.swap_apply_def] using hb2S) (by simpa [Equiv.swap_apply_def] using hb0S) hpS hqS
            (by simpa [Equiv.swap_apply_def] using h02v.symm) (by simpa [Equiv.swap_apply_def] using h2p) (by simpa [Equiv.swap_apply_def] using h2q)
            (by simpa [Equiv.swap_apply_def] using h0p) (by simpa [Equiv.swap_apply_def] using h0q) hpq
            (by simpa [Equiv.swap_apply_def] using hp2) (by simpa [Equiv.swap_apply_def] using hp1) (by simpa [Equiv.swap_apply_def] using hp0)
            (by simpa [Equiv.swap_apply_def] using hq2) (by simpa [Equiv.swap_apply_def] using hq1) (by simpa [Equiv.swap_apply_def] using hq0)
            (by simpa [Equiv.swap_apply_def] using h21) (by simpa [Equiv.swap_apply_def] using h10)

private lemma exists_quad_of_three_extreme
    {S : Set (ℝ × ℝ)}
    (hS : S.ncard = 5)
    (hnoncol : ∀ s ⊆ S, s.ncard = 3 → ¬Collinear ℝ s)
    (hE3 : ((convexHull ℝ S).extremePoints ℝ).ncard = 3) :
    ∃ T ⊆ S, T.ncard = 4 ∧ ¬∃ t ∈ T, t ∈ convexHull ℝ (T \ {t}) := by
  classical
  let E : Set (ℝ × ℝ) := (convexHull ℝ S).extremePoints ℝ
  have hSfin : S.Finite := Set.finite_of_ncard_ne_zero (by rw [hS]; norm_num)
  have hEsubS : E ⊆ S := by
    intro x hx
    exact extremePoints_convexHull_subset (𝕜 := ℝ) (A := S) hx
  have hEfin : E.Finite := hSfin.subset hEsubS
  have hE3E : E.ncard = 3 := by
    simpa [E] using hE3
  have hSsubHullE : S ⊆ convexHull ℝ E := by
    simpa [E] using subset_convexHull_extremePoints_of_finite hSfin
  obtain ⟨A, B, C, hAB, hAC, hBC, hEeq⟩ := Set.ncard_eq_three.mp hE3E
  have hAS : A ∈ S := hEsubS (by simp [hEeq])
  have hBS : B ∈ S := hEsubS (by simp [hEeq])
  have hCS : C ∈ S := hEsubS (by simp [hEeq])
  let D : Set (ℝ × ℝ) := S \ E
  have hDcard : D.ncard = 2 := by
    change (S \ E).ncard = 2
    rw [Set.ncard_diff hEsubS hEfin, hS, hE3E]
  obtain ⟨p, q, hpq, hDeq⟩ := Set.ncard_eq_two.mp hDcard
  have hpD : p ∈ D := by simp [hDeq]
  have hqD : q ∈ D := by simp [hDeq]
  have hpS : p ∈ S := hpD.1
  have hqS : q ∈ S := hqD.1
  have hpnotE : p ∉ E := hpD.2
  have hqnotE : q ∉ E := hqD.2
  have hpA : p ≠ A := by
    intro h
    exact hpnotE (by simp [hEeq, h])
  have hpB : p ≠ B := by
    intro h
    exact hpnotE (by simp [hEeq, h])
  have hpC : p ≠ C := by
    intro h
    exact hpnotE (by simp [hEeq, h])
  have hqA : q ≠ A := by
    intro h
    exact hqnotE (by simp [hEeq, h])
  have hqB : q ≠ B := by
    intro h
    exact hqnotE (by simp [hEeq, h])
  have hqC : q ≠ C := by
    intro h
    exact hqnotE (by simp [hEeq, h])
  let pts : Fin 3 → ℝ × ℝ := ![A, B, C]
  have hABCnot : ¬Collinear ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
    not_collinear_of_mem_distinct hnoncol hAS hBS hCS hAB hAC hBC
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_not_collinear_set]
    simpa [pts] using hABCnot
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) :=
    { toFun := pts
      ind' := hind
      tot' := (hind.affineSpan_eq_top_iff_card_eq_finrank_add_one).2
        (by simp [Module.finrank_prod]) }
  have hb0eq : b 0 = A := rfl
  have hb1eq : b 1 = B := rfl
  have hb2eq : b 2 = C := rfl
  have hRangeB : Set.range b = ({A, B, C} : Set (ℝ × ℝ)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl hb0eq
      · exact Or.inr (Or.inl hb1eq)
      · exact Or.inr (Or.inr hb2eq)
    · intro hx
      simp at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨(0 : Fin 3), hb0eq.symm⟩
      · exact ⟨(1 : Fin 3), hb1eq.symm⟩
      · exact ⟨(2 : Fin 3), hb2eq.symm⟩
  have hb0S : b 0 ∈ S := by rw [hb0eq]; exact hAS
  have hb1S : b 1 ∈ S := by rw [hb1eq]; exact hBS
  have hb2S : b 2 ∈ S := by rw [hb2eq]; exact hCS
  have hb01 : b 0 ≠ b 1 := by rwa [hb0eq, hb1eq]
  have hb02 : b 0 ≠ b 2 := by rwa [hb0eq, hb2eq]
  have hb12 : b 1 ≠ b 2 := by rwa [hb1eq, hb2eq]
  have hb0p : b 0 ≠ p := by rw [hb0eq]; exact hpA.symm
  have hb0q : b 0 ≠ q := by rw [hb0eq]; exact hqA.symm
  have hb1p : b 1 ≠ p := by rw [hb1eq]; exact hpB.symm
  have hb1q : b 1 ≠ q := by rw [hb1eq]; exact hqB.symm
  have hb2p : b 2 ≠ p := by rw [hb2eq]; exact hpC.symm
  have hb2q : b 2 ≠ q := by rw [hb2eq]; exact hqC.symm
  have hpHull : p ∈ convexHull ℝ (Set.range b) := by
    have hpHullE := hSsubHullE hpS
    rw [hRangeB]
    simpa [hEeq] using hpHullE
  have hqHull : q ∈ convexHull ℝ (Set.range b) := by
    have hqHullE := hSsubHullE hqS
    rw [hRangeB]
    simpa [hEeq] using hqHullE
  have hp0 : 0 < b.coord 0 p :=
    coord0_pos_of_mem_convexHull_of_not_collinear b hpHull
      (by
        simpa [hb0eq, hb1eq, hb2eq] using
          not_collinear_of_mem_distinct hnoncol hpS hBS hCS hpB hpC hBC)
  have hp1 : 0 < b.coord 1 p :=
    coord1_pos_of_mem_convexHull_of_not_collinear b hpHull
      (by
        simpa [hb0eq, hb1eq, hb2eq] using
          not_collinear_of_mem_distinct hnoncol hpS hAS hCS hpA hpC hAC)
  have hp2 : 0 < b.coord 2 p :=
    coord2_pos_of_mem_convexHull_of_not_collinear b hpHull
      (by
        simpa [hb0eq, hb1eq, hb2eq] using
          not_collinear_of_mem_distinct hnoncol hpS hAS hBS hpA hpB hAB)
  have hq0 : 0 < b.coord 0 q :=
    coord0_pos_of_mem_convexHull_of_not_collinear b hqHull
      (by
        simpa [hb0eq, hb1eq, hb2eq] using
          not_collinear_of_mem_distinct hnoncol hqS hBS hCS hqB hqC hBC)
  have hq1 : 0 < b.coord 1 q :=
    coord1_pos_of_mem_convexHull_of_not_collinear b hqHull
      (by
        simpa [hb0eq, hb1eq, hb2eq] using
          not_collinear_of_mem_distinct hnoncol hqS hAS hCS hqA hqC hAC)
  have hq2 : 0 < b.coord 2 q :=
    coord2_pos_of_mem_convexHull_of_not_collinear b hqHull
      (by
        simpa [hb0eq, hb1eq, hb2eq] using
          not_collinear_of_mem_distinct hnoncol hqS hAS hBS hqA hqB hAB)
  have hr01ne : b.coord 0 p / b.coord 0 q ≠ b.coord 1 p / b.coord 1 q :=
    ratio01_ne_of_not_collinear b hp0 hp1 hq0 hq1
      (by
        simpa [hb0eq, hb1eq, hb2eq] using
          not_collinear_of_mem_distinct hnoncol hpS hqS hCS hpq hpC hqC)
  have hr12ne : b.coord 1 p / b.coord 1 q ≠ b.coord 2 p / b.coord 2 q :=
    ratio12_ne_of_not_collinear b hp1 hp2 hq1 hq2
      (by
        simpa [hb0eq, hb1eq, hb2eq] using
          not_collinear_of_mem_distinct hnoncol hpS hqS hAS hpq hpA hqA)
  have hr02ne : b.coord 0 p / b.coord 0 q ≠ b.coord 2 p / b.coord 2 q :=
    ratio02_ne_of_not_collinear b hp0 hp2 hq0 hq2
      (by
        simpa [hb0eq, hb1eq, hb2eq] using
          not_collinear_of_mem_distinct hnoncol hpS hqS hBS hpq hpB hqB)
  exact
    exists_quad_of_basis_ratios b hb0S hb1S hb2S hpS hqS hb01 hb02 hb12
      hb0p hb0q hb1p hb1q hb2p hb2q hpq
      hp0 hp1 hp2 hq0 hq1 hq2 hr01ne hr12ne hr02ne

/--
Given five points in a plane, no three of which lie on a straight line, show that some four of these points form the vertices of a convex quadrilateral.
-/
theorem putnam_1962_a1
(S : Set (ℝ × ℝ))
(hS : S.ncard = 5)
(hnoncol : ∀ s ⊆ S, s.ncard = 3 → ¬Collinear ℝ s)
: ∃ T ⊆ S, T.ncard = 4 ∧ ¬∃ t ∈ T, t ∈ convexHull ℝ (T \ {t}) :=
by
  classical
  by_cases hE4 : 4 ≤ ((convexHull ℝ S).extremePoints ℝ).ncard
  · exact exists_quad_of_four_extreme hE4
  · have hnotle2 : ¬ ((convexHull ℝ S).extremePoints ℝ).ncard ≤ 2 :=
      not_extremePoints_ncard_le_two hS hnoncol
    have hE3 : ((convexHull ℝ S).extremePoints ℝ).ncard = 3 := by omega
    exact exists_quad_of_three_extreme hS hnoncol hE3
