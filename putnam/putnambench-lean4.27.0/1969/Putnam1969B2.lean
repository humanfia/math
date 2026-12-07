import Mathlib

open Matrix Filter Topology Set Nat

private lemma putnam_1969_b2_two_subgroups
    (G : Type*) [Group G] (H : Fin 2 → Subgroup G) (hH : ∀ i, H i < ⊤) :
    ⋃ i, (H i : Set G) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  obtain ⟨x, -, hx0⟩ := SetLike.exists_of_lt (hH 0)
  obtain ⟨y, -, hy1⟩ := SetLike.exists_of_lt (hH 1)
  have hmem_top (z : G) : z ∈ ⋃ i, (H i : Set G) := by
    rw [htop]
    simp
  have hx1 : x ∈ H 1 := by
    rcases Set.mem_iUnion.mp (hmem_top x) with ⟨i, hxi⟩
    fin_cases i
    · exact (hx0 hxi).elim
    · simpa using hxi
  have hy0 : y ∈ H 0 := by
    rcases Set.mem_iUnion.mp (hmem_top y) with ⟨i, hyi⟩
    fin_cases i
    · simpa using hyi
    · exact (hy1 hyi).elim
  rcases Set.mem_iUnion.mp (hmem_top (x * y)) with ⟨i, hxyi⟩
  fin_cases i
  · have hx0' : x ∈ H 0 := by
      have : x * y * y⁻¹ ∈ H 0 := (H 0).mul_mem hxyi ((H 0).inv_mem hy0)
      simpa [mul_assoc] using this
    exact hx0 hx0'
  · have hy1' : y ∈ H 1 := by
      have : x⁻¹ * (x * y) ∈ H 1 := (H 1).mul_mem ((H 1).inv_mem hx1) hxyi
      simpa [mul_assoc] using this
    exact hy1 hy1'

abbrev putnam_1969_b2_solution : Prop := False
-- False

private abbrev putnam_1969_b2_G := Multiplicative (ZMod 2 × ZMod 2)

private def putnam_1969_b2_A0 : AddSubgroup (ZMod 2 × ZMod 2) where
  carrier := {x | x.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.2 = 0 at hx
    change y.2 = 0 at hy
    change (x + y).2 = 0
    simp [hx, hy]
  neg_mem' := by
    intro x hx
    change x.2 = 0 at hx
    change (-x).2 = 0
    simp [hx]

private def putnam_1969_b2_A1 : AddSubgroup (ZMod 2 × ZMod 2) where
  carrier := {x | x.1 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.1 = 0 at hx
    change y.1 = 0 at hy
    change (x + y).1 = 0
    simp [hx, hy]
  neg_mem' := by
    intro x hx
    change x.1 = 0 at hx
    change (-x).1 = 0
    simp [hx]

private def putnam_1969_b2_A2 : AddSubgroup (ZMod 2 × ZMod 2) where
  carrier := {x | x.1 = x.2}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.1 = x.2 at hx
    change y.1 = y.2 at hy
    change (x + y).1 = (x + y).2
    simp [hx, hy]
  neg_mem' := by
    intro x hx
    change x.1 = x.2 at hx
    change (-x).1 = (-x).2
    simp [hx]

private def putnam_1969_b2_counterH : Fin 3 → Subgroup putnam_1969_b2_G :=
  ![putnam_1969_b2_A0.toSubgroup, putnam_1969_b2_A1.toSubgroup,
    putnam_1969_b2_A2.toSubgroup]

private lemma putnam_1969_b2_A0_toSubgroup_lt_top :
    putnam_1969_b2_A0.toSubgroup < (⊤ : Subgroup putnam_1969_b2_G) := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hmem : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) ∈ putnam_1969_b2_A0.toSubgroup := by
    rw [htop]
    simp
  rw [Multiplicative.mem_toSubgroup] at hmem
  change (1 : ZMod 2) = 0 at hmem
  norm_num at hmem

private lemma putnam_1969_b2_A1_toSubgroup_lt_top :
    putnam_1969_b2_A1.toSubgroup < (⊤ : Subgroup putnam_1969_b2_G) := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hmem : Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) ∈ putnam_1969_b2_A1.toSubgroup := by
    rw [htop]
    simp
  rw [Multiplicative.mem_toSubgroup] at hmem
  change (1 : ZMod 2) = 0 at hmem
  norm_num at hmem

private lemma putnam_1969_b2_A2_toSubgroup_lt_top :
    putnam_1969_b2_A2.toSubgroup < (⊤ : Subgroup putnam_1969_b2_G) := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hmem : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) ∈ putnam_1969_b2_A2.toSubgroup := by
    rw [htop]
    simp
  rw [Multiplicative.mem_toSubgroup] at hmem
  change (0 : ZMod 2) = 1 at hmem
  norm_num at hmem

private lemma putnam_1969_b2_counterH_lt_top :
    ∀ i, putnam_1969_b2_counterH i < (⊤ : Subgroup putnam_1969_b2_G) := by
  intro i
  fin_cases i <;> simp [putnam_1969_b2_counterH, putnam_1969_b2_A0_toSubgroup_lt_top,
    putnam_1969_b2_A1_toSubgroup_lt_top, putnam_1969_b2_A2_toSubgroup_lt_top]

private lemma putnam_1969_b2_zmod_two_nonzero_eq {a b : ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) :
    a = b := by
  fin_cases a <;> fin_cases b <;> simp at ha hb ⊢

private lemma putnam_1969_b2_counterH_iUnion_eq_top :
    (⋃ i, (putnam_1969_b2_counterH i : Set putnam_1969_b2_G)) = ⊤ := by
  ext x
  constructor
  · intro hx
    simp
  · intro hx
    simp only [Set.mem_iUnion]
    by_cases h2 : (Multiplicative.toAdd x).2 = 0
    · exact ⟨0, by simpa [putnam_1969_b2_counterH, putnam_1969_b2_A0] using h2⟩
    · by_cases h1 : (Multiplicative.toAdd x).1 = 0
      · exact ⟨1, by simpa [putnam_1969_b2_counterH, putnam_1969_b2_A1] using h1⟩
      · have hdiag : (Multiplicative.toAdd x).1 = (Multiplicative.toAdd x).2 :=
          putnam_1969_b2_zmod_two_nonzero_eq h1 h2
        exact ⟨2, by simpa [putnam_1969_b2_counterH, putnam_1969_b2_A2] using hdiag⟩

/--
Show that a finite group can not be the union of two of its proper subgroups. Does the statement remain true if 'two' is replaced by 'three'?
-/
theorem putnam_1969_b2
    (P : ℕ → Prop)
    (P_def : ∀ n, P n ↔ ∀ (G : Type) [Group G] [Finite G],
      ∀ H : Fin n → Subgroup G, (∀ i, H i < ⊤) → ⋃ i, (H i : Set G) < ⊤) :
    P 2 ∧ (P 3 ↔ putnam_1969_b2_solution) :=
  by
  constructor
  · rw [P_def 2]
    intro G _ _ H hH
    exact putnam_1969_b2_two_subgroups G H hH
  · rw [putnam_1969_b2_solution]
    constructor
    · intro hP3
      have hforall := (P_def 3).mp hP3
      have hstrict := hforall putnam_1969_b2_G putnam_1969_b2_counterH
        putnam_1969_b2_counterH_lt_top
      exact (lt_top_iff_ne_top.mp hstrict) putnam_1969_b2_counterH_iUnion_eq_top
    · exact False.elim
