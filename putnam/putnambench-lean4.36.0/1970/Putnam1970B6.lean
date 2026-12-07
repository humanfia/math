import Mathlib

open Metric Set EuclideanGeometry Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal Pointwise

set_option maxHeartbeats 1200000

@[simp] private lemma putnam_1970_b6_zmod4_one_add_one : (1 : ZMod 4) + 1 = 2 := by decide
@[simp] private lemma putnam_1970_b6_zmod4_two_add_one : (2 : ZMod 4) + 1 = 3 := by decide
@[simp] private lemma putnam_1970_b6_zmod4_three_add_one : (3 : ZMod 4) + 1 = 0 := by decide
@[simp] private lemma putnam_1970_b6_zmod4_one_add_two : (1 : ZMod 4) + 2 = 3 := by decide
@[simp] private lemma putnam_1970_b6_zmod4_one_add_three : (1 : ZMod 4) + 3 = 0 := by decide
@[simp] private lemma putnam_1970_b6_zmod4_two_add_two : (2 : ZMod 4) + 2 = 0 := by decide
@[simp] private lemma putnam_1970_b6_zmod4_two_add_three : (2 : ZMod 4) + 3 = 1 := by decide
@[simp] private lemma putnam_1970_b6_zmod4_three_add_two : (3 : ZMod 4) + 2 = 1 := by decide
@[simp] private lemma putnam_1970_b6_zmod4_three_add_three : (3 : ZMod 4) + 3 = 2 := by decide

private lemma putnam_1970_b6_zmod4_range_eq_insert {P : Type*} (L : ZMod 4 → P) :
    {L i | i : ZMod 4} = ({L 0, L 1, L 2, L 3} : Set P) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private lemma putnam_1970_b6_mem_convexHull_quad_cycle1
    {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∈ convexHull ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) :
    X ∈ convexHull ℝ ({B, C, D, A} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hset :
      ({B, C, D, A} : Set (EuclideanSpace ℝ (Fin 2))) =
        ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  simpa [hset] using hX

private lemma putnam_1970_b6_mem_convexHull_quad_cycle2
    {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∈ convexHull ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) :
    X ∈ convexHull ℝ ({C, D, A, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
  exact putnam_1970_b6_mem_convexHull_quad_cycle1
    (putnam_1970_b6_mem_convexHull_quad_cycle1 hX)

private lemma putnam_1970_b6_mem_convexHull_quad_cycle3
    {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∈ convexHull ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) :
    X ∈ convexHull ℝ ({D, A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  exact putnam_1970_b6_mem_convexHull_quad_cycle1
    (putnam_1970_b6_mem_convexHull_quad_cycle2 hX)

private lemma putnam_1970_b6_mem_frontier_convexHull_quad_cycle1
    {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∈ frontier (convexHull ℝ
      ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))) :
    X ∈ frontier (convexHull ℝ
      ({B, C, D, A} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hset :
      ({B, C, D, A} : Set (EuclideanSpace ℝ (Fin 2))) =
        ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  simpa [hset] using hX

private lemma putnam_1970_b6_mem_frontier_convexHull_quad_cycle2
    {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∈ frontier (convexHull ℝ
      ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))) :
    X ∈ frontier (convexHull ℝ
      ({C, D, A, B} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  exact putnam_1970_b6_mem_frontier_convexHull_quad_cycle1
    (putnam_1970_b6_mem_frontier_convexHull_quad_cycle1 hX)

private lemma putnam_1970_b6_mem_frontier_convexHull_quad_cycle3
    {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∈ frontier (convexHull ℝ
      ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))) :
    X ∈ frontier (convexHull ℝ
      ({D, A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  exact putnam_1970_b6_mem_frontier_convexHull_quad_cycle1
    (putnam_1970_b6_mem_frontier_convexHull_quad_cycle2 hX)

private lemma putnam_1970_b6_first_ne_second_of_ncard_quad
    {α : Type*} {A B C D : α} {S : Set α}
    (hS : S = {A, B, C, D}) (hcard : S.ncard = 4) : A ≠ B := by
  have hquad : ({A, B, C, D} : Set α).ncard = 4 := by
    simpa [hS] using hcard
  intro hAB
  have hsub : ({A, B, C, D} : Set α) ⊆ ({B, C, D} : Set α) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl hAB
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hle3 : ({B, C, D} : Set α).ncard ≤ 3 := by
    calc
      ({B, C, D} : Set α).ncard ≤ ({C, D} : Set α).ncard + 1 := by
        exact Set.ncard_insert_le B ({C, D} : Set α)
      _ ≤ 2 + 1 := by
        gcongr
        calc
          ({C, D} : Set α).ncard ≤ ({D} : Set α).ncard + 1 := by
            exact Set.ncard_insert_le C ({D} : Set α)
          _ ≤ 1 + 1 := by
            gcongr
            simp
          _ = 2 := by norm_num
      _ = 3 := by norm_num
  have hle : ({A, B, C, D} : Set α).ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub).trans hle3
  omega

private lemma putnam_1970_b6_ncard_triple_eq_three
    {α : Type*} {A B C : α} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ({A, B, C} : Set α).ncard = 3 := by
  have hA : A ∉ ({B, C} : Set α) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hAB, hAC⟩
  have hB : B ∉ ({C} : Set α) := by
    simpa using hBC
  rw [Set.ncard_insert_of_notMem hA, Set.ncard_insert_of_notMem hB, Set.ncard_singleton]

private lemma putnam_1970_b6_collinear_left_mem_line
    {P : Type*} [MetricSpace P] [NormedAddTorsor (EuclideanSpace ℝ (Fin 2)) P]
    {I A B : P} (hcol : Collinear ℝ ({I, A, B} : Set P)) (hAB : A ≠ B) :
    I ∈ line[ℝ, A, B] := by
  exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAB

private lemma putnam_1970_b6_areaForm_eq_zero_of_mem_line
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∈ line[ℝ, A, B]) :
    Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (X -ᵥ A) = 0 := by
  have hdir : X -ᵥ A ∈ (line[ℝ, A, B]).direction :=
    AffineSubspace.vsub_mem_direction hX (left_mem_affineSpan_pair ℝ A B)
  rw [direction_affineSpan, vectorSpan_pair_rev] at hdir
  rcases Submodule.mem_span_singleton.mp hdir with ⟨c, hc⟩
  rw [← hc, map_smul, Orientation.areaForm_apply_self, smul_zero]

private lemma putnam_1970_b6_areaForm_eq_norm_mul_norm_mul_sin_oangle
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {x y : EuclideanSpace ℝ (Fin 2)} :
    Module.Oriented.positiveOrientation.areaForm x y =
      ‖x‖ * ‖y‖ *
        Real.Angle.sin (Module.Oriented.positiveOrientation.oangle x y) := by
  rw [Orientation.oangle, Real.Angle.sin_coe]
  rw [← Module.Oriented.positiveOrientation.norm_kahler x y]
  rw [Complex.norm_mul_sin_arg]
  rw [Orientation.kahler_apply_apply]
  simp

private lemma putnam_1970_b6_oangle_sign_eq_sign_areaForm
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {x y : EuclideanSpace ℝ (Fin 2)} :
    (Module.Oriented.positiveOrientation.oangle x y).sign =
      SignType.sign (Module.Oriented.positiveOrientation.areaForm x y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.Angle.sign]
  rw [putnam_1970_b6_areaForm_eq_norm_mul_norm_mul_sin_oangle]
  rw [sign_mul]
  have hpos : 0 < ‖x‖ * ‖y‖ :=
    mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  rw [sign_eq_one_iff.mpr hpos]
  simp

private lemma putnam_1970_b6_oangle_sign_ne_zero_of_areaForm_ne_zero
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {x y : EuclideanSpace ℝ (Fin 2)}
    (harea : Module.Oriented.positiveOrientation.areaForm x y ≠ 0) :
    (Module.Oriented.positiveOrientation.oangle x y).sign ≠ 0 := by
  rw [putnam_1970_b6_oangle_sign_eq_sign_areaForm]
  exact (sign_eq_zero_iff.not).2 harea

private lemma putnam_1970_b6_oangle_sign_eq_of_areaForm_product_pos
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {x y z w : EuclideanSpace ℝ (Fin 2)}
    (hprod :
      0 <
        Module.Oriented.positiveOrientation.areaForm x y *
          Module.Oriented.positiveOrientation.areaForm z w) :
    (Module.Oriented.positiveOrientation.oangle x y).sign =
      (Module.Oriented.positiveOrientation.oangle z w).sign := by
  rw [putnam_1970_b6_oangle_sign_eq_sign_areaForm,
    putnam_1970_b6_oangle_sign_eq_sign_areaForm]
  rcases mul_pos_iff.mp hprod with hpos | hneg
  · rw [sign_eq_one_iff.mpr hpos.1, sign_eq_one_iff.mpr hpos.2]
  · rw [sign_eq_neg_one_iff.mpr hneg.1, sign_eq_neg_one_iff.mpr hneg.2]

private lemma putnam_1970_b6_areaForm_cycle
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C : EuclideanSpace ℝ (Fin 2)} :
    Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) =
      Module.Oriented.positiveOrientation.areaForm (C -ᵥ B) (A -ᵥ B) := by
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  calc
    ω (B -ᵥ A) (C -ᵥ A) = -ω (C -ᵥ A) (B -ᵥ A) := by
      rw [Orientation.areaForm_swap]
    _ = -ω ((C -ᵥ B) + (B -ᵥ A)) (B -ᵥ A) := by
      rw [vsub_add_vsub_cancel]
    _ = -(ω (C -ᵥ B) (B -ᵥ A) + ω (B -ᵥ A) (B -ᵥ A)) := by
      simp
    _ = -ω (C -ᵥ B) (B -ᵥ A) := by
      rw [Orientation.areaForm_apply_self]
      ring
    _ = ω (C -ᵥ B) (A -ᵥ B) := by
      have hAB : A -ᵥ B = -(B -ᵥ A) := by simp
      rw [hAB, map_neg]

private lemma putnam_1970_b6_areaForm_reverse_side
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C : EuclideanSpace ℝ (Fin 2)} :
    Module.Oriented.positiveOrientation.areaForm (A -ᵥ B) (C -ᵥ B) =
      -Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) := by
  calc
    Module.Oriented.positiveOrientation.areaForm (A -ᵥ B) (C -ᵥ B) =
        Module.Oriented.positiveOrientation.areaForm (C -ᵥ A) (B -ᵥ A) := by
      simpa using
        (putnam_1970_b6_areaForm_cycle (A := B) (B := A) (C := C))
    _ = -Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) := by
      rw [Orientation.areaForm_swap]

private lemma putnam_1970_b6_areaForm_reverse_side_product
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C X : EuclideanSpace ℝ (Fin 2)} :
    Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) *
        Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (X -ᵥ A) =
      Module.Oriented.positiveOrientation.areaForm (A -ᵥ B) (C -ᵥ B) *
        Module.Oriented.positiveOrientation.areaForm (A -ᵥ B) (X -ᵥ B) := by
  rw [putnam_1970_b6_areaForm_reverse_side (A := A) (B := B) (C := C),
    putnam_1970_b6_areaForm_reverse_side (A := A) (B := B) (C := X)]
  ring

private lemma putnam_1970_b6_mul_pos_of_same_reference_products
    {x y α β : ℝ} (hxα : 0 < x * α) (hyβ : 0 < y * β)
    (hαβ : 0 < α * β) :
    0 < x * y := by
  nlinarith [mul_pos hxα hyβ, mul_pos hαβ hαβ]

private lemma putnam_1970_b6_abs_pair_eq_abs_quad_of_signed_sum_and_same_sign
    {p q a b c d : ℝ}
    (hsum : p + q = a + b + c + d)
    (hpq : 0 < p * q) (hpa : 0 < p * a) (hpb : 0 < p * b)
    (hpc : 0 < p * c) (hpd : 0 < p * d) :
    |p| + |q| = |a| + |b| + |c| + |d| := by
  have hpne : p ≠ 0 := by
    intro hp
    rw [hp, zero_mul] at hpq
    exact (lt_irrefl (0 : ℝ)) hpq
  by_cases hp : 0 < p
  · have hq : 0 < q := by nlinarith
    have ha : 0 < a := by nlinarith
    have hb : 0 < b := by nlinarith
    have hc : 0 < c := by nlinarith
    have hd : 0 < d := by nlinarith
    rw [abs_of_pos hp, abs_of_pos hq, abs_of_pos ha, abs_of_pos hb,
      abs_of_pos hc, abs_of_pos hd]
    linarith
  · have hpneg : p < 0 := lt_of_le_of_ne (le_of_not_gt hp) hpne
    have hq : q < 0 := by nlinarith
    have ha : a < 0 := by nlinarith
    have hb : b < 0 := by nlinarith
    have hc : c < 0 := by nlinarith
    have hd : d < 0 := by nlinarith
    rw [abs_of_neg hpneg, abs_of_neg hq, abs_of_neg ha, abs_of_neg hb,
      abs_of_neg hc, abs_of_neg hd]
    linarith

private lemma putnam_1970_b6_areaForm_swap
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    (v w : EuclideanSpace ℝ (Fin 2)) :
    Module.Oriented.positiveOrientation.areaForm v w =
      -Module.Oriented.positiveOrientation.areaForm w v := by
  exact Orientation.areaForm_swap (o := Module.Oriented.positiveOrientation) v w

private lemma putnam_1970_b6_areaForm_side_to_fan
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    (A B O : EuclideanSpace ℝ (Fin 2)) :
    Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (O -ᵥ A) =
      Module.Oriented.positiveOrientation.areaForm (A -ᵥ O) (B -ᵥ O) := by
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  calc
    ω (B -ᵥ A) (O -ᵥ A) =
        ω ((B -ᵥ O) + (O -ᵥ A)) (O -ᵥ A) := by
      congr 1
      simp only [vsub_eq_sub]
      abel_nf
    _ = ω (B -ᵥ O) (O -ᵥ A) := by
      rw [map_add]
      change
        ω (B -ᵥ O) (O -ᵥ A) + ω (O -ᵥ A) (O -ᵥ A) =
          ω (B -ᵥ O) (O -ᵥ A)
      rw [Orientation.areaForm_apply_self, add_zero]
    _ = ω (B -ᵥ O) (-(A -ᵥ O)) := by
      rw [neg_vsub_eq_vsub_rev]
    _ = -ω (B -ᵥ O) (A -ᵥ O) := by
      rw [map_neg]
    _ = ω (A -ᵥ O) (B -ᵥ O) := by
      rw [putnam_1970_b6_areaForm_swap]
      ring

private lemma putnam_1970_b6_areaForm_triangle_eq_fan_sum
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    (A B C O : EuclideanSpace ℝ (Fin 2)) :
    Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) =
      Module.Oriented.positiveOrientation.areaForm (A -ᵥ O) (B -ᵥ O) +
        Module.Oriented.positiveOrientation.areaForm (B -ᵥ O) (C -ᵥ O) +
        Module.Oriented.positiveOrientation.areaForm (C -ᵥ O) (A -ᵥ O) := by
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  let a : EuclideanSpace ℝ (Fin 2) := A -ᵥ O
  let b : EuclideanSpace ℝ (Fin 2) := B -ᵥ O
  let c : EuclideanSpace ℝ (Fin 2) := C -ᵥ O
  have hBA : B -ᵥ A = b - a := by
    dsimp [a, b]
    abel_nf
  have hCA : C -ᵥ A = c - a := by
    dsimp [a, c]
    abel_nf
  change ω (B -ᵥ A) (C -ᵥ A) = ω a b + ω b c + ω c a
  rw [hBA, hCA]
  simp only [sub_eq_add_neg, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
  rw [Orientation.areaForm_apply_self]
  rw [putnam_1970_b6_areaForm_swap (v := b) (w := a)]
  rw [putnam_1970_b6_areaForm_swap (v := a) (w := c)]
  ring

private lemma putnam_1970_b6_areaForm_quad_diag_eq_fan_sum
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    (A B C D O : EuclideanSpace ℝ (Fin 2)) :
    Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) +
        Module.Oriented.positiveOrientation.areaForm (C -ᵥ A) (D -ᵥ A) =
      Module.Oriented.positiveOrientation.areaForm (A -ᵥ O) (B -ᵥ O) +
        Module.Oriented.positiveOrientation.areaForm (B -ᵥ O) (C -ᵥ O) +
        Module.Oriented.positiveOrientation.areaForm (C -ᵥ O) (D -ᵥ O) +
        Module.Oriented.positiveOrientation.areaForm (D -ᵥ O) (A -ᵥ O) := by
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  have htri1 := putnam_1970_b6_areaForm_triangle_eq_fan_sum
    (A := A) (B := B) (C := C) (O := O)
  have htri2 := putnam_1970_b6_areaForm_triangle_eq_fan_sum
    (A := A) (B := C) (C := D) (O := O)
  change
    ω (B -ᵥ A) (C -ᵥ A) + ω (C -ᵥ A) (D -ᵥ A) =
      ω (A -ᵥ O) (B -ᵥ O) + ω (B -ᵥ O) (C -ᵥ O) +
        ω (C -ᵥ O) (D -ᵥ O) + ω (D -ᵥ O) (A -ᵥ O)
  rw [htri1, htri2]
  rw [putnam_1970_b6_areaForm_swap (v := C -ᵥ O) (w := A -ᵥ O)]
  ring

private lemma putnam_1970_b6_affineMap_image_eq_translate_linear_image
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    f '' s = (fun y => f 0 + y) '' (f.linear '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨f.linear x, ⟨x, hx, rfl⟩, ?_⟩
    simpa [add_comm] using (f.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) x).symm
  · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, hx, ?_⟩
    rw [← hy]
    simpa [add_comm] using (f.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) x)

private lemma putnam_1970_b6_standard_triangle_prod_volume :
    MeasureTheory.volume ({p : ℝ × ℝ |
        p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc 0 (1 - p.1)}) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  rw [Measure.prod_apply]
  · have hfun :
        (fun x : ℝ => volume {a : ℝ |
            x ∈ Icc (0 : ℝ) 1 ∧ a ∈ Icc 0 (1 - x)}) =
          (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) := by
      funext x
      rw [indicator_apply]
      split_ifs with hx
      · have hxset :
          {a : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ a ∈ Icc 0 (1 - x)} = Icc 0 (1 - x) := by
          ext a
          simp [hx]
        rw [hxset, Real.volume_Icc]
        ring_nf
      · have hxset :
          {a : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ a ∈ Icc 0 (1 - x)} = ∅ := by
          ext a
          simp [hx]
        rw [hxset, measure_empty]
    change ∫⁻ x : ℝ, volume {a : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ a ∈ Icc 0 (1 - x)} = _
    rw [hfun, lintegral_indicator measurableSet_Icc]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc]
      rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
      rw [intervalIntegral.integral_sub intervalIntegrable_const]
      · rw [intervalIntegral.integral_const, integral_id]
        norm_num
      · exact continuous_id.intervalIntegrable 0 1
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le (show (0 : ℝ) ≤ 1 by norm_num)).mp
        (IntervalIntegrable.sub intervalIntegrable_const (continuous_id.intervalIntegrable 0 1))
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      exact sub_nonneg.mpr hx.2
  · exact measurableSet_region_between_cc measurable_zero (by fun_prop) measurableSet_Icc

private lemma putnam_1970_b6_standard_triangle_euclidean_volume :
    MeasureTheory.volume ({p : EuclideanSpace ℝ (Fin 2) |
        p (0 : Fin 2) ∈ Icc (0 : ℝ) 1 ∧
          p (1 : Fin 2) ∈ Icc 0 (1 - p (0 : Fin 2))}) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  let Rprod : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc 0 (1 - p.1)}
  let Reuc : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p (0 : Fin 2) ∈ Icc (0 : ℝ) 1 ∧
      p (1 : Fin 2) ∈ Icc 0 (1 - p (0 : Fin 2))}
  let coord : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ :=
    fun p => MeasurableEquiv.finTwoArrow ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm p)
  have hcoord_mp : MeasurePreserving coord volume volume := by
    exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : coord ⁻¹' Rprod = Reuc := by
    ext p
    simp [coord, Rprod, Reuc]
  have hmeas : NullMeasurableSet Rprod (volume : Measure (ℝ × ℝ)) := by
    exact (measurableSet_region_between_cc measurable_zero
      (by fun_prop) measurableSet_Icc).nullMeasurableSet
  change MeasureTheory.volume Reuc = ENNReal.ofReal (1 / 2 : ℝ)
  rw [← hpre]
  rw [hcoord_mp.measure_preimage hmeas]
  exact putnam_1970_b6_standard_triangle_prod_volume

private lemma putnam_1970_b6_standard_triangle_euclidean_convexHull :
    ({p : EuclideanSpace ℝ (Fin 2) |
        p (0 : Fin 2) ∈ Icc (0 : ℝ) 1 ∧
          p (1 : Fin 2) ∈ Icc 0 (1 - p (0 : Fin 2))}) =
      convexHull ℝ
        ({0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he0_ne_zero : e0 ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v (0 : Fin 2)) h
    simp [e0] at this
  have he1_ne_zero : e1 ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v (1 : Fin 2)) h
    simp [e1] at this
  have he0_ne_e1 : e0 ≠ e1 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v (0 : Fin 2)) h
    simp [e0, e1] at this
  have he1_ne_e0 : e1 ≠ e0 := he0_ne_e1.symm
  let T : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p (0 : Fin 2) ∈ Icc (0 : ℝ) 1 ∧
      p (1 : Fin 2) ∈ Icc 0 (1 - p (0 : Fin 2))}
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    ({0, e0, e1} : Set (EuclideanSpace ℝ (Fin 2)))
  change T = convexHull ℝ V
  apply Subset.antisymm
  · intro p hp
    change p ∈ T at hp
    have hp0 : 0 ≤ p (0 : Fin 2) := hp.1.1
    have hp2 : 0 ≤ p (1 : Fin 2) := hp.2.1
    have hp12 : p (1 : Fin 2) ≤ 1 - p (0 : Fin 2) := hp.2.2
    let s : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e0, e1}
    have hsV : (s : Set (EuclideanSpace ℝ (Fin 2))) = V := by
      ext q
      simp [s, V]
    rw [← hsV]
    refine (Finset.mem_convexHull' (s := s) (x := p)).2 ?_
    refine ⟨fun q =>
      if q = 0 then 1 - p 0 - p 1 else
      if q = e0 then p 0 else
      if q = e1 then p 1 else 0, ?_, ?_, ?_⟩
    · intro q hq
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · simp
        linarith
      · simpa [he0_ne_zero] using hp0
      · simpa [he1_ne_zero, he1_ne_e0] using hp2
    · have h0_not :
          (0 : EuclideanSpace ℝ (Fin 2)) ∉
            ({e0, e1} : Finset (EuclideanSpace ℝ (Fin 2))) := by
        simp [he0_ne_zero.symm, he1_ne_zero.symm]
      have he0_not :
          e0 ∉ ({e1} : Finset (EuclideanSpace ℝ (Fin 2))) := by
        simp [he0_ne_e1]
      dsimp [s]
      rw [show ({0, e0, e1} : Finset (EuclideanSpace ℝ (Fin 2))) =
          insert 0 ({e0, e1} : Finset (EuclideanSpace ℝ (Fin 2))) by rfl]
      rw [Finset.sum_insert h0_not]
      rw [show ({e0, e1} : Finset (EuclideanSpace ℝ (Fin 2))) =
          insert e0 ({e1} : Finset (EuclideanSpace ℝ (Fin 2))) by rfl]
      rw [Finset.sum_insert he0_not]
      simp [he0_ne_zero, he1_ne_zero, he1_ne_e0]
    · ext i
      fin_cases i <;>
        simp [s, e0, e1, he0_ne_zero, he1_ne_zero, he0_ne_e1, he1_ne_e0]
  · exact convexHull_min
      (by
        intro p hp
        simp [V, T, e0, e1] at hp ⊢
        rcases hp with rfl | rfl | rfl <;> simp)
      (by
        intro x hx y hy a b ha hb hab
        dsimp [T] at hx hy ⊢
        constructor
        · constructor
          · nlinarith [hx.1.1, hy.1.1]
          · nlinarith [hx.1.2, hy.1.2]
        · constructor
          · nlinarith [hx.2.1, hy.2.1]
          · nlinarith [hx.2.2, hy.2.2])

private lemma putnam_1970_b6_standard_triangle_convexHull_volume :
    MeasureTheory.volume (convexHull ℝ
        ({0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin 2)))) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [← putnam_1970_b6_standard_triangle_euclidean_convexHull]
  exact putnam_1970_b6_standard_triangle_euclidean_volume

private lemma putnam_1970_b6_abs_det_constr_eq_abs_areaForm
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    (u v : EuclideanSpace ℝ (Fin 2)) :
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      b.constr ℝ ![u, v]
    |LinearMap.det lin| =
      |Module.Oriented.positiveOrientation.areaForm u v| := by
  intro b lin
  have hdet_basis : b.det ![u, v] = LinearMap.det lin := by
    rw [Module.Basis.det_apply, ← LinearMap.det_toMatrix b lin]
    congr 1
    ext i j
    rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    fin_cases j <;> simp [lin, b]
  have harea_abs :
      |Module.Oriented.positiveOrientation.areaForm u v| = |b.det ![u, v]| := by
    rw [Orientation.areaForm_to_volumeForm]
    exact Module.Oriented.positiveOrientation.volumeForm_robust'
      (EuclideanSpace.basisFun (Fin 2) ℝ) ![u, v]
  rw [← hdet_basis, harea_abs]

private lemma putnam_1970_b6_triangle_volume_toReal_eq_abs_areaForm_div_two
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    (A B C : EuclideanSpace ℝ (Fin 2)) :
    (MeasureTheory.volume (convexHull ℝ
        ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
      |Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A)| / 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let u : EuclideanSpace ℝ (Fin 2) := B -ᵥ A
  let v : EuclideanSpace ℝ (Fin 2) := C -ᵥ A
  let lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    b.constr ℝ ![u, v]
  let F : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    AffineMap.mk (fun x => A + lin x) lin (by
      intro p w
      simp only [vadd_eq_add]
      rw [map_add]
      abel_nf)
  have hF0 : F 0 = A := by
    simp [F]
  have hFe0 : F (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = B := by
    simp [F, lin, b, u]
  have hFe1 : F (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = C := by
    simp [F, lin, b, v]
  have hFverts :
      F '' ({0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) =
        ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl <;> simp [hF0, hFe0, hFe1]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp, hF0⟩
      · exact ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by simp, hFe0⟩
      · exact ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℝ), by simp, hFe1⟩
  have hHullImage :
      (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) =
        F '' (convexHull ℝ ({0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} :
            Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [← hFverts, ← F.image_convexHull]
  have hmeasure_image (s : Set (EuclideanSpace ℝ (Fin 2))) :
      volume (F '' s) = ENNReal.ofReal |LinearMap.det F.linear| * volume s := by
    rw [putnam_1970_b6_affineMap_image_eq_translate_linear_image F s]
    rw [Set.image_add_left]
    rw [MeasureTheory.measure_preimage_add]
    exact MeasureTheory.Measure.addHaar_image_linearMap volume F.linear s
  have hvol :
      volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) =
        ENNReal.ofReal |LinearMap.det F.linear| * ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [hHullImage]
    rw [hmeasure_image]
    rw [putnam_1970_b6_standard_triangle_convexHull_volume]
  have hdet_abs :
      |LinearMap.det F.linear| =
        |Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A)| := by
    simpa [F, lin, b, u, v] using
      (putnam_1970_b6_abs_det_constr_eq_abs_areaForm (u := u) (v := v))
  calc
    (MeasureTheory.volume (convexHull ℝ
        ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
        (ENNReal.ofReal |LinearMap.det F.linear| * ENNReal.ofReal (1 / 2 : ℝ)).toReal := by
      rw [hvol]
    _ = |LinearMap.det F.linear| * (1 / 2 : ℝ) := by
      rw [ENNReal.toReal_ofReal_mul (h := abs_nonneg (LinearMap.det F.linear))]
      norm_num
    _ = |Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A)| / 2 := by
      rw [hdet_abs]
      ring

private lemma putnam_1970_b6_mem_span_of_areaForm_eq_zero
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (harea : Module.Oriented.positiveOrientation.areaForm v w = 0) :
    w ∈ ℝ ∙ v := by
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
    Module.Oriented.positiveOrientation
  let J := o.rightAngleRotation
  let b := o.basisRightAngleRotation v hv
  have hdecomp : w = (b.repr w 0) • v + (b.repr w 1) • J v := by
    calc
      w = ∑ i : Fin 2, (b.repr w i) • b i := by
        exact (b.sum_repr w).symm
      _ = (b.repr w 0) • v + (b.repr w 1) • J v := by
        simp [Fin.sum_univ_two, b, J, o, Orientation.coe_basisRightAngleRotation]
  have hcalc : o.areaForm v w = b.repr w 1 * ‖v‖ ^ 2 := by
    calc
      o.areaForm v w =
          o.areaForm v ((b.repr w 0) • v + (b.repr w 1) • J v) := by
        nth_rw 1 [hdecomp]
      _ = o.areaForm v ((b.repr w 0) • v) +
          o.areaForm v ((b.repr w 1) • J v) := by
        rw [map_add]
      _ = (b.repr w 0) * o.areaForm v v +
          (b.repr w 1) * o.areaForm v (J v) := by
        rw [map_smul, map_smul]
        rfl
      _ = b.repr w 1 * ‖v‖ ^ 2 := by
        rw [Orientation.areaForm_apply_self, mul_zero, zero_add]
        simp [J, Orientation.areaForm_rightAngleRotation_right]
  have hcoeff1 : b.repr w 1 = 0 := by
    have hnorm : ‖v‖ ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp (by simpa [o, hcalc] using harea)).resolve_right hnorm
  refine Submodule.mem_span_singleton.mpr ⟨b.repr w 0, ?_⟩
  calc
    (b.repr w 0) • v = (b.repr w 0) • v + 0 := by rw [add_zero]
    _ = (b.repr w 0) • v + (b.repr w 1) • J v := by rw [hcoeff1, zero_smul]
    _ = w := hdecomp.symm

private lemma putnam_1970_b6_areaForm_ne_zero_of_not_collinear
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hnot : ¬ Collinear ℝ ({C, A, B} : Set (EuclideanSpace ℝ (Fin 2)))) :
    Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) ≠ 0 := by
  intro hzero
  have hspan : C -ᵥ A ∈ ℝ ∙ (B -ᵥ A) :=
    putnam_1970_b6_mem_span_of_areaForm_eq_zero
      (v := B -ᵥ A) (w := C -ᵥ A) (vsub_ne_zero.mpr hAB.symm) hzero
  rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hc⟩
  have hCline : C ∈ line[ℝ, A, B] := by
    rw [← vsub_vadd C A]
    exact vadd_left_mem_affineSpan_pair.2 ⟨c, hc⟩
  exact hnot (collinear_insert_of_mem_affineSpan_pair hCline)

private lemma putnam_1970_b6_areaForm_product_pos_of_sSameSide
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hsame : line[ℝ, A, B].SSameSide C D) :
    0 <
      Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) *
        Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (D -ᵥ A) := by
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  rcases (AffineSubspace.sSameSide_iff_exists_left
      (s := line[ℝ, A, B]) (x := C) (y := D) (p₁ := A)
      (left_mem_affineSpan_pair ℝ A B)).1 hsame with
    ⟨hCnot, hDnot, P, hPline, hCDsame⟩
  have hC_ne_A : C ≠ A := by
    intro hCA
    exact hCnot (by simpa [hCA] using left_mem_affineSpan_pair ℝ A B)
  have hD_ne_P : D ≠ P := by
    intro hDP
    exact hDnot (by simpa [hDP] using hPline)
  rcases hCDsame.exists_pos_left (vsub_ne_zero.mpr hC_ne_A)
      (vsub_ne_zero.mpr hD_ne_P) with ⟨t, htpos, ht⟩
  have hCarea_ne : ω (B -ᵥ A) (C -ᵥ A) ≠ 0 := by
    intro hzero
    have hspan : C -ᵥ A ∈ ℝ ∙ (B -ᵥ A) :=
      putnam_1970_b6_mem_span_of_areaForm_eq_zero
        (v := B -ᵥ A) (w := C -ᵥ A) (vsub_ne_zero.mpr hAB.symm) (by
          simpa [ω] using hzero)
    rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hc⟩
    exact hCnot (by
      rw [← vsub_vadd C A]
      exact vadd_left_mem_affineSpan_pair.2 ⟨c, hc⟩)
  have hParea : ω (B -ᵥ A) (P -ᵥ A) = 0 := by
    simpa [ω] using putnam_1970_b6_areaForm_eq_zero_of_mem_line hPline
  have hDarea : ω (B -ᵥ A) (D -ᵥ A) = t * ω (B -ᵥ A) (C -ᵥ A) := by
    calc
      ω (B -ᵥ A) (D -ᵥ A) =
          ω (B -ᵥ A) ((D -ᵥ P) + (P -ᵥ A)) := by
        rw [vsub_add_vsub_cancel]
      _ = ω (B -ᵥ A) (D -ᵥ P) + ω (B -ᵥ A) (P -ᵥ A) := by
        rw [map_add]
      _ = ω (B -ᵥ A) (D -ᵥ P) := by
        rw [hParea, add_zero]
      _ = ω (B -ᵥ A) (t • (C -ᵥ A)) := by
        rw [← ht]
      _ = t * ω (B -ᵥ A) (C -ᵥ A) := by
        rw [map_smul]
        rfl
  calc
    ω (B -ᵥ A) (C -ᵥ A) * ω (B -ᵥ A) (D -ᵥ A) =
        t * (ω (B -ᵥ A) (C -ᵥ A)) ^ 2 := by
      rw [hDarea]
      ring
    _ > 0 := mul_pos htpos (sq_pos_of_ne_zero hCarea_ne)

private lemma putnam_1970_b6_mem_convexHull_zero_pair_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v x : E} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) :
    x ∈ convexHull ℝ ({(0 : E), u, v} : Set E) ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ x = a • u + b • v := by
  classical
  let s : Finset E := {0, u, v}
  have h0u : (0 : E) ≠ u := by simpa using hu0.symm
  have h0v : (0 : E) ≠ v := by simpa using hv0.symm
  constructor
  · intro hx
    have hx' : x ∈ convexHull ℝ (s : Set E) := by simpa [s] using hx
    rcases Finset.mem_convexHull'.1 hx' with ⟨w, hw_nonneg, hw_sum, hw_eq⟩
    refine ⟨w u, w v, hw_nonneg u (by simp [s]), hw_nonneg v (by simp [s]), ?_, ?_⟩
    · have hsum : w 0 + w u + w v = 1 := by
        simpa [s, h0u, h0v, huv, huv.symm, add_assoc] using hw_sum
      have h0_nonneg : 0 ≤ w 0 := hw_nonneg 0 (by simp [s])
      linarith
    · have hxlin : w 0 • (0 : E) + w u • u + w v • v = x := by
        simpa [s, h0u, h0v, huv, huv.symm, add_assoc] using hw_eq
      symm
      simpa using hxlin
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let w : E → ℝ := fun y =>
      if y = u then a else if y = v then b else if y = 0 then 1 - a - b else 0
    have hw_nonneg : ∀ y ∈ s, 0 ≤ w y := by
      intro y hy
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · dsimp [w]
        simp [h0u, h0v]
        linarith
      · dsimp [w]
        simp
        exact ha
      · dsimp [w]
        simp [huv.symm]
        exact hb
    have hw_sum : ∑ y ∈ s, w y = 1 := by
      simp [s, w, h0u, h0v, huv, huv.symm]
    have hw_eq : ∑ y ∈ s, w y • y = a • u + b • v := by
      simp [s, w, h0u, h0v, huv, huv.symm]
    have hmem : a • u + b • v ∈ convexHull ℝ (s : Set E) :=
      Finset.mem_convexHull'.2 ⟨w, hw_nonneg, hw_sum, hw_eq⟩
    simpa [s] using hmem

private lemma putnam_1970_b6_coeff_eq_of_smul_add_eq_smul_add
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {u v : EuclideanSpace ℝ (Fin 2)} {a b c d : ℝ}
    (harea : Module.Oriented.positiveOrientation.areaForm u v ≠ 0)
    (h : a • u + b • v = c • u + d • v) : a = c ∧ b = d := by
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  have hsub' : (a - c) • u + (b - d) • v =
      (a • u + b • v) - (c • u + d • v) := by
    module
  have hsub : (a - c) • u + (b - d) • v = 0 := by
    rw [hsub', h, sub_self]
  have hu : (a - c) * ω u v = 0 := by
    have happ := congrArg (fun z => ω z v) hsub
    simpa [ω, map_add, map_smul, Orientation.areaForm_apply_self] using happ
  have hv : (b - d) * ω u v = 0 := by
    have happ := congrArg (fun z => ω u z) hsub
    simpa [ω, map_add, map_smul, Orientation.areaForm_apply_self] using happ
  constructor
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right (by simpa [ω] using harea))
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right (by simpa [ω] using harea))

private lemma putnam_1970_b6_line_ne_top_of_ne
    {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) :
    line[ℝ, u, v] ≠ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
  intro htop
  have hdir : (line[ℝ, u, v]).direction = ℝ ∙ (v -ᵥ u) := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
  have hfin1 : Module.finrank ℝ (line[ℝ, u, v]).direction = 1 := by
    rw [hdir, finrank_span_singleton]
    exact vsub_ne_zero.mpr huv.symm
  have hfin2 : Module.finrank ℝ (line[ℝ, u, v]).direction = 2 := by
    rw [htop, AffineSubspace.direction_top]
    simp
  omega

private lemma putnam_1970_b6_volume_vadd_toReal
    (A : EuclideanSpace ℝ (Fin 2)) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    (MeasureTheory.volume (A +ᵥ s)).toReal = (MeasureTheory.volume s).toReal := by
  have hvol : MeasureTheory.volume (A +ᵥ s) = MeasureTheory.volume s := by
    change MeasureTheory.volume ((fun x => A + x) '' s) = MeasureTheory.volume s
    rw [image_add_left]
    rw [measure_preimage_add]
  rw [hvol]

private lemma putnam_1970_b6_areaForm_coord_decomp
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {u v d : EuclideanSpace ℝ (Fin 2)}
    (harea : Module.Oriented.positiveOrientation.areaForm u v ≠ 0) :
    d =
      (Module.Oriented.positiveOrientation.areaForm d v /
          Module.Oriented.positiveOrientation.areaForm u v) • u +
        (Module.Oriented.positiveOrientation.areaForm u d /
          Module.Oriented.positiveOrientation.areaForm u v) • v := by
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  let a : ℝ := ω d v / ω u v
  let b : ℝ := ω u d / ω u v
  have hareaω : ω u v ≠ 0 := by
    simpa [ω] using harea
  have hu : u ≠ 0 := by
    intro hu
    exact harea (by simp [hu])
  have hself_u : ω u u = 0 := by
    simp [ω]
  have hself_v : ω v v = 0 := by
    simp [ω]
  have hdiff_u : ω u (d - (a • u + b • v)) = 0 := by
    dsimp [a, b]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    rw [hself_u]
    field_simp [hareaω]
    ring
  have hdiff_v : ω v (d - (a • u + b • v)) = 0 := by
    dsimp [a, b]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    rw [hself_v]
    rw [putnam_1970_b6_areaForm_swap (v := v) (w := u)]
    rw [putnam_1970_b6_areaForm_swap (v := v) (w := d)]
    field_simp [hareaω]
    dsimp [ω]
    ring
  have hspan : d - (a • u + b • v) ∈ ℝ ∙ u :=
    putnam_1970_b6_mem_span_of_areaForm_eq_zero (v := u)
      (w := d - (a • u + b • v)) hu (by simpa [ω] using hdiff_u)
  rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hc⟩
  have hc0 : c = 0 := by
    have harea_v : ω v (c • u) = c * ω v u := by
      rw [map_smul]
      rfl
    rw [← hc] at hdiff_v
    rw [harea_v] at hdiff_v
    have hswap : ω v u = -ω u v := by
      exact putnam_1970_b6_areaForm_swap (v := v) (w := u)
    rw [hswap] at hdiff_v
    exact (mul_eq_zero.mp hdiff_v).resolve_right (neg_ne_zero.mpr hareaω)
  have hzero : d - (a • u + b • v) = 0 := by
    rw [← hc, hc0]
    simp
  have hd : d = a • u + b • v := sub_eq_zero.mp hzero
  simpa [a, b, ω] using hd

private lemma putnam_1970_b6_convexHull_quad_zero_eq_union_triangles_of_coords
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {u v d : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (harea : Module.Oriented.positiveOrientation.areaForm u v ≠ 0)
    (hd : d = α • u + β • v) (hα : 0 ≤ α) (hβ : β < 0)
    (hαβ : α + β ≤ 1) :
    convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), u, v, d} :
        Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), u, v} :
        Set (EuclideanSpace ℝ (Fin 2))) ∪
        convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), u, d} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  have hu0 : u ≠ 0 := by intro hu; exact harea (by simp [hu])
  have hv0 : v ≠ 0 := by intro hv; exact harea (by simp [hv])
  have huv : u ≠ v := by
    intro huv'
    exact harea (by simp [huv', Orientation.areaForm_apply_self])
  have hd0 : d ≠ 0 := by
    intro hd0'
    have hlin : (0 : ℝ) • u + (0 : ℝ) • v = α • u + β • v := by
      rw [← hd, hd0']
      simp
    have hcoeff := putnam_1970_b6_coeff_eq_of_smul_add_eq_smul_add
      (u := u) (v := v) harea hlin
    linarith
  have hud : u ≠ d := by
    intro hud'
    have hlin : (1 : ℝ) • u + (0 : ℝ) • v = α • u + β • v := by
      rw [← hd, ← hud']
      simp
    have hcoeff := putnam_1970_b6_coeff_eq_of_smul_add_eq_smul_add
      (u := u) (v := v) harea hlin
    linarith
  have hvd : v ≠ d := by
    intro hvd'
    have hlin : (0 : ℝ) • u + (1 : ℝ) • v = α • u + β • v := by
      rw [← hd, ← hvd']
      simp
    have hcoeff := putnam_1970_b6_coeff_eq_of_smul_add_eq_smul_add
      (u := u) (v := v) harea hlin
    linarith
  apply Set.Subset.antisymm
  · intro x hx
    let s : Finset E := {0, u, v, d}
    have hx' : x ∈ convexHull ℝ (s : Set E) := by simpa [s] using hx
    rcases Finset.mem_convexHull'.1 hx' with ⟨w, hw_nonneg, hw_sum, hw_eq⟩
    have hw0 : 0 ≤ w (0 : E) := hw_nonneg 0 (by simp [s])
    have hwu : 0 ≤ w u := hw_nonneg u (by simp [s])
    have hwv : 0 ≤ w v := hw_nonneg v (by simp [s])
    have hwd : 0 ≤ w d := hw_nonneg d (by simp [s])
    have hsum : w 0 + w u + w v + w d = 1 := by
      have hsum_exp :
          (∑ y ∈ s, w y) = w 0 + (w u + (w v + w d)) := by
        subst s
        rw [Finset.sum_insert]
        · rw [Finset.sum_insert]
          · rw [Finset.sum_insert]
            · rw [Finset.sum_singleton]
            · simp [hvd]
          · simp [huv, hud]
        · simp [hu0.symm, hv0.symm, hd0.symm]
      rw [hsum_exp] at hw_sum
      linarith
    have hxlin :
        x = w u • u + w v • v + w d • d := by
      have hxsum : w 0 • (0 : E) + w u • u + w v • v + w d • d = x := by
        simpa [s, hu0, hv0, hd0, huv, huv.symm, hud, hud.symm, hvd, hvd.symm,
          add_assoc] using hw_eq
      symm
      simpa using hxsum
    let a : ℝ := w u + α * w d
    let b : ℝ := w v + β * w d
    have hxuv : x = a • u + b • v := by
      rw [hxlin]
      have hdsmul : w d • d = w d • (α • u + β • v) := by
        rw [hd]
      rw [hdsmul]
      dsimp [a, b]
      module
    by_cases hb : 0 ≤ b
    · left
      rw [putnam_1970_b6_mem_convexHull_zero_pair_iff hu0 hv0 huv]
      refine ⟨a, b, ?_, hb, ?_, hxuv⟩
      · dsimp [a]
        nlinarith
      · dsimp [a, b]
        nlinarith
    · right
      let p : ℝ := w u - α * (w v / β)
      let q : ℝ := w d + w v / β
      have hβ0 : β ≠ 0 := by linarith
      have hb_le : w v + β * w d ≤ 0 := by
        have hb' : b < 0 := lt_of_not_ge hb
        simpa [b] using hb'.le
      have hq_nonneg : 0 ≤ q := by
        have hq_mul : q * (-β) = -(w v + β * w d) := by
          dsimp [q]
          field_simp [hβ0]
          ring
        have hmul : 0 ≤ q * (-β) := by
          rw [hq_mul]
          linarith
        nlinarith
      have hp_nonneg : 0 ≤ p := by
        have hp_mul : p * (-β) = (-β) * w u + α * w v := by
          dsimp [p]
          field_simp [hβ0]
          ring
        have hmul : 0 ≤ p * (-β) := by
          rw [hp_mul]
          nlinarith
        nlinarith
      have hpq : p + q ≤ 1 := by
        have hpq_mul :
            (p + q) * (-β) =
              (-β) * (w u + w d) - (1 - α) * w v := by
          dsimp [p, q]
          field_simp [hβ0]
          ring
        have hdiff :
            (-β) - (p + q) * (-β) =
              (-β) * w 0 + (1 - α - β) * w v := by
          rw [hpq_mul]
          nlinarith
        have hmul : (p + q) * (-β) ≤ 1 * (-β) := by
          have hnonneg : 0 ≤ (-β) * w 0 + (1 - α - β) * w v := by
            nlinarith
          nlinarith
        nlinarith
      have hxpd : x = p • u + q • d := by
        have hqβ : q * β = w v + β * w d := by
          dsimp [q]
          field_simp [hβ0]
          ring
        have hpqα : p + q * α = w u + α * w d := by
          dsimp [p, q]
          field_simp [hβ0]
          ring
        calc
          x = a • u + b • v := hxuv
          _ = (p + q * α) • u + (q * β) • v := by
            rw [hpqα, hqβ]
          _ = p • u + q • (α • u + β • v) := by
            module
          _ = p • u + q • d := by
            rw [hd]
      rw [putnam_1970_b6_mem_convexHull_zero_pair_iff hu0 hd0 hud]
      exact ⟨p, q, hp_nonneg, hq_nonneg, hpq, hxpd⟩
  · intro x hx
    rcases hx with hx | hx
    · exact convexHull_mono (by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
        tauto) hx
    · exact convexHull_mono (by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
        tauto) hx

private lemma putnam_1970_b6_volume_convexHull_quad_zero_toReal_of_coords
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {u v d : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (harea : Module.Oriented.positiveOrientation.areaForm u v ≠ 0)
    (hd : d = α • u + β • v) (hα : 0 ≤ α) (hβ : β < 0)
    (hαβ : α + β ≤ 1) :
    (MeasureTheory.volume
        (convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)), u, v, d} :
          Set (EuclideanSpace ℝ (Fin 2))))).toReal =
      (|Module.Oriented.positiveOrientation.areaForm u v| +
          |Module.Oriented.positiveOrientation.areaForm u d|) / 2 := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := Module.Oriented.positiveOrientation.areaForm
  let tri1 : Set E := convexHull ℝ ({(0 : E), u, v} : Set E)
  let tri2 : Set E := convexHull ℝ ({(0 : E), u, d} : Set E)
  let quad : Set E := convexHull ℝ ({(0 : E), u, v, d} : Set E)
  have hu0 : u ≠ 0 := by intro hu; exact harea (by simp [hu])
  have hv0 : v ≠ 0 := by intro hv; exact harea (by simp [hv])
  have huv : u ≠ v := by
    intro huv'
    exact harea (by simp [huv', Orientation.areaForm_apply_self])
  have harea_ud : ω u d ≠ 0 := by
    have hcalc : ω u d = β * ω u v := by
      rw [hd]
      simp only [map_add, map_smul, smul_eq_mul]
      rw [Orientation.areaForm_apply_self]
      ring
    rw [hcalc]
    exact mul_ne_zero hβ.ne (by simpa [ω] using harea)
  have hd0 : d ≠ 0 := by
    intro hd0
    exact harea_ud (by simp [hd0])
  have hud : u ≠ d := by
    intro hud'
    exact harea_ud (by
      simp [ω, hud'])
  have hsplit : quad = tri1 ∪ tri2 := by
    simpa [quad, tri1, tri2] using
      (putnam_1970_b6_convexHull_quad_zero_eq_union_triangles_of_coords
        (u := u) (v := v) (d := d) (α := α) (β := β)
        harea hd hα hβ hαβ)
  have hinter_subset :
      tri1 ∩ tri2 ⊆ line[ℝ, (0 : E), u] := by
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    rw [putnam_1970_b6_mem_convexHull_zero_pair_iff hu0 hv0 huv] at hx1
    rw [putnam_1970_b6_mem_convexHull_zero_pair_iff hu0 hd0 hud] at hx2
    rcases hx1 with ⟨a, b, ha, hb, hab, hx1eq⟩
    rcases hx2 with ⟨c, q, hc, hq, hcq, hx2eq⟩
    have hlin : a • u + b • v = (c + q * α) • u + (q * β) • v := by
      rw [← hx1eq, hx2eq, hd]
      module
    have hcoeff := putnam_1970_b6_coeff_eq_of_smul_add_eq_smul_add
      (u := u) (v := v) harea hlin
    have hb0 : b = 0 := by
      have hb_eq : b = q * β := hcoeff.2
      have hb_nonpos : b ≤ 0 := by
        rw [hb_eq]
        exact mul_nonpos_of_nonneg_of_nonpos hq hβ.le
      linarith
    have hxline : AffineMap.lineMap (0 : E) u a = x := by
      calc
        AffineMap.lineMap (0 : E) u a = a • u := by
          rw [AffineMap.lineMap_apply_module]
          simp
        _ = a • u + b • v := by rw [hb0, zero_smul, add_zero]
        _ = x := hx1eq.symm
    rw [← hxline]
    exact AffineMap.lineMap_mem_affineSpan_pair a (0 : E) u
  have hinter_zero : MeasureTheory.volume (tri1 ∩ tri2) = 0 := by
    exact MeasureTheory.measure_mono_null hinter_subset
      (MeasureTheory.Measure.addHaar_affineSubspace
        (MeasureTheory.volume : Measure E) (line[ℝ, (0 : E), u])
        (putnam_1970_b6_line_ne_top_of_ne hu0.symm))
  have htri2_null : NullMeasurableSet tri2 (MeasureTheory.volume : Measure E) := by
    exact (convex_convexHull ℝ ({(0 : E), u, d} : Set E)).nullMeasurableSet
      (MeasureTheory.volume : Measure E)
  have htri1_ne_top : MeasureTheory.volume tri1 ≠ ⊤ := by
    have hfinite : ({(0 : E), u, v} : Set E).Finite :=
      ((Set.finite_singleton _).insert _).insert _
    exact (hfinite.isCompact_convexHull ℝ).measure_ne_top
  have htri2_ne_top : MeasureTheory.volume tri2 ≠ ⊤ := by
    have hfinite : ({(0 : E), u, d} : Set E).Finite :=
      ((Set.finite_singleton _).insert _).insert _
    exact (hfinite.isCompact_convexHull ℝ).measure_ne_top
  have hunion :
      (MeasureTheory.volume : Measure E).real (tri1 ∪ tri2) +
          (MeasureTheory.volume : Measure E).real (tri1 ∩ tri2) =
        (MeasureTheory.volume : Measure E).real tri1 +
          (MeasureTheory.volume : Measure E).real tri2 :=
    MeasureTheory.measureReal_union_add_inter₀
      (μ := (MeasureTheory.volume : Measure E)) (s := tri1) (t := tri2)
      htri2_null htri1_ne_top htri2_ne_top
  have hinter_real : (MeasureTheory.volume : Measure E).real (tri1 ∩ tri2) = 0 := by
    simp [MeasureTheory.Measure.real, hinter_zero]
  have hquad_real :
      (MeasureTheory.volume : Measure E).real quad =
        (MeasureTheory.volume : Measure E).real tri1 +
          (MeasureTheory.volume : Measure E).real tri2 := by
    rw [hsplit]
    linarith
  have htri1 :
      (MeasureTheory.volume : Measure E).real tri1 = |ω u v| / 2 := by
    simpa [tri1, ω, MeasureTheory.Measure.real] using
      (putnam_1970_b6_triangle_volume_toReal_eq_abs_areaForm_div_two
        (A := (0 : E)) (B := u) (C := v))
  have htri2 :
      (MeasureTheory.volume : Measure E).real tri2 = |ω u d| / 2 := by
    simpa [tri2, ω, MeasureTheory.Measure.real] using
      (putnam_1970_b6_triangle_volume_toReal_eq_abs_areaForm_div_two
        (A := (0 : E)) (B := u) (C := d))
  change (MeasureTheory.volume : Measure E).real quad =
    (|ω u v| + |ω u d|) / 2
  rw [hquad_real, htri1, htri2]
  ring

private lemma putnam_1970_b6_quad_split_coords_of_sSameSide
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D : EuclideanSpace ℝ (Fin 2)}
    (harea : Module.Oriented.positiveOrientation.areaForm (C -ᵥ A) (B -ᵥ A) ≠ 0)
    (hAB : A ≠ B) (hBC : B ≠ C) (hCD : C ≠ D)
    (hsAB : line[ℝ, A, B].SSameSide C D)
    (hsBC : line[ℝ, B, C].SSameSide D A)
    (hsCD : line[ℝ, C, D].SSameSide A B) :
    ∃ α β : ℝ,
      D -ᵥ A = α • (C -ᵥ A) + β • (B -ᵥ A) ∧
        0 ≤ α ∧ β < 0 ∧ α + β ≤ 1 := by
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  let u : EuclideanSpace ℝ (Fin 2) := C -ᵥ A
  let v : EuclideanSpace ℝ (Fin 2) := B -ᵥ A
  let d : EuclideanSpace ℝ (Fin 2) := D -ᵥ A
  let p : ℝ := ω u v
  let α : ℝ := ω d v / p
  let β : ℝ := ω u d / p
  have hp : p ≠ 0 := by
    simpa [p, u, v, ω] using harea
  have hdecomp : d = α • u + β • v := by
    simpa [α, β, p, u, v, d, ω] using
      (putnam_1970_b6_areaForm_coord_decomp
        (u := C -ᵥ A) (v := B -ᵥ A) (d := D -ᵥ A) harea)
  have hself_u : ω u u = 0 := by
    simp [ω]
  have hself_v : ω v v = 0 := by
    simp [ω]
  have hswap_vu : ω v u = -p := by
    simpa [p] using putnam_1970_b6_areaForm_swap (v := v) (w := u)
  have hswap_vd : ω v d = -ω d v := by
    exact putnam_1970_b6_areaForm_swap (v := v) (w := d)
  have hα_pos : 0 < α := by
    have hprod := putnam_1970_b6_areaForm_product_pos_of_sSameSide hAB hsAB
    have hprod' : 0 < p * (ω d v) := by
      have h1 :
          ω (B -ᵥ A) (C -ᵥ A) = -p := by
        simpa [u, v, p, ω] using hswap_vu
      have h2 :
          ω (B -ᵥ A) (D -ᵥ A) = -ω d v := by
        simpa [v, d, ω] using hswap_vd
      rw [h1, h2] at hprod
      nlinarith
    have hα_mul : α * p ^ 2 = p * (ω d v) := by
      dsimp [α, p]
      field_simp [hp]
    have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
    nlinarith
  have hCB : C -ᵥ B = u - v := by
    simp [u, v, vsub_eq_sub]
  have hDB : D -ᵥ B = d - v := by
    simp [d, v, vsub_eq_sub]
  have hABv : A -ᵥ B = -v := by
    simp [v, vsub_eq_sub]
  have hCB_D :
      ω (C -ᵥ B) (D -ᵥ B) = (α + β - 1) * p := by
    rw [hCB, hDB, hdecomp]
    simp only [map_sub, map_add, map_smul, smul_eq_mul,
      LinearMap.sub_apply]
    rw [hself_u, hself_v, hswap_vu]
    ring
  have hCB_A :
      ω (C -ᵥ B) (A -ᵥ B) = -p := by
    rw [hCB, hABv]
    simp only [map_sub, map_neg, LinearMap.sub_apply]
    rw [hself_v]
    ring
  have hαβ_lt_one : α + β < 1 := by
    have hprod := putnam_1970_b6_areaForm_product_pos_of_sSameSide hBC hsBC
    rw [hCB_D, hCB_A] at hprod
    have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
    nlinarith
  have hCDv : D -ᵥ C = d - u := by
    simp [d, u, vsub_eq_sub]
  have hACu : A -ᵥ C = -u := by
    simp [u, vsub_eq_sub]
  have hBCv : B -ᵥ C = v - u := by
    simp [u, v, vsub_eq_sub]
  have hCD_A :
      ω (D -ᵥ C) (A -ᵥ C) = β * p := by
    rw [hCDv, hACu, hdecomp]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, map_neg,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hself_u, hswap_vu]
    ring
  have hCD_B :
      ω (D -ᵥ C) (B -ᵥ C) = (α + β - 1) * p := by
    rw [hCDv, hBCv, hdecomp]
    simp only [map_sub, map_add, map_smul, smul_eq_mul,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hself_u, hself_v, hswap_vu]
    ring
  have hβ_neg : β < 0 := by
    have hprod := putnam_1970_b6_areaForm_product_pos_of_sSameSide hCD hsCD
    rw [hCD_A, hCD_B] at hprod
    have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
    have hprod_norm : 0 < β * (α + β - 1) * p ^ 2 := by
      nlinarith
    by_contra hnot
    have hβ_nonneg : 0 ≤ β := le_of_not_gt hnot
    have hsum_neg : α + β - 1 < 0 := by linarith
    have hnonpos : β * (α + β - 1) * p ^ 2 ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hβ_nonneg hsum_neg.le) hp2.le
    linarith
  refine ⟨α, β, ?_, hα_pos.le, hβ_neg, hαβ_lt_one.le⟩
  simpa [u, v, d] using hdecomp

private lemma putnam_1970_b6_volume_convexHull_quad_toReal_of_sSameSide
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D : EuclideanSpace ℝ (Fin 2)}
    (harea : Module.Oriented.positiveOrientation.areaForm (C -ᵥ A) (B -ᵥ A) ≠ 0)
    (hAB : A ≠ B) (hBC : B ≠ C) (hCD : C ≠ D)
    (hsAB : line[ℝ, A, B].SSameSide C D)
    (hsBC : line[ℝ, B, C].SSameSide D A)
    (hsCD : line[ℝ, C, D].SSameSide A B) :
    (MeasureTheory.volume
        (convexHull ℝ ({A, B, C, D} :
          Set (EuclideanSpace ℝ (Fin 2))))).toReal =
      (|Module.Oriented.positiveOrientation.areaForm (C -ᵥ A) (B -ᵥ A)| +
          |Module.Oriented.positiveOrientation.areaForm (C -ᵥ A) (D -ᵥ A)|) / 2 := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let u : E := C -ᵥ A
  let v : E := B -ᵥ A
  let d : E := D -ᵥ A
  rcases putnam_1970_b6_quad_split_coords_of_sSameSide
      (A := A) (B := B) (C := C) (D := D)
      harea hAB hBC hCD hsAB hsBC hsCD with
    ⟨α, β, hd, hα, hβ, hαβ⟩
  have hverts :
      ({A, B, C, D} : Set E) =
        A +ᵥ ({(0 : E), u, v, d} : Set E) := by
    ext x
    constructor
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨v, by simp [u, v, d], by simp [v]⟩
      · exact ⟨u, by simp [u, v, d], by simp [u]⟩
      · exact ⟨d, by simp [u, v, d], by simp [d]⟩
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl | rfl
      · simp
      · simp [u]
      · simp [v]
      · simp [d]
  have hconv :
      convexHull ℝ ({A, B, C, D} : Set E) =
        A +ᵥ convexHull ℝ ({(0 : E), u, v, d} : Set E) := by
    rw [hverts, convexHull_vadd]
  rw [hconv, putnam_1970_b6_volume_vadd_toReal]
  simpa [u, v, d] using
    (putnam_1970_b6_volume_convexHull_quad_zero_toReal_of_coords
      (u := u) (v := v) (d := d) (α := α) (β := β)
      (by simpa [u, v] using harea) (by simpa [u, v, d] using hd)
      hα hβ hαβ)

private lemma putnam_1970_b6_sOppSide_of_areaForm_product_neg
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hprod :
      Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) *
          Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (D -ᵥ A) < 0) :
    line[ℝ, A, B].SOppSide C D := by
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  let α := ω (B -ᵥ A) (C -ᵥ A)
  let β := ω (B -ᵥ A) (D -ᵥ A)
  have hαβ : α * β < 0 := by
    simpa [α, β, ω] using hprod
  have hαne : α ≠ 0 := left_ne_zero_of_mul hαβ.ne
  have hβne : β ≠ 0 := right_ne_zero_of_mul hαβ.ne
  have hCnot : C ∉ line[ℝ, A, B] := by
    intro hCline
    exact hαne (by
      simpa [α, ω] using putnam_1970_b6_areaForm_eq_zero_of_mem_line hCline)
  have hDnot : D ∉ line[ℝ, A, B] := by
    intro hDline
    exact hβne (by
      simpa [β, ω] using putnam_1970_b6_areaForm_eq_zero_of_mem_line hDline)
  let t : ℝ := -β / α
  have htpos : 0 < t := by
    rcases mul_neg_iff.mp hαβ with hposneg | hnegpos
    · exact div_pos (neg_pos.mpr hposneg.2) hposneg.1
    · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hnegpos.2) hnegpos.1
  let P : EuclideanSpace ℝ (Fin 2) := (t • (C -ᵥ A)) +ᵥ D
  have hPD : P -ᵥ D = t • (C -ᵥ A) := by
    simp [P]
  have hParea : ω (B -ᵥ A) (P -ᵥ A) = 0 := by
    have hPsub : P -ᵥ A = (D -ᵥ A) + t • (C -ᵥ A) := by
      simp only [P, vsub_eq_sub, vadd_eq_add]
      module
    calc
      ω (B -ᵥ A) (P -ᵥ A) =
          β + t * α := by
        rw [hPsub]
        rw [map_add, map_smul]
        rfl
      _ = 0 := by
        dsimp [t]
        field_simp [hαne]
        ring
  have hPline : P ∈ line[ℝ, A, B] := by
    have hspan : P -ᵥ A ∈ ℝ ∙ (B -ᵥ A) :=
      putnam_1970_b6_mem_span_of_areaForm_eq_zero
        (v := B -ᵥ A) (w := P -ᵥ A) (vsub_ne_zero.mpr hAB.symm)
        (by simpa [ω] using hParea)
    rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hc⟩
    rw [← vsub_vadd P A]
    exact vadd_left_mem_affineSpan_pair.2 ⟨c, hc⟩
  rw [AffineSubspace.sOppSide_iff_exists_left
    (s := line[ℝ, A, B]) (x := C) (y := D) (p₁ := A)
    (left_mem_affineSpan_pair ℝ A B)]
  refine ⟨hCnot, hDnot, P, hPline, ?_⟩
  rw [hPD]
  exact SameRay.sameRay_pos_smul_right (C -ᵥ A) htpos

private lemma putnam_1970_b6_areaForm_product_pos_of_ne_zero_of_not_sOppSide
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hprod_ne :
      Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) *
          Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (D -ᵥ A) ≠ 0)
    (hnopp : ¬ line[ℝ, A, B].SOppSide C D) :
    0 <
      Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) *
        Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (D -ᵥ A) := by
  by_cases hneg :
      Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) *
          Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (D -ᵥ A) < 0
  · exact False.elim (hnopp (putnam_1970_b6_sOppSide_of_areaForm_product_neg hAB hneg))
  · exact lt_of_le_of_ne (not_lt.mp hneg) hprod_ne.symm

private lemma putnam_1970_b6_sSameSide_of_areaForm_product_pos
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D : EuclideanSpace ℝ (Fin 2)} (hAB : A ≠ B)
    (hprod :
      0 <
        Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) *
          Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (D -ᵥ A)) :
    line[ℝ, A, B].SSameSide C D := by
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  let α := ω (B -ᵥ A) (C -ᵥ A)
  let β := ω (B -ᵥ A) (D -ᵥ A)
  have hprod' : 0 < α * β := by
    simpa [α, β, ω] using hprod
  have hα_ne : α ≠ 0 := by
    exact (mul_ne_zero_iff.mp hprod'.ne').1
  have hβ_ne : β ≠ 0 := by
    exact (mul_ne_zero_iff.mp hprod'.ne').2
  have hCnot : C ∉ line[ℝ, A, B] := by
    intro hCline
    exact hα_ne (by
      simpa [α, ω] using putnam_1970_b6_areaForm_eq_zero_of_mem_line hCline)
  have hDnot : D ∉ line[ℝ, A, B] := by
    intro hDline
    exact hβ_ne (by
      simpa [β, ω] using putnam_1970_b6_areaForm_eq_zero_of_mem_line hDline)
  let k : ℝ := β / α
  have hk_pos : 0 < k := by
    rcases mul_pos_iff.mp hprod' with hpos | hneg
    · exact div_pos hpos.2 hpos.1
    · exact div_pos_of_neg_of_neg hneg.2 hneg.1
  let P : EuclideanSpace ℝ (Fin 2) := (-k • (C -ᵥ A)) +ᵥ D
  have hDP : D -ᵥ P = k • (C -ᵥ A) := by
    simp [P]
  have hParea : ω (B -ᵥ A) (P -ᵥ A) = 0 := by
    have hPA : P -ᵥ A = (D -ᵥ A) - k • (C -ᵥ A) := by
      simp [P, vsub_eq_sub]
      module
    calc
      ω (B -ᵥ A) (P -ᵥ A) =
          ω (B -ᵥ A) ((D -ᵥ A) - k • (C -ᵥ A)) := by rw [hPA]
      _ = β - k * α := by
        simp [α, β, ω, map_sub, map_smul]
      _ = 0 := by
        dsimp [k]
        field_simp [hα_ne]
        ring
  have hPline : P ∈ line[ℝ, A, B] := by
    have hspan : P -ᵥ A ∈ ℝ ∙ (B -ᵥ A) :=
      putnam_1970_b6_mem_span_of_areaForm_eq_zero
        (v := B -ᵥ A) (w := P -ᵥ A) (vsub_ne_zero.mpr hAB.symm) (by
          simpa [ω] using hParea)
    rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hc⟩
    rw [← vsub_vadd P A]
    exact vadd_left_mem_affineSpan_pair.2 ⟨c, hc⟩
  rw [AffineSubspace.sSameSide_iff_exists_left
    (s := line[ℝ, A, B]) (x := C) (y := D) (p₁ := A)
    (left_mem_affineSpan_pair ℝ A B)]
  refine ⟨hCnot, hDnot, P, hPline, ?_⟩
  rw [hDP]
  exact SameRay.sameRay_pos_smul_right (C -ᵥ A) hk_pos

private lemma putnam_1970_b6_mem_segment_of_areaForm_weights_sameSign
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D X : EuclideanSpace ℝ (Fin 2)} {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1)
    (hX : X = a • A + b • B + c • C + d • D)
    (hXarea :
      Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (X -ᵥ A) = 0)
    (hsame :
      0 <
        Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) *
          Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (D -ᵥ A)) :
    X ∈ segment ℝ A B := by
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  let α := ω (B -ᵥ A) (C -ᵥ A)
  let β := ω (B -ᵥ A) (D -ᵥ A)
  have hdecomp :
      X -ᵥ A = b • (B -ᵥ A) + c • (C -ᵥ A) + d • (D -ᵥ A) := by
    have ha' : a = 1 - b - c - d := by linarith
    rw [hX, ha']
    simp only [vsub_eq_sub]
    module
  have hself : ω (B -ᵥ A) (B -ᵥ A) = 0 := by
    simpa [ω] using
      (Orientation.areaForm_apply_self (o := Module.Oriented.positiveOrientation) (B -ᵥ A))
  have harea_eval :
      ω (B -ᵥ A) (X -ᵥ A) =
        b * ω (B -ᵥ A) (B -ᵥ A) + c * α + d * β := by
    rw [hdecomp]
    dsimp [α, β]
    simp only [map_add, map_smul, smul_eq_mul]
  have harea_sum : c * α + d * β = 0 := by
    calc
      c * α + d * β = ω (B -ᵥ A) (X -ᵥ A) := by
        rw [harea_eval, hself]
        ring
      _ = 0 := by
        simpa [ω] using hXarea
  have hsame' : 0 < α * β := by
    simpa [α, β, ω] using hsame
  have hcases : (0 < α ∧ 0 < β) ∨ (α < 0 ∧ β < 0) :=
    mul_pos_iff.mp hsame'
  have hcprod : c * α = 0 := by
    rcases hcases with hpos | hneg
    · have hcprod_nonneg : 0 ≤ c * α := mul_nonneg hc hpos.1.le
      have hdprod_nonneg : 0 ≤ d * β := mul_nonneg hd hpos.2.le
      nlinarith
    · have hcprod_nonpos : c * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hneg.1.le
      have hdprod_nonpos : d * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd hneg.2.le
      nlinarith
  have hdprod : d * β = 0 := by
    nlinarith [harea_sum, hcprod]
  have hαne : α ≠ 0 := by
    rcases hcases with hpos | hneg
    · exact ne_of_gt hpos.1
    · exact ne_of_lt hneg.1
  have hβne : β ≠ 0 := by
    rcases hcases with hpos | hneg
    · exact ne_of_gt hpos.2
    · exact ne_of_lt hneg.2
  have hc0 : c = 0 := (mul_eq_zero.mp hcprod).resolve_right hαne
  have hd0 : d = 0 := (mul_eq_zero.mp hdprod).resolve_right hβne
  have hsum_ab : a + b = 1 := by
    nlinarith only [hsum, hc0, hd0]
  have hble : b ≤ 1 := by
    nlinarith only [ha, hsum_ab]
  have ha_eq : a = 1 - b := by
    nlinarith only [hsum_ab]
  rw [segment_eq_image_lineMap]
  refine ⟨b, ⟨hb, hble⟩, ?_⟩
  calc
    AffineMap.lineMap A B b = (1 - b) • A + b • B := by
      simpa using (AffineMap.lineMap_apply_module A B b)
    _ = a • A + b • B + c • C + d • D := by
      rw [ha_eq, hc0, hd0]
      module
    _ = X := hX.symm

private lemma putnam_1970_b6_mem_segment_of_mem_convexHull_quad_area_sameSign
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (hXhull : X ∈ convexHull ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hXarea :
      Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (X -ᵥ A) = 0)
    (hsame :
      0 <
        Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) *
          Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (D -ᵥ A)) :
    X ∈ segment ℝ A B := by
  classical
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := {A, B, C, D}
  have hXhull' : X ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [s] using hXhull
  rcases (Finset.mem_convexHull'.1 hXhull') with ⟨w, hw_nonneg, hw_sum, hw_eq⟩
  have ha : 0 ≤ w A := hw_nonneg A (by simp [s])
  have hb : 0 ≤ w B := hw_nonneg B (by simp [s])
  have hc : 0 ≤ w C := hw_nonneg C (by simp [s])
  have hd : 0 ≤ w D := hw_nonneg D (by simp [s])
  have hsum : w A + w B + w C + w D = 1 := by
    simpa [s, hAB, hAC, hAD, hBC, hBD, hCD, add_assoc] using hw_sum
  have hX :
      X = w A • A + w B • B + w C • C + w D • D := by
    symm
    simpa [s, hAB, hAC, hAD, hBC, hBD, hCD, add_assoc] using hw_eq
  exact putnam_1970_b6_mem_segment_of_areaForm_weights_sameSign
    (A := A) (B := B) (C := C) (D := D) (X := X)
    (a := w A) (b := w B) (c := w C) (d := w D)
    ha hb hc hd hsum hX hXarea hsame

private lemma putnam_1970_b6_areaForm_product_pos_of_mem_convexHull_quad_notMem_line_area_sameSign
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (hXhull : X ∈ convexHull ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hXnot : X ∉ line[ℝ, A, B])
    (hsame :
      0 <
        Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) *
          Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (D -ᵥ A)) :
    0 <
      Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (C -ᵥ A) *
        Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (X -ᵥ A) := by
  classical
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  let α := ω (B -ᵥ A) (C -ᵥ A)
  let β := ω (B -ᵥ A) (D -ᵥ A)
  let γ := ω (B -ᵥ A) (X -ᵥ A)
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := {A, B, C, D}
  have hXhull' : X ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [s] using hXhull
  rcases (Finset.mem_convexHull'.1 hXhull') with ⟨w, hw_nonneg, hw_sum, hw_eq⟩
  have hb : 0 ≤ w B := hw_nonneg B (by simp [s])
  have hc : 0 ≤ w C := hw_nonneg C (by simp [s])
  have hd : 0 ≤ w D := hw_nonneg D (by simp [s])
  have hsum : w A + w B + w C + w D = 1 := by
    simpa [s, hAB, hAC, hAD, hBC, hBD, hCD, add_assoc] using hw_sum
  have hX :
      X = w A • A + w B • B + w C • C + w D • D := by
    symm
    simpa [s, hAB, hAC, hAD, hBC, hBD, hCD, add_assoc] using hw_eq
  have hdecomp :
      X -ᵥ A = w B • (B -ᵥ A) + w C • (C -ᵥ A) + w D • (D -ᵥ A) := by
    have ha' : w A = 1 - w B - w C - w D := by linarith
    rw [hX, ha']
    simp only [vsub_eq_sub]
    module
  have hself : ω (B -ᵥ A) (B -ᵥ A) = 0 := by
    simpa [ω] using
      (Orientation.areaForm_apply_self (o := Module.Oriented.positiveOrientation) (B -ᵥ A))
  have hγ_eval : γ = w C * α + w D * β := by
    calc
      γ = ω (B -ᵥ A) (X -ᵥ A) := rfl
      _ =
          w B * ω (B -ᵥ A) (B -ᵥ A) + w C * α + w D * β := by
        rw [hdecomp]
        dsimp [α, β]
        simp only [map_add, map_smul, smul_eq_mul]
      _ = w C * α + w D * β := by
        rw [hself]
        ring
  have hsame' : 0 < α * β := by
    simpa [α, β, ω] using hsame
  have hcases : (0 < α ∧ 0 < β) ∨ (α < 0 ∧ β < 0) :=
    mul_pos_iff.mp hsame'
  have hγ_ne : γ ≠ 0 := by
    intro hγzero
    have hspan : X -ᵥ A ∈ ℝ ∙ (B -ᵥ A) :=
      putnam_1970_b6_mem_span_of_areaForm_eq_zero
        (v := B -ᵥ A) (w := X -ᵥ A) (vsub_ne_zero.mpr hAB.symm) (by
          simpa [γ, ω] using hγzero)
    rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hc⟩
    exact hXnot (by
      rw [← vsub_vadd X A]
      exact vadd_left_mem_affineSpan_pair.2 ⟨c, hc⟩)
  have hαγ : 0 < α * γ := by
    rcases hcases with hpos | hneg
    · have hγ_nonneg : 0 ≤ γ := by
        rw [hγ_eval]
        exact add_nonneg (mul_nonneg hc hpos.1.le) (mul_nonneg hd hpos.2.le)
      exact mul_pos hpos.1 (lt_of_le_of_ne hγ_nonneg hγ_ne.symm)
    · have hγ_nonpos : γ ≤ 0 := by
        rw [hγ_eval]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hneg.1.le)
          (mul_nonpos_of_nonneg_of_nonpos hd hneg.2.le)
      exact mul_pos_of_neg_of_neg hneg.1 (lt_of_le_of_ne hγ_nonpos hγ_ne)
  simpa [α, γ, ω] using hαγ

private lemma putnam_1970_b6_mem_segment_of_mem_convexHull_quad_sSameSide
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (hXhull : X ∈ convexHull ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hXline : X ∈ line[ℝ, A, B])
    (hsame : line[ℝ, A, B].SSameSide C D) :
    X ∈ segment ℝ A B := by
  exact putnam_1970_b6_mem_segment_of_mem_convexHull_quad_area_sameSign
    (A := A) (B := B) (C := C) (D := D) (X := X)
    hAB hAC hAD hBC hBD hCD hXhull
    (putnam_1970_b6_areaForm_eq_zero_of_mem_line hXline)
    (putnam_1970_b6_areaForm_product_pos_of_sSameSide hAB hsame)

private lemma putnam_1970_b6_sSameSide_of_mem_convexHull_quad_sSameSide
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D X : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (hXhull : X ∈ convexHull ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hXnot : X ∉ line[ℝ, A, B])
    (hsame : line[ℝ, A, B].SSameSide C D) :
    line[ℝ, A, B].SSameSide X C := by
  classical
  let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    Module.Oriented.positiveOrientation.areaForm
  let α := ω (B -ᵥ A) (C -ᵥ A)
  let β := ω (B -ᵥ A) (D -ᵥ A)
  let γ := ω (B -ᵥ A) (X -ᵥ A)
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := {A, B, C, D}
  have hXhull' : X ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [s] using hXhull
  rcases (Finset.mem_convexHull'.1 hXhull') with ⟨w, hw_nonneg, hw_sum, hw_eq⟩
  have hc : 0 ≤ w C := hw_nonneg C (by simp [s])
  have hd : 0 ≤ w D := hw_nonneg D (by simp [s])
  have hsum : w A + w B + w C + w D = 1 := by
    simpa [s, hAB, hAC, hAD, hBC, hBD, hCD, add_assoc] using hw_sum
  have hX :
      X = w A • A + w B • B + w C • C + w D • D := by
    symm
    simpa [s, hAB, hAC, hAD, hBC, hBD, hCD, add_assoc] using hw_eq
  have hdecomp :
      X -ᵥ A = w B • (B -ᵥ A) + w C • (C -ᵥ A) + w D • (D -ᵥ A) := by
    have ha' : w A = 1 - w B - w C - w D := by linarith
    rw [hX, ha']
    simp only [vsub_eq_sub]
    module
  have hself : ω (B -ᵥ A) (B -ᵥ A) = 0 := by
    simpa [ω] using
      (Orientation.areaForm_apply_self (o := Module.Oriented.positiveOrientation) (B -ᵥ A))
  have hγ_eval : γ = w C * α + w D * β := by
    calc
      γ = ω (B -ᵥ A) (X -ᵥ A) := rfl
      _ =
          w B * ω (B -ᵥ A) (B -ᵥ A) + w C * α + w D * β := by
        rw [hdecomp]
        dsimp [α, β]
        simp only [map_add, map_smul, smul_eq_mul]
      _ = w C * α + w D * β := by
        rw [hself]
        ring
  have hγ_ne : γ ≠ 0 := by
    intro hγzero
    have hspan : X -ᵥ A ∈ ℝ ∙ (B -ᵥ A) :=
      putnam_1970_b6_mem_span_of_areaForm_eq_zero
        (v := B -ᵥ A) (w := X -ᵥ A) (vsub_ne_zero.mpr hAB.symm) (by
          simpa [γ, ω] using hγzero)
    rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hc⟩
    exact hXnot (by
      rw [← vsub_vadd X A]
      exact vadd_left_mem_affineSpan_pair.2 ⟨c, hc⟩)
  have hαβ : 0 < α * β := by
    simpa [α, β, ω] using
      putnam_1970_b6_areaForm_product_pos_of_sSameSide hAB hsame
  have hγα : 0 < γ * α := by
    rcases mul_pos_iff.mp hαβ with hpos | hneg
    · have hγ_nonneg : 0 ≤ γ := by
        rw [hγ_eval]
        exact add_nonneg (mul_nonneg hc hpos.1.le) (mul_nonneg hd hpos.2.le)
      exact mul_pos (lt_of_le_of_ne hγ_nonneg hγ_ne.symm) hpos.1
    · have hγ_nonpos : γ ≤ 0 := by
        rw [hγ_eval]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hneg.1.le)
          (mul_nonpos_of_nonneg_of_nonpos hd hneg.2.le)
      exact mul_pos_of_neg_of_neg (lt_of_le_of_ne hγ_nonpos hγ_ne) hneg.1
  exact putnam_1970_b6_sSameSide_of_areaForm_product_pos hAB (by
    simpa [γ, α, ω] using hγα)

private lemma putnam_1970_b6_not_sOppSide_of_dist_le_orthogonalProjection
    {s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    [Nonempty s] [s.direction.HasOrthogonalProjection]
    {O X : EuclideanSpace ℝ (Fin 2)}
    (hXdist : dist O X ≤ dist O (orthogonalProjection s O)) :
    ¬ s.SOppSide O X := by
  intro hopp
  rcases hopp.exists_sbtw with ⟨P, hP, hPbtw⟩
  have hP_lt : dist O P < dist O X := by
    have hlt := hPbtw.dist_lt_max_dist O
    simpa [dist_comm, max_eq_right dist_nonneg] using hlt
  have hproj_le : dist O (orthogonalProjection s O) ≤ dist O P := by
    rw [dist_orthogonalProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem (SetLike.mem_coe.2 hP)
  linarith

private lemma putnam_1970_b6_mem_segment_of_mem_line_of_not_sOppSide_adjacent
    {A B C D O X : EuclideanSpace ℝ (Fin 2)}
    (hXline : X ∈ line[ℝ, A, B])
    (hBnot : B ∉ line[ℝ, C, A])
    (hAnot : A ∉ line[ℝ, B, D])
    (hCA_same : line[ℝ, C, A].SSameSide B O)
    (hBD_same : line[ℝ, B, D].SSameSide A O)
    (hnotCA : ¬ line[ℝ, C, A].SOppSide O X)
    (hnotBD : ¬ line[ℝ, B, D].SOppSide O X) :
    X ∈ segment ℝ A B := by
  rcases (mem_affineSpan_pair_iff_exists_lineMap_eq.1 hXline) with ⟨t, htX⟩
  have ht_nonneg : 0 ≤ t := by
    by_contra htneg'
    have htneg : t < 0 := lt_of_not_ge htneg'
    have hXB : line[ℝ, C, A].SOppSide X B := by
      simpa [htX] using
        (AffineSubspace.sOppSide_lineMap_left
          (s := line[ℝ, C, A]) (x := A) (y := B)
          (right_mem_affineSpan_pair ℝ C A) hBnot htneg)
    exact hnotCA ((hXB.trans_sSameSide hCA_same).symm)
  have ht_le_one : t ≤ 1 := by
    by_contra htone'
    have htgt : 1 < t := lt_of_not_ge htone'
    have hparam : 1 - t < 0 := by linarith
    have hXA : line[ℝ, B, D].SOppSide X A := by
      have hline :
          AffineMap.lineMap B A (1 - t) = X := by
        rw [← htX]
        simp [AffineMap.lineMap_apply_module]
        module
      simpa [hline] using
        (AffineSubspace.sOppSide_lineMap_left
          (s := line[ℝ, B, D]) (x := B) (y := A)
          (left_mem_affineSpan_pair ℝ B D) hAnot hparam)
    exact hnotBD ((hXA.trans_sSameSide hBD_same).symm)
  rw [segment_eq_image_lineMap]
  exact ⟨t, ⟨ht_nonneg, ht_le_one⟩, htX⟩

private lemma putnam_1970_b6_sphere_tangent_line_of_unique_inter
    {s : Sphere (EuclideanSpace ℝ (Fin 2))} {T A B : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) (hTline : T ∈ line[ℝ, A, B]) (hTmem : T ∈ s)
    (hunique : ∀ X : EuclideanSpace ℝ (Fin 2), X ∈ line[ℝ, A, B] → X ∈ s → X = T) :
    s.IsTangentAt T line[ℝ, A, B] := by
  let side : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, A, B]
  have hdir : B -ᵥ A ∈ side.direction := by
    dsimp [side]
    rw [direction_affineSpan, vectorSpan_pair_rev]
    exact Submodule.mem_span_singleton_self (B -ᵥ A)
  let Q : EuclideanSpace ℝ (Fin 2) := (B -ᵥ A) +ᵥ T
  have hQline : Q ∈ side :=
    AffineSubspace.vadd_mem_of_mem_direction hdir hTline
  have hQneT : Q ≠ T := by
    intro hQT
    have hBAzero : B -ᵥ A = 0 := by
      simpa [Q] using congrArg (fun X => X -ᵥ T) hQT
    exact (vsub_ne_zero.mpr hAB.symm) hBAzero
  have hTQline_eq : line[ℝ, T, Q] = side :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hTline hQline hQneT.symm
  have hsecond_line : s.secondInter T (Q -ᵥ T) ∈ side := by
    rw [← hTQline_eq]
    exact Sphere.secondInter_vsub_mem_affineSpan s T Q
  have hsecond_mem : s.secondInter T (Q -ᵥ T) ∈ s := by
    rw [Sphere.secondInter_mem]
    exact hTmem
  have hsecond_eq : s.secondInter T (Q -ᵥ T) = T :=
    hunique _ hsecond_line hsecond_mem
  have hinner_dir : ⟪B -ᵥ A, T -ᵥ s.center⟫ = 0 := by
    have hinner_Q : ⟪Q -ᵥ T, T -ᵥ s.center⟫ = 0 :=
      (Sphere.secondInter_eq_self_iff.mp hsecond_eq)
    simpa [Q] using hinner_Q
  refine ⟨hTmem, hTline, ?_⟩
  intro X hX
  change X ∈ s.orthRadius T
  rw [Sphere.mem_orthRadius_iff_inner_left]
  have hXdir : X -ᵥ T ∈ side.direction :=
    AffineSubspace.vsub_mem_direction hX hTline
  rw [direction_affineSpan, vectorSpan_pair_rev] at hXdir
  rcases Submodule.mem_span_singleton.mp hXdir with ⟨a, ha⟩
  rw [← ha, inner_smul_left, hinner_dir, mul_zero]

private lemma putnam_1970_b6_contact_bridge
    (L : ZMod 4 → EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hlens : dist (L 0) (L 1) > 0 ∧ dist (L 1) (L 2) > 0 ∧
      dist (L 2) (L 3) > 0 ∧ dist (L 3) (L 0) > 0)
    (hcircum : ∃ (O : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      O ∈ convexHull ℝ S ∧ r > 0 ∧ ∀ i : ZMod 4,
      ∃! I : EuclideanSpace ℝ (Fin 2),
        Collinear ℝ {I, L i, L (i + 1)} ∧ dist O I = r) :
    ∃ (O : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (T : ZMod 4 → EuclideanSpace ℝ (Fin 2)),
      O ∈ convexHull ℝ S ∧ r > 0 ∧
      (∀ i : ZMod 4,
        Collinear ℝ ({T i, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          dist O (T i) = r) ∧
      (∀ i : ZMod 4, T i ∈ line[ℝ, L i, L (i + 1)]) ∧
      (∀ i : ZMod 4, ∀ I : EuclideanSpace ℝ (Fin 2),
        Collinear ℝ ({I, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          dist O I = r → I = T i) ∧
      (∀ i : ZMod 4,
        (⟨O, r⟩ : Sphere (EuclideanSpace ℝ (Fin 2))).IsTangentAt
          (T i) (line[ℝ, L i, L (i + 1)])) := by
  classical
  have hside_ne : ∀ i : ZMod 4, L i ≠ L (i + 1) := by
    intro i
    fin_cases i <;> simp
    · exact dist_pos.mp hlens.1
    · exact dist_pos.mp hlens.2.1
    · exact dist_pos.mp hlens.2.2.1
    · exact dist_pos.mp hlens.2.2.2
  rcases hcircum with ⟨O, r, hOconvex, hrpos, hcontact_exists⟩
  let T : ZMod 4 → EuclideanSpace ℝ (Fin 2) :=
    fun i => Classical.choose (ExistsUnique.exists (hcontact_exists i))
  have hT_spec : ∀ i : ZMod 4,
      Collinear ℝ ({T i, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        dist O (T i) = r := by
    intro i
    exact Classical.choose_spec (ExistsUnique.exists (hcontact_exists i))
  have hT_line : ∀ i : ZMod 4, T i ∈ line[ℝ, L i, L (i + 1)] := by
    intro i
    exact putnam_1970_b6_collinear_left_mem_line (hT_spec i).1 (hside_ne i)
  have hT_unique : ∀ i : ZMod 4, ∀ I : EuclideanSpace ℝ (Fin 2),
      Collinear ℝ ({I, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        dist O I = r → I = T i := by
    intro i I hI
    exact ExistsUnique.unique (hcontact_exists i) hI (hT_spec i)
  have hT_sphere : ∀ i : ZMod 4,
      T i ∈ (⟨O, r⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) := by
    intro i
    rw [EuclideanGeometry.mem_sphere']
    exact (hT_spec i).2
  have hT_tangent : ∀ i : ZMod 4,
      (⟨O, r⟩ : Sphere (EuclideanSpace ℝ (Fin 2))).IsTangentAt
        (T i) (line[ℝ, L i, L (i + 1)]) := by
    intro i
    refine putnam_1970_b6_sphere_tangent_line_of_unique_inter
      (hside_ne i) (hT_line i) (hT_sphere i) ?_
    intro X hXline hXsphere
    apply hT_unique i X
    constructor
    · exact collinear_insert_of_mem_affineSpan_pair hXline
    · rw [EuclideanGeometry.mem_sphere'] at hXsphere
      exact hXsphere
  exact ⟨O, r, T, hOconvex, hrpos, hT_spec, hT_line, hT_unique, hT_tangent⟩

private lemma putnam_1970_b6_tangent_line_eq_orthRadius
    {s : Sphere (EuclideanSpace ℝ (Fin 2))} {A B T : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) (hr : s.radius ≠ 0)
    (ht : s.IsTangentAt T line[ℝ, A, B]) :
    line[ℝ, A, B] = s.orthRadius T := by
  refine ht.eq_orthRadius_of_finrank_add_one_eq hr ?_
  rw [direction_affineSpan, vectorSpan_pair_rev,
    finrank_span_singleton (vsub_ne_zero.mpr hAB.symm)]
  simp

private lemma putnam_1970_b6_tangent_angle_eq_arctan_of_mem
    {s : Sphere (EuclideanSpace ℝ (Fin 2))}
    {as : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {A T : EuclideanSpace ℝ (Fin 2)}
    (ht : s.IsTangentAt T as) (hA : A ∈ as) (hTA : T ≠ A) :
    ∠ T A s.center = Real.arctan (s.radius / dist A T) := by
  have hright : ∠ s.center T A = Real.pi / 2 := by
    simpa [angle_comm] using ht.angle_eq_pi_div_two hA
  have hangle := EuclideanGeometry.angle_eq_arctan_of_angle_eq_pi_div_two
    (p₁ := s.center) (p₂ := T) (p₃ := A) hright hTA.symm
  have hdist : dist s.center T = s.radius := by
    rw [dist_comm]
    exact EuclideanGeometry.mem_sphere.mp ht.mem_sphere
  simpa [hdist] using hangle

private lemma putnam_1970_b6_two_zsmul_oangle_eq_of_mem_lines
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C T U : EuclideanSpace ℝ (Fin 2)}
    (hT : T ∈ line[ℝ, A, B]) (hU : U ∈ line[ℝ, A, C])
    (hBA : B ≠ A) (hTA : T ≠ A) (hCA : C ≠ A) (hUA : U ≠ A) :
    (2 : ℤ) • ∡ B A C = (2 : ℤ) • ∡ T A U := by
  have hcolT : Collinear ℝ ({T, A, B} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_of_mem_affineSpan_pair hT
  have hcol_left : Collinear ℝ ({B, A, T} : Set (EuclideanSpace ℝ (Fin 2))) := by
    exact collinear_insert_of_mem_affineSpan_pair
      (hcolT.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hTA.symm)
  have hcolU : Collinear ℝ ({U, A, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_of_mem_affineSpan_pair hU
  have hcol_right : Collinear ℝ ({C, A, U} : Set (EuclideanSpace ℝ (Fin 2))) := by
    exact collinear_insert_of_mem_affineSpan_pair
      (hcolU.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hUA.symm)
  calc
    (2 : ℤ) • ∡ B A C = (2 : ℤ) • ∡ T A C :=
      hcol_left.two_zsmul_oangle_eq_left hBA hTA
    _ = (2 : ℤ) • ∡ T A U :=
      hcol_right.two_zsmul_oangle_eq_right hCA hUA

private lemma putnam_1970_b6_two_zsmul_oangle_left_eq_oangle_of_bisector
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C O : EuclideanSpace ℝ (Fin 2)}
    (hbis : ∡ B A O = ∡ O A C) (hBA : B ≠ A) (hOA : O ≠ A) (hCA : C ≠ A) :
    (2 : ℤ) • ∡ B A O = ∡ B A C := by
  calc
    (2 : ℤ) • ∡ B A O = ∡ B A O + ∡ B A O := by
      rw [two_zsmul]
    _ = ∡ B A O + ∡ O A C := by
      rw [hbis]
    _ = ∡ B A C :=
      oangle_add hBA hOA hCA

private lemma putnam_1970_b6_opposite_two_zsmul_eq_of_side_splits
    {G : Type*} [AddCommGroup G] {A B a C D c : G}
    (hsideA : (2 : ℤ) • A = (2 : ℤ) • B)
    (hsplitA : (2 : ℤ) • a = B)
    (hsideC : (2 : ℤ) • C = (2 : ℤ) • D)
    (hsplitC : (2 : ℤ) • c = D)
    (hhalf : (4 : ℤ) • a = -((4 : ℤ) • c)) :
    (2 : ℤ) • A = -((2 : ℤ) • C) := by
  calc
    (2 : ℤ) • A = (2 : ℤ) • B := hsideA
    _ = (2 : ℤ) • ((2 : ℤ) • a) := by rw [← hsplitA]
    _ = (4 : ℤ) • a := by rw [← mul_zsmul]; norm_num
    _ = -((4 : ℤ) • c) := hhalf
    _ = -((2 : ℤ) • ((2 : ℤ) • c)) := by
      congr 1
      rw [← mul_zsmul]
      norm_num
    _ = -((2 : ℤ) • D) := by rw [hsplitC]
    _ = -((2 : ℤ) • C) := by rw [hsideC]

private lemma putnam_1970_b6_four_zsmul_coe_eq_neg_of_sum_eq_pi_div_two
    {x y : ℝ} (hxy : x + y = Real.pi / 2) :
    (4 : ℤ) • (x : Real.Angle) = -((4 : ℤ) • (y : Real.Angle)) := by
  rw [← Real.Angle.coe_zsmul, ← Real.Angle.coe_zsmul, ← Real.Angle.coe_neg,
    Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  refine ⟨1, ?_⟩
  rw [Int.cast_one, mul_one]
  norm_num [zsmul_eq_mul]
  nlinarith [hxy]

private lemma putnam_1970_b6_real_eq_pi_of_two_zsmul_coe_eq_zero
    {s : ℝ} (hspos : 0 < s) (hslt : s < 2 * Real.pi)
    (hangle : (2 : ℤ) • (s : Real.Angle) = 0) :
    s = Real.pi := by
  rcases Real.Angle.two_zsmul_eq_zero_iff.mp hangle with hzero | hpi
  · have hto : (s : Real.Angle).toReal = (0 : Real.Angle).toReal := by
      rw [hzero]
    by_cases hs_le_pi : s ≤ Real.pi
    · have hs_to : (s : Real.Angle).toReal = s := by
        rw [Real.Angle.toReal_coe_eq_self_iff]
        exact ⟨by linarith [Real.pi_pos], hs_le_pi⟩
      rw [hs_to] at hto
      simp at hto
      linarith
    · have hs_gt_pi : Real.pi < s := lt_of_not_ge hs_le_pi
      have hs_to : (s : Real.Angle).toReal = s - 2 * Real.pi := by
        rw [Real.Angle.toReal_coe_eq_self_sub_two_pi_iff]
        exact ⟨hs_gt_pi, by linarith [hslt, Real.pi_pos]⟩
      rw [hs_to] at hto
      simp at hto
      linarith [hslt]
  · have hto : (s : Real.Angle).toReal = (Real.pi : Real.Angle).toReal := by
      rw [hpi]
    by_cases hs_le_pi : s ≤ Real.pi
    · have hs_to : (s : Real.Angle).toReal = s := by
        rw [Real.Angle.toReal_coe_eq_self_iff]
        exact ⟨by linarith [Real.pi_pos], hs_le_pi⟩
      rw [hs_to, Real.Angle.toReal_pi] at hto
      exact hto
    · have hs_gt_pi : Real.pi < s := lt_of_not_ge hs_le_pi
      have hs_to : (s : Real.Angle).toReal = s - 2 * Real.pi := by
        rw [Real.Angle.toReal_coe_eq_self_sub_two_pi_iff]
        exact ⟨hs_gt_pi, by linarith [hslt, Real.pi_pos]⟩
      rw [hs_to, Real.Angle.toReal_pi] at hto
      linarith [hslt, Real.pi_pos]

private lemma putnam_1970_b6_two_zsmul_coe_sum_of_pos_oangle_sum
    {θ0 θ1 θ2 θ3 : Real.Angle} {a0 a1 a2 a3 : ℝ}
    (hsum : (2 : ℤ) • (θ0 + θ1 + θ2 + θ3) = 0)
    (h0 : θ0 = (a0 : Real.Angle)) (h1 : θ1 = (a1 : Real.Angle))
    (h2 : θ2 = (a2 : Real.Angle)) (h3 : θ3 = (a3 : Real.Angle)) :
    (2 : ℤ) • ((a0 + a1 + a2 + a3 : ℝ) : Real.Angle) = 0 := by
  subst θ0
  subst θ1
  subst θ2
  subst θ3
  simpa [Real.Angle.coe_add, add_assoc] using hsum

private lemma putnam_1970_b6_two_zsmul_coe_sum_of_neg_oangle_sum
    {θ0 θ1 θ2 θ3 : Real.Angle} {a0 a1 a2 a3 : ℝ}
    (hsum : (2 : ℤ) • (θ0 + θ1 + θ2 + θ3) = 0)
    (h0 : θ0 = -(a0 : Real.Angle)) (h1 : θ1 = -(a1 : Real.Angle))
    (h2 : θ2 = -(a2 : Real.Angle)) (h3 : θ3 = -(a3 : Real.Angle)) :
    (2 : ℤ) • ((a0 + a1 + a2 + a3 : ℝ) : Real.Angle) = 0 := by
  subst θ0
  subst θ1
  subst θ2
  subst θ3
  have hneg : (2 : ℤ) • (-((a0 + a1 + a2 + a3 : ℝ) : Real.Angle)) = 0 := by
    simpa [Real.Angle.coe_add, neg_add, add_assoc, add_comm, add_left_comm] using hsum
  have h := congrArg Neg.neg hneg
  simpa [zsmul_neg] using h

private lemma putnam_1970_b6_four_zsmul_oangle_eq_neg_of_sum_eq_pi_div_two_of_sign_eq
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (hsign_ne : (∡ A B C).sign ≠ 0)
    (hsign : (∡ A B C).sign = (∡ D E F).sign)
    (hang : ∠ A B C + ∠ D E F = Real.pi / 2) :
    (4 : ℤ) • ∡ A B C = -((4 : ℤ) • ∡ D E F) := by
  rcases (∡ A B C).sign.trichotomy with hneg | hzero | hpos
  · have hoangle_left : ∡ A B C = -(∠ A B C : Real.Angle) :=
      EuclideanGeometry.oangle_eq_neg_angle_of_sign_eq_neg_one hneg
    have hoangle_right : ∡ D E F = -(∠ D E F : Real.Angle) :=
      EuclideanGeometry.oangle_eq_neg_angle_of_sign_eq_neg_one (by
        simpa [← hsign] using hneg)
    have hbase := putnam_1970_b6_four_zsmul_coe_eq_neg_of_sum_eq_pi_div_two hang
    rw [hoangle_left, hoangle_right]
    simpa [zsmul_neg] using congrArg Neg.neg hbase
  · exact False.elim (hsign_ne hzero)
  · have hoangle_left : ∡ A B C = (∠ A B C : Real.Angle) :=
      EuclideanGeometry.oangle_eq_angle_of_sign_eq_one hpos
    have hoangle_right : ∡ D E F = (∠ D E F : Real.Angle) :=
      EuclideanGeometry.oangle_eq_angle_of_sign_eq_one (by
        simpa [← hsign] using hpos)
    rw [hoangle_left, hoangle_right]
    exact putnam_1970_b6_four_zsmul_coe_eq_neg_of_sum_eq_pi_div_two hang

private lemma putnam_1970_b6_quadrilateral_oangle_sum
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) (hBC : B ≠ C) (hCD : C ≠ D) (hDA : D ≠ A) :
    ∡ D A B + ∡ A B C + ∡ B C D + ∡ C D A = 0 := by
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
    Module.Oriented.positiveOrientation
  let e0 : EuclideanSpace ℝ (Fin 2) := B -ᵥ A
  let e1 : EuclideanSpace ℝ (Fin 2) := C -ᵥ B
  let e2 : EuclideanSpace ℝ (Fin 2) := D -ᵥ C
  let e3 : EuclideanSpace ℝ (Fin 2) := A -ᵥ D
  have he0 : e0 ≠ 0 := vsub_ne_zero.mpr hAB.symm
  have he1 : e1 ≠ 0 := vsub_ne_zero.mpr hBC.symm
  have he2 : e2 ≠ 0 := vsub_ne_zero.mpr hCD.symm
  have he3 : e3 ≠ 0 := vsub_ne_zero.mpr hDA.symm
  have hcycle :
      o.oangle e0 e1 + o.oangle e1 e2 + o.oangle e2 e3 + o.oangle e3 e0 = 0 := by
    calc
      o.oangle e0 e1 + o.oangle e1 e2 + o.oangle e2 e3 + o.oangle e3 e0 =
          o.oangle e0 e2 + o.oangle e2 e3 + o.oangle e3 e0 := by
        rw [o.oangle_add he0 he1 he2]
      _ = o.oangle e0 e3 + o.oangle e3 e0 := by
        rw [o.oangle_add he0 he2 he3]
      _ = o.oangle e0 e0 := by
        rw [o.oangle_add he0 he3 he0]
      _ = 0 := by
        rw [Orientation.oangle_self]
  have hDAB : ∡ D A B = o.oangle (-e3) e0 := by
    simp [EuclideanGeometry.oangle, o, e0, e3]
  have hABC : ∡ A B C = o.oangle (-e0) e1 := by
    simp [EuclideanGeometry.oangle, o, e0, e1]
  have hBCD : ∡ B C D = o.oangle (-e1) e2 := by
    simp [EuclideanGeometry.oangle, o, e1, e2]
  have hCDA : ∡ C D A = o.oangle (-e2) e3 := by
    simp [EuclideanGeometry.oangle, o, e2, e3]
  rw [hDAB, hABC, hBCD, hCDA]
  rw [o.oangle_neg_left he3 he0, o.oangle_neg_left he0 he1,
    o.oangle_neg_left he1 he2, o.oangle_neg_left he2 he3]
  have h4pi : (4 : ℕ) • (Real.pi : Real.Angle) = 0 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, add_nsmul,
      Real.Angle.two_nsmul_coe_pi, zero_add]
  calc
    o.oangle e3 e0 + Real.pi + (o.oangle e0 e1 + Real.pi) +
          (o.oangle e1 e2 + Real.pi) + (o.oangle e2 e3 + Real.pi) =
          (o.oangle e0 e1 + o.oangle e1 e2 + o.oangle e2 e3 + o.oangle e3 e0) +
          (4 : ℕ) • (Real.pi : Real.Angle) := by
      abel_nf
    _ = 0 := by
      rw [hcycle, h4pi, zero_add]

private lemma putnam_1970_b6_adjacent_tangent_points_ne
    {s : Sphere (EuclideanSpace ℝ (Fin 2))}
    {A B C T₁ T₂ : EuclideanSpace ℝ (Fin 2)}
    (hAB : A ≠ B) (hCA : C ≠ A)
    (hnot : ¬ Collinear ℝ ({C, A, B} : Set (EuclideanSpace ℝ (Fin 2))))
    (hr : s.radius ≠ 0)
    (htAB : s.IsTangentAt T₁ line[ℝ, A, B])
    (htCA : s.IsTangentAt T₂ line[ℝ, C, A]) :
    T₁ ≠ T₂ := by
  intro hT
  have hlineAB : line[ℝ, A, B] = s.orthRadius T₁ :=
    putnam_1970_b6_tangent_line_eq_orthRadius hAB hr htAB
  have hlineCA : line[ℝ, C, A] = s.orthRadius T₂ :=
    putnam_1970_b6_tangent_line_eq_orthRadius hCA hr htCA
  have hlineCA' : line[ℝ, C, A] = s.orthRadius T₁ := by
    simpa [hT] using hlineCA
  have hlines : line[ℝ, C, A] = line[ℝ, A, B] :=
    hlineCA'.trans hlineAB.symm
  apply hnot
  have hCline : C ∈ line[ℝ, A, B] := by
    rw [← hlines]
    exact left_mem_affineSpan_pair ℝ C A
  exact collinear_insert_of_mem_affineSpan_pair hCline

private lemma putnam_1970_b6_left_ne_of_dist_eq_of_ne
    {A T U : EuclideanSpace ℝ (Fin 2)} (h : dist A T = dist A U) (hne : T ≠ U) :
    T ≠ A := by
  intro hTA
  apply hne
  have hAU : dist A U = 0 := by
    simpa [hTA] using h.symm
  have hAeqU : A = U := dist_eq_zero.mp hAU
  rw [hTA, hAeqU]

private lemma putnam_1970_b6_right_ne_of_dist_eq_of_ne
    {A T U : EuclideanSpace ℝ (Fin 2)} (h : dist A T = dist A U) (hne : T ≠ U) :
    U ≠ A := by
  exact putnam_1970_b6_left_ne_of_dist_eq_of_ne h.symm hne.symm

private lemma putnam_1970_b6_tangential_product_sub_sigma
    (x0 x1 x2 x3 : ℝ) :
    (x0 + x1) * (x1 + x2) * (x2 + x3) * (x3 + x0) -
        (x0 + x1 + x2 + x3) *
          (x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3) =
      (x0 * x2 - x1 * x3) ^ 2 := by
  ring

private lemma putnam_1970_b6_tangent_product_eq_sigma_iff
    (x0 x1 x2 x3 : ℝ) :
    (x0 + x1) * (x1 + x2) * (x2 + x3) * (x3 + x0) =
        (x0 + x1 + x2 + x3) *
          (x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3) ↔
      x0 * x2 = x1 * x3 := by
  constructor
  · intro h
    have hsq : (x0 * x2 - x1 * x3) ^ 2 = 0 := by
      have hid := putnam_1970_b6_tangential_product_sub_sigma x0 x1 x2 x3
      nlinarith
    nlinarith [sq_nonneg (x0 * x2 - x1 * x3)]
  · intro h
    nlinarith [putnam_1970_b6_tangential_product_sub_sigma x0 x1 x2 x3]

private lemma putnam_1970_b6_tangent_cross_eq_of_area_sq_and_sigma
    (x0 x1 x2 x3 r : ℝ)
    (harea_sq :
      (r * (x0 + x1 + x2 + x3)) ^ 2 =
        (x0 + x1) * (x1 + x2) * (x2 + x3) * (x3 + x0))
    (hsigma :
      x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3 =
        r ^ 2 * (x0 + x1 + x2 + x3)) :
    x0 * x2 = x1 * x3 := by
  apply (putnam_1970_b6_tangent_product_eq_sigma_iff x0 x1 x2 x3).mp
  rw [← harea_sq, hsigma]
  ring

private lemma putnam_1970_b6_tangent_cross_eq_r_sq_of_sigma
    (x0 x1 x2 x3 r : ℝ)
    (hsum_pos : 0 < x0 + x1 + x2 + x3)
    (hcross : x0 * x2 = x1 * x3)
    (hsigma :
      x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3 =
        r ^ 2 * (x0 + x1 + x2 + x3)) :
    x0 * x2 = r ^ 2 := by
  have hfactor :
      x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3 =
        (x0 * x2) * (x0 + x1 + x2 + x3) := by
    calc
      x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3
          = x0 * x2 * x1 + x0 * (x1 * x3) + x0 * x2 * x3 + (x1 * x3) * x2 := by
        ring
      _ = x0 * x2 * x1 + x0 * (x0 * x2) + x0 * x2 * x3 + (x0 * x2) * x2 := by
        rw [← hcross]
      _ = (x0 * x2) * (x0 + x1 + x2 + x3) := by
        ring
  have hmul :
      (x0 * x2) * (x0 + x1 + x2 + x3) =
        r ^ 2 * (x0 + x1 + x2 + x3) := by
    rw [← hsigma, ← hfactor]
  exact mul_right_cancel₀ hsum_pos.ne' hmul

private lemma putnam_1970_b6_tangent_product_eq_r_sq_of_area_sq_and_sigma
    (x0 x1 x2 x3 r : ℝ)
    (hsum_pos : 0 < x0 + x1 + x2 + x3)
    (harea_sq :
      (r * (x0 + x1 + x2 + x3)) ^ 2 =
        (x0 + x1) * (x1 + x2) * (x2 + x3) * (x3 + x0))
    (hsigma :
      x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3 =
        r ^ 2 * (x0 + x1 + x2 + x3)) :
    x0 * x2 = r ^ 2 := by
  exact putnam_1970_b6_tangent_cross_eq_r_sq_of_sigma x0 x1 x2 x3 r hsum_pos
    (putnam_1970_b6_tangent_cross_eq_of_area_sq_and_sigma x0 x1 x2 x3 r harea_sq hsigma)
    hsigma

private lemma putnam_1970_b6_opposite_product_eq_of_area_sq_and_product
    (x0 x1 x2 x3 r : ℝ)
    (hx0 : 0 < x0) (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3)
    (harea_sq :
      (r * (x0 + x1 + x2 + x3)) ^ 2 =
        (x0 + x1) * (x1 + x2) * (x2 + x3) * (x3 + x0))
    (h02 : x0 * x2 = r ^ 2) :
    x1 * x3 = r ^ 2 := by
  let S := x0 + x1 + x2 + x3
  let Q := x0 ^ 2 + x0 * x1 + x0 * x2 + x0 * x3 +
    x1 * x2 + x1 * x3 + x2 ^ 2 + x2 * x3
  have hprod_eq :
      (x0 + x1) * (x1 + x2) * (x2 + x3) * (x3 + x0) =
        (x0 * x2) * S ^ 2 := by
    dsimp [S]
    rw [← harea_sq, h02]
    ring
  have hfactor :
      (x0 + x1) * (x1 + x2) * (x2 + x3) * (x3 + x0) -
          (x0 * x2) * S ^ 2 =
        (x1 * x3 - x0 * x2) * Q := by
    dsimp [S, Q]
    ring
  have hzero : (x1 * x3 - x0 * x2) * Q = 0 := by
    rw [← hfactor, hprod_eq]
    ring
  have hQpos : 0 < Q := by
    dsimp [Q]
    positivity
  have hmain : x1 * x3 - x0 * x2 = 0 := by
    exact (mul_eq_zero.mp hzero).resolve_right hQpos.ne'
  nlinarith

private lemma putnam_1970_b6_sigma_of_opposite_tangent_products
    (x0 x1 x2 x3 r : ℝ)
    (h02 : x0 * x2 = r ^ 2) (h13 : x1 * x3 = r ^ 2) :
    x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3 =
      r ^ 2 * (x0 + x1 + x2 + x3) := by
  calc
    x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3 =
        x1 * (x0 * x2) + x0 * (x1 * x3) + x3 * (x0 * x2) + x2 * (x1 * x3) := by
      ring
    _ = x1 * r ^ 2 + x0 * r ^ 2 + x3 * r ^ 2 + x2 * r ^ 2 := by
      rw [h02, h13]
    _ = r ^ 2 * (x0 + x1 + x2 + x3) := by
      ring

private lemma putnam_1970_b6_arctan_pair_sum_eq_pi_div_two_of_product
    {x y r : ℝ} (hr : 0 < r) (hx : 0 < x) (hy : 0 < y)
    (hxy : x * y = r ^ 2) :
    Real.arctan (r / x) + Real.arctan (r / y) = Real.pi / 2 := by
  have hratio_pos : 0 < r / x := div_pos hr hx
  have hratio :
      r / y = (r / x)⁻¹ := by
    field_simp [hr.ne', hx.ne', hy.ne']
    nlinarith [hxy]
  rw [hratio, Real.arctan_inv_of_pos hratio_pos]
  ring

private lemma putnam_1970_b6_sigma_of_arctan_sum_eq_pi
    {r x0 x1 x2 x3 : ℝ} (hr : r ≠ 0)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (hx3 : x3 ≠ 0)
    (hsum :
      Real.arctan (r / x0) + Real.arctan (r / x1) +
        Real.arctan (r / x2) + Real.arctan (r / x3) = Real.pi) :
    x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3 =
      r ^ 2 * (x0 + x1 + x2 + x3) := by
  let a0 := Real.arctan (r / x0)
  let a1 := Real.arctan (r / x1)
  let a2 := Real.arctan (r / x2)
  let a3 := Real.arctan (r / x3)
  have hsin : Real.sin (a0 + a1 + a2 + a3) = 0 := by
    rw [show a0 + a1 + a2 + a3 = Real.pi by
      simpa [a0, a1, a2, a3] using hsum]
    exact Real.sin_pi
  have hc0 : Real.cos a0 ≠ 0 := by
    exact (Real.cos_arctan_pos (r / x0)).ne'
  have hc1 : Real.cos a1 ≠ 0 := by
    exact (Real.cos_arctan_pos (r / x1)).ne'
  have hc2 : Real.cos a2 ≠ 0 := by
    exact (Real.cos_arctan_pos (r / x2)).ne'
  have hc3 : Real.cos a3 ≠ 0 := by
    exact (Real.cos_arctan_pos (r / x3)).ne'
  have htrig :
      Real.sin (a0 + a1 + a2 + a3) /
          (Real.cos a0 * Real.cos a1 * Real.cos a2 * Real.cos a3) =
        (Real.tan a0 + Real.tan a1 + Real.tan a2 + Real.tan a3) -
          (Real.tan a0 * Real.tan a1 * Real.tan a2 +
            Real.tan a0 * Real.tan a1 * Real.tan a3 +
            Real.tan a0 * Real.tan a2 * Real.tan a3 +
            Real.tan a1 * Real.tan a2 * Real.tan a3) := by
    simp only [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add]
    field_simp [hc0, hc1, hc2, hc3]
    ring
  have htan_eq :
      (Real.tan a0 + Real.tan a1 + Real.tan a2 + Real.tan a3) -
          (Real.tan a0 * Real.tan a1 * Real.tan a2 +
            Real.tan a0 * Real.tan a1 * Real.tan a3 +
            Real.tan a0 * Real.tan a2 * Real.tan a3 +
            Real.tan a1 * Real.tan a2 * Real.tan a3) = 0 := by
    have := htrig.symm
    rw [hsin, zero_div] at this
    simpa using this
  have hratio :
      (r / x0 + r / x1 + r / x2 + r / x3) -
          ((r / x0) * (r / x1) * (r / x2) +
            (r / x0) * (r / x1) * (r / x3) +
            (r / x0) * (r / x2) * (r / x3) +
            (r / x1) * (r / x2) * (r / x3)) = 0 := by
    simpa [a0, a1, a2, a3] using htan_eq
  have hmul := congrArg (fun z => z * (x0 * x1 * x2 * x3 / r)) hratio
  field_simp [hr, hx0, hx1, hx2, hx3] at hmul
  have hmul0 :
      r *
        (((x1 + x0) * x2 + x0 * x1) * x3 + x0 * x1 * x2 -
          r ^ 2 * (x3 + x2 + x1 + x0)) = 0 := by
    simpa using hmul
  have hcancel :
      ((x1 + x0) * x2 + x0 * x1) * x3 + x0 * x1 * x2 -
        r ^ 2 * (x3 + x2 + x1 + x0) = 0 := by
    exact (mul_eq_zero.mp hmul0).resolve_left hr
  nlinarith [hcancel]

private lemma putnam_1970_b6_sq_eq_product_of_eq_sqrt_product
    {K a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hK : K = Real.sqrt (a * b * c * d)) :
    K ^ 2 = a * b * c * d := by
  rw [hK, Real.sq_sqrt]
  positivity

private lemma putnam_1970_b6_dist_eq_add_dist_of_mem_segment
    {A T B : EuclideanSpace ℝ (Fin 2)} (hT : T ∈ segment ℝ A B) :
    dist A B = dist A T + dist T B := by
  have hW : Wbtw ℝ A T B := (mem_segment_iff_wbtw).1 hT
  exact ((dist_add_dist_eq_iff (a := A) (b := T) (c := B)).2 hW).symm

private lemma putnam_1970_b6_abs_areaForm_side_eq_dist_mul_projection_dist
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)]
    {A B O T : EuclideanSpace ℝ (Fin 2)}
    (hTproj : T = orthogonalProjection (line[ℝ, A, B]) O) :
    |Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (O -ᵥ A)| =
      dist A B * dist O T := by
  let side : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, A, B]
  haveI : Nonempty side := ⟨A, by
    dsimp [side]
    exact left_mem_affineSpan_pair ℝ A B⟩
  have hTline : T ∈ side := by
    rw [hTproj]
    exact orthogonalProjection_mem O
  have hside_dir : B -ᵥ A ∈ side.direction := by
    dsimp [side]
    rw [direction_affineSpan, vectorSpan_pair_rev]
    exact Submodule.mem_span_singleton_self (B -ᵥ A)
  have horth_mem : O -ᵥ T ∈ side.directionᗮ := by
    simpa [side, hTproj] using
      (vsub_orthogonalProjection_mem_direction_orthogonal (s := side) O)
  have horth : ⟪B -ᵥ A, O -ᵥ T⟫ = 0 := by
    have horth' : ⟪O -ᵥ T, B -ᵥ A⟫ = 0 :=
      (side.direction.mem_orthogonal' (O -ᵥ T)).1 horth_mem (B -ᵥ A) hside_dir
    simpa [real_inner_comm] using horth'
  have hTarea :
      Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (T -ᵥ A) = 0 := by
    simpa [side] using putnam_1970_b6_areaForm_eq_zero_of_mem_line hTline
  have hdecomp : O -ᵥ A = (T -ᵥ A) + (O -ᵥ T) := by
    simp only [vsub_eq_sub]
    abel_nf
  calc
    |Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (O -ᵥ A)| =
        |Module.Oriented.positiveOrientation.areaForm
          (B -ᵥ A) ((T -ᵥ A) + (O -ᵥ T))| := by
      rw [hdecomp]
    _ =
        |Module.Oriented.positiveOrientation.areaForm (B -ᵥ A) (O -ᵥ T)| := by
      rw [map_add, hTarea, zero_add]
    _ = ‖B -ᵥ A‖ * ‖O -ᵥ T‖ := by
      exact Module.Oriented.positiveOrientation.abs_areaForm_of_orthogonal horth
    _ = dist A B * dist O T := by
      have hnormAB : ‖B -ᵥ A‖ = ‖A -ᵥ B‖ := by
        have hneg : B -ᵥ A = -(A -ᵥ B) := by simp
        rw [hneg, norm_neg]
      rw [dist_eq_norm_vsub (V := EuclideanSpace ℝ (Fin 2)) A B,
        dist_eq_norm_vsub (V := EuclideanSpace ℝ (Fin 2)) O T, hnormAB]

private lemma putnam_1970_b6_mem_segment_of_mem_triangle_closedInterior_of_mem_side_line
    {A B C X : EuclideanSpace ℝ (Fin 2)}
    (hnot : ¬ Collinear ℝ ({C, A, B} : Set (EuclideanSpace ℝ (Fin 2))))
    (hXclosed :
      X ∈ (⟨![C, A, B], affineIndependent_iff_not_collinear_set.2 hnot⟩ :
        Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).closedInterior)
    (hXline : X ∈ line[ℝ, A, B]) :
    X ∈ segment ℝ A B := by
  classical
  let tri : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![C, A, B], affineIndependent_iff_not_collinear_set.2 hnot⟩
  change X ∈ tri.closedInterior at hXclosed
  rcases hXclosed with ⟨w, hwsum, hwIcc, hXeq⟩
  have hface_span :
      affineSpan ℝ (Set.range (tri.faceOpposite (0 : Fin 3)).points) =
        line[ℝ, A, B] := by
    change affineSpan ℝ (Set.range (tri.faceOpposite (0 : Fin 3)).points) =
      affineSpan ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2)))
    rw [Affine.Simplex.range_faceOpposite_points]
    congr 1
    ext Y
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i
      · simp at hi
      · left
        rfl
      · right
        rfl
    · intro hY
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
      rcases hY with rfl | rfl
      · exact ⟨1, by simp, by simp [tri]⟩
      · exact ⟨2, by simp, by simp [tri]⟩
  have hface_mem :
      Finset.univ.affineCombination ℝ tri.points w ∈
        affineSpan ℝ (Set.range (tri.faceOpposite (0 : Fin 3)).points) := by
    rw [hface_span, hXeq]
    exact hXline
  have hw0 : w 0 = 0 := by
    exact (tri.affineCombination_mem_affineSpan_faceOpposite_iff
      (i := (0 : Fin 3)) (w := w) hwsum).1 hface_mem
  rw [segment_eq_image_lineMap]
  refine ⟨w 2, ⟨(hwIcc 2).1, (hwIcc 2).2⟩, ?_⟩
  rw [← hXeq]
  have hwsum_pair : w 1 + w 2 = 1 := by
    simpa [Fin.sum_univ_three, hw0] using hwsum
  rw [AffineMap.lineMap_apply,
    Finset.affineCombination_eq_linear_combination Finset.univ tri.points w hwsum]
  simp [tri, Fin.sum_univ_three, hw0]
  have hw1 : w 1 = 1 - w 2 := by linarith
  rw [hw1]
  module

private lemma putnam_1970_b6_exists_side_point_mem_interior_convexHull_of_sOppSide
    {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hnot : ¬ Collinear ℝ ({C, A, B} : Set (EuclideanSpace ℝ (Fin 2))))
    (hopp : line[ℝ, A, B].SOppSide C D) :
    ∃ X ∈ segment ℝ A B,
      X ∈ interior (convexHull ℝ
        ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let tri : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![C, A, B], affineIndependent_iff_not_collinear_set.2 hnot⟩
  let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨tri.points, tri.independent, by
      simpa using
        (Affine.Simplex.span_eq_top (T := tri)
          (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2))⟩
  have hface :
      affineSpan ℝ (Set.range (tri.faceOpposite (0 : Fin 3)).points) =
        line[ℝ, A, B] := by
    change affineSpan ℝ (Set.range (tri.faceOpposite (0 : Fin 3)).points) =
      affineSpan ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2)))
    rw [Affine.Simplex.range_faceOpposite_points]
    congr 1
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp [tri] at hi ⊢
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨1, by simp, by simp [tri]⟩
      · exact ⟨2, by simp, by simp [tri]⟩
  have hDcomb :
      Finset.univ.affineCombination ℝ tri.points (fun i => b.coord i D) = D := by
    change Finset.univ.affineCombination ℝ b (fun i => b.coord i D) = D
    exact b.affineCombination_coord_eq_self D
  have hsumD : ∑ i, b.coord i D = 1 := by
    exact b.sum_coord_apply_eq_one D
  have hsumD_three : b.coord 0 D + b.coord 1 D + b.coord 2 D = 1 := by
    have h := hsumD
    rw [Fin.sum_univ_three] at h
    exact h
  have hD0neg : b.coord 0 D < 0 := by
    have hopp' :
        (affineSpan ℝ (Set.range (tri.faceOpposite (0 : Fin 3)).points)).SOppSide
          (tri.points 0)
          (Finset.univ.affineCombination ℝ tri.points (fun i => b.coord i D)) := by
      rw [hface, hDcomb]
      simpa [tri] using hopp
    exact ((tri.sOppSide_affineSpan_faceOpposite_point_left_iff
      (i := (0 : Fin 3)) hsumD).1 hopp')
  obtain ⟨δ, hδpos, hδlt1, hδsmall1, hδsmall2⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        δ * |b.coord 1 D| < 1 / 4 ∧ δ * |b.coord 2 D| < 1 / 4 := by
    let δ : ℝ := min (1 / 2)
      (min (1 / (8 * (|b.coord 1 D| + 1)))
        (1 / (8 * (|b.coord 2 D| + 1))))
    have hden1 : 0 < 8 * (|b.coord 1 D| + 1) := by positivity
    have hden2 : 0 < 8 * (|b.coord 2 D| + 1) := by positivity
    have hδpos : 0 < δ := by positivity
    have hδlehalf : δ ≤ 1 / 2 := by
      dsimp [δ]
      exact min_le_left _ _
    have hδlt1 : δ < 1 := by linarith
    have hδle1 : δ ≤ 1 / (8 * (|b.coord 1 D| + 1)) := by
      dsimp [δ]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hδle2 : δ ≤ 1 / (8 * (|b.coord 2 D| + 1)) := by
      dsimp [δ]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hsmall1 : δ * |b.coord 1 D| < 1 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hδle1 (abs_nonneg (b.coord 1 D))
      have hfrac :
          (1 / (8 * (|b.coord 1 D| + 1))) * |b.coord 1 D| < 1 / 4 := by
        rw [div_mul_eq_mul_div]
        rw [div_lt_iff₀ hden1]
        nlinarith [abs_nonneg (b.coord 1 D)]
      exact lt_of_le_of_lt hmul hfrac
    have hsmall2 : δ * |b.coord 2 D| < 1 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right hδle2 (abs_nonneg (b.coord 2 D))
      have hfrac :
          (1 / (8 * (|b.coord 2 D| + 1))) * |b.coord 2 D| < 1 / 4 := by
        rw [div_mul_eq_mul_div]
        rw [div_lt_iff₀ hden2]
        nlinarith [abs_nonneg (b.coord 2 D)]
      exact lt_of_le_of_lt hmul hfrac
    exact ⟨δ, hδpos, hδlt1, hsmall1, hsmall2⟩
  have hδne : 1 - δ ≠ 0 := by linarith
  have hδdenpos : 0 < 1 - δ := by linarith
  let wx : Fin 3 → ℝ := ![0, (1 / 2 : ℝ), (1 / 2 : ℝ)]
  let wY : Fin 3 → ℝ :=
    ![(-δ * b.coord 0 D) / (1 - δ),
      ((1 / 2 : ℝ) - δ * b.coord 1 D) / (1 - δ),
      ((1 / 2 : ℝ) - δ * b.coord 2 D) / (1 - δ)]
  let X : EuclideanSpace ℝ (Fin 2) := Finset.univ.affineCombination ℝ b wx
  let Y : EuclideanSpace ℝ (Fin 2) := Finset.univ.affineCombination ℝ b wY
  have hsumY : ∑ i, wY i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [wY]
    simp only [Matrix.cons_val_zero]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc
      -δ * (b.coord 0) D * (1 - δ)⁻¹ +
          (1 / 2 - δ * (b.coord 1) D) * (1 - δ)⁻¹ +
          (1 / 2 - δ * (b.coord 2) D) * (1 - δ)⁻¹ =
            (1 - δ * ((b.coord 0) D + (b.coord 1) D + (b.coord 2) D)) *
              (1 - δ)⁻¹ := by ring
      _ = 1 := by
        rw [hsumD_three]
        field_simp [hδne]
  have hsumX : ∑ i, wx i = 1 := by
    rw [Fin.sum_univ_three]
    simp [wx, Matrix.cons_val_zero]
    norm_num
  have hcoordY : ∀ i, b.coord i Y = wY i := by
    intro i
    dsimp [Y]
    exact b.coord_apply_combination_of_mem (Finset.mem_univ i) hsumY
  have hcoordX : ∀ i, b.coord i X = wx i := by
    intro i
    dsimp [X]
    exact b.coord_apply_combination_of_mem (Finset.mem_univ i) hsumX
  have hY_tri : Y ∈ interior (convexHull ℝ (Set.range b)) := by
    rw [AffineBasis.interior_convexHull b]
    intro i
    rw [hcoordY i]
    fin_cases i
    · simp only [wY]
      have hnum : 0 < -δ * (b.coord 0 D) :=
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr hδpos) hD0neg
      exact div_pos hnum hδdenpos
    · simp only [wY]
      apply div_pos _ hδdenpos
      have hle_abs : δ * (b.coord 1 D) ≤ δ * |b.coord 1 D| :=
        mul_le_mul_of_nonneg_left (le_abs_self (b.coord 1 D)) hδpos.le
      nlinarith
    · simp only [wY]
      apply div_pos _ hδdenpos
      have hle_abs : δ * (b.coord 2 D) ≤ δ * |b.coord 2 D| :=
        mul_le_mul_of_nonneg_left (le_abs_self (b.coord 2 D)) hδpos.le
      nlinarith
  have hrange_subset :
      Set.range b ⊆ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro z ⟨i, rfl⟩
    change tri.points i = A ∨ tri.points i = B ∨ tri.points i = C ∨ tri.points i = D
    fin_cases i <;> simp [tri]
  have hY_quad : Y ∈ interior (convexHull ℝ
      ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    interior_mono (convexHull_mono hrange_subset) hY_tri
  have hD_quad : D ∈ convexHull ℝ
      ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    exact subset_convexHull ℝ
      ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))
      (Or.inr (Or.inr (Or.inr rfl)))
  have hline_XYD : AffineMap.lineMap Y D δ = X := by
    have hcoords : ∀ i, b.coord i (AffineMap.lineMap Y D δ) = b.coord i X := by
      intro i
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      rw [hcoordY i, hcoordX i]
      fin_cases i
      · simp only [wY, wx]
        rw [div_eq_mul_inv]
        calc
          (1 - δ) * (-δ * (b.coord 0) D * (1 - δ)⁻¹) + δ * (b.coord 0) D =
              ((1 - δ) * (1 - δ)⁻¹) * (-δ * (b.coord 0) D) +
                δ * (b.coord 0) D := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hδne]; ring
      · simp only [wY, wx]
        rw [div_eq_mul_inv]
        calc
          (1 - δ) * ((1 / 2 - δ * (b.coord 1) D) * (1 - δ)⁻¹) +
              δ * (b.coord 1) D =
              ((1 - δ) * (1 - δ)⁻¹) * (1 / 2 - δ * (b.coord 1) D) +
                δ * (b.coord 1) D := by ring
          _ = 1 / 2 := by rw [mul_inv_cancel₀ hδne]; ring
      · simp only [wY, wx]
        rw [div_eq_mul_inv]
        calc
          (1 - δ) * ((1 / 2 - δ * (b.coord 2) D) * (1 - δ)⁻¹) +
              δ * (b.coord 2) D =
              ((1 - δ) * (1 - δ)⁻¹) * (1 / 2 - δ * (b.coord 2) D) +
                δ * (b.coord 2) D := by ring
          _ = 1 / 2 := by rw [mul_inv_cancel₀ hδne]; ring
    calc
      AffineMap.lineMap Y D δ =
          Finset.univ.affineCombination ℝ b
            (fun i => b.coord i (AffineMap.lineMap Y D δ)) := by
        exact (b.affineCombination_coord_eq_self _).symm
      _ = Finset.univ.affineCombination ℝ b (fun i => b.coord i X) := by
        congr
        ext i
        exact hcoords i
      _ = X := b.affineCombination_coord_eq_self X
  have hX_open : X ∈ openSegment ℝ Y D := by
    rw [← hline_XYD]
    exact lineMap_mem_openSegment ℝ Y D ⟨hδpos, hδlt1⟩
  have hX_interior : X ∈ interior (convexHull ℝ
      ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    exact (convex_convexHull ℝ
        ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))).openSegment_interior_self_subset_interior
      hY_quad hD_quad hX_open
  have hX_line : X = AffineMap.lineMap A B (1 / 2 : ℝ) := by
    have hA : A = b 1 := by
      change A = tri.points 1
      simp [tri, Matrix.cons_val_zero]
    have hB : B = b 2 := by
      change B = tri.points 2
      simp [tri]
    have hcoords : ∀ i, b.coord i (AffineMap.lineMap A B (1 / 2 : ℝ)) = b.coord i X := by
      intro i
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      rw [hA, hB, hcoordX i]
      fin_cases i
      · simp [wx, Matrix.cons_val_zero]
      · simp [wx, Matrix.cons_val_zero]
        norm_num
      · simp [wx]
    calc
      X = Finset.univ.affineCombination ℝ b (fun i => b.coord i X) := by
        exact (b.affineCombination_coord_eq_self X).symm
      _ =
          Finset.univ.affineCombination ℝ b
            (fun i => b.coord i (AffineMap.lineMap A B (1 / 2 : ℝ))) := by
        congr
        ext i
        exact (hcoords i).symm
      _ = AffineMap.lineMap A B (1 / 2 : ℝ) := b.affineCombination_coord_eq_self _
  have hX_segment : X ∈ segment ℝ A B := by
    rw [hX_line, segment_eq_image_lineMap]
    exact ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩
  exact ⟨X, hX_segment, hX_interior⟩

private lemma putnam_1970_b6_not_sOppSide_of_side_subset_frontier
    {A B C D : EuclideanSpace ℝ (Fin 2)}
    (hnot : ¬ Collinear ℝ ({C, A, B} : Set (EuclideanSpace ℝ (Fin 2))))
    (hfront :
      segment ℝ A B ⊆ frontier (convexHull ℝ
        ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))) :
    ¬ line[ℝ, A, B].SOppSide C D := by
  intro hopp
  rcases putnam_1970_b6_exists_side_point_mem_interior_convexHull_of_sOppSide
      hnot hopp with ⟨X, hXseg, hXint⟩
  exact (Set.disjoint_left.mp
    (disjoint_interior_frontier
      (s := convexHull ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 2)))))
    hXint) (hfront hXseg)

set_option maxHeartbeats 5000000 in
/--
Prove that if a quadrilateral with side lengths $a$, $b$, $c$, and $d$ and area $\sqrt{abcd}$ can be circumscribed to a circle (i.e., a circle can be inscribed in it), then it must be cyclic (i.e., it can be inscribed in a circle).
-/
theorem putnam_1970_b6
(L : ZMod 4 → (EuclideanSpace ℝ (Fin 2)))
(S : Set (EuclideanSpace ℝ (Fin 2)))
(S_def : S = {L i | i : ZMod 4})
(hSquad : S.ncard = 4 ∧ ∀ s ⊆ S, s.ncard = 3 → ¬ Collinear ℝ s)
(hlens : dist (L 0) (L 1) > 0 ∧ dist (L 1) (L 2) > 0 ∧ dist (L 2) (L 3) > 0 ∧ dist (L 3) (L 0) > 0)
(horder : ∀ i : ZMod 4, segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ S) = ∅)
(hcircum : ∃ (O: EuclideanSpace ℝ (Fin 2)) (r : ℝ), O ∈ convexHull ℝ S ∧ r > 0 ∧ ∀ i : ZMod 4,
∃! I : EuclideanSpace ℝ (Fin 2), Collinear ℝ {I, L i, L (i + 1)} ∧ dist O I = r)
(harea : (MeasureTheory.volume (convexHull ℝ S)).toReal =
Real.sqrt (dist (L 0) (L 1) * dist (L 1) (L 2) * dist (L 2) (L 3) * dist (L 3) (L 0)))
: Cospherical S :=
by
  classical
  have hside_ne : ∀ i : ZMod 4, L i ≠ L (i + 1) := by
    intro i
    fin_cases i <;> simp
    · exact dist_pos.mp hlens.1
    · exact dist_pos.mp hlens.2.1
    · exact dist_pos.mp hlens.2.2.1
    · exact dist_pos.mp hlens.2.2.2
  have hS_vertices : S = ({L 0, L 1, L 2, L 3} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [S_def, putnam_1970_b6_zmod4_range_eq_insert]
  have h02 : L 0 ≠ L 2 := by
    apply putnam_1970_b6_first_ne_second_of_ncard_quad
      (A := L 0) (B := L 2) (C := L 1) (D := L 3) (S := S)
    · rw [hS_vertices]
      ext x
      simp [or_left_comm]
    · exact hSquad.1
  have h03 : L 0 ≠ L 3 := by
    exact (dist_pos.mp hlens.2.2.2).symm
  have h13 : L 1 ≠ L 3 := by
    apply putnam_1970_b6_first_ne_second_of_ncard_quad
      (A := L 1) (B := L 3) (C := L 0) (D := L 2) (S := S)
    · rw [hS_vertices]
      ext x
      simp [or_left_comm, or_comm]
    · exact hSquad.1
  have hvertex_mem : ∀ i : ZMod 4, L i ∈ S := by
    intro i
    rw [S_def]
    exact ⟨i, rfl⟩
  have hnot_triple :
      ∀ {A B C : EuclideanSpace ℝ (Fin 2)}, A ∈ S → B ∈ S → C ∈ S →
        A ≠ B → A ≠ C → B ≠ C →
        ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro A B C hA hB hC hAB hAC hBC
    have hsub : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hA
      · exact hB
      · exact hC
    have hcard : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 3 :=
      putnam_1970_b6_ncard_triple_eq_three hAB hAC hBC
    exact hSquad.2 ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) hsub hcard
  have hnot301 : ¬ Collinear ℝ ({L 3, L 0, L 1} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hnot_triple (hvertex_mem 3) (hvertex_mem 0) (hvertex_mem 1)
      (by simpa using hside_ne (3 : ZMod 4)) h13.symm
      (by simpa using hside_ne (0 : ZMod 4))
  have hnot012 : ¬ Collinear ℝ ({L 0, L 1, L 2} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hnot_triple (hvertex_mem 0) (hvertex_mem 1) (hvertex_mem 2)
      (by simpa using hside_ne (0 : ZMod 4)) h02
      (by simpa using hside_ne (1 : ZMod 4))
  have hnot123 : ¬ Collinear ℝ ({L 1, L 2, L 3} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hnot_triple (hvertex_mem 1) (hvertex_mem 2) (hvertex_mem 3)
      (by simpa using hside_ne (1 : ZMod 4)) h13
      (by simpa using hside_ne (2 : ZMod 4))
  have hnot230 : ¬ Collinear ℝ ({L 2, L 3, L 0} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hnot_triple (hvertex_mem 2) (hvertex_mem 3) (hvertex_mem 0)
      (by simpa using hside_ne (2 : ZMod 4)) h02.symm
      (by simpa using hside_ne (3 : ZMod 4))
  have hnot201 : ¬ Collinear ℝ ({L 2, L 0, L 1} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
    hnot_triple (hvertex_mem 2) (hvertex_mem 0) (hvertex_mem 1)
      h02.symm (by simpa using (hside_ne (1 : ZMod 4)).symm)
      (by simpa using hside_ne (0 : ZMod 4))
  have hnot312 : ¬ Collinear ℝ ({L 3, L 1, L 2} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
    hnot_triple (hvertex_mem 3) (hvertex_mem 1) (hvertex_mem 2)
      h13.symm (by simpa using (hside_ne (2 : ZMod 4)).symm)
      (by simpa using hside_ne (1 : ZMod 4))
  have hnot023 : ¬ Collinear ℝ ({L 0, L 2, L 3} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
    hnot_triple (hvertex_mem 0) (hvertex_mem 2) (hvertex_mem 3)
      h02 h03 (by simpa using hside_ne (2 : ZMod 4))
  have hnot130 : ¬ Collinear ℝ ({L 1, L 3, L 0} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
    hnot_triple (hvertex_mem 1) (hvertex_mem 3) (hvertex_mem 0)
      h13 (by simpa using (hside_ne (0 : ZMod 4)).symm)
      (by simpa using hside_ne (3 : ZMod 4))
  let triSide0 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![L 2, L 0, L 1], affineIndependent_iff_not_collinear_set.2 hnot201⟩
  let triSide1 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![L 3, L 1, L 2], affineIndependent_iff_not_collinear_set.2 hnot312⟩
  let triSide2 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![L 0, L 2, L 3], affineIndependent_iff_not_collinear_set.2 hnot023⟩
  let triSide3 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![L 1, L 3, L 0], affineIndependent_iff_not_collinear_set.2 hnot130⟩
  have hS_finite : S.Finite := by
    rw [hS_vertices]
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  have hconvexHull_closed : IsClosed (convexHull ℝ S) :=
    hS_finite.isClosed_convexHull ℝ
  have hside_subset_convexHull :
      ∀ i : ZMod 4, segment ℝ (L i) (L (i + 1)) ⊆ convexHull ℝ S := by
    intro i
    exact segment_subset_convexHull (hvertex_mem i) (hvertex_mem (i + 1))
  have hside_subset_frontier :
      ∀ i : ZMod 4, segment ℝ (L i) (L (i + 1)) ⊆ frontier (convexHull ℝ S) := by
    intro i x hx
    rw [hconvexHull_closed.frontier_eq]
    refine ⟨hside_subset_convexHull i hx, ?_⟩
    intro hxint
    have hxempty :
        x ∈ (segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ S)) :=
      ⟨hx, hxint⟩
    have : x ∈ (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
      rwa [horder i] at hxempty
    exact this
  obtain ⟨O, r, T, hOconvex, hrpos, hT_spec, hT_line, hT_unique, hT_tangent⟩ :=
    putnam_1970_b6_contact_bridge L S hlens hcircum
  let incircle : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨O, r⟩
  have hT_projection : ∀ i : ZMod 4,
      T i = orthogonalProjection (line[ℝ, L i, L (i + 1)]) O := by
    intro i
    exact (hT_tangent i).eq_orthogonalProjection
  have hT_segment_of_triangle_closedInterior :
      T 0 ∈ triSide0.closedInterior →
      T 1 ∈ triSide1.closedInterior →
      T 2 ∈ triSide2.closedInterior →
      T 3 ∈ triSide3.closedInterior →
      ∀ i : ZMod 4, T i ∈ segment ℝ (L i) (L (i + 1)) := by
    intro h0 h1 h2 h3 i
    fin_cases i
    · exact putnam_1970_b6_mem_segment_of_mem_triangle_closedInterior_of_mem_side_line
        (A := L 0) (B := L 1) (C := L 2) hnot201
        h0 (hT_line (0 : ZMod 4))
    · exact putnam_1970_b6_mem_segment_of_mem_triangle_closedInterior_of_mem_side_line
        (A := L 1) (B := L 2) (C := L 3) hnot312
        h1 (hT_line (1 : ZMod 4))
    · exact putnam_1970_b6_mem_segment_of_mem_triangle_closedInterior_of_mem_side_line
        (A := L 2) (B := L 3) (C := L 0) hnot023
        h2 (hT_line (2 : ZMod 4))
    · exact putnam_1970_b6_mem_segment_of_mem_triangle_closedInterior_of_mem_side_line
        (A := L 3) (B := L 0) (C := L 1) hnot130
        h3 (hT_line (3 : ZMod 4))
  have hprojection_dist : ∀ i : ZMod 4,
      dist O (orthogonalProjection (line[ℝ, L i, L (i + 1)]) O) = r := by
    intro i
    simpa [← hT_projection i] using (hT_spec i).2
  have hO_not_side_line : ∀ i : ZMod 4, O ∉ line[ℝ, L i, L (i + 1)] := by
    intro i hOline
    have hproj :
        orthogonalProjection (line[ℝ, L i, L (i + 1)]) O = O := by
      exact orthogonalProjection_eq_self_iff.2 hOline
    have hrzero : r = 0 := by
      have hdist := hprojection_dist i
      rw [hproj, dist_self] at hdist
      exact hdist.symm
    linarith
  have hincircle_radius_ne : incircle.radius ≠ 0 := by
    dsimp [incircle]
    linarith
  have hT0_ne_T3 : T 0 ≠ T 3 := by
    exact putnam_1970_b6_adjacent_tangent_points_ne
      (A := L 0) (B := L 1) (C := L 3) (T₁ := T 0) (T₂ := T 3)
      (by simpa using hside_ne (0 : ZMod 4))
      (by simpa using hside_ne (3 : ZMod 4))
      hnot301 hincircle_radius_ne
      (by simpa [incircle] using hT_tangent (0 : ZMod 4))
      (by simpa [incircle] using hT_tangent (3 : ZMod 4))
  have hT0_ne_T1 : T 0 ≠ T 1 := by
    exact (putnam_1970_b6_adjacent_tangent_points_ne
      (A := L 1) (B := L 2) (C := L 0) (T₁ := T 1) (T₂ := T 0)
      (by simpa using hside_ne (1 : ZMod 4))
      (by simpa using hside_ne (0 : ZMod 4))
      hnot012 hincircle_radius_ne
      (by simpa [incircle] using hT_tangent (1 : ZMod 4))
      (by simpa [incircle] using hT_tangent (0 : ZMod 4))).symm
  have hT1_ne_T2 : T 1 ≠ T 2 := by
    exact (putnam_1970_b6_adjacent_tangent_points_ne
      (A := L 2) (B := L 3) (C := L 1) (T₁ := T 2) (T₂ := T 1)
      (by simpa using hside_ne (2 : ZMod 4))
      (by simpa using hside_ne (1 : ZMod 4))
      hnot123 hincircle_radius_ne
      (by simpa [incircle] using hT_tangent (2 : ZMod 4))
      (by simpa [incircle] using hT_tangent (1 : ZMod 4))).symm
  have hT2_ne_T3 : T 2 ≠ T 3 := by
    exact (putnam_1970_b6_adjacent_tangent_points_ne
      (A := L 3) (B := L 0) (C := L 2) (T₁ := T 3) (T₂ := T 2)
      (by simpa using hside_ne (3 : ZMod 4))
      (by simpa using hside_ne (2 : ZMod 4))
      hnot230 hincircle_radius_ne
      (by simpa [incircle] using hT_tangent (3 : ZMod 4))
      (by simpa [incircle] using hT_tangent (2 : ZMod 4))).symm
  have htangent_len0 : dist (L 0) (T 0) = dist (L 0) (T 3) := by
    have htan3 : incircle.IsTangentAt (T 3) (line[ℝ, L 3, L 0]) := by
      simpa [incircle] using hT_tangent (3 : ZMod 4)
    exact Sphere.IsTangentAt.dist_eq_of_mem_of_mem
      (by simpa [incircle] using hT_tangent (0 : ZMod 4)) htan3
      (left_mem_affineSpan_pair ℝ (L 0) (L 1))
      (right_mem_affineSpan_pair ℝ (L 3) (L 0))
  have htangent_len1 : dist (L 1) (T 1) = dist (L 1) (T 0) := by
    exact Sphere.IsTangentAt.dist_eq_of_mem_of_mem
      (by simpa [incircle] using hT_tangent (1 : ZMod 4))
      (by simpa [incircle] using hT_tangent (0 : ZMod 4))
      (left_mem_affineSpan_pair ℝ (L 1) (L 2))
      (right_mem_affineSpan_pair ℝ (L 0) (L 1))
  have htangent_len2 : dist (L 2) (T 2) = dist (L 2) (T 1) := by
    exact Sphere.IsTangentAt.dist_eq_of_mem_of_mem
      (by simpa [incircle] using hT_tangent (2 : ZMod 4))
      (by simpa [incircle] using hT_tangent (1 : ZMod 4))
      (left_mem_affineSpan_pair ℝ (L 2) (L 3))
      (right_mem_affineSpan_pair ℝ (L 1) (L 2))
  have htangent_len3 : dist (L 3) (T 3) = dist (L 3) (T 2) := by
    have htan3 : incircle.IsTangentAt (T 3) (line[ℝ, L 3, L 0]) := by
      simpa [incircle] using hT_tangent (3 : ZMod 4)
    exact Sphere.IsTangentAt.dist_eq_of_mem_of_mem htan3
      (by simpa [incircle] using hT_tangent (2 : ZMod 4))
      (left_mem_affineSpan_pair ℝ (L 3) (L 0))
      (right_mem_affineSpan_pair ℝ (L 2) (L 3))
  have hT0_ne_L0 : T 0 ≠ L 0 :=
    putnam_1970_b6_left_ne_of_dist_eq_of_ne htangent_len0 hT0_ne_T3
  have hT3_ne_L0 : T 3 ≠ L 0 :=
    putnam_1970_b6_right_ne_of_dist_eq_of_ne htangent_len0 hT0_ne_T3
  have hT1_ne_L1 : T 1 ≠ L 1 :=
    putnam_1970_b6_left_ne_of_dist_eq_of_ne htangent_len1 hT0_ne_T1.symm
  have hT0_ne_L1 : T 0 ≠ L 1 :=
    putnam_1970_b6_right_ne_of_dist_eq_of_ne htangent_len1 hT0_ne_T1.symm
  have hT2_ne_L2 : T 2 ≠ L 2 :=
    putnam_1970_b6_left_ne_of_dist_eq_of_ne htangent_len2 hT1_ne_T2.symm
  have hT1_ne_L2 : T 1 ≠ L 2 :=
    putnam_1970_b6_right_ne_of_dist_eq_of_ne htangent_len2 hT1_ne_T2.symm
  have hT3_ne_L3 : T 3 ≠ L 3 :=
    putnam_1970_b6_left_ne_of_dist_eq_of_ne htangent_len3 hT2_ne_T3.symm
  have hT2_ne_L3 : T 2 ≠ L 3 :=
    putnam_1970_b6_right_ne_of_dist_eq_of_ne htangent_len3 hT2_ne_T3.symm
  have hpower0 : incircle.power (L 0) = dist (L 0) (T 0) ^ 2 := by
    have htan0 : incircle.IsTangentAt (T 0) (line[ℝ, L 0, L 1]) := by
      simpa [incircle] using hT_tangent (0 : ZMod 4)
    have hdist := htan0.dist_sq_eq_of_mem
      (left_mem_affineSpan_pair ℝ (L 0) (L 1))
    rw [Sphere.power]
    dsimp [incircle] at hdist ⊢
    rw [hdist]
    ring
  have hpower1 : incircle.power (L 1) = dist (L 1) (T 1) ^ 2 := by
    have htan1 : incircle.IsTangentAt (T 1) (line[ℝ, L 1, L 2]) := by
      simpa [incircle] using hT_tangent (1 : ZMod 4)
    have hdist := htan1.dist_sq_eq_of_mem
      (left_mem_affineSpan_pair ℝ (L 1) (L 2))
    rw [Sphere.power]
    dsimp [incircle] at hdist ⊢
    rw [hdist]
    ring
  have hpower2 : incircle.power (L 2) = dist (L 2) (T 2) ^ 2 := by
    have htan2 : incircle.IsTangentAt (T 2) (line[ℝ, L 2, L 3]) := by
      simpa [incircle] using hT_tangent (2 : ZMod 4)
    have hdist := htan2.dist_sq_eq_of_mem
      (left_mem_affineSpan_pair ℝ (L 2) (L 3))
    rw [Sphere.power]
    dsimp [incircle] at hdist ⊢
    rw [hdist]
    ring
  have hpower3 : incircle.power (L 3) = dist (L 3) (T 3) ^ 2 := by
    have htan3 : incircle.IsTangentAt (T 3) (line[ℝ, L 3, L 0]) := by
      simpa [incircle] using hT_tangent (3 : ZMod 4)
    have hdist := htan3.dist_sq_eq_of_mem
      (left_mem_affineSpan_pair ℝ (L 3) (L 0))
    rw [Sphere.power]
    dsimp [incircle] at hdist ⊢
    rw [hdist]
    ring
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  haveI : Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
    ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation⟩
  have hO_ne_L0 : O ≠ L 0 := by
    intro hO
    exact hO_not_side_line (0 : ZMod 4) (by
      simpa [hO] using left_mem_affineSpan_pair ℝ (L 0) (L 1))
  have hO_ne_L1 : O ≠ L 1 := by
    intro hO
    exact hO_not_side_line (0 : ZMod 4) (by
      simpa [hO] using right_mem_affineSpan_pair ℝ (L 0) (L 1))
  have hO_ne_L2 : O ≠ L 2 := by
    intro hO
    exact hO_not_side_line (1 : ZMod 4) (by
      simpa [hO] using right_mem_affineSpan_pair ℝ (L 1) (L 2))
  have hO_ne_L3 : O ≠ L 3 := by
    intro hO
    exact hO_not_side_line (2 : ZMod 4) (by
      simpa [hO] using right_mem_affineSpan_pair ℝ (L 2) (L 3))
  have hT_side_area_zero :
      ∀ i : ZMod 4,
        Module.Oriented.positiveOrientation.areaForm
          (L (i + 1) -ᵥ L i) (T i -ᵥ L i) = 0 := by
    intro i
    exact putnam_1970_b6_areaForm_eq_zero_of_mem_line (hT_line i)
  have hside_opposite_area_ne_zero :
      ∀ i : ZMod 4,
        Module.Oriented.positiveOrientation.areaForm
          (L (i + 1) -ᵥ L i) (L (i + 2) -ᵥ L i) ≠ 0 := by
    intro i
    fin_cases i
    · exact putnam_1970_b6_areaForm_ne_zero_of_not_collinear
        (A := L 0) (B := L 1) (C := L 2)
        (by simpa using hside_ne (0 : ZMod 4)) hnot201
    · exact putnam_1970_b6_areaForm_ne_zero_of_not_collinear
        (A := L 1) (B := L 2) (C := L 3)
        (by simpa using hside_ne (1 : ZMod 4)) hnot312
    · exact putnam_1970_b6_areaForm_ne_zero_of_not_collinear
        (A := L 2) (B := L 3) (C := L 0)
        (by simpa using hside_ne (2 : ZMod 4)) hnot023
    · exact putnam_1970_b6_areaForm_ne_zero_of_not_collinear
        (A := L 3) (B := L 0) (C := L 1)
        (by simpa using hside_ne (3 : ZMod 4)) hnot130
  have hside_prev_area_ne_zero :
      ∀ i : ZMod 4,
        Module.Oriented.positiveOrientation.areaForm
          (L (i + 1) -ᵥ L i) (L (i + 3) -ᵥ L i) ≠ 0 := by
    intro i
    fin_cases i
    · exact putnam_1970_b6_areaForm_ne_zero_of_not_collinear
        (A := L 0) (B := L 1) (C := L 3)
        (by simpa using hside_ne (0 : ZMod 4)) hnot301
    · exact putnam_1970_b6_areaForm_ne_zero_of_not_collinear
        (A := L 1) (B := L 2) (C := L 0)
        (by simpa using hside_ne (1 : ZMod 4)) hnot012
    · exact putnam_1970_b6_areaForm_ne_zero_of_not_collinear
        (A := L 2) (B := L 3) (C := L 1)
        (by simpa using hside_ne (2 : ZMod 4)) hnot123
    · exact putnam_1970_b6_areaForm_ne_zero_of_not_collinear
        (A := L 3) (B := L 0) (C := L 2)
        (by simpa using hside_ne (3 : ZMod 4)) hnot230
  have hside_opposite_area_product_ne_zero :
      ∀ i : ZMod 4,
        Module.Oriented.positiveOrientation.areaForm
            (L (i + 1) -ᵥ L i) (L (i + 2) -ᵥ L i) *
          Module.Oriented.positiveOrientation.areaForm
            (L (i + 1) -ᵥ L i) (L (i + 3) -ᵥ L i) ≠ 0 := by
    intro i
    exact mul_ne_zero (hside_opposite_area_ne_zero i) (hside_prev_area_ne_zero i)
  have hside_opposite_notMem_line :
      ∀ i : ZMod 4, L (i + 2) ∉ line[ℝ, L i, L (i + 1)] := by
    intro i hline
    exact hside_opposite_area_ne_zero i
      (putnam_1970_b6_areaForm_eq_zero_of_mem_line hline)
  have hside_prev_notMem_line :
      ∀ i : ZMod 4, L (i + 3) ∉ line[ℝ, L i, L (i + 1)] := by
    intro i hline
    exact hside_prev_area_ne_zero i
      (putnam_1970_b6_areaForm_eq_zero_of_mem_line hline)
  have hT_ne_opposite_vertex : ∀ i : ZMod 4, T i ≠ L (i + 2) := by
    intro i hTopp
    exact hside_opposite_area_ne_zero i (by
      simpa [hTopp] using hT_side_area_zero i)
  have hT_ne_prev_vertex : ∀ i : ZMod 4, T i ≠ L (i + 3) := by
    intro i hTprev
    exact hside_prev_area_ne_zero i (by
      simpa [hTprev] using hT_side_area_zero i)
  have hoangle_bisector0 : ∡ (T 3) (L 0) O = ∡ O (L 0) (T 0) := by
    let side3 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, L 3, L 0]
    let side0 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, L 0, L 1]
    have hL0 : L 0 ∈ side3 ⊓ side0 := by
      exact ⟨right_mem_affineSpan_pair ℝ (L 3) (L 0),
        left_mem_affineSpan_pair ℝ (L 0) (L 1)⟩
    have hdist :
        dist O (orthogonalProjection side3 O) =
          dist O (orthogonalProjection side0 O) := by
      dsimp [side3, side0]
      simpa using (hprojection_dist (3 : ZMod 4)).trans
        (hprojection_dist (0 : ZMod 4)).symm
    have hT3' : T 3 = orthogonalProjection side3 O := by
      dsimp [side3]
      simpa using hT_projection (3 : ZMod 4)
    have hT0' : T 0 = orthogonalProjection side0 O := by
      dsimp [side0]
      simpa using hT_projection (0 : ZMod 4)
    have hne : (orthogonalProjection side3 O : EuclideanSpace ℝ (Fin 2)) ≠
        orthogonalProjection side0 O := by
      rw [← hT3', ← hT0']
      exact hT0_ne_T3.symm
    have h := EuclideanGeometry.oangle_eq_of_dist_orthogonalProjection_eq
      (p := O) (p' := L 0) (s₁ := side3) (s₂ := side0) hL0.1 hL0.2 hne hdist
    rw [← hT3', ← hT0'] at h
    exact h
  have hoangle_bisector1 : ∡ (T 0) (L 1) O = ∡ O (L 1) (T 1) := by
    let side0 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, L 0, L 1]
    let side1 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, L 1, L 2]
    have hL1 : L 1 ∈ side0 ⊓ side1 := by
      exact ⟨right_mem_affineSpan_pair ℝ (L 0) (L 1),
        left_mem_affineSpan_pair ℝ (L 1) (L 2)⟩
    have hdist :
        dist O (orthogonalProjection side0 O) =
          dist O (orthogonalProjection side1 O) := by
      dsimp [side0, side1]
      simpa using (hprojection_dist (0 : ZMod 4)).trans
        (hprojection_dist (1 : ZMod 4)).symm
    have hT0' : T 0 = orthogonalProjection side0 O := by
      dsimp [side0]
      simpa using hT_projection (0 : ZMod 4)
    have hT1' : T 1 = orthogonalProjection side1 O := by
      dsimp [side1]
      simpa using hT_projection (1 : ZMod 4)
    have hne : (orthogonalProjection side0 O : EuclideanSpace ℝ (Fin 2)) ≠
        orthogonalProjection side1 O := by
      rw [← hT0', ← hT1']
      exact hT0_ne_T1
    have h := EuclideanGeometry.oangle_eq_of_dist_orthogonalProjection_eq
      (p := O) (p' := L 1) (s₁ := side0) (s₂ := side1) hL1.1 hL1.2 hne hdist
    rw [← hT0', ← hT1'] at h
    exact h
  have hoangle_bisector2 : ∡ (T 1) (L 2) O = ∡ O (L 2) (T 2) := by
    let side1 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, L 1, L 2]
    let side2 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, L 2, L 3]
    have hL2 : L 2 ∈ side1 ⊓ side2 := by
      exact ⟨right_mem_affineSpan_pair ℝ (L 1) (L 2),
        left_mem_affineSpan_pair ℝ (L 2) (L 3)⟩
    have hdist :
        dist O (orthogonalProjection side1 O) =
          dist O (orthogonalProjection side2 O) := by
      dsimp [side1, side2]
      simpa using (hprojection_dist (1 : ZMod 4)).trans
        (hprojection_dist (2 : ZMod 4)).symm
    have hT1' : T 1 = orthogonalProjection side1 O := by
      dsimp [side1]
      simpa using hT_projection (1 : ZMod 4)
    have hT2' : T 2 = orthogonalProjection side2 O := by
      dsimp [side2]
      simpa using hT_projection (2 : ZMod 4)
    have hne : (orthogonalProjection side1 O : EuclideanSpace ℝ (Fin 2)) ≠
        orthogonalProjection side2 O := by
      rw [← hT1', ← hT2']
      exact hT1_ne_T2
    have h := EuclideanGeometry.oangle_eq_of_dist_orthogonalProjection_eq
      (p := O) (p' := L 2) (s₁ := side1) (s₂ := side2) hL2.1 hL2.2 hne hdist
    rw [← hT1', ← hT2'] at h
    exact h
  have hoangle_bisector3 : ∡ (T 2) (L 3) O = ∡ O (L 3) (T 3) := by
    let side2 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, L 2, L 3]
    let side3 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, L 3, L 0]
    have hL3 : L 3 ∈ side2 ⊓ side3 := by
      exact ⟨right_mem_affineSpan_pair ℝ (L 2) (L 3),
        left_mem_affineSpan_pair ℝ (L 3) (L 0)⟩
    have hdist :
        dist O (orthogonalProjection side2 O) =
          dist O (orthogonalProjection side3 O) := by
      dsimp [side2, side3]
      simpa using (hprojection_dist (2 : ZMod 4)).trans
        (hprojection_dist (3 : ZMod 4)).symm
    have hT2' : T 2 = orthogonalProjection side2 O := by
      dsimp [side2]
      simpa using hT_projection (2 : ZMod 4)
    have hT3' : T 3 = orthogonalProjection side3 O := by
      dsimp [side3]
      simpa using hT_projection (3 : ZMod 4)
    have hne : (orthogonalProjection side2 O : EuclideanSpace ℝ (Fin 2)) ≠
        orthogonalProjection side3 O := by
      rw [← hT2', ← hT3']
      exact hT2_ne_T3
    have h := EuclideanGeometry.oangle_eq_of_dist_orthogonalProjection_eq
      (p := O) (p' := L 3) (s₁ := side2) (s₂ := side3) hL3.1 hL3.2 hne hdist
    rw [← hT2', ← hT3'] at h
    exact h
  have hside_oangle0 :
      (2 : ℤ) • ∡ (L 3) (L 0) (L 1) =
        (2 : ℤ) • ∡ (T 3) (L 0) (T 0) := by
    exact putnam_1970_b6_two_zsmul_oangle_eq_of_mem_lines
      (A := L 0) (B := L 3) (C := L 1) (T := T 3) (U := T 0)
      (by
        rw [AffineSubspace.affineSpan_pair_comm]
        simpa using hT_line (3 : ZMod 4))
      (hT_line (0 : ZMod 4))
      (by simpa using hside_ne (3 : ZMod 4)) hT3_ne_L0
      (by simpa using (hside_ne (0 : ZMod 4)).symm) hT0_ne_L0
  have hside_oangle1 :
      (2 : ℤ) • ∡ (L 0) (L 1) (L 2) =
        (2 : ℤ) • ∡ (T 0) (L 1) (T 1) := by
    exact putnam_1970_b6_two_zsmul_oangle_eq_of_mem_lines
      (A := L 1) (B := L 0) (C := L 2) (T := T 0) (U := T 1)
      (by
        rw [AffineSubspace.affineSpan_pair_comm]
        simpa using hT_line (0 : ZMod 4))
      (hT_line (1 : ZMod 4))
      (by simpa using hside_ne (0 : ZMod 4)) hT0_ne_L1
      (by simpa using (hside_ne (1 : ZMod 4)).symm) hT1_ne_L1
  have hside_oangle2 :
      (2 : ℤ) • ∡ (L 1) (L 2) (L 3) =
        (2 : ℤ) • ∡ (T 1) (L 2) (T 2) := by
    exact putnam_1970_b6_two_zsmul_oangle_eq_of_mem_lines
      (A := L 2) (B := L 1) (C := L 3) (T := T 1) (U := T 2)
      (by
        rw [AffineSubspace.affineSpan_pair_comm]
        simpa using hT_line (1 : ZMod 4))
      (hT_line (2 : ZMod 4))
      (by simpa using hside_ne (1 : ZMod 4)) hT1_ne_L2
      (by simpa using (hside_ne (2 : ZMod 4)).symm) hT2_ne_L2
  have hside_oangle3 :
      (2 : ℤ) • ∡ (L 2) (L 3) (L 0) =
        (2 : ℤ) • ∡ (T 2) (L 3) (T 3) := by
    exact putnam_1970_b6_two_zsmul_oangle_eq_of_mem_lines
      (A := L 3) (B := L 2) (C := L 0) (T := T 2) (U := T 3)
      (by
        rw [AffineSubspace.affineSpan_pair_comm]
        simpa using hT_line (2 : ZMod 4))
      (hT_line (3 : ZMod 4))
      (by simpa using hside_ne (2 : ZMod 4)) hT2_ne_L3
      h03 hT3_ne_L3
  have hvertex_oangle_split0 :
      (2 : ℤ) • ∡ (T 3) (L 0) O = ∡ (T 3) (L 0) (T 0) := by
    exact putnam_1970_b6_two_zsmul_oangle_left_eq_oangle_of_bisector hoangle_bisector0
      hT3_ne_L0 hO_ne_L0 hT0_ne_L0
  have hvertex_oangle_split1 :
      (2 : ℤ) • ∡ (T 0) (L 1) O = ∡ (T 0) (L 1) (T 1) := by
    exact putnam_1970_b6_two_zsmul_oangle_left_eq_oangle_of_bisector hoangle_bisector1
      hT0_ne_L1 hO_ne_L1 hT1_ne_L1
  have hvertex_oangle_split2 :
      (2 : ℤ) • ∡ (T 1) (L 2) O = ∡ (T 1) (L 2) (T 2) := by
    exact putnam_1970_b6_two_zsmul_oangle_left_eq_oangle_of_bisector hoangle_bisector2
      hT1_ne_L2 hO_ne_L2 hT2_ne_L2
  have hvertex_oangle_split3 :
      (2 : ℤ) • ∡ (T 2) (L 3) O = ∡ (T 2) (L 3) (T 3) := by
    exact putnam_1970_b6_two_zsmul_oangle_left_eq_oangle_of_bisector hoangle_bisector3
      hT2_ne_L3 hO_ne_L3 hT3_ne_L3
  have hcospherical_of_opposite_oangle :
      (2 : ℤ) • ∡ (L 3) (L 0) (L 1) =
          -((2 : ℤ) • ∡ (L 1) (L 2) (L 3)) → Cospherical S := by
    intro hangle
    have hangle' :
        (2 : ℤ) • ∡ (L 3) (L 0) (L 1) =
            (2 : ℤ) • ∡ (L 3) (L 2) (L 1) := by
      have hrev : ∡ (L 3) (L 2) (L 1) = -∡ (L 1) (L 2) (L 3) := by
        rw [oangle_rev]
      rw [hrev, smul_neg]
      exact hangle
    have hvertices :
        Cospherical ({L 3, L 0, L 2, L 1} :
          Set (EuclideanSpace ℝ (Fin 2))) :=
      EuclideanGeometry.cospherical_of_two_zsmul_oangle_eq_of_not_collinear hangle' hnot301
    have hset :
        ({L 3, L 0, L 2, L 1} : Set (EuclideanSpace ℝ (Fin 2))) =
          ({L 0, L 1, L 2, L 3} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      constructor
      · intro hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
      · intro hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl rfl
    rw [hset] at hvertices
    rw [hS_vertices]
    exact hvertices
  have hcospherical_of_half_zsmul :
      (4 : ℤ) • ∡ (T 3) (L 0) O =
          -((4 : ℤ) • ∡ (T 1) (L 2) O) → Cospherical S := by
    intro hhalf
    apply hcospherical_of_opposite_oangle
    exact putnam_1970_b6_opposite_two_zsmul_eq_of_side_splits
      hside_oangle0 hvertex_oangle_split0 hside_oangle2 hvertex_oangle_split2 hhalf
  have harea_sq_sides :
      ((MeasureTheory.volume (convexHull ℝ S)).toReal) ^ 2 =
        dist (L 0) (L 1) * dist (L 1) (L 2) *
          dist (L 2) (L 3) * dist (L 3) (L 0) := by
    exact putnam_1970_b6_sq_eq_product_of_eq_sqrt_product
      dist_nonneg dist_nonneg dist_nonneg dist_nonneg harea
  have hside_length_of_segment :
      (∀ i : ZMod 4, T i ∈ segment ℝ (L i) (L (i + 1))) →
        ∀ i : ZMod 4, dist (L i) (L (i + 1)) =
          dist (L i) (T i) + dist (T i) (L (i + 1)) := by
    intro hT_segment i
    exact putnam_1970_b6_dist_eq_add_dist_of_mem_segment (hT_segment i)
  have hside_lengths_of_segment :
      (∀ i : ZMod 4, T i ∈ segment ℝ (L i) (L (i + 1))) →
        dist (L 0) (L 1) = dist (L 0) (T 0) + dist (L 1) (T 1) ∧
        dist (L 1) (L 2) = dist (L 1) (T 1) + dist (L 2) (T 2) ∧
        dist (L 2) (L 3) = dist (L 2) (T 2) + dist (L 3) (T 3) ∧
        dist (L 3) (L 0) = dist (L 3) (T 3) + dist (L 0) (T 0) := by
    intro hT_segment
    constructor
    · calc
        dist (L 0) (L 1) = dist (L 0) (T 0) + dist (T 0) (L 1) := by
          simpa using hside_length_of_segment hT_segment (0 : ZMod 4)
        _ = dist (L 0) (T 0) + dist (L 1) (T 1) := by
          rw [dist_comm (T 0) (L 1), ← htangent_len1]
    constructor
    · calc
        dist (L 1) (L 2) = dist (L 1) (T 1) + dist (T 1) (L 2) := by
          simpa using hside_length_of_segment hT_segment (1 : ZMod 4)
        _ = dist (L 1) (T 1) + dist (L 2) (T 2) := by
          rw [dist_comm (T 1) (L 2), ← htangent_len2]
    constructor
    · calc
        dist (L 2) (L 3) = dist (L 2) (T 2) + dist (T 2) (L 3) := by
          simpa using hside_length_of_segment hT_segment (2 : ZMod 4)
        _ = dist (L 2) (T 2) + dist (L 3) (T 3) := by
          rw [dist_comm (T 2) (L 3), ← htangent_len3]
    · calc
        dist (L 3) (L 0) = dist (L 3) (T 3) + dist (T 3) (L 0) := by
          simpa using hside_length_of_segment hT_segment (3 : ZMod 4)
        _ = dist (L 3) (T 3) + dist (L 0) (T 0) := by
          rw [dist_comm (T 3) (L 0), ← htangent_len0]
  have harea_sq_of_segment_and_inradius :
      (∀ i : ZMod 4, T i ∈ segment ℝ (L i) (L (i + 1))) →
      (MeasureTheory.volume (convexHull ℝ S)).toReal =
        r * (dist (L 0) (T 0) + dist (L 1) (T 1) +
          dist (L 2) (T 2) + dist (L 3) (T 3)) →
      (r *
          (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3))) ^ 2 =
        (dist (L 0) (T 0) + dist (L 1) (T 1)) *
          (dist (L 1) (T 1) + dist (L 2) (T 2)) *
          (dist (L 2) (T 2) + dist (L 3) (T 3)) *
          (dist (L 3) (T 3) + dist (L 0) (T 0)) := by
    intro hT_segment harea_inradius
    rcases hside_lengths_of_segment hT_segment with ⟨h01, h12, h23, h30⟩
    calc
      (r *
          (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3))) ^ 2 =
          ((MeasureTheory.volume (convexHull ℝ S)).toReal) ^ 2 := by
        rw [harea_inradius]
      _ = dist (L 0) (L 1) * dist (L 1) (L 2) *
            dist (L 2) (L 3) * dist (L 3) (L 0) := harea_sq_sides
      _ =
        (dist (L 0) (T 0) + dist (L 1) (T 1)) *
          (dist (L 1) (T 1) + dist (L 2) (T 2)) *
          (dist (L 2) (T 2) + dist (L 3) (T 3)) *
          (dist (L 3) (T 3) + dist (L 0) (T 0)) := by
        rw [h01, h12, h23, h30]
  have htangent_sum_pos :
      0 <
        dist (L 0) (T 0) + dist (L 1) (T 1) +
          dist (L 2) (T 2) + dist (L 3) (T 3) := by
    have hx0 : 0 < dist (L 0) (T 0) := dist_pos.mpr hT0_ne_L0.symm
    have hx1 : 0 < dist (L 1) (T 1) := dist_pos.mpr hT1_ne_L1.symm
    have hx2 : 0 < dist (L 2) (T 2) := dist_pos.mpr hT2_ne_L2.symm
    have hx3 : 0 < dist (L 3) (T 3) := dist_pos.mpr hT3_ne_L3.symm
    exact add_pos (add_pos (add_pos hx0 hx1) hx2) hx3
  have hvertex_power_cross_of_tangent_cross :
      dist (L 0) (T 0) * dist (L 2) (T 2) =
        dist (L 1) (T 1) * dist (L 3) (T 3) →
      incircle.power (L 0) * incircle.power (L 2) =
        incircle.power (L 1) * incircle.power (L 3) := by
    intro hcross
    rw [hpower0, hpower1, hpower2, hpower3]
    let x0 := dist (L 0) (T 0)
    let x1 := dist (L 1) (T 1)
    let x2 := dist (L 2) (T 2)
    let x3 := dist (L 3) (T 3)
    change x0 ^ 2 * x2 ^ 2 = x1 ^ 2 * x3 ^ 2
    change x0 * x2 = x1 * x3 at hcross
    calc
      x0 ^ 2 * x2 ^ 2 = (x0 * x2) ^ 2 := by ring
      _ = (x1 * x3) ^ 2 := by rw [hcross]
      _ = x1 ^ 2 * x3 ^ 2 := by ring
  have hvertex_power_cross_of_metric_bridge :
      (r *
          (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3))) ^ 2 =
        (dist (L 0) (T 0) + dist (L 1) (T 1)) *
          (dist (L 1) (T 1) + dist (L 2) (T 2)) *
          (dist (L 2) (T 2) + dist (L 3) (T 3)) *
          (dist (L 3) (T 3) + dist (L 0) (T 0)) →
      dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 2) (T 2) +
          dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 3) (T 3) +
          dist (L 0) (T 0) * dist (L 2) (T 2) * dist (L 3) (T 3) +
          dist (L 1) (T 1) * dist (L 2) (T 2) * dist (L 3) (T 3) =
        r ^ 2 *
          (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3)) →
      incircle.power (L 0) * incircle.power (L 2) =
        incircle.power (L 1) * incircle.power (L 3) := by
    intro harea_sq hsigma
    exact hvertex_power_cross_of_tangent_cross
      (putnam_1970_b6_tangent_cross_eq_of_area_sq_and_sigma
        (dist (L 0) (T 0)) (dist (L 1) (T 1))
        (dist (L 2) (T 2)) (dist (L 3) (T 3)) r harea_sq hsigma)
  have hsigma_of_opposite_tangent_products :
      dist (L 0) (T 0) * dist (L 2) (T 2) = r ^ 2 →
      dist (L 1) (T 1) * dist (L 3) (T 3) = r ^ 2 →
      dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 2) (T 2) +
          dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 3) (T 3) +
          dist (L 0) (T 0) * dist (L 2) (T 2) * dist (L 3) (T 3) +
          dist (L 1) (T 1) * dist (L 2) (T 2) * dist (L 3) (T 3) =
        r ^ 2 *
          (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3)) := by
    intro h02 h13
    exact putnam_1970_b6_sigma_of_opposite_tangent_products
      (dist (L 0) (T 0)) (dist (L 1) (T 1))
      (dist (L 2) (T 2)) (dist (L 3) (T 3)) r h02 h13
  have hhalf_angle_sum02_of_metric_bridge :
      (r *
          (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3))) ^ 2 =
        (dist (L 0) (T 0) + dist (L 1) (T 1)) *
          (dist (L 1) (T 1) + dist (L 2) (T 2)) *
          (dist (L 2) (T 2) + dist (L 3) (T 3)) *
          (dist (L 3) (T 3) + dist (L 0) (T 0)) →
      dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 2) (T 2) +
          dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 3) (T 3) +
          dist (L 0) (T 0) * dist (L 2) (T 2) * dist (L 3) (T 3) +
          dist (L 1) (T 1) * dist (L 2) (T 2) * dist (L 3) (T 3) =
        r ^ 2 *
          (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3)) →
      Real.arctan (r / dist (L 0) (T 0)) +
          Real.arctan (r / dist (L 2) (T 2)) =
        Real.pi / 2 := by
    intro harea_sq hsigma
    have hx0 : 0 < dist (L 0) (T 0) := dist_pos.mpr hT0_ne_L0.symm
    have hx2 : 0 < dist (L 2) (T 2) := dist_pos.mpr hT2_ne_L2.symm
    exact putnam_1970_b6_arctan_pair_sum_eq_pi_div_two_of_product
      hrpos hx0 hx2
      (putnam_1970_b6_tangent_product_eq_r_sq_of_area_sq_and_sigma
        (dist (L 0) (T 0)) (dist (L 1) (T 1))
        (dist (L 2) (T 2)) (dist (L 3) (T 3)) r
        htangent_sum_pos harea_sq hsigma)
  have hangle0_arctan :
      ∠ (T 3) (L 0) O = Real.arctan (r / dist (L 0) (T 0)) := by
    have htan3 : incircle.IsTangentAt (T 3) (line[ℝ, L 3, L 0]) := by
      simpa [incircle] using hT_tangent (3 : ZMod 4)
    have hangle := putnam_1970_b6_tangent_angle_eq_arctan_of_mem
      (s := incircle) (as := line[ℝ, L 3, L 0]) (A := L 0) (T := T 3)
      htan3 (right_mem_affineSpan_pair ℝ (L 3) (L 0)) hT3_ne_L0
    dsimp [incircle] at hangle
    rwa [← htangent_len0] at hangle
  have hangle2_arctan :
      ∠ (T 1) (L 2) O = Real.arctan (r / dist (L 2) (T 2)) := by
    have htan1 : incircle.IsTangentAt (T 1) (line[ℝ, L 1, L 2]) := by
      simpa [incircle] using hT_tangent (1 : ZMod 4)
    have hangle := putnam_1970_b6_tangent_angle_eq_arctan_of_mem
      (s := incircle) (as := line[ℝ, L 1, L 2]) (A := L 2) (T := T 1)
      htan1 (right_mem_affineSpan_pair ℝ (L 1) (L 2)) hT1_ne_L2
    dsimp [incircle] at hangle
    rwa [← htangent_len2] at hangle
  have hoangle0_sign_ne_zero : (∡ (T 3) (L 0) O).sign ≠ 0 := by
    rw [EuclideanGeometry.oangle]
    exact putnam_1970_b6_oangle_sign_ne_zero_of_areaForm_ne_zero
      (putnam_1970_b6_areaForm_ne_zero_of_not_collinear
        (A := L 0) (B := T 3) (C := O) hT3_ne_L0.symm (by
          intro hcol
          have hO_line_L0T3 : O ∈ line[ℝ, L 0, T 3] :=
            putnam_1970_b6_collinear_left_mem_line hcol hT3_ne_L0.symm
          have hline_eq : line[ℝ, L 0, T 3] = line[ℝ, L 3, L 0] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne
              (right_mem_affineSpan_pair ℝ (L 3) (L 0))
              (hT_line (3 : ZMod 4)) hT3_ne_L0.symm
          exact hO_not_side_line (3 : ZMod 4) (by
            simpa [hline_eq] using hO_line_L0T3)))
  have hoangle2_sign_ne_zero : (∡ (T 1) (L 2) O).sign ≠ 0 := by
    rw [EuclideanGeometry.oangle]
    exact putnam_1970_b6_oangle_sign_ne_zero_of_areaForm_ne_zero
      (putnam_1970_b6_areaForm_ne_zero_of_not_collinear
        (A := L 2) (B := T 1) (C := O) hT1_ne_L2.symm (by
          intro hcol
          have hO_line_L2T1 : O ∈ line[ℝ, L 2, T 1] :=
            putnam_1970_b6_collinear_left_mem_line hcol hT1_ne_L2.symm
          have hline_eq : line[ℝ, L 2, T 1] = line[ℝ, L 1, L 2] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne
              (right_mem_affineSpan_pair ℝ (L 1) (L 2))
              (hT_line (1 : ZMod 4)) hT1_ne_L2.symm
          exact hO_not_side_line (1 : ZMod 4) (by
            simpa [hline_eq] using hO_line_L2T1)))
  have hunoriented_half_angle_sum02_of_metric_bridge :
      (r *
          (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3))) ^ 2 =
        (dist (L 0) (T 0) + dist (L 1) (T 1)) *
          (dist (L 1) (T 1) + dist (L 2) (T 2)) *
          (dist (L 2) (T 2) + dist (L 3) (T 3)) *
          (dist (L 3) (T 3) + dist (L 0) (T 0)) →
      dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 2) (T 2) +
          dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 3) (T 3) +
          dist (L 0) (T 0) * dist (L 2) (T 2) * dist (L 3) (T 3) +
          dist (L 1) (T 1) * dist (L 2) (T 2) * dist (L 3) (T 3) =
        r ^ 2 *
          (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3)) →
      ∠ (T 3) (L 0) O + ∠ (T 1) (L 2) O = Real.pi / 2 := by
    intro harea_sq hsigma
    rw [hangle0_arctan, hangle2_arctan]
    exact hhalf_angle_sum02_of_metric_bridge harea_sq hsigma
  have horiented_half_angle_of_metric_bridge :
      (∡ (T 3) (L 0) O).sign = (∡ (T 1) (L 2) O).sign →
      (r *
          (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3))) ^ 2 =
        (dist (L 0) (T 0) + dist (L 1) (T 1)) *
          (dist (L 1) (T 1) + dist (L 2) (T 2)) *
          (dist (L 2) (T 2) + dist (L 3) (T 3)) *
          (dist (L 3) (T 3) + dist (L 0) (T 0)) →
      dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 2) (T 2) +
          dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 3) (T 3) +
          dist (L 0) (T 0) * dist (L 2) (T 2) * dist (L 3) (T 3) +
          dist (L 1) (T 1) * dist (L 2) (T 2) * dist (L 3) (T 3) =
        r ^ 2 *
          (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3)) →
      (4 : ℤ) • ∡ (T 3) (L 0) O =
        -((4 : ℤ) • ∡ (T 1) (L 2) O) := by
    intro hsign harea_sq hsigma
    exact putnam_1970_b6_four_zsmul_oangle_eq_neg_of_sum_eq_pi_div_two_of_sign_eq
      hoangle0_sign_ne_zero hsign
      (hunoriented_half_angle_sum02_of_metric_bridge harea_sq hsigma)
  have hT_segment_of_hull_sSameSide :
      (∀ i : ZMod 4,
        T i ∈ convexHull ℝ
          ({L i, L (i + 1), L (i + 2), L (i + 3)} :
            Set (EuclideanSpace ℝ (Fin 2)))) →
      (∀ i : ZMod 4,
        line[ℝ, L i, L (i + 1)].SSameSide (L (i + 2)) (L (i + 3))) →
      ∀ i : ZMod 4, T i ∈ segment ℝ (L i) (L (i + 1)) := by
    intro hT_hull hside_same i
    fin_cases i
    · exact putnam_1970_b6_mem_segment_of_mem_convexHull_quad_sSameSide
        (A := L 0) (B := L 1) (C := L 2) (D := L 3) (X := T 0)
        (by simpa using hside_ne (0 : ZMod 4)) h02 h03
        (by simpa using hside_ne (1 : ZMod 4)) h13
        (by simpa using hside_ne (2 : ZMod 4))
        (by simpa using hT_hull (0 : ZMod 4))
        (hT_line (0 : ZMod 4))
        (by simpa using hside_same (0 : ZMod 4))
    · exact putnam_1970_b6_mem_segment_of_mem_convexHull_quad_sSameSide
        (A := L 1) (B := L 2) (C := L 3) (D := L 0) (X := T 1)
        (by simpa using hside_ne (1 : ZMod 4)) h13
        (by simpa using (hside_ne (0 : ZMod 4)).symm)
        (by simpa using hside_ne (2 : ZMod 4)) h02.symm
        (by simpa using hside_ne (3 : ZMod 4))
        (by simpa using hT_hull (1 : ZMod 4))
        (hT_line (1 : ZMod 4))
        (by simpa using hside_same (1 : ZMod 4))
    · exact putnam_1970_b6_mem_segment_of_mem_convexHull_quad_sSameSide
        (A := L 2) (B := L 3) (C := L 0) (D := L 1) (X := T 2)
        (by simpa using hside_ne (2 : ZMod 4)) h02.symm
        (by simpa using (hside_ne (1 : ZMod 4)).symm)
        (by simpa using hside_ne (3 : ZMod 4)) h13.symm
        (by simpa using hside_ne (0 : ZMod 4))
        (by simpa using hT_hull (2 : ZMod 4))
        (hT_line (2 : ZMod 4))
        (by simpa using hside_same (2 : ZMod 4))
    · exact putnam_1970_b6_mem_segment_of_mem_convexHull_quad_sSameSide
        (A := L 3) (B := L 0) (C := L 1) (D := L 2) (X := T 3)
        (by simpa using hside_ne (3 : ZMod 4)) h13.symm
        (by simpa using (hside_ne (2 : ZMod 4)).symm)
        (by simpa using hside_ne (0 : ZMod 4)) h02
        (by simpa using hside_ne (1 : ZMod 4))
        (by simpa using hT_hull (3 : ZMod 4))
        (hT_line (3 : ZMod 4))
        (by simpa using hside_same (3 : ZMod 4))
  have hT_segment_of_hull_area_product :
      (∀ i : ZMod 4,
        T i ∈ convexHull ℝ
          ({L i, L (i + 1), L (i + 2), L (i + 3)} :
            Set (EuclideanSpace ℝ (Fin 2)))) →
      (∀ i : ZMod 4,
        0 <
          Module.Oriented.positiveOrientation.areaForm
              (L (i + 1) -ᵥ L i) (L (i + 2) -ᵥ L i) *
            Module.Oriented.positiveOrientation.areaForm
              (L (i + 1) -ᵥ L i) (L (i + 3) -ᵥ L i)) →
      ∀ i : ZMod 4, T i ∈ segment ℝ (L i) (L (i + 1)) := by
    intro hT_hull harea_product
    refine hT_segment_of_hull_sSameSide hT_hull ?_
    intro i
    exact putnam_1970_b6_sSameSide_of_areaForm_product_pos
      (A := L i) (B := L (i + 1)) (C := L (i + 2)) (D := L (i + 3))
      (hside_ne i) (harea_product i)
  have hO_hull0123 :
      O ∈ convexHull ℝ
        ({L 0, L 1, L 2, L 3} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [hS_vertices] using hOconvex
  have hO_hull1230 :
      O ∈ convexHull ℝ
        ({L 1, L 2, L 3, L 0} :
          Set (EuclideanSpace ℝ (Fin 2))) :=
    putnam_1970_b6_mem_convexHull_quad_cycle1 hO_hull0123
  have hO_hull2301 :
      O ∈ convexHull ℝ
        ({L 2, L 3, L 0, L 1} :
          Set (EuclideanSpace ℝ (Fin 2))) :=
    putnam_1970_b6_mem_convexHull_quad_cycle2 hO_hull0123
  have hO_hull3012 :
      O ∈ convexHull ℝ
        ({L 3, L 0, L 1, L 2} :
          Set (EuclideanSpace ℝ (Fin 2))) :=
    putnam_1970_b6_mem_convexHull_quad_cycle3 hO_hull0123
  have hnopp_side :
      ∀ i : ZMod 4,
        ¬ line[ℝ, L i, L (i + 1)].SOppSide (L (i + 2)) (L (i + 3)) := by
    intro i
    fin_cases i
    · have hfront :
          segment ℝ (L 0) (L 1) ⊆ frontier (convexHull ℝ
            ({L 0, L 1, L 2, L 3} : Set (EuclideanSpace ℝ (Fin 2)))) := by
        intro x hx
        have hx' := hside_subset_frontier (0 : ZMod 4) hx
        simpa [hS_vertices] using hx'
      exact putnam_1970_b6_not_sOppSide_of_side_subset_frontier
        (A := L 0) (B := L 1) (C := L 2) (D := L 3) hnot201 hfront
    · have hfront :
          segment ℝ (L 1) (L 2) ⊆ frontier (convexHull ℝ
            ({L 1, L 2, L 3, L 0} : Set (EuclideanSpace ℝ (Fin 2)))) := by
        intro x hx
        have hx' := hside_subset_frontier (1 : ZMod 4) hx
        rw [hS_vertices] at hx'
        exact putnam_1970_b6_mem_frontier_convexHull_quad_cycle1 hx'
      exact putnam_1970_b6_not_sOppSide_of_side_subset_frontier
        (A := L 1) (B := L 2) (C := L 3) (D := L 0) hnot312 hfront
    · have hfront :
          segment ℝ (L 2) (L 3) ⊆ frontier (convexHull ℝ
            ({L 2, L 3, L 0, L 1} : Set (EuclideanSpace ℝ (Fin 2)))) := by
        intro x hx
        have hx' := hside_subset_frontier (2 : ZMod 4) hx
        rw [hS_vertices] at hx'
        exact putnam_1970_b6_mem_frontier_convexHull_quad_cycle2 hx'
      exact putnam_1970_b6_not_sOppSide_of_side_subset_frontier
        (A := L 2) (B := L 3) (C := L 0) (D := L 1) hnot023 hfront
    · have hfront :
          segment ℝ (L 3) (L 0) ⊆ frontier (convexHull ℝ
            ({L 3, L 0, L 1, L 2} : Set (EuclideanSpace ℝ (Fin 2)))) := by
        intro x hx
        have hx' := hside_subset_frontier (3 : ZMod 4) hx
        rw [hS_vertices] at hx'
        exact putnam_1970_b6_mem_frontier_convexHull_quad_cycle3 hx'
      exact putnam_1970_b6_not_sOppSide_of_side_subset_frontier
        (A := L 3) (B := L 0) (C := L 1) (D := L 2) hnot130 hfront
  have harea_product :
      ∀ i : ZMod 4,
        0 <
          Module.Oriented.positiveOrientation.areaForm
              (L (i + 1) -ᵥ L i) (L (i + 2) -ᵥ L i) *
            Module.Oriented.positiveOrientation.areaForm
              (L (i + 1) -ᵥ L i) (L (i + 3) -ᵥ L i) := by
    intro i
    exact putnam_1970_b6_areaForm_product_pos_of_ne_zero_of_not_sOppSide
      (A := L i) (B := L (i + 1)) (C := L (i + 2)) (D := L (i + 3))
      (hside_ne i) (hside_opposite_area_product_ne_zero i) (hnopp_side i)
  have hside_same :
      ∀ i : ZMod 4,
        line[ℝ, L i, L (i + 1)].SSameSide (L (i + 2)) (L (i + 3)) := by
    intro i
    exact putnam_1970_b6_sSameSide_of_areaForm_product_pos
      (A := L i) (B := L (i + 1)) (C := L (i + 2)) (D := L (i + 3))
      (hside_ne i) (harea_product i)
  have hO_side_same :
      ∀ i : ZMod 4,
        line[ℝ, L i, L (i + 1)].SSameSide O (L (i + 2)) := by
    intro i
    fin_cases i
    · exact putnam_1970_b6_sSameSide_of_mem_convexHull_quad_sSameSide
        (A := L 0) (B := L 1) (C := L 2) (D := L 3) (X := O)
        (by simpa using hside_ne (0 : ZMod 4)) h02 h03
        (by simpa using hside_ne (1 : ZMod 4)) h13
        (by simpa using hside_ne (2 : ZMod 4))
        hO_hull0123 (hO_not_side_line (0 : ZMod 4))
        (by simpa using hside_same (0 : ZMod 4))
    · exact putnam_1970_b6_sSameSide_of_mem_convexHull_quad_sSameSide
        (A := L 1) (B := L 2) (C := L 3) (D := L 0) (X := O)
        (by simpa using hside_ne (1 : ZMod 4)) h13
        (by simpa using (hside_ne (0 : ZMod 4)).symm)
        (by simpa using hside_ne (2 : ZMod 4)) h02.symm
        (by simpa using hside_ne (3 : ZMod 4))
        hO_hull1230 (hO_not_side_line (1 : ZMod 4))
        (by simpa using hside_same (1 : ZMod 4))
    · exact putnam_1970_b6_sSameSide_of_mem_convexHull_quad_sSameSide
        (A := L 2) (B := L 3) (C := L 0) (D := L 1) (X := O)
        (by simpa using hside_ne (2 : ZMod 4)) h02.symm
        (by simpa using (hside_ne (1 : ZMod 4)).symm)
        (by simpa using hside_ne (3 : ZMod 4)) h13.symm
        (by simpa using hside_ne (0 : ZMod 4))
        hO_hull2301 (hO_not_side_line (2 : ZMod 4))
        (by simpa using hside_same (2 : ZMod 4))
    · exact putnam_1970_b6_sSameSide_of_mem_convexHull_quad_sSameSide
        (A := L 3) (B := L 0) (C := L 1) (D := L 2) (X := O)
        (by simpa using hside_ne (3 : ZMod 4)) h13.symm
        (by simpa using (hside_ne (2 : ZMod 4)).symm)
        (by simpa using hside_ne (0 : ZMod 4)) h02
        (by simpa using hside_ne (1 : ZMod 4))
        hO_hull3012 (hO_not_side_line (3 : ZMod 4))
        (by simpa using hside_same (3 : ZMod 4))
  have hnot_sOpp_contact :
      ∀ j i : ZMod 4,
        ¬ line[ℝ, L j, L (j + 1)].SOppSide O (T i) := by
    intro j i
    let side : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      line[ℝ, L j, L (j + 1)]
    haveI : Nonempty side := ⟨L j, by
      dsimp [side]
      exact left_mem_affineSpan_pair ℝ (L j) (L (j + 1))⟩
    have hTdist : dist O (T i) = r := (hT_spec i).2
    have hsidedist : dist O (orthogonalProjection side O) = r := by
      dsimp [side]
      exact hprojection_dist j
    have hnot : ¬ side.SOppSide O (T i) :=
      putnam_1970_b6_not_sOppSide_of_dist_le_orthogonalProjection
        (s := side) (O := O) (X := T i) (by rw [hTdist, hsidedist])
    simpa [side] using hnot
  have hT_segment_proved :
      ∀ i : ZMod 4, T i ∈ segment ℝ (L i) (L (i + 1)) := by
    intro i
    fin_cases i
    · exact putnam_1970_b6_mem_segment_of_mem_line_of_not_sOppSide_adjacent
        (A := L 0) (B := L 1) (C := L 3) (D := L 2) (O := O) (X := T 0)
        (hT_line (0 : ZMod 4))
        (hside_opposite_notMem_line (3 : ZMod 4))
        (hside_prev_notMem_line (1 : ZMod 4))
        (by simpa using (hO_side_same (3 : ZMod 4)).symm)
        (by
          have hsameO : line[ℝ, L 1, L 2].SSameSide O (L 0) :=
            (hO_side_same (1 : ZMod 4)).trans (hside_same (1 : ZMod 4))
          simpa using hsameO.symm)
        (hnot_sOpp_contact (3 : ZMod 4) (0 : ZMod 4))
        (hnot_sOpp_contact (1 : ZMod 4) (0 : ZMod 4))
    · exact putnam_1970_b6_mem_segment_of_mem_line_of_not_sOppSide_adjacent
        (A := L 1) (B := L 2) (C := L 0) (D := L 3) (O := O) (X := T 1)
        (hT_line (1 : ZMod 4))
        (hside_opposite_notMem_line (0 : ZMod 4))
        (hside_prev_notMem_line (2 : ZMod 4))
        (by simpa using (hO_side_same (0 : ZMod 4)).symm)
        (by
          have hsameO : line[ℝ, L 2, L 3].SSameSide O (L 1) :=
            (hO_side_same (2 : ZMod 4)).trans (hside_same (2 : ZMod 4))
          simpa using hsameO.symm)
        (hnot_sOpp_contact (0 : ZMod 4) (1 : ZMod 4))
        (hnot_sOpp_contact (2 : ZMod 4) (1 : ZMod 4))
    · exact putnam_1970_b6_mem_segment_of_mem_line_of_not_sOppSide_adjacent
        (A := L 2) (B := L 3) (C := L 1) (D := L 0) (O := O) (X := T 2)
        (hT_line (2 : ZMod 4))
        (hside_opposite_notMem_line (1 : ZMod 4))
        (hside_prev_notMem_line (3 : ZMod 4))
        (by simpa using (hO_side_same (1 : ZMod 4)).symm)
        (by
          have hsameO : line[ℝ, L 3, L 0].SSameSide O (L 2) :=
            (hO_side_same (3 : ZMod 4)).trans (hside_same (3 : ZMod 4))
          simpa using hsameO.symm)
        (hnot_sOpp_contact (1 : ZMod 4) (2 : ZMod 4))
        (hnot_sOpp_contact (3 : ZMod 4) (2 : ZMod 4))
    · exact putnam_1970_b6_mem_segment_of_mem_line_of_not_sOppSide_adjacent
        (A := L 3) (B := L 0) (C := L 2) (D := L 1) (O := O) (X := T 3)
        (hT_line (3 : ZMod 4))
        (hside_opposite_notMem_line (2 : ZMod 4))
        (hside_prev_notMem_line (0 : ZMod 4))
        (by simpa using (hO_side_same (2 : ZMod 4)).symm)
        (by
          have hsameO : line[ℝ, L 0, L 1].SSameSide O (L 3) :=
            (hO_side_same (0 : ZMod 4)).trans (hside_same (0 : ZMod 4))
          simpa using hsameO.symm)
        (hnot_sOpp_contact (2 : ZMod 4) (3 : ZMod 4))
        (hnot_sOpp_contact (0 : ZMod 4) (3 : ZMod 4))
  have hT_hull_proved :
      ∀ i : ZMod 4,
        T i ∈ convexHull ℝ
          ({L i, L (i + 1), L (i + 2), L (i + 3)} :
            Set (EuclideanSpace ℝ (Fin 2))) := by
    intro i
    exact segment_subset_convexHull (by simp) (by simp) (hT_segment_proved i)
  have hside_area_height :
      ∀ i : ZMod 4,
        |Module.Oriented.positiveOrientation.areaForm
            (L (i + 1) -ᵥ L i) (O -ᵥ L i)| =
          dist (L i) (L (i + 1)) * r := by
    intro i
    calc
      |Module.Oriented.positiveOrientation.areaForm
          (L (i + 1) -ᵥ L i) (O -ᵥ L i)| =
          dist (L i) (L (i + 1)) * dist O (T i) := by
        exact putnam_1970_b6_abs_areaForm_side_eq_dist_mul_projection_dist
          (A := L i) (B := L (i + 1)) (O := O) (T := T i)
          (hT_projection i)
      _ = dist (L i) (L (i + 1)) * r := by
        rw [(hT_spec i).2]
  have hfan_triangle_volume :
      ∀ i : ZMod 4,
        (MeasureTheory.volume (convexHull ℝ
          ({L i, L (i + 1), O} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
          dist (L i) (L (i + 1)) * r / 2 := by
    intro i
    calc
      (MeasureTheory.volume (convexHull ℝ
          ({L i, L (i + 1), O} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
          |Module.Oriented.positiveOrientation.areaForm
              (L (i + 1) -ᵥ L i) (O -ᵥ L i)| / 2 := by
        exact putnam_1970_b6_triangle_volume_toReal_eq_abs_areaForm_div_two
          (A := L i) (B := L (i + 1)) (C := O)
      _ = dist (L i) (L (i + 1)) * r / 2 := by
        rw [hside_area_height i]
  have hfan_triangle_metric_sum :
      (MeasureTheory.volume (convexHull ℝ
          ({L 0, L 1, O} : Set (EuclideanSpace ℝ (Fin 2))))).toReal +
        (MeasureTheory.volume (convexHull ℝ
          ({L 1, L 2, O} : Set (EuclideanSpace ℝ (Fin 2))))).toReal +
        (MeasureTheory.volume (convexHull ℝ
          ({L 2, L 3, O} : Set (EuclideanSpace ℝ (Fin 2))))).toReal +
        (MeasureTheory.volume (convexHull ℝ
          ({L 3, L 0, O} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
      r * (dist (L 0) (T 0) + dist (L 1) (T 1) +
        dist (L 2) (T 2) + dist (L 3) (T 3)) := by
    rcases hside_lengths_of_segment hT_segment_proved with ⟨h01, h12, h23, h30⟩
    have htri0 :
        (MeasureTheory.volume (convexHull ℝ
          ({L 0, L 1, O} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
          dist (L 0) (L 1) * r / 2 := by
      simpa using hfan_triangle_volume (0 : ZMod 4)
    have htri1 :
        (MeasureTheory.volume (convexHull ℝ
          ({L 1, L 2, O} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
          dist (L 1) (L 2) * r / 2 := by
      simpa using hfan_triangle_volume (1 : ZMod 4)
    have htri2 :
        (MeasureTheory.volume (convexHull ℝ
          ({L 2, L 3, O} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
          dist (L 2) (L 3) * r / 2 := by
      simpa using hfan_triangle_volume (2 : ZMod 4)
    have htri3 :
        (MeasureTheory.volume (convexHull ℝ
          ({L 3, L 0, O} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
          dist (L 3) (L 0) * r / 2 := by
      simpa using hfan_triangle_volume (3 : ZMod 4)
    rw [htri0, htri1, htri2, htri3]
    rw [h01, h12, h23, h30]
    ring
  have hremaining_bridge :
      (MeasureTheory.volume (convexHull ℝ S)).toReal =
      r * (dist (L 0) (T 0) + dist (L 1) (T 1) +
        dist (L 2) (T 2) + dist (L 3) (T 3)) ∧
      dist (L 0) (T 0) * dist (L 2) (T 2) = r ^ 2 := by
    have harea_inradius :
        (MeasureTheory.volume (convexHull ℝ S)).toReal =
          r * (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3)) := by
      let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
        Module.Oriented.positiveOrientation.areaForm
      let p : ℝ := ω (L 1 -ᵥ L 0) (L 2 -ᵥ L 0)
      let q : ℝ := ω (L 2 -ᵥ L 0) (L 3 -ᵥ L 0)
      let f0 : ℝ := ω (L 1 -ᵥ L 0) (O -ᵥ L 0)
      let f1 : ℝ := ω (L 2 -ᵥ L 1) (O -ᵥ L 1)
      let f2 : ℝ := ω (L 3 -ᵥ L 2) (O -ᵥ L 2)
      let f3 : ℝ := ω (L 0 -ᵥ L 3) (O -ᵥ L 3)
      have hnot102 : ¬ Collinear ℝ
          ({L 1, L 0, L 2} : Set (EuclideanSpace ℝ (Fin 2))) :=
        hnot_triple (hvertex_mem 1) (hvertex_mem 0) (hvertex_mem 2)
          (by simpa using (hside_ne (0 : ZMod 4)).symm)
          (by simpa using hside_ne (1 : ZMod 4)) h02
      have harea_CAB :
          ω (L 2 -ᵥ L 0) (L 1 -ᵥ L 0) ≠ 0 := by
        simpa [ω] using
          (putnam_1970_b6_areaForm_ne_zero_of_not_collinear
            (A := L 0) (B := L 2) (C := L 1) h02 hnot102)
      rcases putnam_1970_b6_quad_split_coords_of_sSameSide
          (A := L 0) (B := L 1) (C := L 2) (D := L 3)
          harea_CAB
          (by simpa using hside_ne (0 : ZMod 4))
          (by simpa using hside_ne (1 : ZMod 4))
          (by simpa using hside_ne (2 : ZMod 4))
          (hside_same (0 : ZMod 4)) (hside_same (1 : ZMod 4)) (hside_same (2 : ZMod 4)) with
        ⟨α, β, hdcoord, hα, hβ, hαβ⟩
      have hquad_vol :
          (MeasureTheory.volume (convexHull ℝ S)).toReal =
            (|ω (L 2 -ᵥ L 0) (L 1 -ᵥ L 0)| +
                |ω (L 2 -ᵥ L 0) (L 3 -ᵥ L 0)|) / 2 := by
        rw [hS_vertices]
        simpa [ω] using
          (putnam_1970_b6_volume_convexHull_quad_toReal_of_sSameSide
            (A := L 0) (B := L 1) (C := L 2) (D := L 3)
            harea_CAB
            (by simpa using hside_ne (0 : ZMod 4))
            (by simpa using hside_ne (1 : ZMod 4))
            (by simpa using hside_ne (2 : ZMod 4))
            (hside_same (0 : ZMod 4)) (hside_same (1 : ZMod 4))
            (hside_same (2 : ZMod 4)))
      have hp_eq : p = -ω (L 2 -ᵥ L 0) (L 1 -ᵥ L 0) := by
        dsimp [p, ω]
        exact putnam_1970_b6_areaForm_swap (v := L 1 -ᵥ L 0) (w := L 2 -ᵥ L 0)
      have hq_eq :
          q = β * ω (L 2 -ᵥ L 0) (L 1 -ᵥ L 0) := by
        have happly := congrArg (fun v => ω (L 2 -ᵥ L 0) v) hdcoord
        calc
          q = (fun v => ω (L 2 -ᵥ L 0) v) (L 3 -ᵥ L 0) := rfl
          _ = (fun v => ω (L 2 -ᵥ L 0) v)
              (α • (L 2 -ᵥ L 0) + β • (L 1 -ᵥ L 0)) := happly
          _ = β * ω (L 2 -ᵥ L 0) (L 1 -ᵥ L 0) := by
            simp only [map_add, map_smul, smul_eq_mul]
            rw [Orientation.areaForm_apply_self]
            ring
      have hpq : 0 < p * q := by
        rw [hp_eq, hq_eq]
        have hsq : 0 < (ω (L 2 -ᵥ L 0) (L 1 -ᵥ L 0)) ^ 2 :=
          sq_pos_of_ne_zero harea_CAB
        nlinarith
      have hpf0 : 0 < p * f0 := by
        have h := putnam_1970_b6_areaForm_product_pos_of_sSameSide
          (A := L 0) (B := L 1) (C := O) (D := L 2)
          (by simpa using hside_ne (0 : ZMod 4)) (hO_side_same (0 : ZMod 4))
        change 0 < f0 * p at h
        simpa [mul_comm] using h
      let r1 : ℝ := ω (L 2 -ᵥ L 1) (L 3 -ᵥ L 1)
      have hp_r1 : 0 < p * r1 := by
        have h := putnam_1970_b6_areaForm_product_pos_of_sSameSide
          (A := L 1) (B := L 2) (C := L 3) (D := L 0)
          (by simpa using hside_ne (1 : ZMod 4)) (hside_same (1 : ZMod 4))
        have hp_as_ref :
            ω (L 2 -ᵥ L 1) (L 0 -ᵥ L 1) = p := by
          dsimp [p, ω]
          symm
          exact putnam_1970_b6_areaForm_cycle (A := L 0) (B := L 1) (C := L 2)
        have h' : 0 < r1 * p := by
          change 0 < r1 * (ω (L 2 -ᵥ L 1) (L 0 -ᵥ L 1)) at h
          rwa [hp_as_ref] at h
        simpa [mul_comm] using h'
      have hf1_r1 : 0 < f1 * r1 := by
        have h := putnam_1970_b6_areaForm_product_pos_of_sSameSide
          (A := L 1) (B := L 2) (C := O) (D := L 3)
          (by simpa using hside_ne (1 : ZMod 4)) (hO_side_same (1 : ZMod 4))
        change 0 <
          Module.Oriented.positiveOrientation.areaForm (L 2 -ᵥ L 1) (O -ᵥ L 1) *
            Module.Oriented.positiveOrientation.areaForm (L 2 -ᵥ L 1) (L 3 -ᵥ L 1)
        exact h
      have hr1_sq : 0 < r1 * r1 := by
        have hr1_ne : r1 ≠ 0 := by
          intro hr1
          rw [hr1, mul_zero] at hp_r1
          exact (lt_irrefl (0 : ℝ)) hp_r1
        simpa [pow_two] using sq_pos_of_ne_zero hr1_ne
      have hpf1 : 0 < p * f1 :=
        putnam_1970_b6_mul_pos_of_same_reference_products hp_r1 hf1_r1 hr1_sq
      let r2 : ℝ := ω (L 3 -ᵥ L 2) (L 0 -ᵥ L 2)
      have hr2_r1 : 0 < r2 * r1 := by
        have h := putnam_1970_b6_areaForm_product_pos_of_sSameSide
          (A := L 2) (B := L 3) (C := L 0) (D := L 1)
          (by simpa using hside_ne (2 : ZMod 4)) (hside_same (2 : ZMod 4))
        have hr1_cycle :
            ω (L 3 -ᵥ L 2) (L 1 -ᵥ L 2) = r1 := by
          dsimp [r1, ω]
          symm
          exact putnam_1970_b6_areaForm_cycle (A := L 1) (B := L 2) (C := L 3)
        have h' : 0 < r2 * ω (L 3 -ᵥ L 2) (L 1 -ᵥ L 2) := by
          change 0 < r2 * ω (L 3 -ᵥ L 2) (L 1 -ᵥ L 2) at h
          exact h
        rwa [hr1_cycle] at h'
      have hpr2 : 0 < p * r2 := by
        exact putnam_1970_b6_mul_pos_of_same_reference_products hp_r1 hr2_r1 hr1_sq
      have hf2_r2 : 0 < f2 * r2 := by
        have h := putnam_1970_b6_areaForm_product_pos_of_sSameSide
          (A := L 2) (B := L 3) (C := O) (D := L 0)
          (by simpa using hside_ne (2 : ZMod 4)) (hO_side_same (2 : ZMod 4))
        change 0 <
          Module.Oriented.positiveOrientation.areaForm (L 3 -ᵥ L 2) (O -ᵥ L 2) *
            Module.Oriented.positiveOrientation.areaForm (L 3 -ᵥ L 2) (L 0 -ᵥ L 2)
        exact h
      have hr2_sq : 0 < r2 * r2 := by
        have hr2_ne : r2 ≠ 0 := by
          intro hr2
          rw [hr2, mul_zero] at hpr2
          exact (lt_irrefl (0 : ℝ)) hpr2
        simpa [pow_two] using sq_pos_of_ne_zero hr2_ne
      have hpf2 : 0 < p * f2 :=
        putnam_1970_b6_mul_pos_of_same_reference_products hpr2 hf2_r2 hr2_sq
      let r3 : ℝ := ω (L 0 -ᵥ L 3) (L 1 -ᵥ L 3)
      have hr3_r2 : 0 < r3 * r2 := by
        have h := putnam_1970_b6_areaForm_product_pos_of_sSameSide
          (A := L 3) (B := L 0) (C := L 1) (D := L 2)
          (by simpa using hside_ne (3 : ZMod 4)) (hside_same (3 : ZMod 4))
        have hr2_cycle :
            ω (L 0 -ᵥ L 3) (L 2 -ᵥ L 3) = r2 := by
          dsimp [r2, ω]
          symm
          exact putnam_1970_b6_areaForm_cycle (A := L 2) (B := L 3) (C := L 0)
        have h' : 0 < r3 * ω (L 0 -ᵥ L 3) (L 2 -ᵥ L 3) := by
          change 0 < r3 * ω (L 0 -ᵥ L 3) (L 2 -ᵥ L 3) at h
          exact h
        rwa [hr2_cycle] at h'
      have hpr3 : 0 < p * r3 := by
        exact putnam_1970_b6_mul_pos_of_same_reference_products hpr2 hr3_r2 hr2_sq
      have hf3_r3 : 0 < f3 * r3 := by
        have h := putnam_1970_b6_areaForm_product_pos_of_sSameSide
          (A := L 3) (B := L 0) (C := O) (D := L 1)
          (by simpa using hside_ne (3 : ZMod 4)) (hO_side_same (3 : ZMod 4))
        change 0 <
          Module.Oriented.positiveOrientation.areaForm (L 0 -ᵥ L 3) (O -ᵥ L 3) *
            Module.Oriented.positiveOrientation.areaForm (L 0 -ᵥ L 3) (L 1 -ᵥ L 3)
        exact h
      have hr3_sq : 0 < r3 * r3 := by
        have hr3_ne : r3 ≠ 0 := by
          intro hr3
          rw [hr3, mul_zero] at hpr3
          exact (lt_irrefl (0 : ℝ)) hpr3
        simpa [pow_two] using sq_pos_of_ne_zero hr3_ne
      have hpf3 : 0 < p * f3 :=
        putnam_1970_b6_mul_pos_of_same_reference_products hpr3 hf3_r3 hr3_sq
      have hsigned :
          p + q = f0 + f1 + f2 + f3 := by
        have hf0_fan : f0 = ω (L 0 -ᵥ O) (L 1 -ᵥ O) := by
          dsimp [f0, ω]
          exact putnam_1970_b6_areaForm_side_to_fan (A := L 0) (B := L 1) (O := O)
        have hf1_fan : f1 = ω (L 1 -ᵥ O) (L 2 -ᵥ O) := by
          dsimp [f1, ω]
          exact putnam_1970_b6_areaForm_side_to_fan (A := L 1) (B := L 2) (O := O)
        have hf2_fan : f2 = ω (L 2 -ᵥ O) (L 3 -ᵥ O) := by
          dsimp [f2, ω]
          exact putnam_1970_b6_areaForm_side_to_fan (A := L 2) (B := L 3) (O := O)
        have hf3_fan : f3 = ω (L 3 -ᵥ O) (L 0 -ᵥ O) := by
          dsimp [f3, ω]
          exact putnam_1970_b6_areaForm_side_to_fan (A := L 3) (B := L 0) (O := O)
        have hfan :
            p + q =
              ω (L 0 -ᵥ O) (L 1 -ᵥ O) +
                ω (L 1 -ᵥ O) (L 2 -ᵥ O) +
                ω (L 2 -ᵥ O) (L 3 -ᵥ O) +
                ω (L 3 -ᵥ O) (L 0 -ᵥ O) := by
          calc
            p + q =
                ω (L 1 -ᵥ L 0) (L 2 -ᵥ L 0) +
                  ω (L 2 -ᵥ L 0) (L 3 -ᵥ L 0) := rfl
            _ =
                ω (L 0 -ᵥ O) (L 1 -ᵥ O) +
                  ω (L 1 -ᵥ O) (L 2 -ᵥ O) +
                  ω (L 2 -ᵥ O) (L 3 -ᵥ O) +
                  ω (L 3 -ᵥ O) (L 0 -ᵥ O) :=
              putnam_1970_b6_areaForm_quad_diag_eq_fan_sum (L 0) (L 1) (L 2) (L 3) O
        calc
          p + q =
              ω (L 0 -ᵥ O) (L 1 -ᵥ O) +
                ω (L 1 -ᵥ O) (L 2 -ᵥ O) +
                ω (L 2 -ᵥ O) (L 3 -ᵥ O) +
                ω (L 3 -ᵥ O) (L 0 -ᵥ O) := hfan
          _ = f0 + f1 + f2 + f3 := by
            rw [← hf0_fan, ← hf1_fan, ← hf2_fan, ← hf3_fan]
      have habs :
          |p| + |q| = |f0| + |f1| + |f2| + |f3| :=
        putnam_1970_b6_abs_pair_eq_abs_quad_of_signed_sum_and_same_sign
          hsigned hpq hpf0 hpf1 hpf2 hpf3
      have hside_abs :
          |f0| + |f1| + |f2| + |f3| =
            2 * (r * (dist (L 0) (T 0) + dist (L 1) (T 1) +
              dist (L 2) (T 2) + dist (L 3) (T 3))) := by
        rcases hside_lengths_of_segment hT_segment_proved with ⟨h01, h12, h23, h30⟩
        have h0 : |f0| = dist (L 0) (L 1) * r := by
          simpa [f0, ω] using hside_area_height (0 : ZMod 4)
        have h1 : |f1| = dist (L 1) (L 2) * r := by
          simpa [f1, ω] using hside_area_height (1 : ZMod 4)
        have h2 : |f2| = dist (L 2) (L 3) * r := by
          simpa [f2, ω] using hside_area_height (2 : ZMod 4)
        have h3 : |f3| = dist (L 3) (L 0) * r := by
          simpa [f3, ω] using hside_area_height (3 : ZMod 4)
        rw [h0, h1, h2, h3, h01, h12, h23, h30]
        ring
      calc
        (MeasureTheory.volume (convexHull ℝ S)).toReal =
            (|ω (L 2 -ᵥ L 0) (L 1 -ᵥ L 0)| +
                |ω (L 2 -ᵥ L 0) (L 3 -ᵥ L 0)|) / 2 := hquad_vol
        _ = (|p| + |q|) / 2 := by
          have hp_abs : |ω (L 2 -ᵥ L 0) (L 1 -ᵥ L 0)| = |p| := by
            calc
              |ω (L 2 -ᵥ L 0) (L 1 -ᵥ L 0)| =
                  |-ω (L 2 -ᵥ L 0) (L 1 -ᵥ L 0)| :=
                (abs_neg (ω (L 2 -ᵥ L 0) (L 1 -ᵥ L 0))).symm
              _ = |p| := by
                rw [hp_eq]
          have hq_abs : |ω (L 2 -ᵥ L 0) (L 3 -ᵥ L 0)| = |q| := rfl
          rw [hp_abs, hq_abs]
        _ = (|f0| + |f1| + |f2| + |f3|) / 2 := by
          rw [habs]
        _ = r * (dist (L 0) (T 0) + dist (L 1) (T 1) +
              dist (L 2) (T 2) + dist (L 3) (T 3)) := by
          rw [hside_abs]
          ring
    have hprod02 :
        dist (L 0) (T 0) * dist (L 2) (T 2) = r ^ 2 := by
      have harea_sq := harea_sq_of_segment_and_inradius hT_segment_proved harea_inradius
      have hangle1_arctan :
          ∠ (T 0) (L 1) O = Real.arctan (r / dist (L 1) (T 1)) := by
        have htan0 : incircle.IsTangentAt (T 0) (line[ℝ, L 0, L 1]) := by
          simpa [incircle] using hT_tangent (0 : ZMod 4)
        have hangle := putnam_1970_b6_tangent_angle_eq_arctan_of_mem
          (s := incircle) (as := line[ℝ, L 0, L 1]) (A := L 1) (T := T 0)
          htan0 (right_mem_affineSpan_pair ℝ (L 0) (L 1)) hT0_ne_L1
        dsimp [incircle] at hangle
        rwa [← htangent_len1] at hangle
      have hangle3_arctan :
          ∠ (T 2) (L 3) O = Real.arctan (r / dist (L 3) (T 3)) := by
        have htan2 : incircle.IsTangentAt (T 2) (line[ℝ, L 2, L 3]) := by
          simpa [incircle] using hT_tangent (2 : ZMod 4)
        have hangle := putnam_1970_b6_tangent_angle_eq_arctan_of_mem
          (s := incircle) (as := line[ℝ, L 2, L 3]) (A := L 3) (T := T 2)
          htan2 (right_mem_affineSpan_pair ℝ (L 2) (L 3)) hT2_ne_L3
        dsimp [incircle] at hangle
        rwa [← htangent_len3] at hangle
      let θ0 : Real.Angle := ∡ (T 3) (L 0) O
      let θ1 : Real.Angle := ∡ (T 0) (L 1) O
      let θ2 : Real.Angle := ∡ (T 1) (L 2) O
      let θ3 : Real.Angle := ∡ (T 2) (L 3) O
      have hside_exact0 :
          ∡ (L 3) (L 0) (L 1) = ∡ (T 3) (L 0) (T 0) := by
        have hw3 : Wbtw ℝ (L 3) (T 3) (L 0) :=
          (mem_segment_iff_wbtw).1 (hT_segment_proved (3 : ZMod 4))
        have hw0 : Wbtw ℝ (L 0) (T 0) (L 1) :=
          (mem_segment_iff_wbtw).1 (hT_segment_proved (0 : ZMod 4))
        calc
          ∡ (L 3) (L 0) (L 1) = ∡ (T 3) (L 0) (L 1) := by
            symm
            exact hw3.symm.oangle_eq_left hT3_ne_L0
          _ = ∡ (T 3) (L 0) (T 0) := by
            symm
            exact hw0.oangle_eq_right hT0_ne_L0
      have hside_exact1 :
          ∡ (L 0) (L 1) (L 2) = ∡ (T 0) (L 1) (T 1) := by
        have hw0 : Wbtw ℝ (L 0) (T 0) (L 1) :=
          (mem_segment_iff_wbtw).1 (hT_segment_proved (0 : ZMod 4))
        have hw1 : Wbtw ℝ (L 1) (T 1) (L 2) :=
          (mem_segment_iff_wbtw).1 (hT_segment_proved (1 : ZMod 4))
        calc
          ∡ (L 0) (L 1) (L 2) = ∡ (T 0) (L 1) (L 2) := by
            symm
            exact hw0.symm.oangle_eq_left hT0_ne_L1
          _ = ∡ (T 0) (L 1) (T 1) := by
            symm
            exact hw1.oangle_eq_right hT1_ne_L1
      have hside_exact2 :
          ∡ (L 1) (L 2) (L 3) = ∡ (T 1) (L 2) (T 2) := by
        have hw1 : Wbtw ℝ (L 1) (T 1) (L 2) :=
          (mem_segment_iff_wbtw).1 (hT_segment_proved (1 : ZMod 4))
        have hw2 : Wbtw ℝ (L 2) (T 2) (L 3) :=
          (mem_segment_iff_wbtw).1 (hT_segment_proved (2 : ZMod 4))
        calc
          ∡ (L 1) (L 2) (L 3) = ∡ (T 1) (L 2) (L 3) := by
            symm
            exact hw1.symm.oangle_eq_left hT1_ne_L2
          _ = ∡ (T 1) (L 2) (T 2) := by
            symm
            exact hw2.oangle_eq_right hT2_ne_L2
      have hside_exact3 :
          ∡ (L 2) (L 3) (L 0) = ∡ (T 2) (L 3) (T 3) := by
        have hw2 : Wbtw ℝ (L 2) (T 2) (L 3) :=
          (mem_segment_iff_wbtw).1 (hT_segment_proved (2 : ZMod 4))
        have hw3 : Wbtw ℝ (L 3) (T 3) (L 0) :=
          (mem_segment_iff_wbtw).1 (hT_segment_proved (3 : ZMod 4))
        calc
          ∡ (L 2) (L 3) (L 0) = ∡ (T 2) (L 3) (L 0) := by
            symm
            exact hw2.symm.oangle_eq_left hT2_ne_L3
          _ = ∡ (T 2) (L 3) (T 3) := by
            symm
            exact hw3.oangle_eq_right hT3_ne_L3
      have htheta_sum :
          (2 : ℤ) • (θ0 + θ1 + θ2 + θ3) = 0 := by
        have hquad := putnam_1970_b6_quadrilateral_oangle_sum
          (A := L 0) (B := L 1) (C := L 2) (D := L 3)
          (by simpa using hside_ne (0 : ZMod 4))
          (by simpa using hside_ne (1 : ZMod 4))
          (by simpa using hside_ne (2 : ZMod 4))
          (by simpa using hside_ne (3 : ZMod 4))
        rw [hside_exact0, hside_exact1, hside_exact2, hside_exact3] at hquad
        rw [← hvertex_oangle_split0, ← hvertex_oangle_split1,
          ← hvertex_oangle_split2, ← hvertex_oangle_split3] at hquad
        simpa [θ0, θ1, θ2, θ3, zsmul_add, add_assoc] using hquad
      let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
        Module.Oriented.positiveOrientation.areaForm
      have htheta_ref0 :
          0 <
            ω (L 3 -ᵥ L 0) (O -ᵥ L 0) *
              ω (L 3 -ᵥ L 0) (L 1 -ᵥ L 0) := by
        have h31 : ((3 : ZMod 4) + 1) = 0 := by decide
        have h32 : ((3 : ZMod 4) + 2) = 1 := by decide
        have hsame3 := hO_side_same (3 : ZMod 4)
        exact putnam_1970_b6_areaForm_product_pos_of_sSameSide
          (A := L 0) (B := L 3) (C := O) (D := L 1)
          h03 (by
            simpa [h31, h32, AffineSubspace.affineSpan_pair_comm] using
              hsame3)
      have htheta_ref1 :
          0 <
            ω (L 0 -ᵥ L 1) (O -ᵥ L 1) *
              ω (L 0 -ᵥ L 1) (L 2 -ᵥ L 1) := by
        exact putnam_1970_b6_areaForm_product_pos_of_sSameSide
          (A := L 1) (B := L 0) (C := O) (D := L 2)
          (by simpa using (hside_ne (0 : ZMod 4)).symm)
          (by
            simpa [AffineSubspace.affineSpan_pair_comm] using
              hO_side_same (0 : ZMod 4))
      have htheta_ref2 :
          0 <
            ω (L 1 -ᵥ L 2) (O -ᵥ L 2) *
              ω (L 1 -ᵥ L 2) (L 3 -ᵥ L 2) := by
        exact putnam_1970_b6_areaForm_product_pos_of_sSameSide
          (A := L 2) (B := L 1) (C := O) (D := L 3)
          (by simpa using (hside_ne (1 : ZMod 4)).symm)
          (by
            simpa [AffineSubspace.affineSpan_pair_comm] using
              hO_side_same (1 : ZMod 4))
      have htheta_ref3 :
          0 <
            ω (L 2 -ᵥ L 3) (O -ᵥ L 3) *
              ω (L 2 -ᵥ L 3) (L 0 -ᵥ L 3) := by
        exact putnam_1970_b6_areaForm_product_pos_of_sSameSide
          (A := L 3) (B := L 2) (C := O) (D := L 0)
          (by simpa using (hside_ne (2 : ZMod 4)).symm)
          (by
            simpa [AffineSubspace.affineSpan_pair_comm] using
              hO_side_same (2 : ZMod 4))
      have href01 :
          0 <
            ω (L 3 -ᵥ L 0) (L 1 -ᵥ L 0) *
              ω (L 0 -ᵥ L 1) (L 2 -ᵥ L 1) := by
        have hR0 :
            ω (L 3 -ᵥ L 0) (L 1 -ᵥ L 0) =
              -ω (L 1 -ᵥ L 0) (L 3 -ᵥ L 0) := by
          rw [Orientation.areaForm_swap]
        have hR1 :
            ω (L 0 -ᵥ L 1) (L 2 -ᵥ L 1) =
              -ω (L 1 -ᵥ L 0) (L 2 -ᵥ L 0) := by
          simpa [ω] using
            (putnam_1970_b6_areaForm_reverse_side (A := L 0) (B := L 1) (C := L 2))
        have hprod : 0 <
            ω (L 1 -ᵥ L 0) (L 2 -ᵥ L 0) *
              ω (L 1 -ᵥ L 0) (L 3 -ᵥ L 0) := by
          simpa [ω] using harea_product (0 : ZMod 4)
        rw [hR0, hR1]
        nlinarith [hprod]
      have href12 :
          0 <
            ω (L 0 -ᵥ L 1) (L 2 -ᵥ L 1) *
              ω (L 1 -ᵥ L 2) (L 3 -ᵥ L 2) := by
        have hR1 :
            ω (L 0 -ᵥ L 1) (L 2 -ᵥ L 1) =
              -ω (L 2 -ᵥ L 1) (L 0 -ᵥ L 1) := by
          rw [Orientation.areaForm_swap]
        have hR2 :
            ω (L 1 -ᵥ L 2) (L 3 -ᵥ L 2) =
              -ω (L 2 -ᵥ L 1) (L 3 -ᵥ L 1) := by
          simpa [ω] using
            (putnam_1970_b6_areaForm_reverse_side (A := L 1) (B := L 2) (C := L 3))
        have hprod : 0 <
            ω (L 2 -ᵥ L 1) (L 3 -ᵥ L 1) *
              ω (L 2 -ᵥ L 1) (L 0 -ᵥ L 1) := by
          simpa [ω] using harea_product (1 : ZMod 4)
        rw [hR1, hR2]
        nlinarith [hprod]
      have href23 :
          0 <
            ω (L 1 -ᵥ L 2) (L 3 -ᵥ L 2) *
              ω (L 2 -ᵥ L 3) (L 0 -ᵥ L 3) := by
        have hR2 :
            ω (L 1 -ᵥ L 2) (L 3 -ᵥ L 2) =
              -ω (L 3 -ᵥ L 2) (L 1 -ᵥ L 2) := by
          rw [Orientation.areaForm_swap]
        have hR3 :
            ω (L 2 -ᵥ L 3) (L 0 -ᵥ L 3) =
              -ω (L 3 -ᵥ L 2) (L 0 -ᵥ L 2) := by
          simpa [ω] using
            (putnam_1970_b6_areaForm_reverse_side (A := L 2) (B := L 3) (C := L 0))
        have hprod : 0 <
            ω (L 3 -ᵥ L 2) (L 0 -ᵥ L 2) *
              ω (L 3 -ᵥ L 2) (L 1 -ᵥ L 2) := by
          simpa [ω] using harea_product (2 : ZMod 4)
        rw [hR2, hR3]
        nlinarith [hprod]
      have hg01 :
          0 <
            ω (L 3 -ᵥ L 0) (O -ᵥ L 0) *
              ω (L 0 -ᵥ L 1) (O -ᵥ L 1) :=
        putnam_1970_b6_mul_pos_of_same_reference_products
          htheta_ref0 htheta_ref1 href01
      have hg12 :
          0 <
            ω (L 0 -ᵥ L 1) (O -ᵥ L 1) *
              ω (L 1 -ᵥ L 2) (O -ᵥ L 2) :=
        putnam_1970_b6_mul_pos_of_same_reference_products
          htheta_ref1 htheta_ref2 href12
      have hg23 :
          0 <
            ω (L 1 -ᵥ L 2) (O -ᵥ L 2) *
              ω (L 2 -ᵥ L 3) (O -ᵥ L 3) :=
        putnam_1970_b6_mul_pos_of_same_reference_products
          htheta_ref2 htheta_ref3 href23
      have hT3_replace : ∡ (T 3) (L 0) O = ∡ (L 3) (L 0) O := by
        have hw : Wbtw ℝ (L 3) (T 3) (L 0) :=
          (mem_segment_iff_wbtw).1 (hT_segment_proved (3 : ZMod 4))
        exact hw.symm.oangle_eq_left hT3_ne_L0
      have hT0_replace : ∡ (T 0) (L 1) O = ∡ (L 0) (L 1) O := by
        have hw : Wbtw ℝ (L 0) (T 0) (L 1) :=
          (mem_segment_iff_wbtw).1 (hT_segment_proved (0 : ZMod 4))
        exact hw.symm.oangle_eq_left hT0_ne_L1
      have hT1_replace : ∡ (T 1) (L 2) O = ∡ (L 1) (L 2) O := by
        have hw : Wbtw ℝ (L 1) (T 1) (L 2) :=
          (mem_segment_iff_wbtw).1 (hT_segment_proved (1 : ZMod 4))
        exact hw.symm.oangle_eq_left hT1_ne_L2
      have hT2_replace : ∡ (T 2) (L 3) O = ∡ (L 2) (L 3) O := by
        have hw : Wbtw ℝ (L 2) (T 2) (L 3) :=
          (mem_segment_iff_wbtw).1 (hT_segment_proved (2 : ZMod 4))
        exact hw.symm.oangle_eq_left hT2_ne_L3
      have hsign01 : θ0.sign = θ1.sign := by
        dsimp [θ0, θ1]
        rw [hT3_replace, hT0_replace]
        exact putnam_1970_b6_oangle_sign_eq_of_areaForm_product_pos (by
          simpa [ω] using hg01)
      have hsign12 : θ1.sign = θ2.sign := by
        dsimp [θ1, θ2]
        rw [hT0_replace, hT1_replace]
        exact putnam_1970_b6_oangle_sign_eq_of_areaForm_product_pos (by
          simpa [ω] using hg12)
      have hsign23 : θ2.sign = θ3.sign := by
        dsimp [θ2, θ3]
        rw [hT1_replace, hT2_replace]
        exact putnam_1970_b6_oangle_sign_eq_of_areaForm_product_pos (by
          simpa [ω] using hg23)
      let a0 : ℝ := Real.arctan (r / dist (L 0) (T 0))
      let a1 : ℝ := Real.arctan (r / dist (L 1) (T 1))
      let a2 : ℝ := Real.arctan (r / dist (L 2) (T 2))
      let a3 : ℝ := Real.arctan (r / dist (L 3) (T 3))
      have ha0_pos : 0 < a0 := by
        exact Real.arctan_pos.mpr
          (div_pos hrpos (dist_pos.mpr hT0_ne_L0.symm))
      have ha1_pos : 0 < a1 := by
        exact Real.arctan_pos.mpr
          (div_pos hrpos (dist_pos.mpr hT1_ne_L1.symm))
      have ha2_pos : 0 < a2 := by
        exact Real.arctan_pos.mpr
          (div_pos hrpos (dist_pos.mpr hT2_ne_L2.symm))
      have ha3_pos : 0 < a3 := by
        exact Real.arctan_pos.mpr
          (div_pos hrpos (dist_pos.mpr hT3_ne_L3.symm))
      have ha0_lt : a0 < Real.pi / 2 := by
        exact Real.arctan_lt_pi_div_two (r / dist (L 0) (T 0))
      have ha1_lt : a1 < Real.pi / 2 := by
        exact Real.arctan_lt_pi_div_two (r / dist (L 1) (T 1))
      have ha2_lt : a2 < Real.pi / 2 := by
        exact Real.arctan_lt_pi_div_two (r / dist (L 2) (T 2))
      have ha3_lt : a3 < Real.pi / 2 := by
        exact Real.arctan_lt_pi_div_two (r / dist (L 3) (T 3))
      have hsum_pos : 0 < a0 + a1 + a2 + a3 := by
        linarith
      have hsum_lt : a0 + a1 + a2 + a3 < 2 * Real.pi := by
        linarith [ha0_lt, ha1_lt, ha2_lt, ha3_lt]
      have hangle0_coe : (∠ (T 3) (L 0) O : Real.Angle) = (a0 : Real.Angle) := by
        simpa [a0] using congrArg (fun x : ℝ => (x : Real.Angle)) hangle0_arctan
      have hangle1_coe : (∠ (T 0) (L 1) O : Real.Angle) = (a1 : Real.Angle) := by
        simpa [a1] using congrArg (fun x : ℝ => (x : Real.Angle)) hangle1_arctan
      have hangle2_coe : (∠ (T 1) (L 2) O : Real.Angle) = (a2 : Real.Angle) := by
        simpa [a2] using congrArg (fun x : ℝ => (x : Real.Angle)) hangle2_arctan
      have hangle3_coe : (∠ (T 2) (L 3) O : Real.Angle) = (a3 : Real.Angle) := by
        simpa [a3] using congrArg (fun x : ℝ => (x : Real.Angle)) hangle3_arctan
      have harctan_sum :
          Real.arctan (r / dist (L 0) (T 0)) +
              Real.arctan (r / dist (L 1) (T 1)) +
              Real.arctan (r / dist (L 2) (T 2)) +
              Real.arctan (r / dist (L 3) (T 3)) =
            Real.pi := by
        have hsum_eq_pi_of_angle :
            (2 : ℤ) • ((a0 + a1 + a2 + a3 : ℝ) : Real.Angle) = 0 →
              a0 + a1 + a2 + a3 = Real.pi := by
          intro h
          exact putnam_1970_b6_real_eq_pi_of_two_zsmul_coe_eq_zero
            hsum_pos hsum_lt h
        have hangle_sum : (2 : ℤ) • ((a0 + a1 + a2 + a3 : ℝ) : Real.Angle) = 0 := by
          rcases θ0.sign.trichotomy with hneg | hzero | hpos
          · have hneg1 : θ1.sign = -1 := by
              simpa [← hsign01] using hneg
            have hneg2 : θ2.sign = -1 := by
              simpa [← hsign12] using hneg1
            have hneg3 : θ3.sign = -1 := by
              simpa [← hsign23] using hneg2
            have hθ0 : θ0 = -(∠ (T 3) (L 0) O : Real.Angle) := by
              dsimp [θ0] at hneg ⊢
              exact EuclideanGeometry.oangle_eq_neg_angle_of_sign_eq_neg_one hneg
            have hθ1 : θ1 = -(∠ (T 0) (L 1) O : Real.Angle) := by
              dsimp [θ1] at hneg1 ⊢
              exact EuclideanGeometry.oangle_eq_neg_angle_of_sign_eq_neg_one hneg1
            have hθ2 : θ2 = -(∠ (T 1) (L 2) O : Real.Angle) := by
              dsimp [θ2] at hneg2 ⊢
              exact EuclideanGeometry.oangle_eq_neg_angle_of_sign_eq_neg_one hneg2
            have hθ3 : θ3 = -(∠ (T 2) (L 3) O : Real.Angle) := by
              dsimp [θ3] at hneg3 ⊢
              exact EuclideanGeometry.oangle_eq_neg_angle_of_sign_eq_neg_one hneg3
            exact putnam_1970_b6_two_zsmul_coe_sum_of_neg_oangle_sum
              htheta_sum
              (hθ0.trans (by rw [hangle0_coe]))
              (hθ1.trans (by rw [hangle1_coe]))
              (hθ2.trans (by rw [hangle2_coe]))
              (hθ3.trans (by rw [hangle3_coe]))
          · exact False.elim (hoangle0_sign_ne_zero (by simpa [θ0] using hzero))
          · have hpos1 : θ1.sign = 1 := by
              simpa [← hsign01] using hpos
            have hpos2 : θ2.sign = 1 := by
              simpa [← hsign12] using hpos1
            have hpos3 : θ3.sign = 1 := by
              simpa [← hsign23] using hpos2
            have hθ0 : θ0 = (∠ (T 3) (L 0) O : Real.Angle) := by
              dsimp [θ0] at hpos ⊢
              exact EuclideanGeometry.oangle_eq_angle_of_sign_eq_one hpos
            have hθ1 : θ1 = (∠ (T 0) (L 1) O : Real.Angle) := by
              dsimp [θ1] at hpos1 ⊢
              exact EuclideanGeometry.oangle_eq_angle_of_sign_eq_one hpos1
            have hθ2 : θ2 = (∠ (T 1) (L 2) O : Real.Angle) := by
              dsimp [θ2] at hpos2 ⊢
              exact EuclideanGeometry.oangle_eq_angle_of_sign_eq_one hpos2
            have hθ3 : θ3 = (∠ (T 2) (L 3) O : Real.Angle) := by
              dsimp [θ3] at hpos3 ⊢
              exact EuclideanGeometry.oangle_eq_angle_of_sign_eq_one hpos3
            exact putnam_1970_b6_two_zsmul_coe_sum_of_pos_oangle_sum
              htheta_sum
              (hθ0.trans hangle0_coe)
              (hθ1.trans hangle1_coe)
              (hθ2.trans hangle2_coe)
              (hθ3.trans hangle3_coe)
        have hsum_real := hsum_eq_pi_of_angle hangle_sum
        simpa [a0, a1, a2, a3, add_assoc] using hsum_real
      have hsigma :
          dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 2) (T 2) +
              dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 3) (T 3) +
              dist (L 0) (T 0) * dist (L 2) (T 2) * dist (L 3) (T 3) +
              dist (L 1) (T 1) * dist (L 2) (T 2) * dist (L 3) (T 3) =
            r ^ 2 *
              (dist (L 0) (T 0) + dist (L 1) (T 1) +
                dist (L 2) (T 2) + dist (L 3) (T 3)) := by
        exact putnam_1970_b6_sigma_of_arctan_sum_eq_pi
          hrpos.ne'
          (dist_pos.mpr hT0_ne_L0.symm).ne'
          (dist_pos.mpr hT1_ne_L1.symm).ne'
          (dist_pos.mpr hT2_ne_L2.symm).ne'
          (dist_pos.mpr hT3_ne_L3.symm).ne'
          harctan_sum
      exact
        putnam_1970_b6_tangent_product_eq_r_sq_of_area_sq_and_sigma
          (dist (L 0) (T 0)) (dist (L 1) (T 1))
          (dist (L 2) (T 2)) (dist (L 3) (T 3)) r
          htangent_sum_pos harea_sq hsigma
    exact ⟨harea_inradius, hprod02⟩
  rcases hremaining_bridge with
    ⟨harea_inradius, hprod02⟩
  have hT_segment :
      ∀ i : ZMod 4, T i ∈ segment ℝ (L i) (L (i + 1)) :=
    hT_segment_proved
  have hsign :
      (∡ (T 3) (L 0) O).sign = (∡ (T 1) (L 2) O).sign := by
    let ω : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      Module.Oriented.positiveOrientation.areaForm
    have hT3_replace : ∡ (T 3) (L 0) O = ∡ (L 3) (L 0) O := by
      have hw : Wbtw ℝ (L 3) (T 3) (L 0) :=
        (mem_segment_iff_wbtw).1 (hT_segment (3 : ZMod 4))
      exact hw.symm.oangle_eq_left hT3_ne_L0
    have hT1_replace : ∡ (T 1) (L 2) O = ∡ (L 1) (L 2) O := by
      have hw : Wbtw ℝ (L 1) (T 1) (L 2) :=
        (mem_segment_iff_wbtw).1 (hT_segment (1 : ZMod 4))
      exact hw.symm.oangle_eq_left hT1_ne_L2
    have hO_side3 :
        0 <
          ω (L 0 -ᵥ L 3) (L 1 -ᵥ L 3) *
            ω (L 0 -ᵥ L 3) (O -ᵥ L 3) := by
      exact putnam_1970_b6_areaForm_product_pos_of_mem_convexHull_quad_notMem_line_area_sameSign
        (A := L 3) (B := L 0) (C := L 1) (D := L 2) (X := O)
        (by simpa using hside_ne (3 : ZMod 4))
        h13.symm
        (by simpa using (hside_ne (2 : ZMod 4)).symm)
        (by simpa using hside_ne (0 : ZMod 4))
        h02
        (by simpa using hside_ne (1 : ZMod 4))
        hO_hull3012
        (hO_not_side_line (3 : ZMod 4))
        (by simpa [ω] using harea_product (3 : ZMod 4))
    have hO_side1 :
        0 <
          ω (L 2 -ᵥ L 1) (L 3 -ᵥ L 1) *
            ω (L 2 -ᵥ L 1) (O -ᵥ L 1) := by
      exact putnam_1970_b6_areaForm_product_pos_of_mem_convexHull_quad_notMem_line_area_sameSign
        (A := L 1) (B := L 2) (C := L 3) (D := L 0) (X := O)
        (by simpa using hside_ne (1 : ZMod 4))
        h13
        (by simpa using (hside_ne (0 : ZMod 4)).symm)
        (by simpa using hside_ne (2 : ZMod 4))
        h02.symm
        (by simpa using hside_ne (3 : ZMod 4))
        hO_hull1230
        (hO_not_side_line (1 : ZMod 4))
        (by simpa [ω] using harea_product (1 : ZMod 4))
    have hcycle012 :
        ω (L 1 -ᵥ L 0) (L 2 -ᵥ L 0) =
          ω (L 2 -ᵥ L 1) (L 0 -ᵥ L 1) := by
      simpa [ω] using
        (putnam_1970_b6_areaForm_cycle (A := L 0) (B := L 1) (C := L 2))
    have hside01 :
        0 <
          ω (L 1 -ᵥ L 0) (L 2 -ᵥ L 0) *
            ω (L 1 -ᵥ L 0) (L 3 -ᵥ L 0) := by
      simpa [ω] using harea_product (0 : ZMod 4)
    have hside12 :
        0 <
          ω (L 2 -ᵥ L 1) (L 3 -ᵥ L 1) *
            ω (L 2 -ᵥ L 1) (L 0 -ᵥ L 1) := by
      simpa [ω] using harea_product (1 : ZMod 4)
    have href :
        0 <
          ω (L 3 -ᵥ L 0) (L 1 -ᵥ L 0) *
            ω (L 1 -ᵥ L 2) (L 3 -ᵥ L 2) := by
      have hsame_ref :
          0 <
            ω (L 1 -ᵥ L 0) (L 3 -ᵥ L 0) *
              ω (L 2 -ᵥ L 1) (L 3 -ᵥ L 1) := by
        have hprod := mul_pos hside01 hside12
        have hnonneg :
            0 ≤ (ω (L 1 -ᵥ L 0) (L 2 -ᵥ L 0) *
              ω (L 2 -ᵥ L 1) (L 0 -ᵥ L 1)) := by
          rw [← hcycle012]
          simpa [sq] using sq_nonneg (ω (L 1 -ᵥ L 0) (L 2 -ᵥ L 0))
        have hpositive :
            0 <
              (ω (L 1 -ᵥ L 0) (L 2 -ᵥ L 0) *
                ω (L 2 -ᵥ L 1) (L 0 -ᵥ L 1)) *
                (ω (L 1 -ᵥ L 0) (L 3 -ᵥ L 0) *
                  ω (L 2 -ᵥ L 1) (L 3 -ᵥ L 1)) := by
          convert hprod using 1
          ring
        exact pos_of_mul_pos_right hpositive hnonneg
      have hR0 :
          ω (L 3 -ᵥ L 0) (L 1 -ᵥ L 0) =
            -ω (L 1 -ᵥ L 0) (L 3 -ᵥ L 0) := by
        rw [Orientation.areaForm_swap]
      have hR1 :
          ω (L 1 -ᵥ L 2) (L 3 -ᵥ L 2) =
            -ω (L 2 -ᵥ L 1) (L 3 -ᵥ L 1) := by
        simpa [ω] using
          (putnam_1970_b6_areaForm_reverse_side (A := L 1) (B := L 2) (C := L 3))
      rw [hR0, hR1]
      nlinarith [hsame_ref]
    have htarget0 :
        0 <
            ω (L 3 -ᵥ L 0) (O -ᵥ L 0) *
            ω (L 3 -ᵥ L 0) (L 1 -ᵥ L 0) := by
      have h := hO_side3
      rw [putnam_1970_b6_areaForm_reverse_side_product
        (A := L 3) (B := L 0) (C := L 1) (X := O)] at h
      simpa only [mul_comm] using h
    have htarget1 :
        0 <
            ω (L 1 -ᵥ L 2) (O -ᵥ L 2) *
            ω (L 1 -ᵥ L 2) (L 3 -ᵥ L 2) := by
      have h := hO_side1
      rw [putnam_1970_b6_areaForm_reverse_side_product
        (A := L 1) (B := L 2) (C := L 3) (X := O)] at h
      simpa only [mul_comm] using h
    have htarget :
        0 <
          ω (L 3 -ᵥ L 0) (O -ᵥ L 0) *
            ω (L 1 -ᵥ L 2) (O -ᵥ L 2) := by
      have hprod := mul_pos htarget0 htarget1
      have href_nonneg :
          0 ≤
            ω (L 3 -ᵥ L 0) (L 1 -ᵥ L 0) *
              ω (L 1 -ᵥ L 2) (L 3 -ᵥ L 2) :=
        href.le
      have hpositive :
          0 <
            (ω (L 3 -ᵥ L 0) (L 1 -ᵥ L 0) *
              ω (L 1 -ᵥ L 2) (L 3 -ᵥ L 2)) *
            (ω (L 3 -ᵥ L 0) (O -ᵥ L 0) *
              ω (L 1 -ᵥ L 2) (O -ᵥ L 2)) := by
        convert hprod using 1
        ring
      exact pos_of_mul_pos_right hpositive href_nonneg
    rw [hT3_replace, hT1_replace]
    change
      (Module.Oriented.positiveOrientation.oangle (L 3 -ᵥ L 0) (O -ᵥ L 0)).sign =
        (Module.Oriented.positiveOrientation.oangle (L 1 -ᵥ L 2) (O -ᵥ L 2)).sign
    exact putnam_1970_b6_oangle_sign_eq_of_areaForm_product_pos (by
      simpa [ω] using htarget)
  have harea_sq :=
    harea_sq_of_segment_and_inradius hT_segment harea_inradius
  have hprod13 :
      dist (L 1) (T 1) * dist (L 3) (T 3) = r ^ 2 := by
    exact putnam_1970_b6_opposite_product_eq_of_area_sq_and_product
      (dist (L 0) (T 0)) (dist (L 1) (T 1))
      (dist (L 2) (T 2)) (dist (L 3) (T 3)) r
      (dist_pos.mpr hT0_ne_L0.symm)
      (dist_pos.mpr hT1_ne_L1.symm)
      (dist_pos.mpr hT2_ne_L2.symm)
      (dist_pos.mpr hT3_ne_L3.symm)
      harea_sq hprod02
  have hsigma :
      dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 2) (T 2) +
          dist (L 0) (T 0) * dist (L 1) (T 1) * dist (L 3) (T 3) +
          dist (L 0) (T 0) * dist (L 2) (T 2) * dist (L 3) (T 3) +
          dist (L 1) (T 1) * dist (L 2) (T 2) * dist (L 3) (T 3) =
        r ^ 2 *
          (dist (L 0) (T 0) + dist (L 1) (T 1) +
            dist (L 2) (T 2) + dist (L 3) (T 3)) :=
    hsigma_of_opposite_tangent_products hprod02 hprod13
  exact hcospherical_of_half_zsmul
    (horiented_half_angle_of_metric_bridge hsign harea_sq hsigma)
