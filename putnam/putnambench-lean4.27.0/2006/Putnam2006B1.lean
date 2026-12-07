import Mathlib

open MeasureTheory Set
open scoped ENNReal Matrix

private noncomputable abbrev putnam_2006_b1_apex : ℝ × ℝ := (-1, -1)

private noncomputable abbrev putnam_2006_b1_vertex₁ : ℝ × ℝ :=
  ((1 + Real.sqrt 3) / 2, (1 - Real.sqrt 3) / 2)

private noncomputable abbrev putnam_2006_b1_vertex₂ : ℝ × ℝ :=
  ((1 - Real.sqrt 3) / 2, (1 + Real.sqrt 3) / 2)

private noncomputable abbrev putnam_2006_b1_triangle : Set (ℝ × ℝ) :=
  {putnam_2006_b1_apex, putnam_2006_b1_vertex₁, putnam_2006_b1_vertex₂}

private def putnam_2006_b1_dsq (P Q : ℝ × ℝ) : ℝ :=
  (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

private lemma putnam_2006_b1_dsq_comm (P Q : ℝ × ℝ) :
    putnam_2006_b1_dsq P Q = putnam_2006_b1_dsq Q P := by
  dsimp [putnam_2006_b1_dsq]
  ring

private lemma putnam_2006_b1_dsq_nonneg (P Q : ℝ × ℝ) :
    0 ≤ putnam_2006_b1_dsq P Q := by
  dsimp [putnam_2006_b1_dsq]
  nlinarith [sq_nonneg (P.1 - Q.1), sq_nonneg (P.2 - Q.2)]

private lemma putnam_2006_b1_dsq_eq_of_common_distance
    {S : Set (ℝ × ℝ)} {P Q R W : ℝ × ℝ}
    (hd : ∃ d : ℝ, ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y →
      Real.sqrt (putnam_2006_b1_dsq X Y) = d)
    (hP : P ∈ S) (hQ : Q ∈ S) (hR : R ∈ S) (hW : W ∈ S)
    (hPQ : P ≠ Q) (hRW : R ≠ W) :
    putnam_2006_b1_dsq P Q = putnam_2006_b1_dsq R W := by
  rcases hd with ⟨d, hd⟩
  have hsqrt :
      Real.sqrt (putnam_2006_b1_dsq P Q) =
        Real.sqrt (putnam_2006_b1_dsq R W) :=
    (hd P hP Q hQ hPQ).trans (hd R hR W hW hRW).symm
  exact (Real.sqrt_inj (putnam_2006_b1_dsq_nonneg P Q)
    (putnam_2006_b1_dsq_nonneg R W)).mp hsqrt

private lemma putnam_2006_b1_curve_factor (x y : ℝ) :
    x ^ 3 + 3 * x * y + y ^ 3 = 1 ↔
      x + y = 1 ∨ (x = -1 ∧ y = -1) := by
  let q : ℝ := x ^ 2 + y ^ 2 - x * y + x + y + 1
  have hfac : x ^ 3 + 3 * x * y + y ^ 3 - 1 = (x + y - 1) * q := by
    dsimp [q]
    ring
  have hqsum : 2 * q = (x - y) ^ 2 + (x + 1) ^ 2 + (y + 1) ^ 2 := by
    dsimp [q]
    ring
  constructor
  · intro h
    have hprod : (x + y - 1) * q = 0 := by
      rw [← hfac]
      linarith
    rcases mul_eq_zero.mp hprod with hline | hq
    · left
      linarith
    · right
      have hsum : (x - y) ^ 2 + (x + 1) ^ 2 + (y + 1) ^ 2 = 0 := by
        nlinarith
      have hx_sq : (x + 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x - y), sq_nonneg (x + 1), sq_nonneg (y + 1)]
      have hy_sq : (y + 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x - y), sq_nonneg (x + 1), sq_nonneg (y + 1)]
      have hx : x + 1 = 0 := eq_zero_of_pow_eq_zero hx_sq
      have hy : y + 1 = 0 := eq_zero_of_pow_eq_zero hy_sq
      constructor <;> linarith
  · rintro (hline | ⟨hx, hy⟩)
    · have hprod : (x + y - 1) * q = 0 := by
        have : x + y - 1 = 0 := by linarith
        rw [this, zero_mul]
      have : x ^ 3 + 3 * x * y + y ^ 3 - 1 = 0 := by
        rw [hfac, hprod]
      linarith
    · subst x
      subst y
      norm_num

private lemma putnam_2006_b1_point_curve_iff (P : ℝ × ℝ) :
    P.1 ^ 3 + 3 * P.1 * P.2 + P.2 ^ 3 = 1 ↔
      P.1 + P.2 = 1 ∨ P = putnam_2006_b1_apex := by
  rw [putnam_2006_b1_curve_factor]
  constructor
  · rintro (hline | ⟨hx, hy⟩)
    · exact Or.inl hline
    · right
      ext
      · simpa [putnam_2006_b1_apex] using hx
      · simpa [putnam_2006_b1_apex] using hy
  · rintro (hline | hP)
    · exact Or.inl hline
    · right
      subst P
      simp

private lemma putnam_2006_b1_apex_ne_vertex₁ :
    putnam_2006_b1_apex ≠ putnam_2006_b1_vertex₁ := by
  intro h
  have hx : (-1 : ℝ) = (1 + Real.sqrt 3) / 2 := congrArg Prod.fst h
  have hspos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  nlinarith

private lemma putnam_2006_b1_apex_ne_vertex₂ :
    putnam_2006_b1_apex ≠ putnam_2006_b1_vertex₂ := by
  intro h
  have hx : (-1 : ℝ) = (1 - Real.sqrt 3) / 2 := congrArg Prod.fst h
  have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (Real.sqrt 3)]

private lemma putnam_2006_b1_vertex₁_ne_vertex₂ :
    putnam_2006_b1_vertex₁ ≠ putnam_2006_b1_vertex₂ := by
  intro h
  have hx : (1 + Real.sqrt 3) / 2 = (1 - Real.sqrt 3) / 2 :=
    congrArg Prod.fst h
  have hspos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  nlinarith

private lemma putnam_2006_b1_triangle_encard :
    putnam_2006_b1_triangle.encard = 3 := by
  exact Set.encard_eq_three.mpr
    ⟨putnam_2006_b1_apex, putnam_2006_b1_vertex₁, putnam_2006_b1_vertex₂,
      putnam_2006_b1_apex_ne_vertex₁, putnam_2006_b1_apex_ne_vertex₂,
      putnam_2006_b1_vertex₁_ne_vertex₂, rfl⟩

private lemma putnam_2006_b1_dsq_apex_vertex₁ :
    putnam_2006_b1_dsq putnam_2006_b1_apex putnam_2006_b1_vertex₁ = 6 := by
  dsimp [putnam_2006_b1_dsq, putnam_2006_b1_apex, putnam_2006_b1_vertex₁]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hs]
  norm_num

private lemma putnam_2006_b1_dsq_apex_vertex₂ :
    putnam_2006_b1_dsq putnam_2006_b1_apex putnam_2006_b1_vertex₂ = 6 := by
  dsimp [putnam_2006_b1_dsq, putnam_2006_b1_apex, putnam_2006_b1_vertex₂]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hs]
  norm_num

private lemma putnam_2006_b1_dsq_vertex₁_vertex₂ :
    putnam_2006_b1_dsq putnam_2006_b1_vertex₁ putnam_2006_b1_vertex₂ = 6 := by
  dsimp [putnam_2006_b1_dsq, putnam_2006_b1_vertex₁, putnam_2006_b1_vertex₂]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hs]
  norm_num

private lemma putnam_2006_b1_triangle_dsq_of_ne {P Q : ℝ × ℝ}
    (hP : P ∈ putnam_2006_b1_triangle) (hQ : Q ∈ putnam_2006_b1_triangle)
    (hPQ : P ≠ Q) :
    putnam_2006_b1_dsq P Q = 6 := by
  simp only [putnam_2006_b1_triangle, Set.mem_insert_iff, Set.mem_singleton_iff] at hP hQ
  rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl
  · exact (hPQ rfl).elim
  · exact putnam_2006_b1_dsq_apex_vertex₁
  · exact putnam_2006_b1_dsq_apex_vertex₂
  · rw [putnam_2006_b1_dsq_comm]
    exact putnam_2006_b1_dsq_apex_vertex₁
  · exact (hPQ rfl).elim
  · exact putnam_2006_b1_dsq_vertex₁_vertex₂
  · rw [putnam_2006_b1_dsq_comm]
    exact putnam_2006_b1_dsq_apex_vertex₂
  · rw [putnam_2006_b1_dsq_comm]
    exact putnam_2006_b1_dsq_vertex₁_vertex₂
  · exact (hPQ rfl).elim

private lemma putnam_2006_b1_triangle_subset_curve
    {curve : Set (ℝ × ℝ)}
    (hcurve : curve = {(x, y) | x ^ 3 + 3 * x * y + y ^ 3 = 1}) :
    putnam_2006_b1_triangle ⊆ curve := by
  intro P hP
  rw [hcurve]
  change P.1 ^ 3 + 3 * P.1 * P.2 + P.2 ^ 3 = 1
  simp only [putnam_2006_b1_triangle, Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  rcases hP with rfl | rfl | rfl
  · exact (putnam_2006_b1_point_curve_iff putnam_2006_b1_apex).2 (Or.inr rfl)
  · exact (putnam_2006_b1_point_curve_iff putnam_2006_b1_vertex₁).2 <| Or.inl <| by
      dsimp [putnam_2006_b1_vertex₁]
      ring
  · exact (putnam_2006_b1_point_curve_iff putnam_2006_b1_vertex₂).2 <| Or.inl <| by
      dsimp [putnam_2006_b1_vertex₂]
      ring

private lemma putnam_2006_b1_triangle_equilateral
    (equilateral : Set (ℝ × ℝ) → Prop)
    (hequilateral : ∀ S, equilateral S ↔ S.encard = 3 ∧
      ∃ d : ℝ, ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
      Real.sqrt ((P.1 - Q.1)^2 + (P.2 - Q.2)^2) = d) :
    equilateral putnam_2006_b1_triangle := by
  rw [hequilateral]
  refine ⟨putnam_2006_b1_triangle_encard, ?_⟩
  refine ⟨Real.sqrt 6, ?_⟩
  intro P hP Q hQ hPQ
  change Real.sqrt (putnam_2006_b1_dsq P Q) = Real.sqrt 6
  rw [putnam_2006_b1_triangle_dsq_of_ne hP hQ hPQ]

private lemma putnam_2006_b1_line_three_eq_dsq_false {A B C : ℝ × ℝ}
    (hAB : A ≠ B) (hBC : B ≠ C)
    (hAline : A.1 + A.2 = 1) (hBline : B.1 + B.2 = 1)
    (hCline : C.1 + C.2 = 1)
    (h1 : putnam_2006_b1_dsq A B = putnam_2006_b1_dsq A C)
    (h2 : putnam_2006_b1_dsq A B = putnam_2006_b1_dsq B C) : False := by
  let a := A.1
  let b := B.1
  let c := C.1
  have hAy : A.2 = 1 - a := by dsimp [a]; linarith
  have hBy : B.2 = 1 - b := by dsimp [b]; linarith
  have hCy : C.2 = 1 - c := by dsimp [c]; linarith
  have hABx : a ≠ b := by
    intro hab
    apply hAB
    ext <;> dsimp [a, b] at hab ⊢ <;> linarith
  have hBCx : b ≠ c := by
    intro hbc
    apply hBC
    ext <;> dsimp [b, c] at hbc ⊢ <;> linarith
  have h1raw := h1
  dsimp [putnam_2006_b1_dsq] at h1raw
  rw [hAy, hBy, hCy] at h1raw
  have h1' : (a - b) ^ 2 = (a - c) ^ 2 := by
    dsimp [a, b, c]
    nlinarith
  have h2raw := h2
  dsimp [putnam_2006_b1_dsq] at h2raw
  rw [hAy, hBy, hCy] at h2raw
  have h2' : (a - b) ^ 2 = (b - c) ^ 2 := by
    dsimp [a, b, c]
    nlinarith
  have hsq := sq_eq_sq_iff_eq_or_eq_neg.mp h1'
  rcases hsq with hEq | hNeg
  · have : b = c := by linarith
    exact hBCx this
  · have : a = b := by nlinarith
    exact hABx this

private lemma putnam_2006_b1_one_apex_eq_triangle {U V : ℝ × ℝ}
    (hUV : U ≠ V)
    (hUline : U.1 + U.2 = 1) (hVline : V.1 + V.2 = 1)
    (hEqPV : putnam_2006_b1_dsq putnam_2006_b1_apex U =
      putnam_2006_b1_dsq putnam_2006_b1_apex V)
    (hEqUV : putnam_2006_b1_dsq putnam_2006_b1_apex U =
      putnam_2006_b1_dsq U V) :
    ({putnam_2006_b1_apex, U, V} : Set (ℝ × ℝ)) = putnam_2006_b1_triangle := by
  let u := U.1
  let v := V.1
  have hUy : U.2 = 1 - u := by dsimp [u]; linarith
  have hVy : V.2 = 1 - v := by dsimp [v]; linarith
  have hUVx : u ≠ v := by
    intro huv
    apply hUV
    ext <;> dsimp [u, v] at huv ⊢ <;> linarith
  have hEqPV' : 2 * u ^ 2 - 2 * u + 5 = 2 * v ^ 2 - 2 * v + 5 := by
    dsimp [putnam_2006_b1_dsq, putnam_2006_b1_apex] at hEqPV
    rw [hUy, hVy] at hEqPV
    dsimp [u, v]
    nlinarith
  have hsum : u + v = 1 := by
    have hprod : (u - v) * (u + v - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h | h
    · exfalso
      exact hUVx (by linarith)
    · linarith
  have hEqUV' : 2 * u ^ 2 - 2 * u + 5 = 2 * (u - v) ^ 2 := by
    dsimp [putnam_2006_b1_dsq, putnam_2006_b1_apex] at hEqUV
    rw [hUy, hVy] at hEqUV
    dsimp [u, v]
    nlinarith
  have huv_vals :
      (u = (1 + Real.sqrt 3) / 2 ∧ v = (1 - Real.sqrt 3) / 2) ∨
      (u = (1 - Real.sqrt 3) / 2 ∧ v = (1 + Real.sqrt 3) / 2) := by
    have hu : u = (1 + Real.sqrt 3) / 2 ∨ u = (1 - Real.sqrt 3) / 2 := by
      have hpoly : (2 * u - 1) ^ 2 = 3 := by nlinarith
      have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq : (2 * u - 1) ^ 2 = (Real.sqrt 3) ^ 2 := by rw [hpoly, hsqrt]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · left
        linarith
      · right
        linarith
    rcases hu with hu | hu
    · left
      constructor
      · exact hu
      · linarith
    · right
      constructor
      · exact hu
      · linarith
  rcases huv_vals with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hU : U = putnam_2006_b1_vertex₁ := by
      ext <;> dsimp [putnam_2006_b1_vertex₁, u] at * <;> linarith
    have hV : V = putnam_2006_b1_vertex₂ := by
      ext <;> dsimp [putnam_2006_b1_vertex₂, v] at * <;> linarith
    subst U
    subst V
    rfl
  · have hU : U = putnam_2006_b1_vertex₂ := by
      ext <;> dsimp [putnam_2006_b1_vertex₂, u] at * <;> linarith
    have hV : V = putnam_2006_b1_vertex₁ := by
      ext <;> dsimp [putnam_2006_b1_vertex₁, v] at * <;> linarith
    subst U
    subst V
    ext X
    simp [putnam_2006_b1_triangle]
    tauto

private lemma putnam_2006_b1_triple_eq_triangle {A B C : ℝ × ℝ}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hAcurve : A.1 ^ 3 + 3 * A.1 * A.2 + A.2 ^ 3 = 1)
    (hBcurve : B.1 ^ 3 + 3 * B.1 * B.2 + B.2 ^ 3 = 1)
    (hCcurve : C.1 ^ 3 + 3 * C.1 * C.2 + C.2 ^ 3 = 1)
    (hd : ∃ d : ℝ, ∀ P ∈ ({A, B, C} : Set (ℝ × ℝ)),
      ∀ Q ∈ ({A, B, C} : Set (ℝ × ℝ)), P ≠ Q →
      Real.sqrt (putnam_2006_b1_dsq P Q) = d) :
    ({A, B, C} : Set (ℝ × ℝ)) = putnam_2006_b1_triangle := by
  have hAcases := (putnam_2006_b1_point_curve_iff A).mp hAcurve
  have hBcases := (putnam_2006_b1_point_curve_iff B).mp hBcurve
  have hCcases := (putnam_2006_b1_point_curve_iff C).mp hCcurve
  rcases hAcases with hAline | hAapex
  · rcases hBcases with hBline | hBapex
    · rcases hCcases with hCline | hCapex
      · have h1 : putnam_2006_b1_dsq A B = putnam_2006_b1_dsq A C :=
          putnam_2006_b1_dsq_eq_of_common_distance hd (by simp) (by simp)
            (by simp) (by simp) hAB hAC
        have h2 : putnam_2006_b1_dsq A B = putnam_2006_b1_dsq B C :=
          putnam_2006_b1_dsq_eq_of_common_distance hd (by simp) (by simp)
            (by simp) (by simp) hAB hBC
        exact (putnam_2006_b1_line_three_eq_dsq_false hAB hBC hAline
          hBline hCline h1 h2).elim
      · subst C
        have hEqPV : putnam_2006_b1_dsq putnam_2006_b1_apex A =
            putnam_2006_b1_dsq putnam_2006_b1_apex B :=
          putnam_2006_b1_dsq_eq_of_common_distance hd (by simp) (by simp)
            (by simp) (by simp) hAC.symm hBC.symm
        have hEqUV : putnam_2006_b1_dsq putnam_2006_b1_apex A =
            putnam_2006_b1_dsq A B :=
          putnam_2006_b1_dsq_eq_of_common_distance hd (by simp) (by simp)
            (by simp) (by simp) hAC.symm hAB
        have htri : ({putnam_2006_b1_apex, A, B} : Set (ℝ × ℝ)) =
            putnam_2006_b1_triangle :=
          putnam_2006_b1_one_apex_eq_triangle hAB hAline hBline hEqPV hEqUV
        ext X
        rw [← htri]
        simp [or_comm, or_assoc]
    · subst B
      rcases hCcases with hCline | hCapex
      · have hEqPV : putnam_2006_b1_dsq putnam_2006_b1_apex A =
            putnam_2006_b1_dsq putnam_2006_b1_apex C :=
          putnam_2006_b1_dsq_eq_of_common_distance hd (by simp) (by simp)
            (by simp) (by simp) hAB.symm hBC
        have hEqUV : putnam_2006_b1_dsq putnam_2006_b1_apex A =
            putnam_2006_b1_dsq A C :=
          putnam_2006_b1_dsq_eq_of_common_distance hd (by simp) (by simp)
            (by simp) (by simp) hAB.symm hAC
        have htri : ({putnam_2006_b1_apex, A, C} : Set (ℝ × ℝ)) =
            putnam_2006_b1_triangle :=
          putnam_2006_b1_one_apex_eq_triangle hAC hAline hCline hEqPV hEqUV
        ext X
        rw [← htri]
        simp [or_comm, or_assoc]
      · subst C
        exact (hBC rfl).elim
  · subst A
    rcases hBcases with hBline | hBapex
    · rcases hCcases with hCline | hCapex
      · have hEqPV : putnam_2006_b1_dsq putnam_2006_b1_apex B =
            putnam_2006_b1_dsq putnam_2006_b1_apex C :=
          putnam_2006_b1_dsq_eq_of_common_distance hd (by simp) (by simp)
            (by simp) (by simp) hAB hAC
        have hEqUV : putnam_2006_b1_dsq putnam_2006_b1_apex B =
            putnam_2006_b1_dsq B C :=
          putnam_2006_b1_dsq_eq_of_common_distance hd (by simp) (by simp)
            (by simp) (by simp) hAB hBC
        exact putnam_2006_b1_one_apex_eq_triangle hBC hBline hCline hEqPV hEqUV
      · subst C
        exact (hAC rfl).elim
    · subst B
      exact (hAB rfl).elim

private noncomputable abbrev putnam_2006_b1_stdTriangle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) (1 - p.1)}

private noncomputable abbrev putnam_2006_b1_stdTriangleVertices : Finset (ℝ × ℝ) :=
  {(0, 0), (1, 0), (0, 1)}

private noncomputable abbrev putnam_2006_b1_linearMap :
    (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![(3 + Real.sqrt 3) / 2, (3 - Real.sqrt 3) / 2;
       (3 - Real.sqrt 3) / 2, (3 + Real.sqrt 3) / 2]

private noncomputable abbrev putnam_2006_b1_affineMap :
    (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun p := putnam_2006_b1_apex + putnam_2006_b1_linearMap p
  linear := putnam_2006_b1_linearMap
  map_vadd' p v := by
    ext <;> simp [putnam_2006_b1_linearMap] <;> ring_nf

private lemma putnam_2006_b1_stdTriangle_volume :
    volume putnam_2006_b1_stdTriangle = ENNReal.ofReal (1 / 2 : ℝ) := by
  let openTri : Set (ℝ × ℝ) :=
    regionBetween (fun _ : ℝ => (0 : ℝ)) (fun x : ℝ => 1 - x) (Icc (0 : ℝ) 1)
  have hclosed_meas : MeasurableSet putnam_2006_b1_stdTriangle := by
    simpa [putnam_2006_b1_stdTriangle] using
      (measurableSet_region_between_cc (f := fun _ : ℝ => (0 : ℝ))
        (g := fun x : ℝ => 1 - x) measurable_const
        ((continuous_const.sub continuous_id).measurable) measurableSet_Icc)
  have hopen_meas : MeasurableSet openTri := by
    simpa [openTri] using
      (measurableSet_regionBetween (f := fun _ : ℝ => (0 : ℝ))
        (g := fun x : ℝ => 1 - x) measurable_const
        ((continuous_const.sub continuous_id).measurable) measurableSet_Icc)
  have hsame : volume putnam_2006_b1_stdTriangle = volume openTri := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hclosed_meas,
      Measure.prod_apply hopen_meas]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hx' : 0 ≤ x ∧ x ≤ 1 := hx
      have hclosed_fiber :
          Prod.mk x ⁻¹' putnam_2006_b1_stdTriangle = Icc (0 : ℝ) (1 - x) := by
        ext y
        constructor
        · intro hy
          exact hy.2
        · intro hy
          exact ⟨hx', hy⟩
      have hopen_fiber : Prod.mk x ⁻¹' openTri = Ioo (0 : ℝ) (1 - x) := by
        ext y
        constructor
        · intro hy
          exact hy.2
        · intro hy
          exact ⟨hx, hy⟩
      simp [hclosed_fiber, hopen_fiber, Real.volume_Icc, Real.volume_Ioo]
    · have hclosed_fiber : Prod.mk x ⁻¹' putnam_2006_b1_stdTriangle = ∅ := by
        ext y
        constructor
        · intro hy
          exact (hx hy.1).elim
        · intro hy
          exact False.elim hy
      have hopen_fiber : Prod.mk x ⁻¹' openTri = ∅ := by
        ext y
        constructor
        · intro hy
          exact (hx hy.1).elim
        · intro hy
          exact False.elim hy
      simp [hclosed_fiber, hopen_fiber]
  rw [hsame]
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hf_int : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Icc (0 : ℝ) 1) volume := by
    exact (continuous_const.continuousOn).integrableOn_Icc
  have hg_int : IntegrableOn (fun x : ℝ => 1 - x) (Icc (0 : ℝ) 1) volume := by
    exact ((continuous_const.sub continuous_id).continuousOn).integrableOn_Icc
  rw [volume_regionBetween_eq_integral hf_int hg_int measurableSet_Icc]
  · have hIntegral :
        (∫ x in (Icc (0 : ℝ) 1), (1 - x) ∂volume) = (1 / 2 : ℝ) := by
      rw [← setIntegral_congr_set
        (MeasureTheory.Ioc_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1))]
      rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
      rw [intervalIntegral.integral_sub]
      · have hxint : (∫ x in (0 : ℝ)..1, x) = (1 / 2 : ℝ) := by
          simp
        rw [intervalIntegral.integral_const, hxint]
        norm_num
      · exact intervalIntegrable_const (μ := volume)
      · exact Continuous.intervalIntegrable (μ := volume) continuous_id 0 1
    have hIntegral' :
        (∫ x in (Icc (0 : ℝ) 1),
          (((fun x : ℝ => 1 - x) - (fun _ : ℝ => (0 : ℝ))) x) ∂volume) =
          (1 / 2 : ℝ) := by
      simpa using hIntegral
    rw [hIntegral']
  · intro x hx
    exact sub_nonneg.2 hx.2

private lemma putnam_2006_b1_stdTriangle_convexHull :
    putnam_2006_b1_stdTriangle =
      convexHull ℝ (putnam_2006_b1_stdTriangleVertices : Set (ℝ × ℝ)) := by
  ext p
  constructor
  · intro hp
    rw [Finset.mem_convexHull']
    let w : ℝ × ℝ → ℝ := fun q =>
      if q = ((0 : ℝ), (0 : ℝ)) then 1 - p.1 - p.2
      else if q = ((1 : ℝ), (0 : ℝ)) then p.1
      else if q = ((0 : ℝ), (1 : ℝ)) then p.2
      else 0
    refine ⟨w, ?_⟩
    have hnonneg : ∀ y ∈ putnam_2006_b1_stdTriangleVertices, 0 ≤ w y := by
      intro y hy
      simp only [putnam_2006_b1_stdTriangleVertices, Finset.mem_insert,
        Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · have hsum : p.1 + p.2 ≤ 1 := by nlinarith [hp.2.2]
        dsimp [w]
        simp
        linarith
      · dsimp [w]
        simp
        exact hp.1.1
      · dsimp [w]
        simp
        exact hp.2.1
    have hsumw : (∑ y ∈ putnam_2006_b1_stdTriangleVertices, w y) = 1 := by
      dsimp [putnam_2006_b1_stdTriangleVertices, w]
      simp
    have hcenter : (∑ y ∈ putnam_2006_b1_stdTriangleVertices, w y • y) = p := by
      dsimp [putnam_2006_b1_stdTriangleVertices, w]
      simp
    exact ⟨hnonneg, hsumw, hcenter⟩
  · intro hp
    rw [Finset.mem_convexHull'] at hp
    rcases hp with ⟨w, hnonneg, hsumw, hcenter⟩
    have hsum_exp :
        w ((0 : ℝ), (0 : ℝ)) + w ((1 : ℝ), (0 : ℝ)) +
            w ((0 : ℝ), (1 : ℝ)) = 1 := by
      simpa [putnam_2006_b1_stdTriangleVertices, add_assoc] using hsumw
    have hfst : p.1 = w ((1 : ℝ), (0 : ℝ)) := by
      have h := congrArg Prod.fst hcenter
      simpa [putnam_2006_b1_stdTriangleVertices] using h.symm
    have hsnd : p.2 = w ((0 : ℝ), (1 : ℝ)) := by
      have h := congrArg Prod.snd hcenter
      simpa [putnam_2006_b1_stdTriangleVertices] using h.symm
    have h0_nonneg : 0 ≤ w ((0 : ℝ), (0 : ℝ)) := by
      exact hnonneg _ (by simp [putnam_2006_b1_stdTriangleVertices])
    have h1_nonneg : 0 ≤ w ((1 : ℝ), (0 : ℝ)) := by
      exact hnonneg _ (by simp [putnam_2006_b1_stdTriangleVertices])
    have h2_nonneg : 0 ≤ w ((0 : ℝ), (1 : ℝ)) := by
      exact hnonneg _ (by simp [putnam_2006_b1_stdTriangleVertices])
    dsimp [putnam_2006_b1_stdTriangle]
    constructor
    · constructor
      · linarith
      · nlinarith [h0_nonneg, h2_nonneg, hsum_exp]
    · constructor
      · linarith
      · nlinarith [h0_nonneg, hsum_exp, hfst, hsnd]

private lemma putnam_2006_b1_affineMap_stdTriangleVertices :
    putnam_2006_b1_affineMap ''
        (putnam_2006_b1_stdTriangleVertices : Set (ℝ × ℝ)) =
      putnam_2006_b1_triangle := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp only [putnam_2006_b1_stdTriangleVertices, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · left
      ext <;> simp [putnam_2006_b1_affineMap, putnam_2006_b1_apex,
        putnam_2006_b1_linearMap]
    · right; left
      ext <;> simp [putnam_2006_b1_affineMap, putnam_2006_b1_apex,
        putnam_2006_b1_linearMap] <;> ring_nf
    · right; right
      ext <;> simp [putnam_2006_b1_affineMap, putnam_2006_b1_apex,
        putnam_2006_b1_linearMap] <;> ring_nf
  · intro hp
    simp only [putnam_2006_b1_triangle, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨(0, 0), by simp [putnam_2006_b1_stdTriangleVertices], ?_⟩
      ext <;> simp [putnam_2006_b1_affineMap, putnam_2006_b1_apex,
        putnam_2006_b1_linearMap]
    · refine ⟨(1, 0), by simp [putnam_2006_b1_stdTriangleVertices], ?_⟩
      ext <;> simp [putnam_2006_b1_affineMap, putnam_2006_b1_apex,
        putnam_2006_b1_linearMap] <;> ring_nf
    · refine ⟨(0, 1), by simp [putnam_2006_b1_stdTriangleVertices], ?_⟩
      ext <;> simp [putnam_2006_b1_affineMap, putnam_2006_b1_apex,
        putnam_2006_b1_linearMap] <;> ring_nf

private lemma putnam_2006_b1_linearMap_det :
    LinearMap.det putnam_2006_b1_linearMap = 3 * Real.sqrt 3 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) putnam_2006_b1_linearMap]
  simp [putnam_2006_b1_linearMap, LinearMap.toMatrix_toLin, Matrix.det_fin_two_of]
  ring_nf

private lemma putnam_2006_b1_triangle_convexHull_image :
    convexHull ℝ putnam_2006_b1_triangle =
      putnam_2006_b1_affineMap '' putnam_2006_b1_stdTriangle := by
  calc
    convexHull ℝ putnam_2006_b1_triangle =
        convexHull ℝ
          (putnam_2006_b1_affineMap ''
            (putnam_2006_b1_stdTriangleVertices : Set (ℝ × ℝ))) := by
      rw [putnam_2006_b1_affineMap_stdTriangleVertices]
    _ = putnam_2006_b1_affineMap ''
        convexHull ℝ (putnam_2006_b1_stdTriangleVertices : Set (ℝ × ℝ)) := by
      rw [AffineMap.image_convexHull]
    _ = putnam_2006_b1_affineMap '' putnam_2006_b1_stdTriangle := by
      rw [← putnam_2006_b1_stdTriangle_convexHull]

private lemma putnam_2006_b1_triangle_area :
    (volume (convexHull ℝ putnam_2006_b1_triangle)).toReal =
      3 * Real.sqrt 3 / 2 := by
  have h_translate :
      volume ((fun q : ℝ × ℝ => putnam_2006_b1_apex + q) ''
          (putnam_2006_b1_linearMap '' putnam_2006_b1_stdTriangle)) =
        volume (putnam_2006_b1_linearMap '' putnam_2006_b1_stdTriangle) := by
    rw [Set.image_add_left]
    rw [MeasureTheory.measure_preimage_add volume (-putnam_2006_b1_apex)
      (putnam_2006_b1_linearMap '' putnam_2006_b1_stdTriangle)]
  have haff_image :
      putnam_2006_b1_affineMap '' putnam_2006_b1_stdTriangle =
        (fun q : ℝ × ℝ => putnam_2006_b1_apex + q) ''
          (putnam_2006_b1_linearMap '' putnam_2006_b1_stdTriangle) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨putnam_2006_b1_linearMap x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hdet_nonneg : 0 ≤ 3 * Real.sqrt 3 := by positivity
  have hvolume :
      volume (convexHull ℝ putnam_2006_b1_triangle) =
        ENNReal.ofReal (3 * Real.sqrt 3) * ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [putnam_2006_b1_triangle_convexHull_image, haff_image, h_translate]
    rw [MeasureTheory.Measure.addHaar_image_linearMap volume
      putnam_2006_b1_linearMap putnam_2006_b1_stdTriangle]
    rw [putnam_2006_b1_linearMap_det, abs_of_nonneg hdet_nonneg,
      putnam_2006_b1_stdTriangle_volume]
  rw [hvolume]
  rw [ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal hdet_nonneg,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  ring

noncomputable abbrev putnam_2006_b1_solution : ℝ := 3 * Real.sqrt 3 / 2
/--
Show that the curve $x^3 + 3xy + y^3 = 1$ contains only one set of three distinct points, $A$, $B$, and $C$, which are vertices of an equilateral triangle, and find its area.
-/
theorem putnam_2006_b1
  (curve : Set (ℝ × ℝ))
  (hcurve : curve = {(x, y) | x ^ 3 + 3 * x * y + y ^ 3 = 1})
  (equilateral : Set (ℝ × ℝ) → Prop)
  (hequilateral : ∀ S, equilateral S ↔ S.encard = 3 ∧
    ∃ d : ℝ, ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
    Real.sqrt ((P.1 - Q.1)^2 + (P.2 - Q.2)^2) = d) :
  (∃! S : Set (ℝ × ℝ), S ⊆ curve ∧ equilateral S) ∧
  (∃ S : Set (ℝ × ℝ), S ⊆ curve ∧ equilateral S ∧ (MeasureTheory.volume (convexHull ℝ S)).toReal = putnam_2006_b1_solution) :=
by
  have htri_sub : putnam_2006_b1_triangle ⊆ curve :=
    putnam_2006_b1_triangle_subset_curve hcurve
  have htri_eq : equilateral putnam_2006_b1_triangle :=
    putnam_2006_b1_triangle_equilateral equilateral hequilateral
  constructor
  · refine ⟨putnam_2006_b1_triangle, ⟨htri_sub, htri_eq⟩, ?_⟩
    intro S hS
    rcases hS with ⟨hSsub, hSeq⟩
    rcases (hequilateral S).mp hSeq with ⟨hSencard, hdS⟩
    rcases Set.encard_eq_three.mp hSencard with ⟨A, B, C, hAB, hAC, hBC, hSABC⟩
    have hcurve_of_mem : ∀ P ∈ S, P.1 ^ 3 + 3 * P.1 * P.2 + P.2 ^ 3 = 1 := by
      intro P hP
      have hPcurve := hSsub hP
      rwa [hcurve] at hPcurve
    have hAcurve : A.1 ^ 3 + 3 * A.1 * A.2 + A.2 ^ 3 = 1 := by
      exact hcurve_of_mem A (by rw [hSABC]; simp)
    have hBcurve : B.1 ^ 3 + 3 * B.1 * B.2 + B.2 ^ 3 = 1 := by
      exact hcurve_of_mem B (by rw [hSABC]; simp)
    have hCcurve : C.1 ^ 3 + 3 * C.1 * C.2 + C.2 ^ 3 = 1 := by
      exact hcurve_of_mem C (by rw [hSABC]; simp)
    have hdABC : ∃ d : ℝ, ∀ P ∈ ({A, B, C} : Set (ℝ × ℝ)),
        ∀ Q ∈ ({A, B, C} : Set (ℝ × ℝ)), P ≠ Q →
        Real.sqrt (putnam_2006_b1_dsq P Q) = d := by
      rcases hdS with ⟨d, hdS⟩
      refine ⟨d, ?_⟩
      intro P hP Q hQ hPQ
      change Real.sqrt ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2) = d
      exact hdS P (by rwa [hSABC]) Q (by rwa [hSABC]) hPQ
    calc
      S = ({A, B, C} : Set (ℝ × ℝ)) := hSABC
      _ = putnam_2006_b1_triangle :=
        putnam_2006_b1_triple_eq_triangle hAB hAC hBC hAcurve hBcurve hCcurve hdABC
  · exact ⟨putnam_2006_b1_triangle, htri_sub, htri_eq,
      putnam_2006_b1_triangle_area⟩
