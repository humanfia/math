import Mathlib

open MvPolynomial Set Nat
open scoped RealInnerProductSpace

set_option maxHeartbeats 1000000

private lemma inner_eq_of_unit_dist_eq
    {u v w : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : dist u v = dist u w) :
    ⟪u, v⟫ = ⟪u, w⟫ := by
  have hsq : dist u v ^ 2 = dist u w ^ 2 := by rw [h]
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, hu, hv, hw] at hsq
  nlinarith

private lemma putnam_hABC_sum_eq_zero
    (A B C : EuclideanSpace ℝ (Fin 2))
    (hABC : dist 0 A = 1 ∧ dist 0 B = 1 ∧ dist 0 C = 1 ∧
      dist A B = dist A C ∧ dist A B = dist B C ∧ dist A B ≠ 0) :
    A + B + C = 0 := by
  classical
  have hA0 : dist 0 A = 1 := hABC.1
  have hB0 : dist 0 B = 1 := hABC.2.1
  have hC0 : dist 0 C = 1 := hABC.2.2.1
  have hABAC : dist A B = dist A C := hABC.2.2.2.1
  have hABBC : dist A B = dist B C := hABC.2.2.2.2.1
  have hABne : dist A B ≠ 0 := hABC.2.2.2.2.2
  have hAn : ‖A‖ = 1 := by simpa [dist_eq_norm] using hA0
  have hBn : ‖B‖ = 1 := by simpa [dist_eq_norm] using hB0
  have hCn : ‖C‖ = 1 := by simpa [dist_eq_norm] using hC0
  let k : ℝ := ⟪A, B⟫
  have hAC : ⟪A, C⟫ = k := by
    simpa [k] using (inner_eq_of_unit_dist_eq hAn hBn hCn hABAC).symm
  have hBC : ⟪B, C⟫ = k := by
    have hBA_BC : dist B A = dist B C := by
      rwa [dist_comm B A]
    have h := inner_eq_of_unit_dist_eq hBn hAn hCn hBA_BC
    rw [real_inner_comm] at h
    simpa [k] using h.symm
  have hk_ne_one : k ≠ 1 := by
    intro hk
    have hk' : ⟪A, B⟫ = 1 := by simpa [k] using hk
    have hsq : ‖A - B‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hAn, hBn, hk']
      norm_num
    have hn : ‖A - B‖ = 0 := by
      nlinarith [sq_nonneg ‖A - B‖]
    have hAB : A = B := sub_eq_zero.mp (norm_eq_zero.mp hn)
    apply hABne
    simp [hAB]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![A, B, C]
  have hnot : ¬ LinearIndependent ℝ v := by
    intro hli
    have hcard : Fintype.card (Fin 3) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) :=
      hli.fintype_card_le_finrank
    norm_num at hcard
  obtain ⟨g, hg, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have heq0 : g 0 + k * g 1 + k * g 2 = 0 := by
    have h := congrArg (fun x => ⟪x, A⟫) hg
    rw [Fin.sum_univ_three] at h
    simp [v, k, hAC, real_inner_comm, hAn, inner_add_left, inner_smul_left] at h
    nlinarith
  have heq1 : k * g 0 + g 1 + k * g 2 = 0 := by
    have h := congrArg (fun x => ⟪x, B⟫) hg
    rw [Fin.sum_univ_three] at h
    simp [v, k, hBC, real_inner_comm, hBn, inner_add_left, inner_smul_left] at h
    nlinarith
  have heq2 : k * g 0 + k * g 1 + g 2 = 0 := by
    have h := congrArg (fun x => ⟪x, C⟫) hg
    rw [Fin.sum_univ_three] at h
    simp [v, k, hAC, hBC, hCn, inner_add_left, inner_smul_left] at h
    nlinarith
  have hk1 : 1 - k ≠ 0 := by
    intro h
    apply hk_ne_one
    linarith
  have hg01 : g 0 = g 1 := by
    have hmul : (1 - k) * (g 0 - g 1) = 0 := by nlinarith [heq0, heq1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk1)
  have hg02 : g 0 = g 2 := by
    have hmul : (1 - k) * (g 0 - g 2) = 0 := by nlinarith [heq0, heq2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk1)
  have hg0_ne : g 0 ≠ 0 := by
    have hi : g i = g 0 := by
      fin_cases i
      · rfl
      · exact hg01.symm
      · exact hg02.symm
    intro h0
    exact hgi (hi.trans h0)
  have hlin : g 0 • (A + B + C) = 0 := by
    calc
      g 0 • (A + B + C) = g 0 • A + g 0 • B + g 0 • C := by module
      _ = g 0 • A + g 1 • B + g 2 • C := by
        rw [← hg01, ← hg02]
      _ = ∑ i : Fin 3, g i • v i := by
        rw [Fin.sum_univ_three]
        simp [v]
      _ = 0 := hg
  exact smul_eq_zero.mp hlin |>.resolve_left hg0_ne

private lemma norm_sq_combo_eq
    {A B : EuclideanSpace ℝ (Fin 2)}
    (hAn : ‖A‖ = 1) (hBn : ‖B‖ = 1) (hAB : ⟪A, B⟫ = (-1 / 2 : ℝ))
    (u v : ℝ) :
    ‖u • A + v • B‖ ^ 2 = u ^ 2 + v ^ 2 - u * v := by
  have hAA : ⟪A, A⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hAn]
    norm_num
  have hBB : ⟪B, B⟫ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hBn]
    norm_num
  have hBA : ⟪B, A⟫ = (-1 / 2 : ℝ) := by
    rw [real_inner_comm]
    exact hAB
  rw [← real_inner_self_eq_norm_sq (u • A + v • B)]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hAA, hBB,
    hAB, hBA]
  simp
  ring_nf

private lemma norm_eq_of_sq_eq {E : Type*} [SeminormedAddCommGroup E] {u v : E}
    (h : ‖u‖ ^ 2 = ‖v‖ ^ 2) : ‖u‖ = ‖v‖ := by
  have hs := sq_eq_sq_iff_eq_or_eq_neg.mp h
  rcases hs with hs | hs
  · exact hs
  · nlinarith [norm_nonneg u, norm_nonneg v]

private lemma putnam_hABC_inner_AB
    (A B C : EuclideanSpace ℝ (Fin 2))
    (hABC : dist 0 A = 1 ∧ dist 0 B = 1 ∧ dist 0 C = 1 ∧
      dist A B = dist A C ∧ dist A B = dist B C ∧ dist A B ≠ 0) :
    ⟪A, B⟫ = (-1 / 2 : ℝ) := by
  have hsum : A + B + C = 0 := putnam_hABC_sum_eq_zero A B C hABC
  have hA0 : dist 0 A = 1 := hABC.1
  have hB0 : dist 0 B = 1 := hABC.2.1
  have hC0 : dist 0 C = 1 := hABC.2.2.1
  have hAn : ‖A‖ = 1 := by simpa [dist_eq_norm] using hA0
  have hBn : ‖B‖ = 1 := by simpa [dist_eq_norm] using hB0
  have hCn : ‖C‖ = 1 := by simpa [dist_eq_norm] using hC0
  have hCeq : C = -(A + B) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa [add_assoc, add_comm, add_left_comm] using hsum
  have hsq : ‖A + B‖ ^ 2 = 1 := by
    calc
      ‖A + B‖ ^ 2 = ‖C‖ ^ 2 := by
        rw [hCeq]
        rw [norm_neg]
      _ = 1 := by rw [hCn]; norm_num
  rw [norm_add_sq_real, hAn, hBn] at hsq
  nlinarith

private lemma putnam_hABC_linearIndependent_AB
    (A B C : EuclideanSpace ℝ (Fin 2))
    (hABC : dist 0 A = 1 ∧ dist 0 B = 1 ∧ dist 0 C = 1 ∧
      dist A B = dist A C ∧ dist A B = dist B C ∧ dist A B ≠ 0) :
    LinearIndependent ℝ ![A, B] := by
  have hA0 : dist 0 A = 1 := hABC.1
  have hB0 : dist 0 B = 1 := hABC.2.1
  have hAn : ‖A‖ = 1 := by simpa [dist_eq_norm] using hA0
  have hBn : ‖B‖ = 1 := by simpa [dist_eq_norm] using hB0
  have hABinner : ⟪A, B⟫ = (-1 / 2 : ℝ) := putnam_hABC_inner_AB A B C hABC
  rw [linearIndependent_fin2]
  constructor
  · intro hBzero
    change B = 0 at hBzero
    have : ‖B‖ = 0 := by simp [hBzero]
    linarith
  · intro a ha
    change a • B = A at ha
    have hinner := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => ⟪x, B⟫) ha
    change ⟪a • B, B⟫ = ⟪A, B⟫ at hinner
    have haeq : a = (-1 / 2 : ℝ) := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq, hBn, hABinner] at hinner
      norm_num at hinner
      linarith
    have hnorm := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖) ha
    change ‖a • B‖ = ‖A‖ at hnorm
    rw [norm_smul, hBn, hAn] at hnorm
    rw [haeq] at hnorm
    norm_num [Real.norm_eq_abs] at hnorm

/--
Let $A,B$, and $C$ be equidistant points on the circumference of a circle of unit radius centered at $O$, and let $P$ be any point in the circle's interior. Let $a, b, c$ be the distance from $P$ to $A, B, C$, respectively. Show that there is a triangle with side lengths $a, b, c$, and that the area of this triangle depends only on the distance from $P$ to $O$.
-/
theorem putnam_2003_b5
(A B C : EuclideanSpace ℝ (Fin 2))
(hABC : dist 0 A = 1 ∧ dist 0 B = 1 ∧ dist 0 C = 1 ∧ dist A B = dist A C ∧ dist A B = dist B C ∧ dist A B ≠ 0)
: (∃ f : ℝ → ℝ, ∀ P : EuclideanSpace ℝ (Fin 2), dist 0 P < 1 → ∃ X Y Z : EuclideanSpace ℝ (Fin 2),
      dist X Y = dist P A ∧ dist Y Z = dist P B ∧ dist X Z = dist P C ∧
      (MeasureTheory.volume (convexHull ℝ {X, Y, Z})).toReal = f (dist 0 P)) :=
by
  have hA0 : dist 0 A = 1 := hABC.1
  have hB0 : dist 0 B = 1 := hABC.2.1
  have hAn : ‖A‖ = 1 := by simpa [dist_eq_norm] using hA0
  have hBn : ‖B‖ = 1 := by simpa [dist_eq_norm] using hB0
  have hsum : A + B + C = 0 := putnam_hABC_sum_eq_zero A B C hABC
  have hCeq : C = -(A + B) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa [add_assoc, add_comm, add_left_comm] using hsum
  have hABinner : ⟪A, B⟫ = (-1 / 2 : ℝ) := putnam_hABC_inner_AB A B C hABC
  have hLI : LinearIndependent ℝ ![A, B] := putnam_hABC_linearIndependent_AB A B C hABC
  let e : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    @basisOfLinearIndependentOfCardEqFinrank ℝ _ _ _ _ _ _ _ ![A, B] hLI (by norm_num)
  have he : (e : Fin 2 → EuclideanSpace ℝ (Fin 2)) = ![A, B] := by
    exact coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have he0 : e 0 = A := by
    simpa using congrFun he 0
  have he1 : e 1 = B := by
    simpa using congrFun he 1
  let baseVol : ℝ :=
    (MeasureTheory.volume
      (convexHull ℝ ({0, A, B} : Set (EuclideanSpace ℝ (Fin 2))))).toReal
  refine ⟨fun r : ℝ => (1 - r ^ 2) * baseVol, ?_⟩
  intro P hPdist
  let x : ℝ := e.repr P 0
  let y : ℝ := e.repr P 1
  have hPcoords : P = x • A + y • B := by
    have h := e.sum_repr P
    rw [Fin.sum_univ_two] at h
    simpa [x, y, he0, he1] using h.symm
  let X : EuclideanSpace ℝ (Fin 2) := 0
  let Y : EuclideanSpace ℝ (Fin 2) := P - A
  let Z : EuclideanSpace ℝ (Fin 2) := (x - y) • A + (x + 1) • B
  have hXY : dist X Y = dist P A := by
    change dist (0 : EuclideanSpace ℝ (Fin 2)) (P - A) = dist P A
    rw [dist_eq_norm, dist_eq_norm]
    have h : (0 : EuclideanSpace ℝ (Fin 2)) - (P - A) = -(P - A) := by module
    rw [h, norm_neg]
  have hYZ : dist Y Z = dist P B := by
    have hYZsq : ‖Y - Z‖ ^ 2 = ‖P - B‖ ^ 2 := by
      have hleft : Y - Z = (y - 1) • A + (y - x - 1) • B := by
        simp [Y, Z, hPcoords]
        module
      have hright : P - B = x • A + (y - 1) • B := by
        rw [hPcoords]
        module
      rw [hleft, hright,
        norm_sq_combo_eq hAn hBn hABinner (y - 1) (y - x - 1),
        norm_sq_combo_eq hAn hBn hABinner x (y - 1)]
      ring
    simpa [dist_eq_norm] using norm_eq_of_sq_eq hYZsq
  have hXZ : dist X Z = dist P C := by
    have hXZsq : ‖Z‖ ^ 2 = ‖P - C‖ ^ 2 := by
      have hright : P - C = (x + 1) • A + (y + 1) • B := by
        rw [hPcoords, hCeq]
        module
      rw [hright]
      change ‖(x - y) • A + (x + 1) • B‖ ^ 2 =
        ‖(x + 1) • A + (y + 1) • B‖ ^ 2
      rw [
        norm_sq_combo_eq hAn hBn hABinner (x - y) (x + 1),
        norm_sq_combo_eq hAn hBn hABinner (x + 1) (y + 1)]
      ring
    simpa [X, dist_eq_norm, norm_neg] using norm_eq_of_sq_eq hXZsq
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := e.constr ℝ ![Y, Z]
  have hL0 : L 0 = X := by simp [L, X]
  have hLA : L A = Y := by
    rw [← he0]
    simp [L]
  have hLB : L B = Z := by
    rw [← he1]
    simp [L]
  have hYcoords : Y = (x - 1) • A + y • B := by
    simp [Y, hPcoords]
    module
  have hZcoords : Z = (x - y) • A + (x + 1) • B := rfl
  have hverts :
      L '' ({0, A, B} : Set (EuclideanSpace ℝ (Fin 2))) =
        ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
      rcases hu with rfl | rfl | rfl <;> simp [hL0, hLA, hLB]
    · intro hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by simp, hL0⟩
      · exact ⟨A, by simp, hLA⟩
      · exact ⟨B, by simp, hLB⟩
  have hHullImage :
      convexHull ℝ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))) =
        L '' convexHull ℝ ({0, A, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hverts, ← L.image_convexHull]
  have hm00 : LinearMap.toMatrix e e L 0 0 = x - 1 := by
    rw [LinearMap.toMatrix_apply, he0, hLA, hYcoords, ← he0, ← he1]
    rw [map_add, map_smul, map_smul]
    change (x - 1) * e.repr (e 0) 0 + y * e.repr (e 1) 0 = x - 1
    norm_num
  have hm10 : LinearMap.toMatrix e e L 1 0 = y := by
    rw [LinearMap.toMatrix_apply, he0, hLA, hYcoords, ← he0, ← he1]
    rw [map_add, map_smul, map_smul]
    change (x - 1) * e.repr (e 0) 1 + y * e.repr (e 1) 1 = y
    norm_num
  have hm01 : LinearMap.toMatrix e e L 0 1 = x - y := by
    rw [LinearMap.toMatrix_apply, he1, hLB, hZcoords, ← he0, ← he1]
    rw [map_add, map_smul, map_smul]
    change (x - y) * e.repr (e 0) 0 + (x + 1) * e.repr (e 1) 0 = x - y
    norm_num
  have hm11 : LinearMap.toMatrix e e L 1 1 = x + 1 := by
    rw [LinearMap.toMatrix_apply, he1, hLB, hZcoords, ← he0, ← he1]
    rw [map_add, map_smul, map_smul]
    change (x - y) * e.repr (e 0) 1 + (x + 1) * e.repr (e 1) 1 = x + 1
    norm_num
  have hPnormsq : dist 0 P ^ 2 = x ^ 2 + y ^ 2 - x * y := by
    have h := norm_sq_combo_eq hAn hBn hABinner x y
    rw [← hPcoords] at h
    simpa [dist_eq_norm, norm_neg] using h
  have hdet : LinearMap.det L = dist 0 P ^ 2 - 1 := by
    rw [← LinearMap.det_toMatrix e L, Matrix.det_fin_two]
    rw [hm00, hm01, hm10, hm11, hPnormsq]
    ring
  have hdet_abs : |LinearMap.det L| = 1 - dist 0 P ^ 2 := by
    rw [hdet]
    have hrnonneg : 0 ≤ dist 0 P := dist_nonneg
    have hle : dist 0 P ^ 2 - 1 ≤ 0 := by
      nlinarith
    rw [abs_of_nonpos hle]
    ring
  have hvol :
      MeasureTheory.volume
          (convexHull ℝ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2)))) =
        ENNReal.ofReal |LinearMap.det L| *
          MeasureTheory.volume
            (convexHull ℝ ({0, A, B} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [hHullImage]
    exact MeasureTheory.Measure.addHaar_image_linearMap MeasureTheory.volume L _
  have hvol_toReal :
      (MeasureTheory.volume
          (convexHull ℝ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
        (1 - dist 0 P ^ 2) * baseVol := by
    calc
      (MeasureTheory.volume
          (convexHull ℝ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
          (ENNReal.ofReal |LinearMap.det L| *
            MeasureTheory.volume
              (convexHull ℝ ({0, A, B} : Set (EuclideanSpace ℝ (Fin 2))))).toReal := by
        rw [hvol]
      _ = |LinearMap.det L| *
          (MeasureTheory.volume
            (convexHull ℝ ({0, A, B} : Set (EuclideanSpace ℝ (Fin 2))))).toReal := by
        rw [ENNReal.toReal_ofReal_mul (h := abs_nonneg (LinearMap.det L))]
      _ = (1 - dist 0 P ^ 2) * baseVol := by
        rw [hdet_abs]
  refine ⟨X, Y, Z, hXY, hYZ, hXZ, ?_⟩
  simpa [baseVol] using hvol_toReal
