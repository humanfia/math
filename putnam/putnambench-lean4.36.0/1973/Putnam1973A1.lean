import Mathlib

open Nat Set MeasureTheory Topology Filter

set_option maxHeartbeats 1000000

private abbrev Putnam1973A1Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def putnam_1973_a1_triangleMap
    (b : AffineBasis (Fin 3) ℝ Putnam1973A1Plane)
    (P Q R : Putnam1973A1Plane) : Putnam1973A1Plane →ᵃ[ℝ] Putnam1973A1Plane :=
  (Finset.univ.affineCombination ℝ ![P, Q, R]).comp b.coords

private lemma putnam_1973_a1_triangleMap_apply0
    (b : AffineBasis (Fin 3) ℝ Putnam1973A1Plane)
    (P Q R : Putnam1973A1Plane) :
    putnam_1973_a1_triangleMap b P Q R (b 0) = P := by
  have hcoord (i : Fin 3) : b.coord i (b 0) = if i = 0 then 1 else 0 := by
    simpa using b.coord_apply i 0
  simp [putnam_1973_a1_triangleMap, hcoord]

private lemma putnam_1973_a1_triangleMap_apply1
    (b : AffineBasis (Fin 3) ℝ Putnam1973A1Plane)
    (P Q R : Putnam1973A1Plane) :
    putnam_1973_a1_triangleMap b P Q R (b 1) = Q := by
  have hcoord (i : Fin 3) : b.coord i (b 1) = if i = 1 then 1 else 0 := by
    simpa using b.coord_apply i 1
  simp [putnam_1973_a1_triangleMap, hcoord]

private lemma putnam_1973_a1_triangleMap_apply2
    (b : AffineBasis (Fin 3) ℝ Putnam1973A1Plane)
    (P Q R : Putnam1973A1Plane) :
    putnam_1973_a1_triangleMap b P Q R (b 2) = R := by
  have hcoord (i : Fin 3) : b.coord i (b 2) = if i = 2 then 1 else 0 := by
    simpa using b.coord_apply i 2
  simp [putnam_1973_a1_triangleMap, hcoord]

private lemma putnam_1973_a1_affineMap_image_eq_translate_linear_image
    (f : Putnam1973A1Plane →ᵃ[ℝ] Putnam1973A1Plane)
    (s : Set Putnam1973A1Plane) :
    f '' s = (fun y => f 0 + y) '' (f.linear '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨f.linear x, ⟨x, hx, rfl⟩, ?_⟩
    simpa [add_comm] using (f.map_vadd (0 : Putnam1973A1Plane) x).symm
  · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, hx, ?_⟩
    rw [← hy]
    simpa [add_comm] using (f.map_vadd (0 : Putnam1973A1Plane) x)

private lemma putnam_1973_a1_triangle_volume_eq_det_mul
    (b : AffineBasis (Fin 3) ℝ Putnam1973A1Plane)
    (P Q R : Putnam1973A1Plane) :
    volume (convexHull ℝ ({P, Q, R} : Set Putnam1973A1Plane)) =
      ENNReal.ofReal |LinearMap.det (putnam_1973_a1_triangleMap b P Q R).linear| *
        volume (convexHull ℝ ({b 0, b 1, b 2} : Set Putnam1973A1Plane)) := by
  let F : Putnam1973A1Plane →ᵃ[ℝ] Putnam1973A1Plane :=
    putnam_1973_a1_triangleMap b P Q R
  have hF0 : F (b 0) = P := putnam_1973_a1_triangleMap_apply0 b P Q R
  have hF1 : F (b 1) = Q := putnam_1973_a1_triangleMap_apply1 b P Q R
  have hF2 : F (b 2) = R := putnam_1973_a1_triangleMap_apply2 b P Q R
  have hFverts :
      F '' ({b 0, b 1, b 2} : Set Putnam1973A1Plane) =
        ({P, Q, R} : Set Putnam1973A1Plane) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl <;> simp [hF0, hF1, hF2]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨b 0, by simp, hF0⟩
      · exact ⟨b 1, by simp, hF1⟩
      · exact ⟨b 2, by simp, hF2⟩
  have hHullImage :
      (convexHull ℝ ({P, Q, R} : Set Putnam1973A1Plane)) =
        F '' (convexHull ℝ ({b 0, b 1, b 2} : Set Putnam1973A1Plane)) := by
    rw [← hFverts, ← F.image_convexHull]
  have hmeasure_image (s : Set Putnam1973A1Plane) :
      volume (F '' s) = ENNReal.ofReal |LinearMap.det F.linear| * volume s := by
    rw [putnam_1973_a1_affineMap_image_eq_translate_linear_image F s]
    rw [Set.image_add_left]
    rw [MeasureTheory.measure_preimage_add]
    exact MeasureTheory.Measure.addHaar_image_linearMap volume F.linear s
  rw [hHullImage]
  exact hmeasure_image _

private lemma putnam_1973_a1_triangle_volume_eq_of_det_nonneg
    (b : AffineBasis (Fin 3) ℝ Putnam1973A1Plane)
    (P Q R : Putnam1973A1Plane) {c : ℝ}
    (hdet : LinearMap.det (putnam_1973_a1_triangleMap b P Q R).linear = c)
    (hc : 0 ≤ c) :
    volume (convexHull ℝ ({P, Q, R} : Set Putnam1973A1Plane)) =
      ENNReal.ofReal c *
        volume (convexHull ℝ ({b 0, b 1, b 2} : Set Putnam1973A1Plane)) := by
  rw [putnam_1973_a1_triangle_volume_eq_det_mul, hdet, abs_of_nonneg hc]

private def putnam_1973_a1_fin2EquivFin3NeZero : Fin 2 ≃ {j : Fin 3 // j ≠ 0} where
  toFun
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
  invFun j := if (j : Fin 3) = 1 then 0 else 1
  left_inv i := by
    fin_cases i <;> simp
  right_inv j := by
    rcases j with ⟨j, hj⟩
    fin_cases j <;> simp at hj ⊢

private lemma putnam_1973_a1_det_of_map_basis
    (e : Module.Basis (Fin 2) ℝ Putnam1973A1Plane)
    (L : Putnam1973A1Plane →ₗ[ℝ] Putnam1973A1Plane)
    {a b c d : ℝ}
    (h0 : L (e 0) = a • e 0 + b • e 1)
    (h1 : L (e 1) = c • e 0 + d • e 1) :
    LinearMap.det L = a * d - c * b := by
  have hm00 : LinearMap.toMatrix e e L 0 0 = a := by
    rw [LinearMap.toMatrix_apply, h0]
    rw [map_add, map_smul, map_smul]
    change a * e.repr (e 0) 0 + b * e.repr (e 1) 0 = a
    norm_num [e.repr_self_apply]
  have hm10 : LinearMap.toMatrix e e L 1 0 = b := by
    rw [LinearMap.toMatrix_apply, h0]
    rw [map_add, map_smul, map_smul]
    change a * e.repr (e 0) 1 + b * e.repr (e 1) 1 = b
    norm_num [e.repr_self_apply]
  have hm01 : LinearMap.toMatrix e e L 0 1 = c := by
    rw [LinearMap.toMatrix_apply, h1]
    rw [map_add, map_smul, map_smul]
    change c * e.repr (e 0) 0 + d * e.repr (e 1) 0 = c
    norm_num [e.repr_self_apply]
  have hm11 : LinearMap.toMatrix e e L 1 1 = d := by
    rw [LinearMap.toMatrix_apply, h1]
    rw [map_add, map_smul, map_smul]
    change c * e.repr (e 0) 1 + d * e.repr (e 1) 1 = d
    norm_num [e.repr_self_apply]
  rw [← LinearMap.det_toMatrix e L, Matrix.det_fin_two]
  rw [hm00, hm01, hm10, hm11]

private lemma putnam_1973_a1_lineMap_param_le_half_of_dist_le
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A B X : P} {t : ℝ}
    (hAB : A ≠ B) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hX : X = AffineMap.lineMap A B t)
    (hdist : dist A X ≤ dist X B) : t ≤ 1 / 2 := by
  have hdist' : ‖t‖ * dist A B ≤ ‖1 - t‖ * dist A B := by
    rw [hX, dist_left_lineMap, dist_lineMap_right] at hdist
    exact hdist
  have hdist'' : t * dist A B ≤ (1 - t) * dist A B := by
    simpa [Real.norm_of_nonneg ht0, Real.norm_of_nonneg (sub_nonneg.mpr ht1)] using hdist'
  have hpos : 0 < dist A B := dist_pos.mpr hAB
  nlinarith

private lemma putnam_1973_a1_D_ge_quarter_low {x y z : ℝ}
    (hx : x ≤ 1 / 2) (hy : y ≤ 1 / 2) (hz : z ≤ 1 / 2) :
    1 / 4 ≤ (1 - x) * (1 - y) * (1 - z) + x * y * z := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
      (sub_nonneg.mpr hz)]

private lemma putnam_1973_a1_D_ge_quarter_high {x y z : ℝ}
    (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) (hz : 1 / 2 ≤ z) :
    1 / 4 ≤ (1 - x) * (1 - y) * (1 - z) + x * y * z := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
      (sub_nonneg.mpr hz)]

private lemma putnam_1973_a1_r2_le_D_cross {x y z : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz1 : z ≤ 1)
    (hx : x ≤ 1 / 2) (hz : 1 / 2 ≤ z) :
    x * (1 - z) ≤ (1 - x) * (1 - y) * (1 - z) + x * y * z := by
  by_cases hxz : 1 ≤ x + z
  · have hprod1 : 0 ≤ y * (x + z - 1) :=
      mul_nonneg hy0 (sub_nonneg.mpr hxz)
    have hprod2 : 0 ≤ (1 - 2 * x) * (1 - z) :=
      mul_nonneg (by nlinarith) (sub_nonneg.mpr hz1)
    nlinarith
  · have hxzle : x + z ≤ 1 := le_of_not_ge hxz
    have hprod1 : 0 ≤ (1 - y) * (1 - x - z) :=
      mul_nonneg (sub_nonneg.mpr hy1) (by nlinarith)
    have hprod2 : 0 ≤ (2 * x) * (z - 1 / 2) :=
      mul_nonneg (by nlinarith) (sub_nonneg.mpr hz)
    nlinarith

private lemma putnam_1973_a1_r1_le_D_cross {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy1 : y ≤ 1) (hz0 : 0 ≤ z)
    (hz : z ≤ 1 / 2) (hy : 1 / 2 ≤ y) :
    z * (1 - y) ≤ (1 - x) * (1 - y) * (1 - z) + x * y * z := by
  by_cases hyz : 1 ≤ y + z
  · have hprod1 : 0 ≤ (1 - x) * (y + z - 1) :=
      mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hyz)
    have hprod2 : 0 ≤ (1 - 2 * z) * x :=
      mul_nonneg (by nlinarith) hx0
    nlinarith
  · have hyzle : y + z ≤ 1 := le_of_not_ge hyz
    have hprod1 : 0 ≤ x * (1 - y - z) :=
      mul_nonneg hx0 (by nlinarith)
    have hprod2 : 0 ≤ (2 * z) * (y - 1 / 2) :=
      mul_nonneg (by nlinarith) (sub_nonneg.mpr hy)
    nlinarith

private lemma putnam_1973_a1_r3_le_D_cross {x y z : ℝ}
    (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hy : y ≤ 1 / 2) (hx : 1 / 2 ≤ x) :
    y * (1 - x) ≤ (1 - x) * (1 - y) * (1 - z) + x * y * z := by
  by_cases hxy : 1 ≤ x + y
  · have hprod1 : 0 ≤ (1 - z) * (x + y - 1) :=
      mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hxy)
    have hprod2 : 0 ≤ (1 - 2 * y) * z :=
      mul_nonneg (by nlinarith) hz0
    nlinarith
  · have hxyle : x + y ≤ 1 := le_of_not_ge hxy
    have hprod1 : 0 ≤ z * (1 - x - y) :=
      mul_nonneg hz0 (by nlinarith)
    have hprod2 : 0 ≤ (2 * y) * (x - 1 / 2) :=
      mul_nonneg (by nlinarith) (sub_nonneg.mpr hx)
    nlinarith

private lemma putnam_1973_a1_corner_le_D {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    z * (1 - y) ≤ (1 - x) * (1 - y) * (1 - z) + x * y * z ∨
    x * (1 - z) ≤ (1 - x) * (1 - y) * (1 - z) + x * y * z ∨
    y * (1 - x) ≤ (1 - x) * (1 - y) * (1 - z) + x * y * z := by
  let D := (1 - x) * (1 - y) * (1 - z) + x * y * z
  by_cases hx : x ≤ 1 / 2
  · by_cases hz : z ≤ 1 / 2
    · by_cases hy : y ≤ 1 / 2
      · have hD : 1 / 4 ≤ D := by
          dsimp [D]
          exact putnam_1973_a1_D_ge_quarter_low hx hy hz
        by_contra h
        push_neg at h
        have hsum : z * (1 - y) + x * (1 - z) + y * (1 - x) + D = 1 := by
          dsimp [D]
          ring
        nlinarith
      · left
        exact putnam_1973_a1_r1_le_D_cross hx0 hx1 hy1 hz0 hz
          (le_of_lt (not_le.mp hy))
    · right; left
      exact putnam_1973_a1_r2_le_D_cross hx0 hy0 hy1 hz1 hx
        (le_of_lt (not_le.mp hz))
  · have hxh : 1 / 2 ≤ x := le_of_lt (not_le.mp hx)
    by_cases hy : y ≤ 1 / 2
    · right; right
      exact putnam_1973_a1_r3_le_D_cross hx1 hy0 hz0 hz1 hy hxh
    · have hyh : 1 / 2 ≤ y := le_of_lt (not_le.mp hy)
      by_cases hz : z ≤ 1 / 2
      · left
        exact putnam_1973_a1_r1_le_D_cross hx0 hx1 hy1 hz0 hz hyh
      · have hzh : 1 / 2 ≤ z := le_of_lt (not_le.mp hz)
        have hD : 1 / 4 ≤ D := by
          dsimp [D]
          exact putnam_1973_a1_D_ge_quarter_high hxh hyh hzh
        by_contra h
        push_neg at h
        have hsum : z * (1 - y) + x * (1 - z) + y * (1 - x) + D = 1 := by
          dsimp [D]
          ring
        nlinarith

/--
Let $\triangle ABC$ be any triangle in the Euclidean plane, and let points $X$, $Y$, and $Z$ lie on sides $\overline{BC}$, $\overline{CA}$, and $\overline{AB}$ respectively. If $BX \le XC$, $CY \le YA$, and $AZ \le ZB$, prove that $[\triangle XYZ] \ge \frac{1}{4} [\triangle ABC]$.  Regardless of this constraint on $X$, $Y$, and $Z$, prove that one of $[\triangle AZY]$, $[\triangle BXZ]$, or $[\triangle CYX]$ is less than or equal to $[\triangle XYZ]$. (Here, $[\triangle]$ denotes the area of triangle $\triangle$.)
-/
theorem putnam_1973_a1
(A B C X Y Z : EuclideanSpace ℝ (Fin 2))
(hnoncol : ¬Collinear ℝ {A, B, C})
(hX : X ∈ segment ℝ B C)
(hY : Y ∈ segment ℝ C A)
(hZ : Z ∈ segment ℝ A B)
: ((dist B X ≤ dist X C ∧ dist C Y ≤ dist Y A ∧ dist A Z ≤ dist Z B) →
volume (convexHull ℝ {X, Y, Z}) ≥ (1/4) * volume (convexHull ℝ {A, B, C})) ∧
sInf {volume (convexHull ℝ {A, Z, Y}), volume (convexHull ℝ {B, X, Z}), volume (convexHull ℝ {C, Y, X})} ≤ volume (convexHull ℝ {X, Y, Z}) :=
by
  classical
  let V : Fin 3 → Putnam1973A1Plane := ![A, B, C]
  have hAI : AffineIndependent ℝ V := by
    simpa [V] using (affineIndependent_iff_not_collinear_set (k := ℝ)).2 hnoncol
  have hcard : Fintype.card (Fin 3) =
      Module.finrank ℝ Putnam1973A1Plane + 1 := by
    norm_num
  have htop : affineSpan ℝ (Set.range V) =
      (⊤ : AffineSubspace ℝ Putnam1973A1Plane) := by
    exact (hAI.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 hcard
  let b : AffineBasis (Fin 3) ℝ Putnam1973A1Plane :=
    { toFun := V, ind' := hAI, tot' := htop }
  have hbV : (b : Fin 3 → Putnam1973A1Plane) = V := rfl
  have hcoordA (i : Fin 3) : b.coord i A = if i = 0 then 1 else 0 := by
    simpa [hbV, V] using b.coord_apply i 0
  have hcoordB (i : Fin 3) : b.coord i B = if i = 1 then 1 else 0 := by
    simpa [hbV, V] using b.coord_apply i 1
  have hcoordC (i : Fin 3) : b.coord i C = if i = 2 then 1 else 0 := by
    simpa [hbV, V] using b.coord_apply i 2
  rw [segment_eq_image_lineMap] at hX
  rw [segment_eq_image_lineMap] at hY
  rw [segment_eq_image_lineMap] at hZ
  rcases hX with ⟨x, hxmem, hXline⟩
  rcases hY with ⟨y, hymem, hYline⟩
  rcases hZ with ⟨z, hzmem, hZline⟩
  have hx0 : 0 ≤ x := hxmem.1
  have hx1 : x ≤ 1 := hxmem.2
  have hy0 : 0 ≤ y := hymem.1
  have hy1 : y ≤ 1 := hymem.2
  have hz0 : 0 ≤ z := hzmem.1
  have hz1 : z ≤ 1 := hzmem.2
  have hAB : A ≠ B := ne₁₂_of_not_collinear hnoncol
  have hAC : A ≠ C := ne₁₃_of_not_collinear hnoncol
  have hBC : B ≠ C := ne₂₃_of_not_collinear hnoncol
  have hcoordX1 : b.coord 1 X = 1 - x := by
    rw [← hXline, (b.coord 1).apply_lineMap B C x]
    simp [hcoordB, hcoordC, AffineMap.lineMap_apply_ring]
  have hcoordX2 : b.coord 2 X = x := by
    rw [← hXline, (b.coord 2).apply_lineMap B C x]
    simp [hcoordB, hcoordC, AffineMap.lineMap_apply_ring]
  have hcoordY1 : b.coord 1 Y = 0 := by
    rw [← hYline, (b.coord 1).apply_lineMap C A y]
    simp [hcoordC, hcoordA]
  have hcoordY2 : b.coord 2 Y = 1 - y := by
    rw [← hYline, (b.coord 2).apply_lineMap C A y]
    simp [hcoordC, hcoordA, AffineMap.lineMap_apply_ring]
  have hcoordZ1 : b.coord 1 Z = z := by
    rw [← hZline, (b.coord 1).apply_lineMap A B z]
    simp [hcoordA, hcoordB, AffineMap.lineMap_apply_ring]
  have hcoordZ2 : b.coord 2 Z = 0 := by
    rw [← hZline, (b.coord 2).apply_lineMap A B z]
    simp [hcoordA, hcoordB]
  let e : Module.Basis (Fin 2) ℝ Putnam1973A1Plane :=
    (b.basisOf 0).reindex putnam_1973_a1_fin2EquivFin3NeZero.symm
  have he0 : e 0 = B -ᵥ A := by
    rw [Module.Basis.reindex_apply, AffineBasis.basisOf_apply]
    change V 1 -ᵥ V 0 = B -ᵥ A
    simp [V]
  have he1 : e 1 = C -ᵥ A := by
    rw [Module.Basis.reindex_apply, AffineBasis.basisOf_apply]
    change V 2 -ᵥ V 0 = C -ᵥ A
    simp [V]
  have hcoord_sum (p : Putnam1973A1Plane) :
      b.coord 0 p + b.coord 1 p + b.coord 2 p = 1 := by
    have hsum := b.sum_coord_apply_eq_one p
    rw [Fin.sum_univ_three] at hsum
    exact hsum
  have hvector_from_A (p : Putnam1973A1Plane) :
      p -ᵥ A = b.coord 1 p • e 0 + b.coord 2 p • e 1 := by
    have hp : b.coord 0 p • A + b.coord 1 p • B + b.coord 2 p • C = p := by
      have h := b.linear_combination_coord_eq_self p
      rw [Fin.sum_univ_three] at h
      simpa [hbV, V] using h
    have hsum : b.coord 0 p + b.coord 1 p + b.coord 2 p = 1 := hcoord_sum p
    calc
      p -ᵥ A =
          (b.coord 0 p • A + b.coord 1 p • B + b.coord 2 p • C) -ᵥ A := by
        exact (congrArg (fun q => q -ᵥ A) hp).symm
      _ = b.coord 1 p • (B -ᵥ A) + b.coord 2 p • (C -ᵥ A) := by
        have h0 : b.coord 0 p = 1 - b.coord 1 p - b.coord 2 p := by
          linarith
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, h0]
        module
      _ = b.coord 1 p • e 0 + b.coord 2 p • e 1 := by
        rw [he0, he1]
  let D : ℝ := (1 - x) * (1 - y) * (1 - z) + x * y * z
  have hDnonneg : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1))
        (sub_nonneg.mpr hz1))
      (mul_nonneg (mul_nonneg hx0 hy0) hz0)
  let FXYZ : Putnam1973A1Plane →ᵃ[ℝ] Putnam1973A1Plane :=
    putnam_1973_a1_triangleMap b X Y Z
  have hFXYZA : FXYZ A = X := by
    simpa [FXYZ, hbV, V] using putnam_1973_a1_triangleMap_apply0 b X Y Z
  have hFXYZB : FXYZ B = Y := by
    simpa [FXYZ, hbV, V] using putnam_1973_a1_triangleMap_apply1 b X Y Z
  have hFXYZC : FXYZ C = Z := by
    simpa [FXYZ, hbV, V] using putnam_1973_a1_triangleMap_apply2 b X Y Z
  have hYXvec : Y -ᵥ X = (x - 1) • e 0 + (1 - y - x) • e 1 := by
    calc
      Y -ᵥ X = (Y -ᵥ A) - (X -ᵥ A) := by
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
        abel
      _ = (b.coord 1 Y - b.coord 1 X) • e 0 +
          (b.coord 2 Y - b.coord 2 X) • e 1 := by
        rw [hvector_from_A Y, hvector_from_A X]
        module
      _ = (x - 1) • e 0 + (1 - y - x) • e 1 := by
        rw [hcoordY1, hcoordX1, hcoordY2, hcoordX2]
        module
  have hZXvec : Z -ᵥ X = (z + x - 1) • e 0 + (-x) • e 1 := by
    calc
      Z -ᵥ X = (Z -ᵥ A) - (X -ᵥ A) := by
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
        abel
      _ = (b.coord 1 Z - b.coord 1 X) • e 0 +
          (b.coord 2 Z - b.coord 2 X) • e 1 := by
        rw [hvector_from_A Z, hvector_from_A X]
        module
      _ = (z + x - 1) • e 0 + (-x) • e 1 := by
        rw [hcoordZ1, hcoordX1, hcoordZ2, hcoordX2]
        module
  have hFXYZe0 : FXYZ.linear (e 0) = Y -ᵥ X := by
    rw [he0, FXYZ.linearMap_vsub, hFXYZB, hFXYZA]
  have hFXYZe1 : FXYZ.linear (e 1) = Z -ᵥ X := by
    rw [he1, FXYZ.linearMap_vsub, hFXYZC, hFXYZA]
  have hFXYZcol0 : FXYZ.linear (e 0) = (x - 1) • e 0 + (1 - y - x) • e 1 := by
    rw [hFXYZe0, hYXvec]
  have hFXYZcol1 : FXYZ.linear (e 1) = (z + x - 1) • e 0 + (-x) • e 1 := by
    rw [hFXYZe1, hZXvec]
  have hdetXYZ : LinearMap.det FXYZ.linear = D := by
    have hdet := putnam_1973_a1_det_of_map_basis e FXYZ.linear hFXYZcol0 hFXYZcol1
    dsimp [D]
    rw [hdet]
    ring
  have hvolXYZ :
      volume (convexHull ℝ ({X, Y, Z} : Set Putnam1973A1Plane)) =
        ENNReal.ofReal D *
          volume (convexHull ℝ ({A, B, C} : Set Putnam1973A1Plane)) := by
    have h := putnam_1973_a1_triangle_volume_eq_of_det_nonneg b X Y Z hdetXYZ hDnonneg
    simpa [hbV, V] using h
  have hZAvec : Z -ᵥ A = z • e 0 + (0 : ℝ) • e 1 := by
    simpa [hcoordZ1, hcoordZ2] using hvector_from_A Z
  have hYAvec : Y -ᵥ A = (0 : ℝ) • e 0 + (1 - y) • e 1 := by
    simpa [hcoordY1, hcoordY2] using hvector_from_A Y
  let FAZY : Putnam1973A1Plane →ᵃ[ℝ] Putnam1973A1Plane :=
    putnam_1973_a1_triangleMap b A Z Y
  have hFAZYA : FAZY A = A := by
    simpa [FAZY, hbV, V] using putnam_1973_a1_triangleMap_apply0 b A Z Y
  have hFAZYB : FAZY B = Z := by
    simpa [FAZY, hbV, V] using putnam_1973_a1_triangleMap_apply1 b A Z Y
  have hFAZYC : FAZY C = Y := by
    simpa [FAZY, hbV, V] using putnam_1973_a1_triangleMap_apply2 b A Z Y
  have hFAZYcol0 : FAZY.linear (e 0) = z • e 0 + (0 : ℝ) • e 1 := by
    calc
      FAZY.linear (e 0) = FAZY.linear (B -ᵥ A) := by rw [he0]
      _ = Z -ᵥ A := by rw [FAZY.linearMap_vsub, hFAZYB, hFAZYA]
      _ = z • e 0 + (0 : ℝ) • e 1 := hZAvec
  have hFAZYcol1 : FAZY.linear (e 1) = (0 : ℝ) • e 0 + (1 - y) • e 1 := by
    calc
      FAZY.linear (e 1) = FAZY.linear (C -ᵥ A) := by rw [he1]
      _ = Y -ᵥ A := by rw [FAZY.linearMap_vsub, hFAZYC, hFAZYA]
      _ = (0 : ℝ) • e 0 + (1 - y) • e 1 := hYAvec
  have hdetAZY : LinearMap.det FAZY.linear = z * (1 - y) := by
    have hdet := putnam_1973_a1_det_of_map_basis (e := e) (L := FAZY.linear)
      (a := z) (b := 0) (c := 0) (d := 1 - y) hFAZYcol0 hFAZYcol1
    rw [hdet]
    ring
  have hr1nonneg : 0 ≤ z * (1 - y) :=
    mul_nonneg hz0 (sub_nonneg.mpr hy1)
  have hvolAZY :
      volume (convexHull ℝ ({A, Z, Y} : Set Putnam1973A1Plane)) =
        ENNReal.ofReal (z * (1 - y)) *
          volume (convexHull ℝ ({A, B, C} : Set Putnam1973A1Plane)) := by
    have h := putnam_1973_a1_triangle_volume_eq_of_det_nonneg b A Z Y hdetAZY hr1nonneg
    simpa [hbV, V] using h
  have hXBvec : X -ᵥ B = (-x) • e 0 + x • e 1 := by
    calc
      X -ᵥ B = (X -ᵥ A) - (B -ᵥ A) := by
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
        abel
      _ = (b.coord 1 X - 1) • e 0 + b.coord 2 X • e 1 := by
        rw [hvector_from_A X, ← he0]
        module
      _ = (-x) • e 0 + x • e 1 := by
        rw [hcoordX1, hcoordX2]
        module
  have hZBvec : Z -ᵥ B = (z - 1) • e 0 + (0 : ℝ) • e 1 := by
    calc
      Z -ᵥ B = (Z -ᵥ A) - (B -ᵥ A) := by
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
        abel
      _ = (b.coord 1 Z - 1) • e 0 + b.coord 2 Z • e 1 := by
        rw [hvector_from_A Z, ← he0]
        module
      _ = (z - 1) • e 0 + (0 : ℝ) • e 1 := by
        rw [hcoordZ1, hcoordZ2]
  let FBXZ : Putnam1973A1Plane →ᵃ[ℝ] Putnam1973A1Plane :=
    putnam_1973_a1_triangleMap b B X Z
  have hFBXZA : FBXZ A = B := by
    simpa [FBXZ, hbV, V] using putnam_1973_a1_triangleMap_apply0 b B X Z
  have hFBXZB : FBXZ B = X := by
    simpa [FBXZ, hbV, V] using putnam_1973_a1_triangleMap_apply1 b B X Z
  have hFBXZC : FBXZ C = Z := by
    simpa [FBXZ, hbV, V] using putnam_1973_a1_triangleMap_apply2 b B X Z
  have hFBXZcol0 : FBXZ.linear (e 0) = (-x) • e 0 + x • e 1 := by
    calc
      FBXZ.linear (e 0) = FBXZ.linear (B -ᵥ A) := by rw [he0]
      _ = X -ᵥ B := by rw [FBXZ.linearMap_vsub, hFBXZB, hFBXZA]
      _ = (-x) • e 0 + x • e 1 := hXBvec
  have hFBXZcol1 : FBXZ.linear (e 1) = (z - 1) • e 0 + (0 : ℝ) • e 1 := by
    calc
      FBXZ.linear (e 1) = FBXZ.linear (C -ᵥ A) := by rw [he1]
      _ = Z -ᵥ B := by rw [FBXZ.linearMap_vsub, hFBXZC, hFBXZA]
      _ = (z - 1) • e 0 + (0 : ℝ) • e 1 := hZBvec
  have hdetBXZ : LinearMap.det FBXZ.linear = x * (1 - z) := by
    have hdet := putnam_1973_a1_det_of_map_basis (e := e) (L := FBXZ.linear)
      (a := -x) (b := x) (c := z - 1) (d := 0) hFBXZcol0 hFBXZcol1
    rw [hdet]
    ring
  have hr2nonneg : 0 ≤ x * (1 - z) :=
    mul_nonneg hx0 (sub_nonneg.mpr hz1)
  have hvolBXZ :
      volume (convexHull ℝ ({B, X, Z} : Set Putnam1973A1Plane)) =
        ENNReal.ofReal (x * (1 - z)) *
          volume (convexHull ℝ ({A, B, C} : Set Putnam1973A1Plane)) := by
    have h := putnam_1973_a1_triangle_volume_eq_of_det_nonneg b B X Z hdetBXZ hr2nonneg
    simpa [hbV, V] using h
  have hYCvec : Y -ᵥ C = (0 : ℝ) • e 0 + (-y) • e 1 := by
    calc
      Y -ᵥ C = (Y -ᵥ A) - (C -ᵥ A) := by
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
        abel
      _ = b.coord 1 Y • e 0 + (b.coord 2 Y - 1) • e 1 := by
        rw [hvector_from_A Y, ← he1]
        module
      _ = (0 : ℝ) • e 0 + (-y) • e 1 := by
        rw [hcoordY1, hcoordY2]
        module
  have hXCvec : X -ᵥ C = (1 - x) • e 0 + (x - 1) • e 1 := by
    calc
      X -ᵥ C = (X -ᵥ A) - (C -ᵥ A) := by
        rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
        abel
      _ = b.coord 1 X • e 0 + (b.coord 2 X - 1) • e 1 := by
        rw [hvector_from_A X, ← he1]
        module
      _ = (1 - x) • e 0 + (x - 1) • e 1 := by
        rw [hcoordX1, hcoordX2]
  let FCYX : Putnam1973A1Plane →ᵃ[ℝ] Putnam1973A1Plane :=
    putnam_1973_a1_triangleMap b C Y X
  have hFCYXA : FCYX A = C := by
    simpa [FCYX, hbV, V] using putnam_1973_a1_triangleMap_apply0 b C Y X
  have hFCYXB : FCYX B = Y := by
    simpa [FCYX, hbV, V] using putnam_1973_a1_triangleMap_apply1 b C Y X
  have hFCYXC : FCYX C = X := by
    simpa [FCYX, hbV, V] using putnam_1973_a1_triangleMap_apply2 b C Y X
  have hFCYXcol0 : FCYX.linear (e 0) = (0 : ℝ) • e 0 + (-y) • e 1 := by
    calc
      FCYX.linear (e 0) = FCYX.linear (B -ᵥ A) := by rw [he0]
      _ = Y -ᵥ C := by rw [FCYX.linearMap_vsub, hFCYXB, hFCYXA]
      _ = (0 : ℝ) • e 0 + (-y) • e 1 := hYCvec
  have hFCYXcol1 : FCYX.linear (e 1) = (1 - x) • e 0 + (x - 1) • e 1 := by
    calc
      FCYX.linear (e 1) = FCYX.linear (C -ᵥ A) := by rw [he1]
      _ = X -ᵥ C := by rw [FCYX.linearMap_vsub, hFCYXC, hFCYXA]
      _ = (1 - x) • e 0 + (x - 1) • e 1 := hXCvec
  have hdetCYX : LinearMap.det FCYX.linear = y * (1 - x) := by
    have hdet := putnam_1973_a1_det_of_map_basis (e := e) (L := FCYX.linear)
      (a := 0) (b := -y) (c := 1 - x) (d := x - 1) hFCYXcol0 hFCYXcol1
    rw [hdet]
    ring
  have hr3nonneg : 0 ≤ y * (1 - x) :=
    mul_nonneg hy0 (sub_nonneg.mpr hx1)
  have hvolCYX :
      volume (convexHull ℝ ({C, Y, X} : Set Putnam1973A1Plane)) =
        ENNReal.ofReal (y * (1 - x)) *
          volume (convexHull ℝ ({A, B, C} : Set Putnam1973A1Plane)) := by
    have h := putnam_1973_a1_triangle_volume_eq_of_det_nonneg b C Y X hdetCYX hr3nonneg
    simpa [hbV, V] using h
  constructor
  · intro hdist
    have hxhalf : x ≤ 1 / 2 :=
      putnam_1973_a1_lineMap_param_le_half_of_dist_le hBC hx0 hx1 hXline.symm hdist.1
    have hyhalf : y ≤ 1 / 2 :=
      putnam_1973_a1_lineMap_param_le_half_of_dist_le hAC.symm hy0 hy1 hYline.symm
        hdist.2.1
    have hzhalf : z ≤ 1 / 2 :=
      putnam_1973_a1_lineMap_param_le_half_of_dist_le hAB hz0 hz1 hZline.symm
        hdist.2.2
    have hDquarter : (1 / 4 : ℝ) ≤ D := by
      dsimp [D]
      exact putnam_1973_a1_D_ge_quarter_low hxhalf hyhalf hzhalf
    rw [hvolXYZ]
    have hquarter : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (x := 1) (y := 4) (by norm_num)]
      norm_num [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have hcoeff : (1 / 4 : ENNReal) ≤ ENNReal.ofReal D := by
      rw [hquarter]
      exact ENNReal.ofReal_le_ofReal hDquarter
    exact mul_le_mul_left hcoeff _
  · have hcorner := putnam_1973_a1_corner_le_D hx0 hx1 hy0 hy1 hz0 hz1
    rcases hcorner with hleAZY | hleBXZ | hleCYX
    · have hvol_le :
          volume (convexHull ℝ ({A, Z, Y} : Set Putnam1973A1Plane)) ≤
            volume (convexHull ℝ ({X, Y, Z} : Set Putnam1973A1Plane)) := by
        rw [hvolAZY, hvolXYZ]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hleAZY) _
      exact le_trans (sInf_le (by simp)) hvol_le
    · have hvol_le :
          volume (convexHull ℝ ({B, X, Z} : Set Putnam1973A1Plane)) ≤
            volume (convexHull ℝ ({X, Y, Z} : Set Putnam1973A1Plane)) := by
        rw [hvolBXZ, hvolXYZ]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hleBXZ) _
      exact le_trans (sInf_le (by simp)) hvol_le
    · have hvol_le :
          volume (convexHull ℝ ({C, Y, X} : Set Putnam1973A1Plane)) ≤
            volume (convexHull ℝ ({X, Y, Z} : Set Putnam1973A1Plane)) := by
        rw [hvolCYX, hvolXYZ]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hleCYX) _
      exact le_trans (sInf_le (by simp)) hvol_le
