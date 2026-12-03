import Mathlib

noncomputable section

open Matrix MeasureTheory
open scoped Matrix

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def p2018e0 : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private def p2018e1 : Plane := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private def p2018tri0 : Set Plane := convexHull ℝ ({0, p2018e0, p2018e1} : Set Plane)
private def p2018colMat (u v : Plane) : Matrix (Fin 2) (Fin 2) ℝ := !![u 0, v 0; u 1, v 1]
private def p2018linCols (u v : Plane) : Plane →ₗ[ℝ] Plane :=
  Matrix.toEuclideanLin (p2018colMat u v)
private def p2018det2 (u v : Plane) : ℝ := u 0 * v 1 - v 0 * u 1

private def p2018affCols (A u v : Plane) : Plane →ᵃ[ℝ] Plane where
  toFun x := A + p2018linCols u v x
  linear := p2018linCols u v
  map_vadd' p w := by
    change A + p2018linCols u v (w + p) = p2018linCols u v w + (A + p2018linCols u v p)
    rw [map_add]
    abel

private lemma p2018linCols_e0 (u v : Plane) : p2018linCols u v p2018e0 = u := by
  ext i
  fin_cases i <;> simp [p2018linCols, p2018colMat, p2018e0, Matrix.toEuclideanLin_apply]

private lemma p2018linCols_e1 (u v : Plane) : p2018linCols u v p2018e1 = v := by
  ext i
  fin_cases i <;> simp [p2018linCols, p2018colMat, p2018e1, Matrix.toEuclideanLin_apply]

private lemma p2018affCols_zero (A u v : Plane) : p2018affCols A u v 0 = A := by
  simp [p2018affCols, p2018linCols]

private lemma p2018affCols_e0 (A u v : Plane) : p2018affCols A u v p2018e0 = A + u := by
  simp [p2018affCols, p2018linCols_e0]

private lemma p2018affCols_e1 (A u v : Plane) : p2018affCols A u v p2018e1 = A + v := by
  simp [p2018affCols, p2018linCols_e1]

private lemma p2018det_linCols (u v : Plane) :
    LinearMap.det (p2018linCols u v) = p2018det2 u v := by
  simp [p2018linCols, p2018colMat, p2018det2, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.det_fin_two]

private lemma p2018volume_image_add_left (a : Plane) (s : Set Plane) :
    volume ((fun x => a + x) '' s) = volume s := by
  rw [← measure_preimage_add volume (-a) s]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    refine ⟨-a + x, hx, ?_⟩
    simp

private lemma p2018affCols_image_tri0 (A u v : Plane) :
    p2018affCols A u v '' p2018tri0 =
      convexHull ℝ ({A, A + u, A + v} : Set Plane) := by
  rw [p2018tri0, AffineMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
    rcases hy with rfl | rfl | rfl
    · simp [p2018affCols_zero]
    · simp [p2018affCols_e0]
    · simp [p2018affCols_e1]
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp, by simp [p2018affCols_zero]⟩
    · exact ⟨p2018e0, by simp, by simp [p2018affCols_e0]⟩
    · exact ⟨p2018e1, by simp, by simp [p2018affCols_e1]⟩

private lemma p2018volume_affCols_tri0 (A u v : Plane) :
    volume (convexHull ℝ ({A, A + u, A + v} : Set Plane)) =
      ENNReal.ofReal |p2018det2 u v| * volume p2018tri0 := by
  rw [← p2018affCols_image_tri0]
  calc
    volume (p2018affCols A u v '' p2018tri0)
        = volume ((fun y => A + y) '' (p2018linCols u v '' p2018tri0)) := by
            congr 1
            ext x
            constructor
            · rintro ⟨z, hz, rfl⟩
              exact ⟨p2018linCols u v z, ⟨z, hz, rfl⟩, rfl⟩
            · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
              exact ⟨z, hz, rfl⟩
    _ = volume (p2018linCols u v '' p2018tri0) := p2018volume_image_add_left A _
    _ = ENNReal.ofReal |LinearMap.det (p2018linCols u v)| * volume p2018tri0 := by
          exact Measure.addHaar_image_linearMap volume (p2018linCols u v) p2018tri0
    _ = ENNReal.ofReal |p2018det2 u v| * volume p2018tri0 := by
          rw [p2018det_linCols]

private lemma p2018volume_triangle_det (A B C : Plane) :
    volume (convexHull ℝ ({A, B, C} : Set Plane)) =
      ENNReal.ofReal |p2018det2 (B - A) (C - A)| * volume p2018tri0 := by
  have hset : ({A, A + (B - A), A + (C - A)} : Set Plane) = ({A, B, C} : Set Plane) := by
    simp [sub_eq_add_neg]
  rw [← hset]
  exact p2018volume_affCols_tri0 A (B - A) (C - A)

private lemma p2018span_e0_e1 : Submodule.span ℝ ({p2018e0, p2018e1} : Set Plane) = ⊤ := by
  rw [show ({p2018e0, p2018e1} : Set Plane) =
      Set.range (EuclideanSpace.basisFun (Fin 2) ℝ) by
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨0, by simpa [p2018e0] using h.symm⟩
      · exact ⟨1, by simpa [p2018e1] using h.symm⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [p2018e0, p2018e1]]
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq

private lemma p2018affineSpan_tri0_top :
    affineSpan ℝ ({0, p2018e0, p2018e1} : Set Plane) = ⊤ := by
  have hspan : Submodule.span ℝ ({p2018e0, p2018e1} : Set Plane) = ⊤ := p2018span_e0_e1
  apply SetLike.ext
  intro x
  change x ∈ (affineSpan ℝ (insert 0 ({p2018e0, p2018e1} : Set Plane)) : Set Plane) ↔
    x ∈ (⊤ : AffineSubspace ℝ Plane)
  rw [affineSpan_insert_zero]
  simp [hspan]

private lemma p2018tri0_volume_pos : volume p2018tri0 ≠ 0 := by
  have hnonempty : (interior p2018tri0).Nonempty := by
    rw [p2018tri0]
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact p2018affineSpan_tri0_top
  exact ne_of_gt (Measure.measure_pos_of_nonempty_interior (μ := volume) hnonempty)

private lemma p2018tri0_volume_ne_top : volume p2018tri0 ≠ ⊤ := by
  rw [p2018tri0]
  exact ((Set.toFinite ({0, p2018e0, p2018e1} : Set Plane)).isCompact_convexHull).measure_ne_top

private lemma p2018dist_sq_eq_inner_sub (P Q : Plane) :
    dist P Q ^ 2 = inner ℝ (Q - P) (Q - P) := by
  rw [dist_eq_norm]
  have hnorm : ‖P - Q‖ = ‖Q - P‖ := by
    rw [show P - Q = -(Q - P) by ext i; simp, norm_neg]
  rw [hnorm, ← real_inner_self_eq_norm_sq]

private lemma p2018inner_sub_eq_sqdist (A B C : Plane) :
    inner ℝ (B - A) (C - A) =
      (dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2) / 2 := by
  have hpolar (u v : Plane) :
      inner ℝ u v = (inner ℝ u u + inner ℝ v v - inner ℝ (v - u) (v - u)) / 2 := by
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm v u]
    ring
  rw [hpolar]
  rw [p2018dist_sq_eq_inner_sub A B, p2018dist_sq_eq_inner_sub A C,
    p2018dist_sq_eq_inner_sub B C]
  have hv : C - A - (B - A) = C - B := by
    ext i
    simp
  rw [hv]

private lemma p2018inner_fin_two (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply]
  ring

private lemma p2018det_mul_det (u v w : Plane) :
    p2018det2 u v * p2018det2 u w =
      inner ℝ u u * inner ℝ v w - inner ℝ u v * inner ℝ u w := by
  rw [p2018inner_fin_two u u, p2018inner_fin_two v w, p2018inner_fin_two u v,
    p2018inner_fin_two u w]
  simp [p2018det2]
  ring

private lemma p2018det_sq_eq (u w : Plane) :
    p2018det2 u w ^ 2 = inner ℝ u u * inner ℝ w w - inner ℝ u w ^ 2 := by
  rw [p2018inner_fin_two u u, p2018inner_fin_two w w, p2018inner_fin_two u w]
  simp [p2018det2]
  ring

/--
Suppose that $A$, $B$, $C$, and $D$ are distinct points, no three of which lie on a line, in the Euclidean plane. Show that if the squares of the lengths of the line segments $AB$, $AC$, $AD$, $BC$, $BD$, and $CD$ are rational numbers, then the quotient $\frac{\text{area}(\triangle ABC)}{\text{area}(\triangle ABD)}$ is a rational number.
-/
theorem putnam_2018_a6
  (A B C D : EuclideanSpace ℝ (Fin 2))
  (PPprops : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → Prop)
  (hPPprops : ∀ P1 P2, PPprops P1 P2 ↔ P1 ≠ P2 ∧ (∃ q : ℚ, (dist P1 P2) ^ 2 = q))
  (ABCDnoline : ¬Collinear ℝ {A, B, C} ∧ ¬Collinear ℝ {A, B, D} ∧ ¬Collinear ℝ {A, C, D} ∧ ¬Collinear ℝ {B, C, D})
  (ABCDsqrrat : PPprops A B ∧ PPprops A C ∧ PPprops A D ∧ PPprops B C ∧ PPprops B D ∧ PPprops C D) :
  ∃ q : ℚ, (MeasureTheory.volume (convexHull ℝ {A, B, C}) / MeasureTheory.volume (convexHull ℝ {A, B, D})).toReal = q :=
by
  have _ := ABCDnoline
  rcases ABCDsqrrat with ⟨hABp, hACp, hADp, hBCp, hBDp, hCDp⟩
  rcases (hPPprops A B).mp hABp with ⟨_, ⟨qAB, hABq⟩⟩
  rcases (hPPprops A C).mp hACp with ⟨_, ⟨qAC, hACq⟩⟩
  rcases (hPPprops A D).mp hADp with ⟨_, ⟨qAD, hADq⟩⟩
  rcases (hPPprops B C).mp hBCp with ⟨_, ⟨qBC, hBCq⟩⟩
  rcases (hPPprops B D).mp hBDp with ⟨_, ⟨qBD, hBDq⟩⟩
  rcases (hPPprops C D).mp hCDp with ⟨_, ⟨qCD, hCDq⟩⟩
  by_cases hdetD : p2018det2 (B - A) (D - A) = 0
  · use 0
    have hdenvol : MeasureTheory.volume (convexHull ℝ ({A, B, D} : Set Plane)) = 0 := by
      rw [p2018volume_triangle_det A B D, hdetD, abs_zero, ENNReal.ofReal_zero, zero_mul]
    rw [hdenvol]
    simp
  · let qUV : ℚ := (qAB + qAC - qBC) / 2
    let qUW : ℚ := (qAB + qAD - qBD) / 2
    let qVW : ℚ := (qAC + qAD - qCD) / 2
    let numQ : ℚ := qAB * qVW - qUV * qUW
    let denQ : ℚ := qAB * qAD - qUW * qUW
    have hUU : inner ℝ (B - A) (B - A) = (qAB : ℝ) := by
      rw [← hABq, p2018dist_sq_eq_inner_sub]
    have hWW : inner ℝ (D - A) (D - A) = (qAD : ℝ) := by
      rw [← hADq, p2018dist_sq_eq_inner_sub]
    have hUV : inner ℝ (B - A) (C - A) = (qUV : ℝ) := by
      rw [p2018inner_sub_eq_sqdist A B C, hABq, hACq, hBCq]
      norm_num [qUV]
    have hUW : inner ℝ (B - A) (D - A) = (qUW : ℝ) := by
      rw [p2018inner_sub_eq_sqdist A B D, hABq, hADq, hBDq]
      norm_num [qUW]
    have hVW : inner ℝ (C - A) (D - A) = (qVW : ℝ) := by
      rw [p2018inner_sub_eq_sqdist A C D, hACq, hADq, hCDq]
      norm_num [qVW]
    have hnum :
        p2018det2 (B - A) (C - A) * p2018det2 (B - A) (D - A) = (numQ : ℝ) := by
      rw [p2018det_mul_det, hUU, hVW, hUV, hUW]
      norm_num [numQ]
    have hden : p2018det2 (B - A) (D - A) ^ 2 = (denQ : ℝ) := by
      rw [p2018det_sq_eq, hUU, hWW, hUW]
      norm_num [denQ]
      ring
    use |numQ / denQ|
    have hquot_enn :
        MeasureTheory.volume (convexHull ℝ ({A, B, C} : Set Plane)) /
            MeasureTheory.volume (convexHull ℝ ({A, B, D} : Set Plane)) =
          ENNReal.ofReal |p2018det2 (B - A) (C - A)| /
            ENNReal.ofReal |p2018det2 (B - A) (D - A)| := by
      rw [p2018volume_triangle_det A B C, p2018volume_triangle_det A B D]
      exact ENNReal.mul_div_mul_right _ _ p2018tri0_volume_pos p2018tri0_volume_ne_top
    have hquot :
        (MeasureTheory.volume (convexHull ℝ ({A, B, C} : Set Plane)) /
            MeasureTheory.volume (convexHull ℝ ({A, B, D} : Set Plane))).toReal =
          |p2018det2 (B - A) (C - A)| / |p2018det2 (B - A) (D - A)| := by
      rw [hquot_enn, ENNReal.toReal_div, ENNReal.toReal_ofReal (abs_nonneg _),
        ENNReal.toReal_ofReal (abs_nonneg _)]
    rw [hquot]
    have hcast : ((numQ / denQ : ℚ) : ℝ) =
        p2018det2 (B - A) (C - A) / p2018det2 (B - A) (D - A) := by
      rw [Rat.cast_div, ← hnum, ← hden]
      field_simp [hdetD]
    rw [← abs_div, ← hcast, ← Rat.cast_abs]
