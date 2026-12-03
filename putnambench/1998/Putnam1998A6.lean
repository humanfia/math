import Mathlib

open Set Function Metric
open MeasureTheory
open scoped InnerProductSpace

set_option maxHeartbeats 1000000

private lemma putnam_1998_a6_closed_triangle_volume_prod :
    ((volume : Measure (ℝ × ℝ))
        {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) (1 - p.1)}) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  let Tcc : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) (1 - p.1)}
  let Too : Set (ℝ × ℝ) :=
    regionBetween (fun _ : ℝ => (0 : ℝ)) (fun x : ℝ => 1 - x) (Icc (0 : ℝ) 1)
  have hTcc_meas : MeasurableSet Tcc := by
    dsimp [Tcc]
    simpa using
      (measurableSet_region_between_cc (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ)))
        ((continuous_const.sub continuous_id).measurable) measurableSet_Icc)
  have hToo_meas : MeasurableSet Too := by
    dsimp [Too]
    exact measurableSet_regionBetween (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ)))
      ((continuous_const.sub continuous_id).measurable) measurableSet_Icc
  have hsame_prod : (volume.prod volume) Tcc = (volume.prod volume) Too := by
    rw [Measure.prod_apply hTcc_meas, Measure.prod_apply hToo_meas]
    congr with x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hxIcc : 0 ≤ x ∧ x ≤ 1 := by simpa [Set.mem_Icc] using hx
      have hcc : Prod.mk x ⁻¹' Tcc = Icc (0 : ℝ) (1 - x) := by
        ext y
        simp [Tcc, hxIcc]
      have hoo : Prod.mk x ⁻¹' Too = Ioo (0 : ℝ) (1 - x) := by
        ext y
        simp [Too, regionBetween, hxIcc]
      rw [hcc, hoo, Real.volume_Icc, Real.volume_Ioo]
    · have hxIcc : ¬ (0 ≤ x ∧ x ≤ 1) := by simpa [Set.mem_Icc] using hx
      have hcc : Prod.mk x ⁻¹' Tcc = (∅ : Set ℝ) := by
        ext y
        simp [Tcc, hxIcc]
      have hoo : Prod.mk x ⁻¹' Too = (∅ : Set ℝ) := by
        ext y
        simp [Too, regionBetween, hxIcc]
      rw [hcc, hoo]
  have h_integral : (∫ x in Icc (0 : ℝ) 1, (1 - x) ∂volume) = (1 / 2 : ℝ) := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    calc
      (∫ x in (0 : ℝ)..1, 1 - x ∂volume)
          = (∫ x in (0 : ℝ)..1,
              (fun _ : ℝ => (1 : ℝ)) x - (fun y : ℝ => y) x ∂volume) := rfl
      _ = (∫ x in (0 : ℝ)..1, (1 : ℝ) ∂volume) -
            (∫ x in (0 : ℝ)..1, x ∂volume) := by
        exact intervalIntegral.integral_sub
          (intervalIntegrable_const (a := (0 : ℝ)) (b := 1) (c := (1 : ℝ)))
          ((continuous_id : Continuous (fun y : ℝ => y)).intervalIntegrable 0 1)
      _ = (1 / 2 : ℝ) := by
        rw [intervalIntegral.integral_const, integral_id]
        norm_num
  have hToo_vol : (volume.prod volume) Too = ENNReal.ofReal (1 / 2 : ℝ) := by
    dsimp [Too]
    rw [volume_regionBetween_eq_integral]
    · simpa using congrArg ENNReal.ofReal h_integral
    · exact (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).integrableOn_Icc
    · exact (continuous_const.sub continuous_id).integrableOn_Icc
    · exact measurableSet_Icc
    · intro x hx
      exact sub_nonneg.mpr hx.2
  have hvol : (volume : Measure (ℝ × ℝ)) Tcc = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [Measure.volume_eq_prod ℝ ℝ, hsame_prod, hToo_vol]
  rw [show {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) (1 - p.1)} =
    Tcc by rfl]
  exact hvol

private lemma putnam_1998_a6_closed_triangle_volume_fun :
    ((volume : Measure (Fin 2 → ℝ))
        {p : Fin 2 → ℝ | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) (1 - p 0)}) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  let Tprod : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) (1 - p.1)}
  let Tfun : Set (Fin 2 → ℝ) :=
    {p : Fin 2 → ℝ | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) (1 - p 0)}
  have hpre : MeasurableEquiv.finTwoArrow ⁻¹' Tprod = Tfun := by
    ext p
    simp [Tprod, Tfun, MeasurableEquiv.finTwoArrow]
  have hTprod_meas : MeasurableSet Tprod := by
    dsimp [Tprod]
    simpa using
      (measurableSet_region_between_cc (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ)))
        ((continuous_const.sub continuous_id).measurable) measurableSet_Icc)
  have hvol : (volume : Measure (Fin 2 → ℝ)) Tfun = (volume : Measure (ℝ × ℝ)) Tprod := by
    rw [← hpre]
    exact (volume_preserving_finTwoArrow ℝ).measure_preimage hTprod_meas.nullMeasurableSet
  rw [show {p : Fin 2 → ℝ | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) (1 - p 0)} =
    Tfun by rfl]
  rw [hvol]
  exact putnam_1998_a6_closed_triangle_volume_prod

private lemma putnam_1998_a6_closed_triangle_volume_euclidean :
    ((volume : Measure (EuclideanSpace ℝ (Fin 2)))
        {p : EuclideanSpace ℝ (Fin 2) |
          p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) (1 - p 0)}) =
      ENNReal.ofReal (1 / 2 : ℝ) := by
  let Tfun : Set (Fin 2 → ℝ) :=
    {p : Fin 2 → ℝ | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) (1 - p 0)}
  let Teuc : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) (1 - p 0)}
  have hpre : WithLp.ofLp ⁻¹' Tfun = Teuc := by
    ext p
    rfl
  have hTfun_meas : MeasurableSet Tfun := by
    let Tprod : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) (1 - p.1)}
    have hTprod_meas : MeasurableSet Tprod := by
      dsimp [Tprod]
      simpa using
        (measurableSet_region_between_cc
          (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ)))
          ((continuous_const.sub continuous_id).measurable) measurableSet_Icc)
    have hpre2 : MeasurableEquiv.finTwoArrow ⁻¹' Tprod = Tfun := by
      ext p
      simp [Tprod, Tfun, MeasurableEquiv.finTwoArrow]
    rw [← hpre2]
    exact hTprod_meas.preimage MeasurableEquiv.finTwoArrow.measurable
  have hvol :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) Teuc =
        (volume : Measure (Fin 2 → ℝ)) Tfun := by
    rw [← hpre]
    exact (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hTfun_meas.nullMeasurableSet
  rw [show {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) (1 - p 0)} = Teuc by rfl]
  rw [hvol]
  exact putnam_1998_a6_closed_triangle_volume_fun

private lemma putnam_1998_a6_std_triangle_convex :
    Convex ℝ ({p : EuclideanSpace ℝ (Fin 2) |
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}) := by
  let f0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)
  let f1 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)
  let fs : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := f0 + f1
  have h0 : Convex ℝ (f0 ⁻¹' Ici (0 : ℝ)) :=
    (convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage f0
  have h1 : Convex ℝ (f1 ⁻¹' Ici (0 : ℝ)) :=
    (convex_Ici (𝕜 := ℝ) (0 : ℝ)).linear_preimage f1
  have hs : Convex ℝ (fs ⁻¹' Iic (1 : ℝ)) :=
    (convex_Iic (𝕜 := ℝ) (1 : ℝ)).linear_preimage fs
  convert h0.inter (h1.inter hs) using 1

private lemma putnam_1998_a6_convexHull_standard_subset_triangle :
    convexHull ℝ
        ({(0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 (1 : ℝ),
          EuclideanSpace.single 1 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1} := by
  refine convexHull_min ?_ putnam_1998_a6_std_triangle_convex
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · norm_num
  · constructor
    · rw [EuclideanSpace.single_apply]; norm_num
    · constructor
      · rw [EuclideanSpace.single_apply]; norm_num
      · rw [EuclideanSpace.single_apply, EuclideanSpace.single_apply]; norm_num
  · constructor
    · rw [EuclideanSpace.single_apply]; norm_num
    · constructor
      · rw [EuclideanSpace.single_apply]; norm_num
      · rw [EuclideanSpace.single_apply, EuclideanSpace.single_apply]; norm_num

private lemma putnam_1998_a6_affineMap_image_eq_translate_linear_image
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

private lemma putnam_1998_a6_det_constr_standard
    (A B C : EuclideanSpace ℝ (Fin 2)) :
    let E := EuclideanSpace ℝ (Fin 2)
    let e : Module.Basis (Fin 2) ℝ E := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let L : E →ₗ[ℝ] E := (e.constr ℝ) ![A - B, C - B]
    LinearMap.det L =
      (A 0 - B 0) * (C 1 - B 1) - (C 0 - B 0) * (A 1 - B 1) := by
  intro E e L
  have hL0 : L (e 0) = A - B := by simp [L]
  have hL1 : L (e 1) = C - B := by simp [L]
  have hrepr (x : E) (i : Fin 2) : e.repr x i = x i := by
    change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr x) i = x i
    simp
  have h00 : LinearMap.toMatrix e e L 0 0 = A 0 - B 0 := by
    rw [LinearMap.toMatrix_apply, hL0, hrepr]
    simp
  have h10 : LinearMap.toMatrix e e L 1 0 = A 1 - B 1 := by
    rw [LinearMap.toMatrix_apply, hL0, hrepr]
    simp
  have h01 : LinearMap.toMatrix e e L 0 1 = C 0 - B 0 := by
    rw [LinearMap.toMatrix_apply, hL1, hrepr]
    simp
  have h11 : LinearMap.toMatrix e e L 1 1 = C 1 - B 1 := by
    rw [LinearMap.toMatrix_apply, hL1, hrepr]
    simp
  rw [← LinearMap.det_toMatrix e L, Matrix.det_fin_two]
  rw [h00, h01, h10, h11]

private lemma putnam_1998_a6_triangle_volume_le_abs_det_div_two
    (A B C : EuclideanSpace ℝ (Fin 2)) :
    (volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤
      |(A 0 - B 0) * (C 1 - B 1) - (C 0 - B 0) * (A 1 - B 1)| / 2 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let stdTri : Set E :=
    {p : E | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) (1 - p 0)}
  let stdVerts : Set E := {0, EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)}
  let e : Module.Basis (Fin 2) ℝ E := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L : E →ₗ[ℝ] E := (e.constr ℝ) ![A - B, C - B]
  let F : E →ᵃ[ℝ] E := AffineMap.mk (fun x : E => B + L x) L (by
    intro p v
    simp
    abel)
  have hstd_subset : convexHull ℝ stdVerts ⊆ stdTri := by
    intro x hx
    have hx' := putnam_1998_a6_convexHull_standard_subset_triangle hx
    exact ⟨⟨hx'.1, by nlinarith [hx'.2.1, hx'.2.2]⟩, ⟨hx'.2.1, by nlinarith [hx'.2.2]⟩⟩
  have hF0 : F 0 = B := by simp [F]
  have he0 : (EuclideanSpace.single 0 (1 : ℝ) : E) = e 0 := by
    change (EuclideanSpace.single 0 (1 : ℝ) : E) =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have he1 : (EuclideanSpace.single 1 (1 : ℝ) : E) = e 1 := by
    change (EuclideanSpace.single 1 (1 : ℝ) : E) =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hFe0 : F (EuclideanSpace.single 0 (1 : ℝ) : E) = A := by
    rw [he0]
    simp [F, L]
  have hFe1 : F (EuclideanSpace.single 1 (1 : ℝ) : E) = C := by
    rw [he1]
    simp [F, L]
  have hFverts : F '' stdVerts = ({A, B, C} : Set E) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [stdVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      rcases hy with rfl | rfl | rfl <;> simp [hF0, hFe0, hFe1]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [stdVerts], hFe0⟩
      · exact ⟨0, by simp [stdVerts], hF0⟩
      · exact ⟨EuclideanSpace.single 1 (1 : ℝ), by simp [stdVerts], hFe1⟩
  have hHullImage :
      convexHull ℝ ({A, B, C} : Set E) = F '' convexHull ℝ stdVerts := by
    rw [← hFverts, ← F.image_convexHull]
  have htarget_subset : convexHull ℝ ({A, B, C} : Set E) ⊆ F '' stdTri := by
    rw [hHullImage]
    exact image_mono hstd_subset
  have hstd_vol : volume stdTri = ENNReal.ofReal (1 / 2 : ℝ) := by
    exact putnam_1998_a6_closed_triangle_volume_euclidean
  have hmeasure_image :
      volume (F '' stdTri) = ENNReal.ofReal |LinearMap.det L| * volume stdTri := by
    rw [putnam_1998_a6_affineMap_image_eq_translate_linear_image F stdTri]
    rw [Set.image_add_left]
    rw [MeasureTheory.measure_preimage_add]
    exact Measure.addHaar_image_linearMap volume F.linear stdTri
  have htarget_le :
      volume (convexHull ℝ ({A, B, C} : Set E)) ≤
        ENNReal.ofReal |LinearMap.det L| * volume stdTri := by
    calc
      volume (convexHull ℝ ({A, B, C} : Set E)) ≤ volume (F '' stdTri) :=
        measure_mono htarget_subset
      _ = ENNReal.ofReal |LinearMap.det L| * volume stdTri := hmeasure_image
  have htop :
      ENNReal.ofReal |LinearMap.det L| * volume stdTri ≠ ⊤ := by
    rw [hstd_vol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hdet :
      LinearMap.det L =
        (A 0 - B 0) * (C 1 - B 1) - (C 0 - B 0) * (A 1 - B 1) := by
    simpa [E, e, L] using putnam_1998_a6_det_constr_standard A B C
  have hprod_toReal :
      (ENNReal.ofReal |LinearMap.det L| * volume stdTri).toReal =
        |LinearMap.det L| / 2 := by
    calc
      (ENNReal.ofReal |LinearMap.det L| * volume stdTri).toReal =
          |LinearMap.det L| * (volume stdTri).toReal := by
        exact ENNReal.toReal_ofReal_mul _ _ (abs_nonneg _)
      _ = |LinearMap.det L| / 2 := by
        rw [hstd_vol, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        ring
  calc
    (volume (convexHull ℝ ({A, B, C} : Set E))).toReal ≤
        (ENNReal.ofReal |LinearMap.det L| * volume stdTri).toReal :=
      ENNReal.toReal_mono htop htarget_le
    _ = |LinearMap.det L| / 2 := hprod_toReal
    _ = |(A 0 - B 0) * (C 1 - B 1) - (C 0 - B 0) * (A 1 - B 1)| / 2 := by
      rw [hdet]

private lemma putnam_1998_a6_lattice_eq_orthogonal_of_real_ineq
    (m n d z : ℤ) (p q : ℝ)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hm : p ^ 2 = (m : ℝ)) (hn : q ^ 2 = (n : ℝ))
    (hident : m * n = d ^ 2 + z ^ 2)
    (hineq : (p + q) ^ 2 < 4 * |(d : ℝ)| + 1) :
    m = n ∧ z = 0 := by
  let D : ℤ := |d|
  have hD0_int : (0 : ℤ) ≤ D := by exact abs_nonneg d
  have hD0 : (0 : ℝ) ≤ D := by exact_mod_cast hD0_int
  have hD_cast : (D : ℝ) = |(d : ℝ)| := by simp [D]
  have hD_sq : D ^ 2 = d ^ 2 := by simp [D, sq_abs]
  have hpq0 : 0 ≤ p * q := mul_nonneg hp0 hq0
  have hpq_sq : (p * q) ^ 2 = ((m * n : ℤ) : ℝ) := by
    rw [mul_pow, hm, hn]
    norm_num
  have hD_le_pq : (D : ℝ) ≤ p * q := by
    have hsq : (D : ℝ) ^ 2 ≤ (p * q) ^ 2 := by
      rw [hpq_sq]
      have hz_nonneg : (0 : ℤ) ≤ z ^ 2 := sq_nonneg z
      have hDmn : D ^ 2 ≤ m * n := by nlinarith [hz_nonneg, hident, hD_sq]
      exact_mod_cast hDmn
    have habs : |(D : ℝ)| ≤ |p * q| := sq_le_sq.mp hsq
    simpa [abs_of_nonneg hD0, abs_of_nonneg hpq0] using habs
  have hsum_sq : (p + q) ^ 2 = (m + n : ℤ) + 2 * (p * q) := by
    rw [add_sq, hm, hn]
    norm_num
    ring
  have hS_lt_real : ((m + n : ℤ) : ℝ) < (2 * D : ℤ) + 1 := by
    rw [hsum_sq] at hineq
    rw [← hD_cast] at hineq
    norm_num at hineq ⊢
    nlinarith [hD_le_pq]
  have hS_le_int : m + n ≤ 2 * D := by
    rw [← Int.lt_add_one_iff]
    exact_mod_cast hS_lt_real
  have hS_ge_real : ((2 * D : ℤ) : ℝ) ≤ (m + n : ℤ) := by
    have htwopq_le : 2 * (p * q) ≤ p ^ 2 + q ^ 2 := by
      have hsquares : 0 ≤ (p - q) ^ 2 := sq_nonneg (p - q)
      nlinarith [hsquares]
    norm_num
    nlinarith [htwopq_le, hD_le_pq, hm, hn]
  have hS_ge_int : 2 * D ≤ m + n := by exact_mod_cast hS_ge_real
  have hS : m + n = 2 * D := le_antisymm hS_le_int hS_ge_int
  have hzero : (m - n) ^ 2 + 4 * z ^ 2 = 0 := by
    nlinarith [hident, hD_sq, hS]
  have hzsq : z ^ 2 = 0 := by
    have hz_nonneg : (0 : ℤ) ≤ z ^ 2 := sq_nonneg z
    have hdiff_nonneg : (0 : ℤ) ≤ (m - n) ^ 2 := sq_nonneg (m - n)
    nlinarith [hzero, hz_nonneg, hdiff_nonneg]
  have hdiffsq : (m - n) ^ 2 = 0 := by
    have hz_nonneg : (0 : ℤ) ≤ z ^ 2 := sq_nonneg z
    have hdiff_nonneg : (0 : ℤ) ≤ (m - n) ^ 2 := sq_nonneg (m - n)
    nlinarith [hzero, hz_nonneg, hdiff_nonneg]
  have hz : z = 0 := by exact sq_eq_zero_iff.mp hzsq
  have hmn : m = n := by
    have hdiff : m - n = 0 := sq_eq_zero_iff.mp hdiffsq
    omega
  exact ⟨hmn, hz⟩

/--
Let $A, B, C$ denote distinct points with integer coordinates in $\mathbb R^2$. Prove that if
\[(|AB|+|BC|)^2<8\cdot [ABC]+1\]
then $A, B, C$ are three vertices of a square. Here $|XY|$ is the length of segment $XY$ and $[ABC]$ is the area of triangle $ABC$.
-/
theorem putnam_1998_a6
(A B C : EuclideanSpace ℝ (Fin 2))
(hint : ∀ i : Fin 2, ∃ a b c : ℤ, A i = a ∧ B i = b ∧ C i = c)
(htriangle : A ≠ B ∧ A ≠ C ∧ B ≠ C)
(harea : (dist A B + dist B C) ^ 2 < 8 * (MeasureTheory.volume (convexHull ℝ {A, B, C})).toReal + 1)
(threesquare : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → Prop)
(threesquare_def : threesquare = fun P Q R ↦ dist Q P = dist Q R ∧ ⟪P - Q, R - Q⟫_ℝ = 0)
: (threesquare A B C ∨ threesquare B C A ∨ threesquare C A B) :=
by
  classical
  have _ : A ≠ B := htriangle.1
  clear htriangle
  rcases hint 0 with ⟨a0, b0, c0, hA0, hB0, hC0⟩
  rcases hint 1 with ⟨a1, b1, c1, hA1, hB1, hC1⟩
  let x0 : ℤ := a0 - b0
  let x1 : ℤ := a1 - b1
  let y0 : ℤ := c0 - b0
  let y1 : ℤ := c1 - b1
  let m : ℤ := x0 ^ 2 + x1 ^ 2
  let n : ℤ := y0 ^ 2 + y1 ^ 2
  let d : ℤ := x0 * y1 - y0 * x1
  let z : ℤ := x0 * y0 + x1 * y1
  let p : ℝ := dist A B
  let q : ℝ := dist B C
  have hp0 : 0 ≤ p := dist_nonneg
  have hq0 : 0 ≤ q := dist_nonneg
  have hm_sq : p ^ 2 = (m : ℝ) := by
    dsimp [p, m, x0, x1]
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, hA0, hB0, hA1, hB1, sq]
  have hn_sq : q ^ 2 = (n : ℝ) := by
    dsimp [q, n, y0, y1]
    rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, hB0, hC0, hB1, hC1, sq]
    ring
  have hident : m * n = d ^ 2 + z ^ 2 := by
    dsimp [m, n, d, z, x0, x1, y0, y1]
    ring
  have hdet_real :
      (A 0 - B 0) * (C 1 - B 1) - (C 0 - B 0) * (A 1 - B 1) = (d : ℝ) := by
    dsimp [d, x0, x1, y0, y1]
    simp [hA0, hB0, hC0, hA1, hB1, hC1]
  have hvol_bound :
      (volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤
        |(d : ℝ)| / 2 := by
    simpa [hdet_real] using putnam_1998_a6_triangle_volume_le_abs_det_div_two A B C
  have hineq : (p + q) ^ 2 < 4 * |(d : ℝ)| + 1 := by
    dsimp [p, q]
    nlinarith [harea, hvol_bound]
  have harith := putnam_1998_a6_lattice_eq_orthogonal_of_real_ineq
    m n d z p q hp0 hq0 hm_sq hn_sq hident hineq
  rcases harith with ⟨hmn, hz⟩
  have hpq_sq : p ^ 2 = q ^ 2 := by
    rw [hm_sq, hn_sq, hmn]
  have hpq : p = q := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hpq_sq) with hpq | hpq_neg
    · exact hpq
    · nlinarith [hp0, hq0, hpq_neg]
  have hinner :
      ⟪A - B, C - B⟫_ℝ = (z : ℝ) := by
    dsimp [z, x0, x1, y0, y1]
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_two, hA0, hB0, hC0, hA1, hB1, hC1]
    ring
  have hinner0 : ⟪A - B, C - B⟫_ℝ = 0 := by
    rw [hinner, hz]
    norm_num
  rw [threesquare_def]
  left
  constructor
  · simpa [p, q, dist_comm] using hpq
  · exact hinner0
