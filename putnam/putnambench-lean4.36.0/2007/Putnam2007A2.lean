import Mathlib

open MeasureTheory

open scoped ENNReal

set_option maxHeartbeats 1000000

private abbrev Plane := Fin 2 → ℝ

private def cross (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

private def openStdTriangle : Set Plane :=
  {z | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1}

private lemma convex_openStdTriangle : Convex ℝ openStdTriangle := by
  have h0 : Convex ℝ {z : Plane | 0 < z 0} := by
    simpa using convex_halfSpace_gt (𝕜 := ℝ)
      (LinearMap.isLinear (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)) (0 : ℝ)
  have h1 : Convex ℝ {z : Plane | 0 < z 1} := by
    simpa using convex_halfSpace_gt (𝕜 := ℝ)
      (LinearMap.isLinear (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)) (0 : ℝ)
  have hsum : Convex ℝ {z : Plane | z 0 + z 1 < 1} := by
    simpa using convex_halfSpace_lt (𝕜 := ℝ)
      (LinearMap.isLinear
        ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) +
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))) (1 : ℝ)
  simpa [openStdTriangle, Set.setOf_and] using h0.inter (h1.inter hsum)

private lemma openStdTriangle_image :
    (MeasurableEquiv.finTwoArrow : Plane ≃ᵐ ℝ × ℝ) '' openStdTriangle =
      regionBetween (fun _ : ℝ => 0) (fun x => 1 - x) (Set.Ioc 0 1) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hz with ⟨hz0, hz1, hzsum⟩
    simp only [MeasurableEquiv.finTwoArrow_apply, regionBetween, Set.mem_setOf_eq,
      Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · exact ⟨hz0, by linarith⟩
    · exact ⟨hz1, by linarith⟩
  · intro hp
    refine ⟨![p.1, p.2], ?_, ?_⟩
    · simp only [openStdTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_setOf_eq]
      simp only [regionBetween, Set.mem_setOf_eq, Set.mem_Ioc, Set.mem_Ioo] at hp
      exact ⟨hp.1.1, hp.2.1, by linarith [hp.2.2]⟩
    · simp [MeasurableEquiv.finTwoArrow_apply]

private lemma integral_one_sub_Ioc :
    (∫ x in Set.Ioc (0 : ℝ) 1, (1 - x : ℝ) ∂volume) = (1 / 2 : ℝ) := by
  rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  let F : ℝ → ℝ := fun x => x - x ^ 2 / 2
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, DifferentiableAt ℝ F x := by
    intro x _
    dsimp [F]
    fun_prop
  have hderiv_eq : deriv F = fun x => 1 - x := by
    funext x
    dsimp [F]
    have h : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - x) x := by
      exact ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by norm_num)
    exact h.deriv
  rw [← hderiv_eq]
  have hint : IntervalIntegrable (deriv F) volume (0 : ℝ) 1 := by
    rw [hderiv_eq]
    exact
      (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).sub continuous_id).intervalIntegrable
        (μ := volume) (a := (0 : ℝ)) (b := 1))
  rw [intervalIntegral.integral_deriv_eq_sub hderiv hint]
  norm_num [F]

private lemma volume_openStdTriangle :
    volume openStdTriangle = ENNReal.ofReal (1 / 2 : ℝ) := by
  let e : Plane ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let R : Set (ℝ × ℝ) := regionBetween (fun _ : ℝ => 0) (fun x => 1 - x) (Set.Ioc 0 1)
  have hR : e '' openStdTriangle = R := by
    simpa [e, R] using openStdTriangle_image
  have hRmeas : MeasurableSet R := by
    exact measurableSet_regionBetween measurable_const (by fun_prop) measurableSet_Ioc
  have hpre : e ⁻¹' (e '' openStdTriangle) = openStdTriangle := by
    exact e.toEquiv.preimage_image openStdTriangle
  have hfint : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioc (0 : ℝ) 1) volume := by
    exact integrableOn_const (C := (0 : ℝ)) (s := Set.Ioc (0 : ℝ) 1) (μ := volume)
      (hs := by simp [Real.volume_Ioc])
  have hgint : IntegrableOn (fun x : ℝ => 1 - x) (Set.Ioc (0 : ℝ) 1) volume := by
    exact
      (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).sub continuous_id).integrableOn_Ioc
        (μ := volume) (a := (0 : ℝ)) (b := 1))
  have hfg :
      ∀ x ∈ Set.Ioc (0 : ℝ) 1, (fun _ : ℝ => (0 : ℝ)) x ≤ (fun x : ℝ => 1 - x) x := by
    intro x hx
    simp only
    exact sub_nonneg.mpr hx.2
  have hvolR : volume R = ENNReal.ofReal
      (∫ x in Set.Ioc (0 : ℝ) 1, (1 - x : ℝ) ∂volume) := by
    have h := (volume_regionBetween_eq_integral (μ := volume) (f := fun _ : ℝ => (0 : ℝ))
        (g := fun x : ℝ => 1 - x) (s := Set.Ioc (0 : ℝ) 1)
        hfint hgint measurableSet_Ioc hfg)
    rw [← Measure.volume_eq_prod] at h
    simpa [R, Pi.sub_apply] using h
  calc
    volume openStdTriangle = volume (e ⁻¹' (e '' openStdTriangle)) := by rw [hpre]
    _ = volume (e '' openStdTriangle) := by
      rw [(volume_preserving_finTwoArrow ℝ).measure_preimage]
      exact hRmeas.nullMeasurableSet.congr (by rw [hR])
    _ = volume R := by rw [hR]
    _ = ENNReal.ofReal (1 / 2 : ℝ) := by rw [hvolR, integral_one_sub_Ioc]

private noncomputable def spanMap (u v : Plane) : Plane →ₗ[ℝ] Plane :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight u +
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight v

private lemma spanMap_apply (u v z : Plane) :
    spanMap u v z = z 0 • u + z 1 • v := by
  simp [spanMap]

private noncomputable def openTriangle (p q r : Plane) : Set Plane :=
  (fun z => p + spanMap (q - p) (r - p) z) '' openStdTriangle

private lemma image_translate_linear (p : Plane) (L : Plane →ₗ[ℝ] Plane) (s : Set Plane) :
    (fun z => p + L z) '' s = (fun y => p + y) '' (L '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨L x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

private lemma convex_openTriangle (p q r : Plane) : Convex ℝ (openTriangle p q r) := by
  rw [openTriangle, image_translate_linear p (spanMap (q - p) (r - p)) openStdTriangle]
  exact (convex_openStdTriangle.linear_image (spanMap (q - p) (r - p))).translate p

private lemma openTriangle_subset_of_convex {S : Set Plane} (hS : Convex ℝ S)
    {p q r : Plane} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) :
    openTriangle p q r ⊆ S := by
  intro x hx
  rcases hx with ⟨z, hz, rfl⟩
  rcases hz with ⟨hz0, hz1, hzsum⟩
  let a := z 0
  let b := z 1
  let c := 1 - a - b
  have hc_pos : 0 < c := by dsimp [c, a, b]; linarith
  have hab_pos : 0 < a + b := by dsimp [a, b]; linarith
  have hab_nonneg : 0 ≤ a + b := hab_pos.le
  have hc_nonneg : 0 ≤ c := hc_pos.le
  have hsum : c + (a + b) = 1 := by dsimp [c]; ring
  have hqa_nonneg : 0 ≤ a / (a + b) :=
    div_nonneg (by dsimp [a]; linarith) hab_nonneg
  have hqb_nonneg : 0 ≤ b / (a + b) :=
    div_nonneg (by dsimp [b]; linarith) hab_nonneg
  have hqsum : a / (a + b) + b / (a + b) = 1 := by
    field_simp [hab_pos.ne']
  let w : Plane := (a / (a + b)) • q + (b / (a + b)) • r
  have hw : w ∈ S := by
    exact (segment_subset_iff ℝ).1 (hS.segment_subset hq hr)
      (a / (a + b)) (b / (a + b)) hqa_nonneg hqb_nonneg hqsum
  have hxS : c • p + (a + b) • w ∈ S := by
    exact (segment_subset_iff ℝ).1 (hS.segment_subset hp hw)
      c (a + b) hc_nonneg hab_nonneg hsum
  convert hxS using 1
  ext i
  simp [spanMap_apply, w, a, b, c]
  field_simp [hab_pos.ne']
  ring

private lemma det_spanMap (u v : Plane) : LinearMap.det (spanMap u v) = cross u v := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)) (spanMap u v), Matrix.det_fin_two]
  simp [spanMap, cross]
  ring

private lemma volume_affine_spanMap_image (p u v : Plane) (s : Set Plane) :
    volume ((fun z => p + spanMap u v z) '' s) =
      ENNReal.ofReal |cross u v| * volume s := by
  rw [image_translate_linear p (spanMap u v) s]
  rw [Set.image_add_left]
  rw [MeasureTheory.measure_preimage_add]
  rw [MeasureTheory.Measure.addHaar_image_linearMap]
  rw [det_spanMap]

private lemma volume_openTriangle (p q r : Plane) :
    volume (openTriangle p q r) =
      ENNReal.ofReal |cross (q - p) (r - p)| * ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [openTriangle, volume_affine_spanMap_image, volume_openStdTriangle]

private lemma disjoint_openTriangle_same_base {a b c d : Plane}
    (hc : 0 < cross (c - a) (b - a))
    (hd : 0 < cross (b - a) (d - a)) :
    Disjoint (openTriangle a c b) (openTriangle a b d) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rcases hx1 with ⟨z, hz, rfl⟩
  rcases hz with ⟨hz0, _, _⟩
  rcases hx2 with ⟨w, hw, hxw⟩
  rcases hw with ⟨_, hw1, _⟩
  have horient_left : cross (b - a) ((a + spanMap (c - a) (b - a) z) - a) < 0 := by
    have hcalc : cross (b - a) ((a + spanMap (c - a) (b - a) z) - a) =
        -z 0 * cross (c - a) (b - a) := by
      simp [spanMap_apply, cross]
      ring
    rw [hcalc]
    nlinarith
  have horient_right : 0 < cross (b - a) ((a + spanMap (c - a) (b - a) z) - a) := by
    have hrewrite := congrArg (fun y => cross (b - a) (y - a)) hxw
    change cross (b - a) ((a + spanMap (b - a) (d - a) w) - a) =
        cross (b - a) ((a + spanMap (c - a) (b - a) z) - a) at hrewrite
    rw [← hrewrite]
    have hcalc : cross (b - a) ((a + spanMap (b - a) (d - a) w) - a) =
        w 1 * cross (b - a) (d - a) := by
      simp [spanMap_apply, cross]
      ring
    rw [hcalc]
    nlinarith
  exact not_lt_of_ge horient_right.le horient_left

private lemma ennreal_four_le_half_sum {d1 d2 : ℝ}
    (h1 : 0 < d1) (h2 : 0 < d2) (hsum : 8 ≤ d1 + d2) :
    (4 : ENNReal) ≤ ENNReal.ofReal d1 * ENNReal.ofReal (1 / 2 : ℝ) +
      ENNReal.ofReal d2 * ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [← ENNReal.ofReal_mul h1.le, ← ENNReal.ofReal_mul h2.le]
  rw [← ENNReal.ofReal_add]
  · rw [← ENNReal.ofReal_ofNat 4]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · positivity
  · positivity

private lemma ennreal_four_le_half_single {d : ℝ} (hd : 8 ≤ d) :
    (4 : ENNReal) ≤ ENNReal.ofReal |d| * ENNReal.ofReal (1 / 2 : ℝ) := by
  have hdpos : 0 < d := by nlinarith
  rw [abs_of_pos hdpos]
  rw [← ENNReal.ofReal_mul hdpos.le]
  rw [← ENNReal.ofReal_ofNat 4]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

private lemma convex_set_volume_ge_of_four_points {S : Set Plane} (hS : Convex ℝ S)
    {A B C D : Plane} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hD : D ∈ S)
    (hdet_sum : 8 ≤ cross (C - A) (B - A) + cross (B - A) (D - A)) :
    (4 : ENNReal) ≤ volume S := by
  let d1 := cross (C - A) (B - A)
  let d2 := cross (B - A) (D - A)
  let T1 := openTriangle A C B
  let T2 := openTriangle A B D
  have hT1S : T1 ⊆ S := by
    intro x hx
    exact openTriangle_subset_of_convex hS hA hC hB hx
  have hT2S : T2 ⊆ S := by
    intro x hx
    exact openTriangle_subset_of_convex hS hA hB hD hx
  have hvolT1 : volume T1 = ENNReal.ofReal |d1| * ENNReal.ofReal (1 / 2 : ℝ) := by
    dsimp [T1, d1]
    rw [volume_openTriangle]
  have hvolT2 : volume T2 = ENNReal.ofReal |d2| * ENNReal.ofReal (1 / 2 : ℝ) := by
    dsimp [T2, d2]
    rw [volume_openTriangle]
  by_cases h1 : 0 < d1
  · by_cases h2 : 0 < d2
    · have hdisj : Disjoint T1 T2 := disjoint_openTriangle_same_base h1 h2
      have hnullT2 : NullMeasurableSet T2 volume := by
        dsimp [T2]
        exact (convex_openTriangle A B D).nullMeasurableSet volume
      have hvol_union : volume (T1 ∪ T2) = volume T1 + volume T2 :=
        measure_union₀ hnullT2 hdisj.aedisjoint
      have hsumvol : (4 : ENNReal) ≤ volume T1 + volume T2 := by
        rw [hvolT1, hvolT2, abs_of_pos h1, abs_of_pos h2]
        exact ennreal_four_le_half_sum h1 h2 (by nlinarith [hdet_sum])
      exact hsumvol.trans (by
        rw [← hvol_union]
        exact measure_mono (Set.union_subset hT1S hT2S))
    · have hd1large : 8 ≤ d1 := by nlinarith [hdet_sum]
      have htri : (4 : ENNReal) ≤ volume T1 := by
        rw [hvolT1]
        exact ennreal_four_le_half_single hd1large
      exact htri.trans (measure_mono hT1S)
  · have hd2large : 8 ≤ d2 := by nlinarith [hdet_sum]
    have htri : (4 : ENNReal) ≤ volume T2 := by
      rw [hvolT2]
      exact ennreal_four_le_half_single hd2large
    exact htri.trans (measure_mono hT2S)

private lemma two_le_div_add_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 ≤ x / y + y / x := by
  have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  field_simp [hx.ne', hy.ne']
  nlinarith

private lemma hyperbola_det_sum
    {A B C D : Plane}
    (hA0 : 0 < A 0) (hAxy : A 0 * A 1 = 1)
    (hB0 : B 0 < 0) (hBxy : B 0 * B 1 = 1)
    (hC0 : C 0 < 0) (hCxy : C 0 * C 1 = -1)
    (hD0 : 0 < D 0) (hDxy : D 0 * D 1 = -1) :
    8 ≤ cross (C - A) (B - A) + cross (B - A) (D - A) := by
  have hA1' : A 1 = 1 / A 0 := by
    rw [eq_div_iff hA0.ne']
    nlinarith
  have hB1' : B 1 = -1 / (-B 0) := by
    rw [eq_div_iff]
    · nlinarith
    · linarith
  have hC1' : C 1 = 1 / (-C 0) := by
    rw [eq_div_iff]
    · nlinarith
    · linarith
  have hD1' : D 1 = -1 / D 0 := by
    rw [eq_div_iff hD0.ne']
    nlinarith
  have hAC := two_le_div_add_div hA0 (neg_pos.mpr hC0)
  have hCB := two_le_div_add_div (neg_pos.mpr hC0) (neg_pos.mpr hB0)
  have hBD := two_le_div_add_div (neg_pos.mpr hB0) hD0
  have hAD := two_le_div_add_div hA0 hD0
  simp [cross]
  rw [hA1', hB1', hC1', hD1']
  ring_nf at hAC hCB hBD hAD ⊢
  nlinarith

noncomputable abbrev putnam_2007_a2_solution : ENNReal := 4
-- 4
/--
Find the least possible area of a convex set in the plane that intersects both branches of the hyperbola $xy=1$ and both branches of the hyperbola $xy=-1$. (A set $S$ in the plane is called \emph{convex} if for any two points in $S$ the line segment connecting them is contained in $S$.)
-/
theorem putnam_2007_a2 :
  IsLeast
    {y | ∃ S : Set (Fin 2 → ℝ),
      Convex ℝ S ∧
      (∃ p ∈ S, p 0 > 0 ∧ p 1 > 0 ∧ p 0 * p 1 = 1) ∧
      (∃ p ∈ S, p 0 < 0 ∧ p 1 < 0 ∧ p 0 * p 1 = 1) ∧
      (∃ p ∈ S, p 0 < 0 ∧ p 1 > 0 ∧ p 0 * p 1 = -1) ∧
      (∃ p ∈ S, p 0 > 0 ∧ p 1 < 0 ∧ p 0 * p 1 = -1) ∧
    volume S = y} putnam_2007_a2_solution :=
by
  rw [putnam_2007_a2_solution]
  constructor
  · let S : Set Plane := Set.Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
    refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact convex_Icc _ _
    · refine ⟨![1, 1], ?_, ?_, ?_, ?_⟩ <;> norm_num [S, Set.mem_Icc, Pi.le_def]
    · refine ⟨![-1, -1], ?_, ?_, ?_, ?_⟩ <;> norm_num [S, Set.mem_Icc, Pi.le_def]
    · refine ⟨![-1, 1], ?_, ?_, ?_, ?_⟩ <;> norm_num [S, Set.mem_Icc, Pi.le_def]
    · refine ⟨![1, -1], ?_, ?_, ?_, ?_⟩ <;> norm_num [S, Set.mem_Icc, Pi.le_def]
    · rw [Real.volume_Icc_pi]
      norm_num [S, Fin.prod_univ_two]
  · intro y hy
    rcases hy with ⟨S, hSconv, hAex, hBex, hCex, hDex, hvol⟩
    rcases hAex with ⟨A, hAS, hA0, _, hAxy⟩
    rcases hBex with ⟨B, hBS, hB0, _, hBxy⟩
    rcases hCex with ⟨C, hCS, hC0, _, hCxy⟩
    rcases hDex with ⟨D, hDS, hD0, _, hDxy⟩
    have hdet_sum : 8 ≤ cross (C - A) (B - A) + cross (B - A) (D - A) :=
      hyperbola_det_sum hA0 hAxy hB0 hBxy hC0 hCxy hD0 hDxy
    have hlower : (4 : ENNReal) ≤ volume S :=
      convex_set_volume_ge_of_four_points hSconv hAS hBS hCS hDS hdet_sum
    rwa [hvol] at hlower
