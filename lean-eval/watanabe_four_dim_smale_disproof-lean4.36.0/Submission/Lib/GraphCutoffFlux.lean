-- Adapted from: here:o011
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Submission.Lib.CubicalGraphStokes

/-!
# Cutoffs for collision scales on boxes

If a distance on a sector is a positive smooth unit times a product of radial
coordinates, its logarithm is a smooth function plus a sum of coordinate
logarithms. A normal coefficient of a form which vanishes tangentially on a
face cancels the corresponding pole in the logarithmic derivative.
-/

namespace Submission.Lib.GraphCutoffFlux

open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

variable {n : ℕ}

open Submission.Lib.CubicalGraphStokes

/-- A smooth coefficient zero on a coordinate face grows at most linearly
with distance from that face, uniformly on the closed box. -/
theorem exists_face_bound {a b : Coord n} (i : Fin n) (ha : a i = 0)
    {f : Coord n → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hface : ∀ x ∈ Icc a b, x i = 0 → f x = 0) :
    ∃ C ≥ 0, ∀ x ∈ Icc a b, |f x| ≤ C * x i := by
  obtain ⟨C, hC⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  refine ⟨C, C.2, ?_⟩
  intro x hx
  let y := Function.update x i 0
  have hxi : 0 ≤ x i := ha ▸ hx.1 i
  have hy : y ∈ Icc a b := by
    constructor <;> intro j <;> by_cases h : j = i
    · simpa [y, h] using ha.le
    · simpa [y, h] using hx.1 j
    · simpa [y, h] using hxi.trans (hx.2 i)
    · simpa [y, h] using hx.2 j
  have hdist : dist x y ≤ x i := by
    apply (dist_pi_le_iff hxi).2
    intro j
    by_cases h : j = i
    · simp [y, h, abs_of_nonneg hxi]
    · simpa [y, h] using hxi
  have h := hC.dist_le_mul x hx y hy
  rw [hface y hy (by simp [y]), dist_zero_right, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left hdist C.2)

/-- Logarithm of a product of designated radial coordinates times a smooth unit.
The smooth term is the logarithm of the unit. -/
def sectorLog (S : Finset (Fin n)) (g : Coord n → ℝ) (x : Coord n) : ℝ :=
  g x + ∑ j ∈ S, Real.log (x j)

theorem sectorLog_derivative (S : Finset (Fin n)) {g : Coord n → ℝ} {x : Coord n}
    (hg : DifferentiableAt ℝ g x) (hx : ∀ i ∈ S, x i ≠ 0) (i : Fin n) :
    fderiv ℝ (sectorLog S g) x (coordinateFrame i) = fderiv ℝ g x (coordinateFrame i) +
      if i ∈ S then (x i)⁻¹ else 0 := by
  let proj (j : Fin n) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hd (j) (hj : j ∈ S) : HasFDerivAt (fun y : Coord n ↦ Real.log (y j))
      ((x j)⁻¹ • proj j) x := (proj j).hasFDerivAt.log (hx _ hj)
  have hD := hg.hasFDerivAt.add (HasFDerivAt.fun_sum hd)
  rw [show fderiv ℝ (sectorLog S g) x = _ from hD.fderiv, add_apply, sum_apply]
  congr 1
  simp [proj, coordinateFrame, Pi.single_apply, eq_comm]

private theorem sectorLog_diff {S : Finset (Fin n)} {g : Coord n → ℝ} {x : Coord n}
    (hg : DifferentiableAt ℝ g x) (hx : ∀ i ∈ S, x i ≠ 0) :
    DifferentiableAt ℝ (sectorLog S g) x :=
  hg.fun_add (DifferentiableAt.fun_sum fun j hj ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).differentiableAt.log (hx j hj)))

/-- Contract the derivative of a scalar cutoff with the signed tangential
coefficients of a codimension-one form. -/
def normalFlux (f : Coord n → ℝ) (β : Fin n → Coord n → ℝ) (x : Coord n) : ℝ :=
  ∑ i, fderiv ℝ f x (coordinateFrame i) * β i x

def openBox (a b : Coord n) := Set.pi univ (fun i ↦ Ioo (a i) (b i))

private theorem openBox_subset (a b : Coord n) : openBox a b ⊆ Icc a b :=
  fun _ hx ↦ ⟨fun i ↦ (hx i trivial).1.le, fun i ↦ (hx i trivial).2.le⟩

theorem bounded_sectorLog_flux (S : Finset (Fin n)) {a b : Coord n}
    (ha : ∀ i ∈ S, a i = 0) {g : Coord n → ℝ} (hg : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 g x)
    {β : Fin n → Coord n → ℝ} (hβ : ∀ i, ContDiffOn ℝ 1 (β i) (Icc a b))
    (hface : ∀ i ∈ S, ∀ x ∈ Icc a b, x i = 0 → β i x = 0) :
    ∃ C ≥ 0, ∀ x ∈ openBox a b, |normalFlux (sectorLog S g) β x| ≤ C := by
  have hg' : ContinuousOn (fderiv ℝ g) (Icc a b) :=
    fun x hx ↦ ((hg x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have each (i : Fin n) : ∃ C ≥ 0, ∀ x ∈ openBox a b,
      |fderiv ℝ (sectorLog S g) x (coordinateFrame i) * β i x| ≤ C := by
    have hc : ContinuousOn (fun x ↦ fderiv ℝ g x (coordinateFrame i) * β i x) (Icc a b) :=
      (hg'.clm_apply continuousOn_const).mul (hβ i).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    by_cases hi : i ∈ S
    · obtain ⟨K, hK, hbound⟩ := exists_face_bound i (ha i hi) (hβ i) (hface i hi)
      refine ⟨max 0 M + K, by positivity, ?_⟩
      intro x hx
      have hx' := openBox_subset a b hx
      have hp (j) (hj : j ∈ S) : 0 < x j := ha j hj ▸ (hx j trivial).1
      rw [sectorLog_derivative S ((hg _ hx').differentiableAt one_ne_zero) (fun j hj ↦ (hp j hj).ne') i,
        ite_eq_left hi, add_mul]
      apply (abs_add_le ..).trans
      apply add_le_add ((hM x hx').trans (le_max_right _ _))
      rw [abs_mul, abs_inv, abs_of_pos (hp i hi), inv_mul_eq_div, div_le_iff₀ (hp i hi)]
      exact hbound x hx'
    · refine ⟨max 0 M, le_max_left .., ?_⟩
      intro x hx
      have hx' := openBox_subset a b hx
      have hp (j) (hj : j ∈ S) : 0 < x j := ha j hj ▸ (hx j trivial).1
      rw [sectorLog_derivative S ((hg _ hx').differentiableAt one_ne_zero) (fun j hj ↦ (hp j hj).ne') i,
        ite_eq_right hi, add_zero]
      exact (hM x hx').trans (le_max_right _ _)
  choose C hC hbound using each
  exact ⟨∑ i, C i, Finset.sum_nonneg (fun i _ ↦ hC i), fun x hx ↦
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦ hbound i x hx)⟩

/-- This cutoff tends to one on the interior as the logarithmic threshold
moves toward the collision face. -/
def logCut (m : ℕ) (S : Finset (Fin n)) (g : Coord n → ℝ) (x : Coord n) : ℝ :=
  Real.smoothTransition (m + sectorLog S g x)

private theorem flux_logCut (m : ℕ) (S : Finset (Fin n)) {g : Coord n → ℝ} (β : Fin n → Coord n → ℝ)
    {x : Coord n} (hg : DifferentiableAt ℝ g x) (hx : ∀ i ∈ S, x i ≠ 0) :
    normalFlux (logCut m S g) β x =
      deriv Real.smoothTransition (m + sectorLog S g x) * normalFlux (sectorLog S g) β x := by
  have h := (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt.comp_hasFDerivAt x
    ((sectorLog_diff hg hx).hasFDerivAt.const_add (m : ℝ))
  change HasFDerivAt (logCut m S g) _ x at h
  simp only [normalFlux, h.fderiv, smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _

private theorem smoothTransition_deriv_one {a : ℝ} (h : 1 < a) : deriv Real.smoothTransition a = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 a] (fun _ ↦ (1 : ℝ)) :=
    (lt_mem_nhds h).mono fun _ hy ↦ Real.smoothTransition.one_of_one_le hy.le
  rw [he.deriv_eq, deriv_const]

private theorem smoothTransition_deriv_bounded :
    ∃ C ≥ 0, ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  obtain ⟨K, hK⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    (Real.smoothTransition.contDiff.continuous_deriv (n := ∞) (by simp)).continuousOn
  refine ⟨max 0 K, le_max_left .., fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with h | h
  · have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) :=
      (gt_mem_nhds h).mono fun _ hy ↦ Real.smoothTransition.zero_of_nonpos hy.le
    simp [he.deriv_eq]
  rcases le_or_gt t 1 with h' | h'
  · exact (hK _ ⟨h,h'⟩).trans (le_max_right _ _)
  · simp [smoothTransition_deriv_one h']

/-- The integral of the absolute cutoff error on a sector tends to zero.
The bound comes from the vanishing tangential coefficients at its faces. -/
theorem integrable_logCut_flux_and_limit (S : Finset (Fin n)) {a b : Coord n}
    (ha : ∀ i ∈ S, a i = 0) {g : Coord n → ℝ} (hg : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 g x)
    {β : Fin n → Coord n → ℝ} (hβ : ∀ i, ContDiffOn ℝ 1 (β i) (Icc a b))
    (hface : ∀ i ∈ S, ∀ x ∈ Icc a b, x i = 0 → β i x = 0) :
    (∀ m, IntegrableOn (fun x ↦ |normalFlux (logCut m S g) β x|) (openBox a b)) ∧
      Tendsto (fun m : ℕ ↦ ∫ x in openBox a b, |normalFlux (logCut m S g) β x|) atTop (𝓝 0) := by
  have hO : IsOpen (openBox a b) := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  have hp {x : Coord n} (hx : x ∈ openBox a b) (i : Fin n) (hi : i ∈ S) : 0 < x i :=
    ha i hi ▸ (hx i trivial).1
  have hcf (m : ℕ) (x : Coord n) (hx : x ∈ openBox a b) : ContDiffAt ℝ 1 (logCut m S g) x := by
    have he : ContDiffAt ℝ 1 (sectorLog S g) x :=
      (hg x (openBox_subset a b hx)).add (ContDiffAt.sum fun i hi ↦
        (Real.contDiffAt_log.mpr (hp hx i hi).ne').comp x ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.contDiffAt))
    exact Real.smoothTransition.contDiffAt.comp x (contDiffAt_const.add he)
  have hm (m : ℕ) : ContinuousOn (fun x ↦ |normalFlux (logCut m S g) β x|) (openBox a b) := by
    apply ContinuousOn.abs
    apply continuousOn_finsetSum
    intro i _
    have hder : ContinuousOn (fderiv ℝ (logCut m S g)) (openBox a b) :=
      fun x hx ↦ ((hcf m x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact (hder.clm_apply continuousOn_const).mul
        ((hβ i).continuousOn.mono (openBox_subset a b))
  obtain ⟨M, hM, hbnd⟩ := bounded_sectorLog_flux S ha hg hβ hface
  obtain ⟨K, hK, hd⟩ := smoothTransition_deriv_bounded
  have hbnd' (m : ℕ) : ∀ᵐ x ∂volume.restrict (openBox a b), ‖|normalFlux (logCut m S g) β x|‖ ≤ K * M := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_abs, flux_logCut _ _ _ ((hg _ (openBox_subset a b hx)).differentiableAt one_ne_zero)
      (fun i hi ↦ (hp hx i hi).ne'), abs_mul]
    exact mul_le_mul (hd _) (hbnd _ hx) (abs_nonneg _) hK
  have hlim : ∀ᵐ x ∂volume.restrict (openBox a b), Tendsto (fun m : ℕ ↦ |normalFlux (logCut m S g) β x|) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    have he : ∀ᶠ m : ℕ in atTop, 1 - sectorLog S g x < (m : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with m hm
    rw [flux_logCut _ _ _ ((hg _ (openBox_subset a b hx)).differentiableAt one_ne_zero)
      (fun i hi ↦ (hp hx i hi).ne'), smoothTransition_deriv_one (by linarith), zero_mul, abs_zero]
  have hfin := (measure_mono (μ := (volume : Measure (Coord n))) (openBox_subset a b)).trans_lt
    isCompact_Icc.measure_lt_top
  refine ⟨fun m ↦ Integrable.mono' (integrableOn_const hfin.ne) ((hm m).aestronglyMeasurable hO.measurableSet) (hbnd' m), ?_⟩
  simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ K * M)
    (fun m ↦ (hm m).aestronglyMeasurable hO.measurableSet) (integrableOn_const hfin.ne) hbnd' hlim

/-- Leibniz rule in signed normal coordinates. -/
theorem normalFlux_finsetProd {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → Coord n → ℝ)
    (β : Fin n → Coord n → ℝ) {x : Coord n} (hf : ∀ j ∈ T, DifferentiableAt ℝ (f j) x) :
    normalFlux (fun y ↦ ∏ j ∈ T, f j y) β x =
      ∑ j ∈ T, (∏ l ∈ T.erase j, f l x) * normalFlux (f j) β x := by
  simp only [normalFlux, fderiv_finsetProd hf, sum_apply, smul_apply, smul_eq_mul, Finset.sum_mul,
    mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem differentiableAt_logCut {m : ℕ} {S : Finset (Fin n)} {g : Coord n → ℝ} {x : Coord n}
    (hg : DifferentiableAt ℝ g x) (hx : ∀ i ∈ S, x i ≠ 0) :
    DifferentiableAt ℝ (logCut m S g) x :=
  (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).comp x
    ((sectorLog_diff hg hx).const_add _)

/-- Simultaneous cutoffs can be applied to all the edge lengths and inverse
radii of a sector. The absolute integral of the resulting error tends to
zero. -/
theorem integral_abs_product_flux_tendsto_zero {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (S : ι → Finset (Fin n)) {a b : Coord n}
    (ha : ∀ j ∈ T, ∀ i ∈ S j, a i = 0) (g : ι → Coord n → ℝ)
    (hg : ∀ j ∈ T, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (g j) x)
    {β : Fin n → Coord n → ℝ} (hβ : ∀ i, ContDiffOn ℝ 1 (β i) (Icc a b))
    (hface : ∀ j ∈ T, ∀ i ∈ S j, ∀ x ∈ Icc a b, x i = 0 → β i x = 0) :
    Tendsto (fun m : ℕ ↦ ∫ x in openBox a b,
      |normalFlux (fun y ↦ ∏ j ∈ T, logCut m (S j) (g j) y) β x|) atTop (𝓝 0) := by
  let μ := (volume : Measure (Coord n)).restrict (openBox a b)
  let F (m : ℕ) (j : ι) (x : Coord n) := |normalFlux (logCut m (S j) (g j)) β x|
  have hh (j : ι) (hj : j ∈ T) := integrable_logCut_flux_and_limit (S j) (ha j hj) (hg j hj) hβ (hface j hj)
  have hF (m j) (hj : j ∈ T) : Integrable (F m j) μ := (hh j hj).1 m
  have hlim : Tendsto (fun m ↦ ∑ j ∈ T, ∫ x, F m j x ∂μ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using (tendsto_finsetSum T fun j hj ↦ (hh j hj).2)
  apply squeeze_zero (fun _ ↦ integral_nonneg (fun _ ↦ abs_nonneg _)) _ hlim
  intro m
  rw [← integral_finsetSum T (hF m)]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (integrable_finsetSum T (hF m))
  have hO : IsOpen (openBox a b) := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  filter_upwards [ae_restrict_mem (μ := volume) hO.measurableSet] with x hx
  have hd (j : ι) (hj : j ∈ T) : DifferentiableAt ℝ (logCut m (S j) (g j)) x := by
    apply differentiableAt_logCut ((hg _ hj x (openBox_subset a b hx)).differentiableAt one_ne_zero)
    intro i hi
    exact (show 0 < x i from ha j hj i hi ▸ (hx i trivial).1).ne'
  rw [normalFlux_finsetProd _ _ _ hd]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀ <;> intro l _
  · exact abs_nonneg _
  · rw [logCut, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _

/-- Coefficients of a codimension-one form with the boundary orientation. -/
def normalCoefficients (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    (i : Fin (n+1)) (x : Coord (n+1)) : ℝ :=
  (-1 : ℝ) ^ i.val * A x (i.removeNth coordinateFrame)

theorem extDeriv_cutoff_apply {A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ}
    {f : Coord (n+1) → ℝ} {x : Coord (n+1)} (hf : DifferentiableAt ℝ f x)
    (hA : DifferentiableAt ℝ A x) :
    extDeriv (fun y ↦ f y • A y) x coordinateFrame =
      normalFlux f (normalCoefficients A) x + f x * extDeriv A x coordinateFrame := by
  have h : DifferentiableAt ℝ (fun y ↦ f y • A y) x := hf.smul hA
  rw [extDeriv_apply h, extDeriv_apply hA, normalFlux, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let v := i.removeNth coordinateFrame
  have hi : DifferentiableAt ℝ (fun y ↦ A y v) x :=
    (ContinuousAlternatingMap.apply ℝ _ ℝ v).differentiableAt.comp x hA
  change ((-1 : ℤ) ^ i.val) • fderiv ℝ (fun y ↦ f y * A y v) x (coordinateFrame i) = _
  rw [fderiv_fun_mul hf hi]
  simp only [normalCoefficients, add_apply, smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, v]
  ring

/-- On an integrable end density the same finite product of cutoffs tends
to the unweighted integral. The functions may be the logarithms of the
distances or inverse radii in the original configuration coordinates. -/
theorem integral_cutoffs_tendsto {X ι : Type*} [MeasurableSpace X] [DecidableEq ι] {μ : Measure X}
    (T : Finset ι) (L : ι → X → ℝ) (hL : ∀ j ∈ T, AEStronglyMeasurable (L j) μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun m : ℕ ↦ ∫ x, (∏ j ∈ T, Real.smoothTransition ((m : ℝ) + L j x)) * f x ∂μ)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖) ?_ hf.norm ?_ ?_
  · intro m
    refine (Finset.aestronglyMeasurable_fun_prod (f := fun j x ↦ Real.smoothTransition ((m : ℝ) + L j x)) T fun j hj ↦ ?_).mul hf.aestronglyMeasurable
    exact Real.smoothTransition.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.add (hL j hj))
  · intro m
    apply Eventually.of_forall
    intro x
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    apply Finset.prod_le_one₀ <;> intro j _
    · exact abs_nonneg _
    · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    have hh (j : ι) : ∀ᶠ m : ℕ in atTop, Real.smoothTransition ((m : ℝ) + L j x) = 1 := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 - L j x)] with m hm
      exact Real.smoothTransition.one_of_one_le (by linarith)
    filter_upwards [T.eventually_all.mpr (fun j _ ↦ hh j)] with m hm
    rw [Finset.prod_congr rfl hm]
    simp

/-- Stokes on a coordinate box with an integrable exterior derivative. Its
right-hand side can in particular be the error from differentiating a cutoff. -/
theorem box_stokes (a b : Coord (n+1)) (hab : a ≤ b)
    (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ)
    (hA : ContinuousOn A (Icc a b)) (hd : ∀ x ∈ openBox a b, DifferentiableAt ℝ A x)
    (hi : IntegrableOn (fun x ↦ extDeriv A x coordinateFrame) (openBox a b)) :
    ∑ i : Fin (n+1), (-1 : ℝ) ^ i.val * (faceIntegral a b A i (b i) - faceIntegral a b A i (a i)) =
      ∫ x in openBox a b, extDeriv A x coordinateFrame := by
  classical
  let coeff (i : Fin (n+1)) (x : Coord (n+1)) := A x (i.removeNth coordinateFrame)
  let D (i : Fin (n+1)) (x : Coord (n+1)) := ((-1 : ℝ) ^ i.val) • fderiv ℝ (coeff i) x
  have hc (i) : ContinuousOn (normalCoefficients A i) (Icc a b) :=
    continuousOn_const.mul ((ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).continuous.comp_continuousOn hA)
  have hf {x} (hx : x ∈ openBox a b) (i : Fin (n+1)) : HasFDerivAt (normalCoefficients A i) (D i x) x := by
    have hh : DifferentiableAt ℝ (coeff i) x :=
      (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth coordinateFrame)).differentiableAt.comp x (hd x hx)
    exact hh.hasFDerivAt.const_mul _
  have ho : IsOpen (openBox a b) := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  have hdiv : (fun x ↦ ∑ i, D i x (coordinateFrame i)) =ᵐ[volume.restrict (openBox a b)]
      (fun x ↦ extDeriv A x coordinateFrame) := by
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
    simpa [D, coeff, zsmul_eq_mul] using (extDeriv_apply (hd x hx) coordinateFrame).symm
  have hbox : openBox a b =ᵐ[volume] Icc a b := Measure.univ_pi_Ioo_ae_eq_Icc
  have hi' := (hi.congr_fun_ae hdiv.symm).congr_set_ae hbox.symm
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab (normalCoefficients A) D ∅
    countable_empty hc (fun x hx i ↦ hf hx.1 i) hi'
  change (∫ x in Icc a b, ∑ i, D i x (coordinateFrame i)) = _ at h
  rw [← setIntegral_congr_set hbox, integral_congr_ae hdiv] at h
  simpa only [normalCoefficients, integral_const_mul, ← mul_sub, faceIntegral] using h.symm

end

end Submission.Lib.GraphCutoffFlux
