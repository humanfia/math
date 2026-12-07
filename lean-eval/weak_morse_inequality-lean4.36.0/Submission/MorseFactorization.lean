import Submission.MorseLocal
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open LeanEval.Geometry.WeakMorseInequality
open scoped Interval Manifold ContDiff Topology

namespace Submission

noncomputable section

abbrev AveragedHessianJet
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (order : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin order => E)
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ)

noncomputable def curryIteratedFDerivTwo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (order : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (order + 2) => E) ℝ ≃ₗᵢ[ℝ]
      AveragedHessianJet E order :=
  (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
    (@finSumFinEquiv order 2).symm).trans
      (ContinuousMultilinearMap.currySumEquiv ℝ (Fin order) (Fin 2) E ℝ)

@[simp]
theorem curryIteratedFDerivTwo_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (order : ℕ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin (order + 2) => E) ℝ)
    (derivativeDirections : Fin order → E) (hessianDirections : Fin 2 → E) :
    curryIteratedFDerivTwo (E := E) order A derivativeDirections hessianDirections =
      A (Sum.elim derivativeDirections hessianDirections ∘
        (@finSumFinEquiv order 2).symm) := by
  rfl

noncomputable def averagedHessianJetUncurried
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (order : ℕ) (g : E → ℝ) (center displacement : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (order + 2) => E) ℝ :=
  ∫ t in (0 : ℝ)..1,
    (2 * (1 - t) * t ^ order) •
      iteratedFDeriv ℝ (order + 2) g (center + t • displacement)

noncomputable def averagedHessianJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (order : ℕ) (g : E → ℝ) (center displacement : E) :
    AveragedHessianJet E order :=
  curryIteratedFDerivTwo (E := E) order <|
    averagedHessianJetUncurried order g center displacement

theorem intervalIntegrable_averagedHessianJet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {order : ℕ} {g : E → ℝ} {center displacement : E}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (order + 2) g (center + t • displacement)) :
    IntervalIntegrable
      (fun t : ℝ => (2 * (1 - t) * t ^ order) •
        iteratedFDeriv ℝ (order + 2) g (center + t • displacement))
      MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have hiterated : ContinuousAt
      (fun s : ℝ => iteratedFDeriv ℝ (order + 2) g (center + s • displacement)) t := by
    have hpath : ContinuousAt (fun s : ℝ => center + s • displacement) t := by
      fun_prop
    have houter : ContinuousAt (iteratedFDeriv ℝ (order + 2) g)
        (center + t • displacement) :=
      (hg t (by simpa [Set.uIcc_of_le zero_le_one] using ht)).continuousAt_iteratedFDeriv
        le_rfl
    simpa only [Function.comp_apply] using
      houter.comp' (f := fun s : ℝ => center + s • displacement) hpath
  exact (by fun_prop : ContinuousAt (fun t : ℝ => 2 * (1 - t) * t ^ order) t).smul
    hiterated

theorem averagedHessianJet_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {order : ℕ} {g : E → ℝ} {center displacement : E}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ (order + 2) g (center + t • displacement))
    (derivativeDirections : Fin order → E) (hessianDirections : Fin 2 → E) :
    averagedHessianJet order g center displacement derivativeDirections hessianDirections =
      ∫ t in (0 : ℝ)..1, (2 * (1 - t) * t ^ order) *
        iteratedFDeriv ℝ (order + 2) g (center + t • displacement)
          (Sum.elim derivativeDirections hessianDirections ∘
            (@finSumFinEquiv order 2).symm) := by
  let evaluateDerivative := ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin order => E)
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) derivativeDirections
  let evaluateHessian := ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin 2 => E) ℝ hessianDirections
  let curryMap :=
    (curryIteratedFDerivTwo (E := E) order).toContinuousLinearEquiv.toContinuousLinearMap
  let evaluation := (evaluateHessian.comp evaluateDerivative).comp curryMap
  have hintegrable := intervalIntegrable_averagedHessianJet hg
  change evaluation (∫ t in (0 : ℝ)..1,
    (2 * (1 - t) * t ^ order) •
      iteratedFDeriv ℝ (order + 2) g (center + t • displacement)) = _
  rw [← evaluation.intervalIntegral_comp_comm hintegrable]
  apply intervalIntegral.integral_congr
  intro t ht
  simp [evaluation, evaluateDerivative, evaluateHessian, curryMap]

theorem hasFDerivAt_averagedHessianJet_integrand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {order : ℕ} {g : E → ℝ} {center displacement : E} (t : ℝ)
    (hg : ContDiffAt ℝ ∞ g (center + t • displacement)) :
    HasFDerivAt
      (fun y : E => (2 * (1 - t) * t ^ order) •
        iteratedFDeriv ℝ (order + 2) g (center + t • y))
      ((2 * (1 - t) * t ^ (order + 1)) •
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (order + 3) => E) ℝ)
            (iteratedFDeriv ℝ (order + 3) g (center + t • displacement)))
      displacement := by
  have hiterated : DifferentiableAt ℝ (iteratedFDeriv ℝ (order + 2) g)
      (center + t • displacement) :=
    hg.differentiableAt_iteratedFDeriv
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl (order + 2))
  have hfderiv : fderiv ℝ (iteratedFDeriv ℝ (order + 2) g)
      (center + t • displacement) =
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (order + 3) => E) ℝ)
          (iteratedFDeriv ℝ (order + 3) g (center + t • displacement)) := by
    simpa only [Function.comp_apply, Nat.add_assoc] using
      congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (f := g) (n := order + 2))
        (center + t • displacement)
  have houter : HasFDerivAt (iteratedFDeriv ℝ (order + 2) g)
      ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (order + 3) => E) ℝ)
          (iteratedFDeriv ℝ (order + 3) g (center + t • displacement)))
      (center + t • displacement) := by
    simpa only [hfderiv] using hiterated.hasFDerivAt
  have hpath : HasFDerivAt (fun y : E => center + t • y)
      (t • ContinuousLinearMap.id ℝ E) displacement := by
    simpa using (t • ContinuousLinearMap.id ℝ E).hasFDerivAt.const_add center
  have hcomp := (houter.comp displacement hpath).const_smul
    (2 * (1 - t) * t ^ order)
  apply hcomp.congr_fderiv
  ext direction arguments
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    continuousMultilinearCurryLeftEquiv_apply, ContinuousLinearMap.id_apply]
  rw [ContinuousMultilinearMap.cons_smul]
  simp only [smul_eq_mul]
  ring

theorem curryIteratedFDerivTwo_succ_curryLeft
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (order : ℕ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin (order + 3) => E) ℝ)
    (direction : E) (derivativeDirections : Fin order → E)
    (hessianDirections : Fin 2 → E) :
    (curryIteratedFDerivTwo (E := E) (order + 1) A).curryLeft direction
        derivativeDirections hessianDirections =
      curryIteratedFDerivTwo (E := E) order (A.curryLeft direction)
        derivativeDirections hessianDirections := by
  simp only [ContinuousMultilinearMap.curryLeft_apply, curryIteratedFDerivTwo_apply]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.addCases (m := order) (fun k => ?_) (fun k => ?_) j
    · have hs : (Fin.castAdd 2 k).succ = Fin.castAdd 2 k.succ := by
        apply Fin.ext
        rfl
      conv_lhs => rw [hs]
      simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
        Sum.elim_inl, Fin.cons_succ]
    · have hs : (Fin.natAdd order k).succ = Fin.natAdd (order + 1) k := by
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_natAdd]
        omega
      conv_lhs => rw [hs]
      simp only [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inr, Fin.cons_succ]

noncomputable def radialHessianAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (center displacement : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  ∫ t in (0 : ℝ)..1,
    (1 - t) • iteratedFDeriv ℝ 2 g (center + t • displacement)

noncomputable def normalizedHessianAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (center displacement : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
  2 • radialHessianAverage g center displacement

noncomputable def normalizedHessianAverageBilin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (center displacement : E) : LinearMap.BilinForm ℝ E :=
  (ContinuousLinearMap.coeLM ℝ).comp
    (((continuousMultilinearCurryFin1 ℝ E ℝ).toLinearIsometry.toContinuousLinearMap.comp
      (normalizedHessianAverage g center displacement).curryLeft).toLinearMap)

@[simp]
theorem normalizedHessianAverageBilin_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (center displacement v w : E) :
    normalizedHessianAverageBilin g center displacement v w =
      normalizedHessianAverage g center displacement ![v, w] := by
  simp [normalizedHessianAverageBilin, continuousMultilinearCurryFin1_apply,
    ContinuousMultilinearMap.curryLeft_apply]

theorem intervalIntegrable_radialHessian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {center displacement : E}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 g (center + t • displacement)) :
    IntervalIntegrable
      (fun t : ℝ => (1 - t) • iteratedFDeriv ℝ 2 g (center + t • displacement))
      MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt
    ((fun t : ℝ => 1 - t) •
      fun t : ℝ => iteratedFDeriv ℝ 2 g (center + t • displacement)) t
  have hiterated : ContinuousAt
      (fun s : ℝ => iteratedFDeriv ℝ 2 g (center + s • displacement)) t := by
    have hpath : ContinuousAt (fun s : ℝ => center + s • displacement) t := by
      fun_prop
    have houter : ContinuousAt (iteratedFDeriv ℝ 2 g)
        (center + t • displacement) :=
      (hg t (by simpa [Set.uIcc_of_le zero_le_one] using ht)).continuousAt_iteratedFDeriv
        (k := 2) le_rfl
    simpa only [Function.comp_apply] using
      houter.comp' (f := fun s : ℝ => center + s • displacement) hpath
  exact (by fun_prop : ContinuousAt (fun t : ℝ => 1 - t) t).smul
    hiterated

theorem radialHessianAverage_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {center displacement : E}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 g (center + t • displacement))
    (directions : Fin 2 → E) :
    radialHessianAverage g center displacement directions =
      ∫ t in (0 : ℝ)..1,
        (1 - t) * iteratedFDeriv ℝ 2 g (center + t • displacement) directions := by
  let evaluation := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ directions
  have hintegrable := intervalIntegrable_radialHessian hg
  change evaluation (∫ t in (0 : ℝ)..1,
    (1 - t) • iteratedFDeriv ℝ 2 g (center + t • displacement)) = _
  rw [← evaluation.intervalIntegral_comp_comm hintegrable]
  simp [evaluation]

theorem averagedHessianJet_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {center displacement : E}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 g (center + t • displacement)) :
    averagedHessianJet 0 g center displacement (fun i => Fin.elim0 i) =
      normalizedHessianAverage g center displacement := by
  ext hessianDirections
  rw [averagedHessianJet_apply hg]
  simp only [normalizedHessianAverage, smul_apply]
  rw [radialHessianAverage_apply hg]
  simp only [pow_zero, mul_one]
  rw [two_smul, ← two_mul]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have hindex :
      (Sum.elim (fun i : Fin 0 => Fin.elim0 i) hessianDirections ∘
        (@finSumFinEquiv 0 2).symm) = hessianDirections := by
    funext i
    fin_cases i <;> rfl
  simp only [hindex]
  ring

theorem map_add_eq_add_fderiv_add_radialHessianAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {center displacement : E}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 g (center + t • displacement)) :
    g (center + displacement) = g center + fderiv ℝ g center displacement +
      radialHessianAverage g center displacement ![displacement, displacement] := by
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hg
  rw [radialHessianAverage_apply hg]
  have hdirections : (fun _ : Fin 2 => displacement) = ![displacement, displacement] := by
    funext i
    fin_cases i <;> rfl
  rw [← hdirections]
  simpa [Finset.sum_range_succ, iteratedFDeriv_one_apply] using hTaylor

theorem map_add_eq_add_fderiv_add_normalizedHessianAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {center displacement : E}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 g (center + t • displacement)) :
    g (center + displacement) = g center + fderiv ℝ g center displacement +
      (2 : ℝ)⁻¹ * normalizedHessianAverage g center displacement
        ![displacement, displacement] := by
  rw [map_add_eq_add_fderiv_add_radialHessianAverage hg]
  simp [normalizedHessianAverage]

theorem radialHessianAverage_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (center : E) :
    radialHessianAverage g center 0 =
      (2 : ℝ)⁻¹ • iteratedFDeriv ℝ 2 g center := by
  simp [radialHessianAverage, intervalIntegral.integral_smul_const]
  congr 1
  let primitive : ℝ → ℝ := fun y => y - y * y / 2
  have hderiv : ∀ x : ℝ, HasDerivAt primitive (1 - x) x := by
    intro x
    have h := (hasDerivAt_id x).sub
      (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2)
    have heq : primitive =ᶠ[nhds x]
        (id - fun y : ℝ => ((id : ℝ → ℝ) * (id : ℝ → ℝ)) y / 2) := by
      filter_upwards with y
      simp [primitive]
    apply (h.congr_of_eventuallyEq heq).congr_deriv
    simp only [id_eq, one_mul, mul_one]
    ring
  have hintegrable : IntervalIntegrable (fun x : ℝ => 1 - x)
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => 1 - x)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hintegrable]
  norm_num [primitive]

theorem normalizedHessianAverage_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (center : E) :
    normalizedHessianAverage g center 0 = iteratedFDeriv ℝ 2 g center := by
  rw [normalizedHessianAverage, radialHessianAverage_zero]
  module

theorem continuous_radialHessianAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (center : E) :
    Continuous (radialHessianAverage g center) := by
  have hHessian : Continuous (iteratedFDeriv ℝ 2 g) :=
    (hg.iteratedFDeriv_right (m := 0) (i := 2) le_rfl).continuous
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (Function.uncurry fun (displacement : E) (t : ℝ) =>
    (1 - t) • iteratedFDeriv ℝ 2 g (center + t • displacement))
  fun_prop

theorem continuous_normalizedHessianAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (center : E) :
    Continuous (normalizedHessianAverage g center) := by
  exact (continuous_radialHessianAverage hg center).const_smul 2

theorem continuousOn_radialHessianAverage_of_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {center : E} {radius : ℝ} {U : Set E}
    (hball : Metric.ball center radius ⊆ U)
    (hg : ∀ z ∈ U, ContDiffAt ℝ 2 g z) :
    ContinuousOn (radialHessianAverage g center) (Metric.ball 0 radius) := by
  rw [continuousOn_iff_continuous_restrict]
  let clamp : ℝ → ℝ := fun t => Set.projIcc 0 1 zero_le_one t
  have hclamp : Continuous clamp := by
    exact continuous_subtype_val.comp continuous_projIcc
  let integrand : Metric.ball (0 : E) radius → ℝ →
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ :=
    fun displacement t =>
      (1 - t) • iteratedFDeriv ℝ 2 g (center + clamp t • displacement.1)
  have hpath (displacement : Metric.ball (0 : E) radius) (t : ℝ) :
      center + clamp t • displacement.1 ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Set.projIcc 0 1 zero_le_one t).2.1]
    exact (mul_le_of_le_one_left (norm_nonneg displacement.1)
      (Set.projIcc 0 1 zero_le_one t).2.2).trans_lt
        (by
          have hdisplacement := displacement.2
          rw [Metric.mem_ball, dist_zero_right] at hdisplacement
          exact hdisplacement)
  have hpath_continuous : Continuous
      (fun p : Metric.ball (0 : E) radius × ℝ => center + clamp p.2 • p.1.1) := by
    fun_prop
  have hHessian : Continuous
      (fun p : Metric.ball (0 : E) radius × ℝ =>
        iteratedFDeriv ℝ 2 g (center + clamp p.2 • p.1.1)) := by
    rw [continuous_iff_continuousAt]
    intro p
    have houter : ContinuousAt (iteratedFDeriv ℝ 2 g)
        (center + clamp p.2 • p.1.1) :=
      (hg _ (hpath p.1 p.2)).continuousAt_iteratedFDeriv le_rfl
    exact houter.comp' (f := fun p : Metric.ball (0 : E) radius × ℝ =>
      center + clamp p.2 • p.1.1) hpath_continuous.continuousAt
  have hintegrand : Continuous integrand.uncurry := by
    change Continuous (fun p : Metric.ball (0 : E) radius × ℝ =>
      (1 - p.2) • iteratedFDeriv ℝ 2 g (center + clamp p.2 • p.1.1))
    fun_prop
  have hintegral : Continuous (fun displacement : Metric.ball (0 : E) radius =>
      ∫ t in (0 : ℝ)..1, integrand displacement t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hintegrand 0 1
  apply hintegral.congr
  intro displacement
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le zero_le_one] using ht
  simp only [integrand, clamp, Set.projIcc_of_mem zero_le_one ht']

theorem continuousOn_normalizedHessianAverage_of_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {center : E} {radius : ℝ} {U : Set E}
    (hball : Metric.ball center radius ⊆ U)
    (hg : ∀ z ∈ U, ContDiffAt ℝ 2 g z) :
    ContinuousOn (normalizedHessianAverage g center) (Metric.ball 0 radius) :=
  (continuousOn_radialHessianAverage_of_ball hball hg).const_smul 2

theorem contDiffAt_localRepresentation_of_mem_target
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M) {y : E}
    (hy : y ∈ (extChartAt I x).target) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt I x).symm) y := by
  let x' := (extChartAt I x).symm y
  have hx' : x' ∈ (extChartAt I x).source := (extChartAt I x).symm.map_source hy
  have hxChart : x' ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using hx'
  have hsmooth := hf.smooth.contMDiffAt (x := x')
  rw [contMDiffAt_iff_source_of_mem_source hxChart, I.range_eq_univ,
    contMDiffWithinAt_univ] at hsmooth
  have hright : extChartAt I x x' = y := (extChartAt I x).right_inv hy
  rw [hright] at hsmooth
  exact hsmooth.contDiffAt

theorem exists_chartBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (x : M) :
    ∃ radius : ℝ, 0 < radius ∧
      Metric.ball (extChartAt I x x) radius ⊆ (extChartAt I x).target := by
  exact Metric.isOpen_iff.mp (isOpen_extChartAt_target x) _ (mem_extChartAt_target x)

theorem segment_mem_chartTarget_of_mem_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {center displacement : E} {radius : ℝ} {s : Set E}
    (hball : Metric.ball center radius ⊆ s)
    (hdisplacement : ‖displacement‖ < radius)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    center + t • displacement ∈ s := by
  exact hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg displacement) ht.2).trans_lt hdisplacement)

set_option maxHeartbeats 800000 in
theorem hasFDerivAt_averagedHessianJet_of_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {order : ℕ} {g : E → ℝ} {center displacement : E} {radius : ℝ} {U : Set E}
    (hball : Metric.ball center radius ⊆ U)
    (hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g z)
    (hdisplacement : ‖displacement‖ < radius) :
    HasFDerivAt (averagedHessianJet order g center)
      (averagedHessianJet (order + 1) g center displacement).curryLeft displacement := by
  letI : Nonempty (Fin (order + 2)) := ⟨⟨0, by omega⟩⟩
  letI : Nonempty (Fin (order + 3)) := ⟨⟨0, by omega⟩⟩
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin (order + 2) => E) ℝ) :=
    ContinuousMultilinearMap.normedAddCommGroup'
  letI : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin (order + 2) => E) ℝ) :=
    ContinuousMultilinearMap.normedSpace'
  letI : NormedAddCommGroup (AveragedHessianJet E order) :=
    ContinuousMultilinearMap.normedAddCommGroup'
  letI : NormedSpace ℝ (AveragedHessianJet E order) :=
    ContinuousMultilinearMap.normedSpace'
  let epsilon := (radius - ‖displacement‖) / 2
  have hepsilon : 0 < epsilon := by
    dsimp [epsilon]
    linarith
  let closedDisplacements := Metric.closedBall displacement epsilon
  have hclosed_mem : closedDisplacements ∈ 𝓝 displacement :=
    Metric.closedBall_mem_nhds displacement hepsilon
  have hnorm {y : E} (hy : y ∈ closedDisplacements) : ‖y‖ < radius := by
    have hdist : dist y displacement ≤ epsilon := by
      simpa [closedDisplacements, Metric.mem_closedBall] using hy
    calc
      ‖y‖ = ‖(y - displacement) + displacement‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - displacement‖ + ‖displacement‖ := norm_add_le _ _
      _ = dist y displacement + ‖displacement‖ := by rw [dist_eq_norm]
      _ ≤ epsilon + ‖displacement‖ := by linarith
      _ < radius := by dsimp [epsilon]; linarith
  have hpath {y : E} (hy : y ∈ closedDisplacements) {t : ℝ}
      (ht : t ∈ Set.Icc (0 : ℝ) 1) : center + t • y ∈ U :=
    segment_mem_chartTarget_of_mem_ball hball (hnorm hy) ht
  let F : E → ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin (order + 2) => E) ℝ :=
    fun y t => (2 * (1 - t) * t ^ order) •
      iteratedFDeriv ℝ (order + 2) g (center + t • y)
  let F' : E → ℝ → E →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin (order + 2) => E) ℝ :=
    fun y t => (2 * (1 - t) * t ^ (order + 1)) •
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (order + 3) => E) ℝ)
          (iteratedFDeriv ℝ (order + 3) g (center + t • y))
  have hF_continuous (y : E) (hy : y ∈ closedDisplacements) :
      ContinuousOn (F y) (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have houter : ContinuousAt (iteratedFDeriv ℝ (order + 2) g)
        (center + t • y) :=
      (hg _ (hpath hy ht)).continuousAt_iteratedFDeriv
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl (order + 2))
    have hiterated : ContinuousAt
        (fun s : ℝ => iteratedFDeriv ℝ (order + 2) g (center + s • y)) t :=
      houter.comp' (f := fun s : ℝ => center + s • y) (by fun_prop)
    exact (by fun_prop : ContinuousAt (fun t : ℝ => 2 * (1 - t) * t ^ order) t).smul
      hiterated
  have hF'_continuous (y : E) (hy : y ∈ closedDisplacements) :
      ContinuousOn (F' y) (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have houter : ContinuousAt (iteratedFDeriv ℝ (order + 3) g)
        (center + t • y) :=
      (hg _ (hpath hy ht)).continuousAt_iteratedFDeriv
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl (order + 3))
    have hiterated : ContinuousAt
        (fun s : ℝ => iteratedFDeriv ℝ (order + 3) g (center + s • y)) t :=
      houter.comp' (f := fun s : ℝ => center + s • y) (by fun_prop)
    have hcurried : ContinuousAt
        (fun s : ℝ => (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (order + 3) => E) ℝ)
            (iteratedFDeriv ℝ (order + 3) g (center + s • y))) t := by
      simpa only [Function.comp_apply] using
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (order + 3) => E) ℝ).continuous.continuousAt.comp' hiterated
    exact (by fun_prop : ContinuousAt
      (fun t : ℝ => 2 * (1 - t) * t ^ (order + 1)) t).smul hcurried
  have hF'_continuousOn : ContinuousOn F'.uncurry
      (closedDisplacements ×ˢ Set.Icc (0 : ℝ) 1) := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    apply ContinuousAt.continuousWithinAt
    have houter : ContinuousAt (iteratedFDeriv ℝ (order + 3) g)
        (center + t • y) :=
      (hg _ (hpath hy ht)).continuousAt_iteratedFDeriv
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl (order + 3))
    have hiterated : ContinuousAt
        (fun p : E × ℝ => iteratedFDeriv ℝ (order + 3) g (center + p.2 • p.1))
        (y, t) :=
      houter.comp' (f := fun p : E × ℝ => center + p.2 • p.1) (by fun_prop)
    have hcurried : ContinuousAt
        (fun p : E × ℝ => (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (order + 3) => E) ℝ)
            (iteratedFDeriv ℝ (order + 3) g (center + p.2 • p.1))) (y, t) := by
      simpa only [Function.comp_apply] using
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (order + 3) => E) ℝ).continuous.continuousAt.comp' hiterated
    exact (by fun_prop : ContinuousAt
      (fun p : E × ℝ => 2 * (1 - p.2) * p.2 ^ (order + 1)) (y, t)).smul hcurried
  have hcompact : IsCompact (closedDisplacements ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall displacement epsilon).prod isCompact_Icc
  have hF'_norm_continuousOn : ContinuousOn (fun p : E × ℝ => ‖F'.uncurry p‖)
      (closedDisplacements ×ˢ Set.Icc (0 : ℝ) 1) :=
    by
      change ContinuousOn
        ((fun q : E →L[ℝ] ContinuousMultilinearMap ℝ
          (fun _ : Fin (order + 2) => E) ℝ => ‖q‖) ∘ F'.uncurry) _
      exact (continuous_norm (E := E →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin (order + 2) => E) ℝ)).comp_continuousOn
          hF'_continuousOn
  obtain ⟨bound, hbound⟩ := hcompact.bddAbove_image hF'_norm_continuousOn
  have huIoc : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := by
    simpa only [Set.uIcc_of_le zero_le_one] using
      (Set.uIoc_subset_uIcc : Set.uIoc (0 : ℝ) 1 ⊆ Set.uIcc 0 1)
  have hF_meas : ∀ᶠ y in 𝓝 displacement,
      MeasureTheory.AEStronglyMeasurable (F y)
        (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    filter_upwards [hclosed_mem] with y hy
    have hy_integrable : IntervalIntegrable (F y) MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      simpa only [Set.uIcc_of_le zero_le_one] using hF_continuous y hy
    simpa only [Set.uIoc_of_le zero_le_one] using hy_integrable.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F displacement) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le zero_le_one] using
      hF_continuous displacement (Metric.mem_closedBall_self hepsilon.le)
  have hF'_int : IntervalIntegrable (F' displacement) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le zero_le_one] using
      hF'_continuous displacement (Metric.mem_closedBall_self hepsilon.le)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' displacement)
      (MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    simpa only [Set.uIoc_of_le zero_le_one] using hF'_int.aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1),
      ∀ y ∈ closedDisplacements, ‖F' y t‖ ≤ bound := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
    intro y hy
    change ‖F'.uncurry (y, t)‖ ≤ bound
    exact hbound (Set.mem_image_of_mem (fun p : E × ℝ => ‖F'.uncurry p‖)
      ⟨hy, huIoc ht⟩)
  have h_diff : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1),
      ∀ y ∈ closedDisplacements, HasFDerivAt (fun y => F y t) (F' y t) y := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
    intro y hy
    exact hasFDerivAt_averagedHessianJet_integrand t
      (hg _ (hpath hy (huIoc ht)))
  have hintegral : HasFDerivAt (averagedHessianJetUncurried order g center)
      (∫ t in (0 : ℝ)..1, F' displacement t) displacement :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le'' hclosed_mem hF_meas hF_int
      hF'_meas h_bound intervalIntegrable_const h_diff
  let curryMap :=
    (curryIteratedFDerivTwo (E := E) order).toContinuousLinearEquiv.toContinuousLinearMap
  have hcurried := curryMap.hasFDerivAt.comp displacement hintegral
  apply hcurried.congr_fderiv
  ext direction derivativeDirections hessianDirections
  have hsmooth (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiffAt ℝ (order + 3) g (center + t • displacement) :=
    (hg _ (hpath (Metric.mem_closedBall_self hepsilon.le) ht)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl (order + 3))
  rw [ContinuousMultilinearMap.curryLeft_apply, averagedHessianJet_apply hsmooth]
  let evaluateDirection := ContinuousLinearMap.apply ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin (order + 2) => E) ℝ) direction
  let evaluateArguments := ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin (order + 2) => E) ℝ
      (Sum.elim derivativeDirections hessianDirections ∘
        (@finSumFinEquiv order 2).symm)
  let evaluation := evaluateArguments.comp evaluateDirection
  change evaluation (∫ t in (0 : ℝ)..1, F' displacement t) = _
  rw [← evaluation.intervalIntegral_comp_comm hF'_int]
  apply intervalIntegral.integral_congr
  intro t ht
  change (2 * (1 - t) * t ^ (order + 1)) *
      curryIteratedFDerivTwo (E := E) order
        ((iteratedFDeriv ℝ (order + 3) g (center + t • displacement)).curryLeft direction)
          derivativeDirections hessianDirections = _
  rw [← curryIteratedFDerivTwo_succ_curryLeft]
  rfl

set_option maxHeartbeats 800000 in
theorem contDiffAt_averagedHessianJet_of_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {center displacement : E} {radius : ℝ} {U : Set E}
    (hball : Metric.ball center radius ⊆ U)
    (hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g z)
    (hdisplacement : ‖displacement‖ < radius)
    (order degree : ℕ) :
    ContDiffAt ℝ degree (averagedHessianJet order g center) displacement := by
  induction degree generalizing order with
  | zero =>
      have hzero : ContDiffAt ℝ (0 : ℕ∞ω)
          (averagedHessianJet order g center) displacement := by
        rw [contDiffAt_zero]
        refine ⟨Metric.ball (0 : E) radius,
          Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right]), ?_⟩
        intro y hy
        have hynorm : ‖y‖ < radius := by
          simpa [Metric.mem_ball, dist_zero_right] using hy
        exact (hasFDerivAt_averagedHessianJet_of_ball hball hg
          hynorm).continuousAt.continuousWithinAt
      simpa using hzero
  | succ degree ih =>
      letI : NormedAddCommGroup (AveragedHessianJet E order) :=
        ContinuousMultilinearMap.normedAddCommGroup'
      letI : NormedSpace ℝ (AveragedHessianJet E order) :=
        ContinuousMultilinearMap.normedSpace'
      letI : NormedAddCommGroup (AveragedHessianJet E (order + 1)) :=
        ContinuousMultilinearMap.normedAddCommGroup'
      letI : NormedSpace ℝ (AveragedHessianJet E (order + 1)) :=
        ContinuousMultilinearMap.normedSpace'
      have hsucc : ContDiffAt ℝ ((degree : ℕ∞ω) + 1)
          (averagedHessianJet order g center) displacement := by
        rw [contDiffAt_succ_iff_hasFDerivAt]
        refine ⟨fun y => (averagedHessianJet (order + 1) g center y).curryLeft,
          ⟨Metric.ball (0 : E) radius,
            Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right]), ?_⟩, ?_⟩
        · intro y hy
          have hynorm : ‖y‖ < radius := by
            simpa [Metric.mem_ball, dist_zero_right] using hy
          exact hasFDerivAt_averagedHessianJet_of_ball hball hg hynorm
        · have hjet := ih (order + 1)
          let curryEquiv := continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (order + 1) => E)
            (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ)
          have hcomp := curryEquiv.contDiff.comp_contDiffAt displacement hjet
          apply hcomp.congr_of_eventuallyEq
          filter_upwards with y
          rfl
      simpa only [Nat.cast_add, Nat.cast_one] using hsucc

theorem contDiffAt_infty_averagedHessianJet_of_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {center displacement : E} {radius : ℝ} {U : Set E}
    (hball : Metric.ball center radius ⊆ U)
    (hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g z)
    (hdisplacement : ‖displacement‖ < radius) (order : ℕ) :
    ContDiffAt ℝ ∞ (averagedHessianJet order g center) displacement := by
  rw [contDiffAt_infty]
  intro degree
  exact contDiffAt_averagedHessianJet_of_ball hball hg hdisplacement order degree

theorem contDiffOn_infty_normalizedHessianAverage_of_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {center : E} {radius : ℝ} {U : Set E}
    (hball : Metric.ball center radius ⊆ U)
    (hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g z) :
    ContDiffOn ℝ ∞ (normalizedHessianAverage g center) (Metric.ball 0 radius) := by
  intro displacement hdisplacement
  have hnorm : ‖displacement‖ < radius := by
    simpa [Metric.mem_ball, dist_zero_right] using hdisplacement
  have hjet := contDiffAt_infty_averagedHessianJet_of_ball hball hg hnorm 0
  let emptyDirections : Fin 0 → E := fun i => Fin.elim0 i
  let evaluateEmpty := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E)
    (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ) emptyDirections
  have hevaluated : ContDiffAt ℝ ∞
      (evaluateEmpty ∘ averagedHessianJet 0 g center) displacement :=
    evaluateEmpty.contDiff.comp_contDiffAt displacement hjet
  have heq : normalizedHessianAverage g center =ᶠ[𝓝 displacement]
      evaluateEmpty ∘ averagedHessianJet 0 g center := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hdisplacement] with y hy
    symm
    apply averagedHessianJet_zero
    intro t ht
    exact (hg _ (segment_mem_chartTarget_of_mem_ball hball
      (by simpa [Metric.mem_ball, dist_zero_right] using hy) ht)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  exact (hevaluated.congr_of_eventuallyEq heq).contDiffWithinAt

set_option backward.isDefEq.respectTransparency false in
theorem fderiv_localRepresentation_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {x : M}
    (hx : IsCriticalPoint I f x) :
    fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 := by
  have hmdiff : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) f x :=
    hf.smooth.mdifferentiableAt (by simp)
  rw [IsCriticalPoint, mfderiv, if_pos hmdiff] at hx
  have hx' : fderivWithin ℝ (writtenInExtChartAt I (modelWithCornersSelf ℝ ℝ) x f)
      (Set.range I) (extChartAt I x x) = 0 := by
    ext v
    have hv := congrArg (fun L ↦ (tangentSpaceCastModel (modelWithCornersSelf ℝ ℝ) (f x))
      (L ((tangentSpaceCastModel I x).symm v))) hx
    simpa using hv
  simpa [writtenInExtChartAt, I.range_eq_univ, fderivWithin_univ] using hx'

theorem exists_local_secondOrder_factorization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {x : M}
    (hx : IsCriticalPoint I f x) :
    ∃ radius : ℝ, 0 < radius ∧
      Metric.ball (extChartAt I x x) radius ⊆ (extChartAt I x).target ∧
      ∀ displacement : E, ‖displacement‖ < radius →
        f ((extChartAt I x).symm (extChartAt I x x + displacement)) = f x +
          radialHessianAverage (f ∘ (extChartAt I x).symm)
            (extChartAt I x x) displacement ![displacement, displacement] := by
  obtain ⟨radius, hradius, hball⟩ := exists_chartBall (I := I) x
  refine ⟨radius, hradius, hball, ?_⟩
  intro displacement hdisplacement
  have hsmooth (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm)
        (extChartAt I x x + t • displacement) :=
    (contDiffAt_localRepresentation_of_mem_target hf x
      (segment_mem_chartTarget_of_mem_ball hball hdisplacement ht)).of_le
        (WithTop.coe_le_coe.mpr le_top)
  have hfactor := map_add_eq_add_fderiv_add_radialHessianAverage hsmooth
  rw [fderiv_localRepresentation_eq_zero hf hx] at hfactor
  simpa [Function.comp_apply, extChartAt_to_inv] using hfactor

theorem exists_local_normalized_secondOrder_factorization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {x : M}
    (hx : IsCriticalPoint I f x) :
    ∃ radius : ℝ, 0 < radius ∧
      Metric.ball (extChartAt I x x) radius ⊆ (extChartAt I x).target ∧
      ∀ displacement : E, ‖displacement‖ < radius →
        f ((extChartAt I x).symm (extChartAt I x x + displacement)) = f x +
          (2 : ℝ)⁻¹ * normalizedHessianAverage (f ∘ (extChartAt I x).symm)
            (extChartAt I x x) displacement ![displacement, displacement] := by
  obtain ⟨radius, hradius, hball⟩ := exists_chartBall (I := I) x
  refine ⟨radius, hradius, hball, ?_⟩
  intro displacement hdisplacement
  have hsmooth (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm)
        (extChartAt I x x + t • displacement) :=
    (contDiffAt_localRepresentation_of_mem_target hf x
      (segment_mem_chartTarget_of_mem_ball hball hdisplacement ht)).of_le
        (WithTop.coe_le_coe.mpr le_top)
  have hfactor := map_add_eq_add_fderiv_add_normalizedHessianAverage hsmooth
  rw [fderiv_localRepresentation_eq_zero hf hx] at hfactor
  simpa [Function.comp_apply, extChartAt_to_inv] using hfactor

theorem exists_chartBall_continuousOn_normalizedHessianAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M) :
    ∃ radius : ℝ, 0 < radius ∧
      Metric.ball (extChartAt I x x) radius ⊆ (extChartAt I x).target ∧
      ContinuousOn
        (normalizedHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x))
        (Metric.ball 0 radius) := by
  obtain ⟨radius, hradius, hball⟩ := exists_chartBall (I := I) x
  refine ⟨radius, hradius, hball,
    continuousOn_normalizedHessianAverage_of_ball hball ?_⟩
  intro z hz
  exact (contDiffAt_localRepresentation_of_mem_target hf x hz).of_le
    (WithTop.coe_le_coe.mpr le_top)

theorem exists_chartBall_contDiffOn_zero_normalizedHessianAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M) :
    ∃ radius : ℝ, 0 < radius ∧
      Metric.ball (extChartAt I x x) radius ⊆ (extChartAt I x).target ∧
      ContDiffOn ℝ 0
        (normalizedHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x))
        (Metric.ball 0 radius) := by
  obtain ⟨radius, hradius, hball, hcontinuous⟩ :=
    exists_chartBall_continuousOn_normalizedHessianAverage hf x
  exact ⟨radius, hradius, hball, contDiffOn_zero.mpr hcontinuous⟩

theorem exists_chartBall_contDiffOn_infty_normalizedHessianAverage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M) :
    ∃ radius : ℝ, 0 < radius ∧
      Metric.ball (extChartAt I x x) radius ⊆ (extChartAt I x).target ∧
      ContDiffOn ℝ ∞
        (normalizedHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x))
        (Metric.ball 0 radius) := by
  obtain ⟨radius, hradius, hball⟩ := exists_chartBall (I := I) x
  refine ⟨radius, hradius, hball,
    contDiffOn_infty_normalizedHessianAverage_of_ball hball ?_⟩
  intro z hz
  exact contDiffAt_localRepresentation_of_mem_target hf x hz

theorem radialHessianAverage_localRepresentation_symmetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M)
    {displacement : E}
    (hsegment : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      extChartAt I x x + t • displacement ∈ (extChartAt I x).target)
    (v w : E) :
    radialHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x)
        displacement ![v, w] =
      radialHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x)
        displacement ![w, v] := by
  have hsmooth (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm)
        (extChartAt I x x + t • displacement) :=
    (contDiffAt_localRepresentation_of_mem_target hf x (hsegment t ht)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  rw [radialHessianAverage_apply hsmooth, radialHessianAverage_apply hsmooth]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  congr 1
  apply ((hsmooth t (by simpa [Set.uIcc_of_le zero_le_one] using ht)).isSymmSndFDerivAt ?_).iteratedFDeriv_cons
  rw [minSmoothness_of_isRCLikeNormedField]

theorem normalizedHessianAverage_localRepresentation_symmetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) (x : M)
    {displacement : E}
    (hsegment : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      extChartAt I x x + t • displacement ∈ (extChartAt I x).target)
    (v w : E) :
    normalizedHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x)
        displacement ![v, w] =
      normalizedHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x)
        displacement ![w, v] := by
  simp only [normalizedHessianAverage, smul_apply]
  rw [radialHessianAverage_localRepresentation_symmetric hf x hsegment v w]

theorem radialHessianAverage_localRepresentation_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) :
    radialHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x) 0 =
      (2 : ℝ)⁻¹ • localHessian I f x := by
  exact radialHessianAverage_zero _ _

theorem normalizedHessianAverage_localRepresentation_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) :
    normalizedHessianAverage (f ∘ (extChartAt I x).symm) (extChartAt I x x) 0 =
      localHessian I f x := by
  exact normalizedHessianAverage_zero _ _

theorem normalizedHessianAverageBilin_localRepresentation_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) :
  normalizedHessianAverageBilin (f ∘ (extChartAt I x).symm)
      (extChartAt I x x) 0 = localHessianBilin I f x := by
  ext v w
  rw [normalizedHessianAverageBilin_apply, localHessianBilin_apply,
    normalizedHessianAverage_localRepresentation_zero]

end

end Submission
