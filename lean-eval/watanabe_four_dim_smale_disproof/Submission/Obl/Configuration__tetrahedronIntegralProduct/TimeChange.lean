import Mathlib
import Submission.Lib.TetrahedronIntegral
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.ChartIntegral

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct

open NormedSpace
open scoped ContDiff Topology
open Submission.Lib Submission.Lib.TetrahedronIntegral

noncomputable section

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Change the loop parameter, leaving the framing parameter and the fiber fixed. -/
def changeTime {X : Type*} (φ : ℝ → ℝ) (z : Base × X) : Base × X :=
  ((z.1.1, φ z.1.2), z.2)

theorem contDiff_changeTime {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (@changeTime X φ) := by
  unfold changeTime
  fun_prop

theorem pull_comp_at {f : X → Y} {g : Y → Z} (η : ThreeForm Z) {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pull f (pull g η) x = pull (g ∘ f) η x := by
  unfold pull
  rw [fderiv_comp x hg hf]
  rfl

/-- The polar lift of a pair commutes with all time changes, also on tangent vectors. -/
theorem interior_changeTime (η : ThreeForm PolarChart) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {z : PairChart} (hz : z.2.1 ≠ z.2.2) :
    interior (pull (changeTime φ) η) z = pull (changeTime φ) (interior η) z := by
  let F (y : PairChart) : PolarChart := (y.1, y.2.1, ‖y.2.2 - y.2.1‖,
    normalize (y.2.2 - y.2.1))
  have hF (y : PairChart) (hy : y.2.1 ≠ y.2.2) : DifferentiableAt ℝ F y := by
    have hd : DifferentiableAt ℝ (fun v : PairChart ↦ v.2.2 - v.2.1) y := by fun_prop
    have hn := hd.norm ℝ (sub_ne_zero.mpr hy.symm)
    exact differentiableAt_fst.prodMk ((by fun_prop : DifferentiableAt ℝ (fun v : PairChart ↦ v.2.1) y).prodMk
      (hn.prodMk ((hn.inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm))).smul hd)))
  change pull F (pull (changeTime φ) η) z = pull (changeTime φ) (pull F η) z
  rw [pull_comp_at η (hF z hz) ((contDiff_changeTime hφ).differentiable (by simp) _),
    pull_comp_at η ((contDiff_changeTime hφ).differentiable (by simp) _) (hF _ hz)]
  rfl

/-- A time change in the eighteen ordered coordinates of the integral. -/
def totalTime (φ : ℝ → ℝ) (z : Total) : Total :=
  WithLp.toLp 2 (Function.update (fun i ↦ z i) 1 (φ (z 1)))

theorem totalTime_apply {φ : ℝ → ℝ} (z : Total) (i : Fin 18) :
    totalTime φ z i = if i = 1 then φ (z 1) else z i := by
  by_cases h : i = 1 <;> simp [totalTime, Function.update, h]

theorem contDiff_totalTime {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (totalTime φ) := by
  apply (contDiff_piLp 2).mpr
  intro i
  by_cases h : i = 1 <;> simp only [totalTime_apply, h, ite_true, ite_false] <;> fun_prop

theorem vertex_totalTime (φ : ℝ → ℝ) (z : Total) (i : Fin 4) :
    vertex (totalTime φ z) i = vertex z i := by
  ext j
  change totalTime φ z ⟨2 + 4 * i.val + j.val, _⟩ = _
  rw [totalTime_apply, ite_eq_right (by intro h; have := congrArg Fin.val h; simp at this; omega)]
  rfl

theorem edgeProjection_totalTime (φ : ℝ → ℝ) (e : Fin 6) :
    edgeProjection e ∘ totalTime φ = changeTime φ ∘ edgeProjection e := by
  funext z
  simp [edgeProjection, vertex_totalTime, parameter, totalTime_apply,
    changeTime]

private abbrev basisVector (i : Fin 18) := EuclideanSpace.basisFun (Fin 18) ℝ i

private theorem fderiv_totalTime_basis {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Total)
    (j : Fin 18) :
    fderiv ℝ (totalTime φ) z (basisVector j) =
      (if j = 1 then deriv φ (z 1) else 1) • basisVector j := by
  let proj (i : Fin 18) : Total →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) i
  have hT := (contDiff_totalTime hφ).differentiable (by simp) z
  ext i
  change proj i (fderiv ℝ (totalTime φ) z (basisVector j)) = _
  rw [← ContinuousLinearMap.comp_apply, ← (proj i).fderiv,
    ← fderiv_comp z (proj i).differentiableAt hT]
  by_cases hi : i = 1
  · subst i
    have he : proj 1 ∘ totalTime φ = φ ∘ proj 1 := by
      funext y
      exact (totalTime_apply y 1).trans (ite_eq_left rfl)
    rw [he, fderiv_comp z (hφ.differentiable (by simp) _) (proj 1).differentiableAt,
      (proj 1).fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]
    by_cases hj : j = 1 <;> simp [proj, basisVector, EuclideanSpace.basisFun_apply,
      hj, eq_comm]
  · have he : proj i ∘ totalTime φ = proj i := by
      funext y
      exact (totalTime_apply y i).trans (ite_eq_right hi)
    rw [he, (proj i).fderiv]
    by_cases hj : j = 1
    · subst j
      simp [proj, basisVector, EuclideanSpace.basisFun_apply, hi]
    · simp [hj, proj]

open Set MeasureTheory

/-- Configurations with the loop time restricted to a prescribed subset of the real line. -/
def timeSlab (J : Set ℝ) : Set Total :=
  {z | (z 0 ∈ Icc 0 1 ∧ z 1 ∈ J) ∧ Function.Injective (vertex z)}

theorem timeSlab_unit : timeSlab (Icc 0 1) = configurations := rfl

theorem measurableSet_timeSlab {J : Set ℝ} (hJ : MeasurableSet J) :
    MeasurableSet (timeSlab J) := by
  have hv (i : Fin 4) : Continuous (fun z ↦ vertex z i) := by unfold vertex; fun_prop
  have hne (i j : Fin 4) : MeasurableSet {z : Total | vertex z i ≠ vertex z j} :=
    (isClosed_eq (hv i) (hv j)).isOpen_compl.measurableSet
  have hI : MeasurableSet {z : Total | Function.Injective (vertex z)} := by
    have heq : {z : Total | Function.Injective (vertex z)} =
        ⋂ i : Fin 4, ⋂ j : Fin 4, ⋂ _ : i ≠ j, {z : Total | vertex z i ≠ vertex z j} := by
      ext z
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i j => h.ne, fun h i j e => by_contra fun hn => h i j hn e⟩
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ hne i j
  have hc (i : Fin 18) : Measurable (fun z : Total ↦ z i) := by fun_prop
  exact ((measurableSet_Icc.preimage (hc 0)).inter (hJ.preimage (hc 1))).inter hI

theorem totalTime_injOn {φ : ℝ → ℝ} {J : Set ℝ} (hφ : InjOn φ J) :
    InjOn (totalTime φ) (timeSlab J) := by
  intro z hz y hy he
  ext i
  have h := congrArg (fun v : Total ↦ v i) he
  by_cases hi : i = 1
  · subst i
    exact hφ hz.1.2 hy.1.2 (by simpa [totalTime_apply] using h)
  · simpa [totalTime_apply, hi] using h

theorem image_totalTime (φ : ℝ → ℝ) (J : Set ℝ) :
    totalTime φ '' timeSlab J = timeSlab (φ '' J) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨by simpa [totalTime_apply] using hx.1.1,
      by simpa [totalTime_apply] using (mem_image_of_mem φ hx.1.2)⟩,
      by simpa [funext (vertex_totalTime φ x)] using hx.2⟩
  · rintro ⟨⟨hs, t, ht, htz⟩, hv⟩
    let lift := totalTime (fun _ ↦ t) z
    refine ⟨lift, ⟨⟨by simpa [lift, totalTime_apply] using hs,
      by simpa [lift, totalTime_apply] using ht⟩,
      by simpa [lift, funext (vertex_totalTime (fun _ ↦ t) z)] using hv⟩, ?_⟩
    ext i
    by_cases hi : i = 1 <;> simp [totalTime_apply, lift, hi, htz]

theorem det_fderiv_totalTime {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Total) :
    (fderiv ℝ (totalTime φ) z).det = deriv φ (z 1) := by
  let b := (EuclideanSpace.basisFun (Fin 18) ℝ).toBasis
  let d (j : Fin 18) := if j = 1 then deriv φ (z 1) else 1
  let L := (fderiv ℝ (totalTime φ) z).toLinearMap
  have hdiag : LinearMap.toMatrix b b L = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hj : L (b j) = d j • b j := fderiv_totalTime_basis hφ z j
    rw [hj, map_smul, b.repr_self]
    by_cases hij : i = j <;> simp [hij]
  change LinearMap.det L = _
  rw [← LinearMap.det_toMatrix b, hdiag, Matrix.det_diagonal]
  simp [d]

private theorem time_changed_edges (η : ThreeForm PolarChart) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {z : Total} (hz : Function.Injective (vertex z)) :
    (fun i ↦ pull (edgeProjection i) (interior (pull (changeTime φ) η)) z) =
      fun i ↦ pull (edgeProjection i ∘ totalTime φ) (interior η) z := by
  funext i
  have hsep : (edgeProjection i z).2.1 ≠ (edgeProjection i z).2.2 := by
    apply hz.ne
    fin_cases i <;> decide
  have hEdge : ContDiff ℝ ∞ (edgeProjection i) := by
    delta edgeProjection vertex parameter
    fun_prop
  change (interior (pull (changeTime φ) η) (edgeProjection i z)).compContinuousLinearMap _ = _
  rw [interior_changeTime η hφ hsep]
  change pull (edgeProjection i) (pull (changeTime φ) (interior η)) z = _
  rw [pull_comp_at _ (hEdge.differentiable (by simp) _)
    ((contDiff_changeTime hφ).differentiable (by simp) _), edgeProjection_totalTime]

/-- A time change pulls back each edge form and multiplies the evaluated
top form by the one-dimensional Jacobian of the clock. -/
theorem density_changeTime (η : ThreeForm PolarChart) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {z : Total} (hz : Function.Injective (vertex z)) :
    density (pull (changeTime φ) η) z = deriv φ (z 1) * density η (totalTime φ z) :=
  (Sectors.density_eq_jacobian_mul _ _ ((contDiff_totalTime hφ).differentiable (by simp) z)
    (time_changed_edges η hφ hz)).trans
    (congrArg (fun a : ℝ ↦ a * density η (totalTime φ z)) (det_fderiv_totalTime hφ z))

private theorem jacobian_density {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (η : ThreeForm PolarChart) {z : Total} (hz : Function.Injective (vertex z)) :
    |(fderiv ℝ (totalTime φ) z).det| • density η (totalTime φ z) =
      density (pull (changeTime φ) η) z := by
  rw [density_changeTime η hs hz, det_fderiv_totalTime hs, abs_of_nonneg hm.deriv_nonneg, smul_eq_mul]

/-- Over an interval on which the clock is one-to-one, substitution in the
raw configuration integral is valid for arbitrary polar forms. -/
theorem integral_timeSlab_changeTime (η : ThreeForm PolarChart) {φ : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ φ) (hm : Monotone φ) {J : Set ℝ} (hJ : MeasurableSet J)
    (hi : InjOn φ J) :
    (∫ z in timeSlab J, density (pull (changeTime φ) η) z) =
      ∫ z in timeSlab (φ '' J), density η z := by
  rw [← image_totalTime, integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_timeSlab hJ) (fun x _ ↦ ((contDiff_totalTime hs).differentiable (by simp)
      x).hasFDerivAt.hasFDerivWithinAt) (totalTime_injOn hi)]
  exact setIntegral_congr_fun (measurableSet_timeSlab hJ) fun z hz ↦
    (jacobian_density hs hm η hz.2).symm

theorem integrableOn_timeSlab_changeTime (η : ThreeForm PolarChart) {φ : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ φ) (hm : Monotone φ) {J : Set ℝ} (hJ : MeasurableSet J)
    (hi : InjOn φ J) :
    IntegrableOn (density η) (timeSlab (φ '' J)) ↔
      IntegrableOn (density (pull (changeTime φ) η)) (timeSlab J) := by
  rw [← image_totalTime, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_timeSlab hJ) (fun x _ ↦ ((contDiff_totalTime hs).differentiable (by simp)
      x).hasFDerivAt.hasFDerivWithinAt) (totalTime_injOn hi)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem (measurableSet_timeSlab hJ)] with z hz
  exact jacobian_density hs hm η hz.2

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct
