import Submission.Obl.Configuration__poweredAngularComparison.FaceExchange
import Submission.Lib.CubicalGraphStokes

/-! The interpolating form in the coordinates used by the configuration integral. -/

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open NormedSpace Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

def chartModel (y : PolarChart) : Model := ((y.1,y.2.2.1,y.2.2.2),y.2.1)
def chartCylinder (y : ℝ × PolarChart) : Cylinder := modelTime y.1 (chartModel y.2)
def pairModel (y : PairChart) : Model := chartModel (pairPolar y)
def pairCylinder (y : ℝ × PairChart) : Cylinder := modelTime y.1 (pairModel y.2)
def pairLift (y : ℝ × PairChart) : ℝ × PolarChart := (y.1,pairPolar y.2)
def pairFlip (y : ℝ × PairChart) : ℝ × PairChart := (y.1,exchange y.2)

theorem smooth_chartModel : ContDiff ℝ ∞ chartModel := by unfold chartModel; fun_prop
theorem smooth_chartCylinder : ContDiff ℝ ∞ chartCylinder := by unfold chartCylinder modelTime chartModel; fun_prop
theorem smooth_pairModel {y : PairChart} (hn : y.2.1 ≠ y.2.2) : ContDiffAt ℝ ∞ pairModel y :=
  smooth_chartModel.contDiffAt.comp y (smoothAt_pairPolar hn)
theorem smooth_pairLift {y : ℝ × PairChart} (hn : y.2.2.1 ≠ y.2.2.2) : ContDiffAt ℝ ∞ pairLift y :=
  contDiffAt_fst.prodMk ((smoothAt_pairPolar hn).comp y contDiffAt_snd)
theorem smooth_pairCylinder {y : ℝ × PairChart} (hn : y.2.2.1 ≠ y.2.2.2) : ContDiffAt ℝ ∞ pairCylinder y :=
  smooth_chartCylinder.contDiffAt.comp y (smooth_pairLift hn)
theorem smooth_pairFlip : ContDiff ℝ ∞ pairFlip := contDiff_fst.prodMk (smooth_exchange.comp contDiff_snd)

theorem pairModel_valid {z : PairChart} (hb : z.1 ∈ square) (hn : z.2.1 ≠ z.2.2) : valid (pairModel z).1 :=
  ⟨hb,norm_nonneg _,(normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hn.symm)⟩

theorem modelPolar_pairModel : modelPolar ∘ pairModel = pairPolar := by
  funext y
  simp [pairModel,chartModel,pairPolar,modelPolar,normalize_normalize]

theorem modelPair_pairModel : modelPair ∘ pairModel = id := by
  funext y
  simp [pairModel,chartModel,pairPolar,modelPair,normalize_normalize,norm_smul_normalize]

theorem pairModel_exchange : pairModel ∘ exchange = modelSwap ∘ pairModel := by
  funext y
  change pairModel (exchange y) = ((_,_,_),((modelPair ∘ pairModel) y).2.2)
  rw [modelPair_pairModel]
  change ((y.1,‖y.2.1-y.2.2‖,normalize (y.2.1-y.2.2)),y.2.2) = _
  rw [← neg_sub y.2.2 y.2.1,norm_neg,normalize_neg]
  rfl

theorem pairCylinder_flip : pairCylinder ∘ pairFlip = cylinderSwap ∘ pairCylinder := by
  funext y
  exact congrArg (modelTime y.1) (congrFun pairModel_exchange y.2)

variable {p : SmoothLoop} (G : DirectionMap p) (w : Propagator p)

def physicalForm : ThreeForm (ℝ × PolarChart) := pull chartCylinder (symmetricForm G w)

theorem physicalForm_smooth {z : ℝ × PolarChart} (hb : z.2.1 ∈ square) (hr : 0 ≤ z.2.2.2.1)
    (hn : z.2.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ (physicalForm G w) z :=
  smoothAt_pull (symmetricForm_regular G w (z := chartCylinder z) ⟨hb,hr,hn⟩).1 smooth_chartCylinder.contDiffAt

theorem physicalForm_pair {z : ℝ × PairChart} (hn : z.2.2.1 ≠ z.2.2.2) :
    ClutchingCylinder.pairForm (physicalForm G w) z = pull pairCylinder (symmetricForm G w) z :=
  pull_compose _ ((smooth_pairLift hn).differentiableAt (by simp)) (smooth_chartCylinder.differentiable (by simp) _)

theorem physicalForm_regular {z : ℝ × PairChart} (hb : z.2.1 ∈ square) (hn : z.2.2.1 ≠ z.2.2.2) :
    ContDiffAt ℝ ∞ (ClutchingCylinder.pairForm (physicalForm G w)) z ∧
      extDeriv (ClutchingCylinder.pairForm (physicalForm G w)) z = 0 := by
  have h := symmetricForm_regular G w (z := pairCylinder z) (pairModel_valid hb hn)
  have hs := smooth_pairCylinder hn
  have hn' : ∀ᶠ y : ℝ × PairChart in 𝓝 z, y.2.2.1 ≠ y.2.2.2 :=
    (isOpen_ne_fun (by fun_prop) (by fun_prop)).mem_nhds hn
  have he : ClutchingCylinder.pairForm (physicalForm G w) =ᶠ[𝓝 z] pull pairCylinder (symmetricForm G w) :=
    hn'.mono fun _ hy ↦ physicalForm_pair G w hy
  exact ⟨(smoothAt_pull h.1 hs).congr_of_eventuallyEq he,he.extDeriv_eq.trans (closed_pull hs h.1 h.2)⟩

theorem physicalForm_symmetric {z : ℝ × PairChart} (hb : z.2.1 ∈ square) (hn : z.2.2.1 ≠ z.2.2.2) :
    pull pairFlip (ClutchingCylinder.pairForm (physicalForm G w)) z =
      ClutchingCylinder.pairForm (physicalForm G w) z := by
  have ha := pairModel_valid hb hn
  rw [pull_eq_of_value pairFlip (physicalForm_pair G w (z := pairFlip z) hn.symm),
    pull_compose _ (smooth_pairFlip.differentiable (by simp) _) ((smooth_pairCylinder (y := pairFlip z) hn.symm).differentiableAt (by simp)),
    pairCylinder_flip,← pull_compose _ ((smooth_pairCylinder hn).differentiableAt (by simp))
      ((smooth_cylinderSwap (z := pairCylinder z) ha.2.2).differentiableAt (by simp)),
    pull_eq_of_value pairCylinder (symmetricForm_swap G w ha),physicalForm_pair G w hn]

private theorem physicalForm_end (t : ℝ) (η : ThreeForm PolarChart)
    (he : ∀ m : Model, valid m.1 → 0 < m.1.2.1 → pull (modelTime t) (symmetricForm G w) m = pull modelPolar η m) :
    ClutchingCylinder.EndTrace (physicalForm G w) t η := by
  intro z hb hn
  have h := smooth_pairModel hn
  have ha := pairModel_valid hb hn
  have hr : 0 < (pairModel z).1.2.1 := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
  have hi : ContDiff ℝ ∞ (Prod.mk t : PairChart → ℝ × PairChart) := contDiff_const.prodMk contDiff_id
  rw [pull_eq_of_value (Prod.mk t) (physicalForm_pair G w (z := (t,z)) hn),
    pull_compose _ (hi.differentiable (by simp) _) ((smooth_pairCylinder (y := (t,z)) hn).differentiableAt (by simp)),
    show pairCylinder ∘ Prod.mk t = modelTime t ∘ pairModel from rfl,
    ← pull_compose _ (h.differentiableAt (by simp)) ((smooth_modelTime t).differentiable (by simp) _),
    pull_eq_of_value pairModel (he _ ha hr),pull_compose _ (h.differentiableAt (by simp))
      ((smooth_modelPolar ha.2.2).differentiableAt (by simp)),modelPolar_pairModel]
  rfl

theorem physicalForm_start : ClutchingCylinder.EndTrace (physicalForm G w) 0 (angularPullback G) :=
  physicalForm_end G w 0 _ (fun _ ha hr ↦ symmetricForm_start G w ha hr)

theorem physicalForm_finish : ClutchingCylinder.EndTrace (physicalForm G w) 1 ((G.degree : ℝ) • w.form) := by
  apply physicalForm_end
  intro m ha hr
  rw [symmetricForm_finish G w ha hr]
  exact (pull_smul modelPolar (fun _ ↦ (G.degree : ℝ)) w.form m).symm

private theorem wedge_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
    (c : ℝ) (B : Fin k → X [⋀^Fin 3]→L[ℝ] ℝ) :
    DiskGraphForms.edgeWedge (fun i ↦ c • B i) = c^k • DiskGraphForms.edgeWedge B := by
  let A := DiskGraphCalculus.edgeWedgeMultilinear (P := X) (k := k)
  have h := A.toMultilinearMap.map_smul_univ (fun _ ↦ c) B
  change DiskGraphForms.edgeWedge (fun i ↦ c • B i) = (∏ _ : Fin k, c) • DiskGraphForms.edgeWedge B at h
  simpa using h

private theorem eval_scaled_edges {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
    (c : ℝ) (F G : Fin k → X [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin k × Fin 3 → X)
    (hf : ∀ e, F e = c • G e) :
    DiskGraphForms.edgeWedge F v = c ^ k * DiskGraphForms.edgeWedge G v := by
  rw [funext hf, wedge_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

theorem density_smul (c : ℝ) (η : ThreeForm PolarChart) (z : Total) :
    density (c • η) z = c^6 * density η z := by
  unfold density
  refine eval_scaled_edges (X := Total) (k := 6) c _ _ _ ?_
  intro i
  ext v
  rfl

theorem comparison_of_ends
    (h : (∫ z in configurations, density (angularPullback G) z) =
      ∫ z in configurations, density ((G.degree : ℝ) • w.form) z) :
    (G.degree : ℝ)^6 * w.integral = pullbackIntegral G := by
  simpa only [density_smul,integral_const_mul,Propagator.integral,pullbackIntegral,angularPullback] using h.symm

end
end Submission.Obl.Configuration__poweredAngularComparison
