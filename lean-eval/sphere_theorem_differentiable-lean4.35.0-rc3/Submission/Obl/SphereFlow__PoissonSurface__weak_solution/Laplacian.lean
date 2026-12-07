import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.ChartPDE
import Submission.Obl.SphereFlow__PoissonSurface__weak_solution.Energy

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

open Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity of the local metric trace of a smooth Hessian. -/
lemma continuousOn_lapC (b : Module.Basis (Fin 2) ℝ E)
    {U : Set E} (hU : IsOpen U) {G : E → E →L[ℝ] E →L[ℝ] ℝ} {a : E → ℝ}
    (hG : ContDiffOn ℝ ∞ G U) (ha : ContDiffOn ℝ ∞ a U)
    (hpos : ∀ y ∈ U, PosSymm (G y)) : ContinuousOn (lapC b G a) U := by
  have hgr : ∀ i j, ContinuousOn (fun y => gr b (G y) i j) U := fun i j =>
    (hG.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hgd : ContinuousOn (fun y => gdet b (G y)) U :=
    ((hgr 0 0).mul (hgr 1 1)).sub ((hgr 0 1).mul (hgr 1 0))
  have hp0 : ∀ y ∈ U, 0 < gr b (G y) 0 0 := fun y hy => gr00_pos b _ (hpos y hy)
  have hpd : ∀ y ∈ U, 0 < gdet b (G y) := fun y hy => gdet_pos b _ (hpos y hy)
  have hf0 : ContinuousOn (fun y => fr0 b (G y)) U :=
    ((hgr 0 0).sqrt.inv₀ (fun y hy => (Real.sqrt_pos.mpr (hp0 y hy)).ne')).smul continuousOn_const
  have hf1 : ContinuousOn (fun y => fr1 b (G y)) U :=
    (((hgr 0 0).mul hgd).sqrt.inv₀
      (fun y hy => (Real.sqrt_pos.mpr (mul_pos (hp0 y hy) (hpd y hy))).ne')).smul
        (((hgr 0 0).smul continuousOn_const).sub ((hgr 0 1).smul continuousOn_const))
  have hda := ha.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hdda := hda.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hdG := hG.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hα : ∀ i, ContinuousOn (fun y => fderiv ℝ a y (b i)) U :=
    fun i => hda.continuousOn.clm_apply continuousOn_const
  have hY : ContinuousOn (fun y => sharp b (G y) (fderiv ℝ a y)) U :=
    (((((hgr 1 1).mul (hα 0)).sub ((hgr 0 1).mul (hα 1))).div₀ hgd
      (fun y hy => (hpd y hy).ne')).smul continuousOn_const).add
      (((((hgr 0 0).mul (hα 1)).sub ((hgr 1 0).mul (hα 0))).div₀ hgd
        (fun y hy => (hpd y hy).ne')).smul continuousOn_const)
  have hh : ∀ e : E → E, ContinuousOn e U →
      ContinuousOn (fun y => hterm G a y (sharp b (G y) (fderiv ℝ a y)) (e y)) U := by
    intro e he
    exact (((hdda.continuousOn.clm_apply he).clm_apply he).sub
      (((hdG.continuousOn.clm_apply he).clm_apply he).clm_apply hY)).add
      (continuousOn_const.mul (((hdG.continuousOn.clm_apply hY).clm_apply he).clm_apply he))
  exact (hh _ hf0).add (hh _ hf1)

variable [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The frame formulation of the Laplace operator in the frozen theorem. -/
def IsFrameLaplacian (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (h L : M → ℝ) : Prop :=
  ∀ X Y : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
    ∀ x, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 → inner ℝ (X x) (Y x) = 0 →
      (mvfderiv I (fun y => mvfderiv I h y (X y)) x (X x) - mvfderiv I h x (cov X x (X x))) +
      (mvfderiv I (fun y => mvfderiv I h y (Y y)) x (Y x) - mvfderiv I h x (cov Y x (Y x))) = L x

lemma IsFrameLaplacian.continuous
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hLC : cov.IsLeviCivitaConnection) (hdim : Module.finrank ℝ E = 2)
    {h L : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hL : IsFrameLaplacian cov h L) :
    Continuous L := by
  let b := Module.finBasisOfFinrankEq ℝ E hdim
  apply continuous_iff_continuousAt.mpr
  intro x₀
  have hlc : ContinuousOn (lapC b (Gc I x₀) (h ∘ (extChartAt I x₀).symm))
      (extChartAt I x₀).target :=
    continuousOn_lapC b (isOpen_extChartAt_target x₀) (Gc_contDiffOn x₀)
      (Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contDiffOn_comp_extChartAt_symm
        x₀ hh) (fun y hy => Gc_posSymm hy)
  have heq : EqOn L (fun x => lapC b (Gc I x₀) (h ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ x)) (extChartAt I x₀).source := by
    intro x hx
    obtain ⟨X, Y, hX, hY, hXX, hYY, hXY, hframe⟩ := lap_chart hLC b hx
    exact (hL X Y hX hY x hXX hYY hXY).symm.trans (hframe h hh)
  have hc : ContinuousOn L (extChartAt I x₀).source :=
    (hlc.comp (continuousOn_extChartAt x₀) (extChartAt I x₀).mapsTo).congr heq
  exact hc.continuousAt ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
