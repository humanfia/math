-- Adapted from this LOT tree, o058/x0146 at fb4a70a, PhysicalWeakGraph.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CappedCylinder
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalObservation
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.WeakGraph
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowHolder

/-! # Strong physical monopole trajectories from the weak bounded-spinor equation -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalWeakGraph

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open MeasureTheory Filter Set UniformSpace SpectralBands HessianGradient CappedSource
open scoped Manifold ContDiff Topology ENNReal NNReal GraphHilbert VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {base : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ base.spinor) (r τ : ℝ)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat] using congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞)) h

/-- Simultaneous L² and L⁴ limits of finite graph fields agree as physical sections. -/
theorem identify {w : ℕ → GraphHilbert.Space (operator g hu r τ)}
    {y : SectionL2 g} {z : Lp Variation 4 g.vol}
    (h₂ : Tendsto (fun n => graphValue g hu r τ (w n)) atTop (𝓝 y))
    (h₄ : Tendsto (fun n => graphL4 g hu r τ (w n)) atTop (𝓝 z)) :
    (fun x => y x) =ᵐ[g.vol] fun x => fiberEquiv (z x) := by
  obtain ⟨φ,hφ,hj⟩ := (tendstoInMeasure_of_tendsto_Lp h₂).exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,hl⟩ := (tendstoInMeasure_of_tendsto_Lp (h₄.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have ae := ae_all_iff.mpr (fun n => PhysicalSource.graph_field_ae g hu r τ (w n))
  filter_upwards [hj,hl,ae] with x h₂ h₄ e
  apply tendsto_nhds_unique (h₂.comp hψ.tendsto_atTop)
  exact (fiberEquiv.continuous.continuousAt.tendsto.comp h₄).congr fun n => (e (φ (ψ n))).symm

omit [FiniteDimensional ℝ E] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem pair_holder {S : ℝ≥0} (u : cap g.vol S) (z : Lp Variation 4 g.vol)
    (eq : (fun x => u.val x) =ᵐ[g.vol] fun x => fiberEquiv (z x)) :
    pair g.vol S u u.val = (quadraticFiber.holderL g.vol 4 4 2) z z := by
  apply Lp.ext
  filter_upwards [pair_ae g.vol S u u.val,quadraticFiber.coeFn_holder (r := 2) z z,eq] with x hp hq he
  simp only [hp,he,ContinuousLinearEquiv.symm_apply_apply]
  exact hq.symm

/-- Every bounded-spinor physical weak solution for a Lipschitz external source
has a continuous spatial graph representative and solves the strong cylinder equation. -/
theorem recover (S : ℝ≥0) (u : C(ℝ,cap g.vol S)) (p : C(ℝ,SectionL2 g)) {D : ℝ≥0} (hp : LipschitzWith D p)
    (weak : ∀ w t, HasDerivAt (fun s => inner ℝ (graphValue g hu r τ w) (u s).val)
      (-(inner ℝ (graphAction g hu r τ w) (u t).val +
        inner ℝ (graphValue g hu r τ w) (pair g.vol S (u t) (u t).val + p t))) t) :
    ∃ v : C(ℝ,GraphHilbert.Space (operator g hu r τ)),
      (∀ t, graphValue g hu r τ (v t) = (u t).val) ∧
      ∀ t, HasDerivAt (fun s => graphValue g hu r τ (v s))
        (-(graphAction g hu r τ (v t)+(graphBilinear g hu r τ quadraticFiber (v t) (v t)+p t))) t := by
  let A := operator g hu r τ
  let F := physicalEquiv g
  let L := graphL4 g hu r τ
  let B := quadraticFiber.holderL g.vol 4 4 2
  let X : C(ℝ,SectionL2 g) := ⟨fun t => (u t).val,continuous_subtype_val.comp u.continuous⟩
  let f : C(ℝ,SectionL2 g) := ⟨fun t => pair g.vol S (u t) (u t).val+p t,
    ((continuous_quadratic g.vol S).comp u.continuous).add p.continuous⟩
  obtain ⟨b⟩ := hessian_resolution_of_weak_eigen g hu r τ
    (fun e _ he => weakEigen_smooth_rep g r base τ e hu he)
  have ode : SpectralShell.Equation b F X f := by
    intro i t
    let w := GraphHilbert.testGraph A (b.vector i)
    have inc : graphValue g hu r τ w = F (b.basis i) := by
      change F (GraphHilbert.inclusion A (GraphHilbert.testGraph A (b.vector i))) = _
      exact congrArg F ((GraphHilbert.inclusion_testGraph ..).trans (b.included i))
    have act : graphAction g hu r τ w = b.value i • F (b.basis i) := by
      change F (GraphHilbert.action A (GraphHilbert.testGraph A (b.vector i))) = _
      rw [GraphHilbert.action_testGraph,b.eigen,Completion.coe_smul,map_smul]
      exact congrArg (fun z => b.value i • F z) (b.included i)
    have d := weak w t
    rw [act,real_inner_smul_left,inc] at d
    apply d.congr_deriv
    change -(_ + _) = -(b.value i * inner ℝ (F (b.basis i)) (u t).val) -
      inner ℝ (F (b.basis i)) (pair g.vol S (u t) (u t).val + p t)
    ring
  obtain ⟨C,hC,interp⟩ := MonopoleCompact.graph_interpolation g hu r τ
  have interp' (w : GraphHilbert.Space A) : ‖L w‖^4 ≤ C*‖GraphHilbert.inclusion A w‖*‖w‖^3 := by
    have h := interp w
    change ‖L w‖^4 ≤ C*‖F (GraphHilbert.inclusion A w)‖*‖w‖^3 at h
    simpa only [F.norm_map] using h
  have fmod (R : ℝ) (hR : 0 ≤ R) : ∃ C ≥ (0:ℝ), ∀ s t, |s| ≤ R → |t| ≤ R → |t-s| ≤ 1 →
      ‖f t-f s‖ ≤ C*|t-s|^(1/8:ℝ) := by
    obtain ⟨z,U,hU,hz,hd,hlim⟩ := LocalObservation.on_slab b F L hC interp' X f ode R hR
    have nonlinear (t : ℝ) (ht : |t| ≤ R) : pair g.vol S (u t) (u t).val = B (z t) (z t) := by
      apply pair_holder g
      exact identify g hu r τ (SpectralSeries.physical_limit b F (X t)) (hlim t ht)
    refine ⟨‖B‖*(2*U)*U+D,by positivity,?_⟩
    intro s t hs ht small
    have hb : ‖B (z t) (z t)-B (z s) (z s)‖ ≤ ‖B‖*(2*U)*(U*|t-s|^(1/8:ℝ)) := by
      apply (FlowHolder.quadratic_difference B _ _).trans
      apply mul_le_mul _ (hd s t) (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith only [hz s,hz t]) (norm_nonneg B)
    have htau : |t-s| ≤ |t-s|^(1/8:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge_of_imp
        (abs_nonneg (t-s)) small (by norm_num : (1/8:ℝ) ≤ 1) (by norm_num)
    have bp : ‖p t-p s‖ ≤ D*|t-s|^(1/8:ℝ) := (show ‖p t-p s‖ ≤ D*|t-s| by
      simpa only [dist_eq_norm,Real.norm_eq_abs] using hp.dist_le_mul t s).trans
        (mul_le_mul_of_nonneg_left htau D.property)
    have e : f t-f s = (B (z t) (z t)-B (z s) (z s)) + (p t-p s) := by
      change pair g.vol S (u t) (u t).val+p t-(pair g.vol S (u s) (u s).val+p s) = _
      rw [nonlinear t ht,nonlinear s hs]
      abel
    rw [e]
    linarith only [norm_add_le (B (z t) (z t)-B (z s) (z s)) (p t-p s),hb,bp]
  obtain ⟨v,hv,flow⟩ := WeakGraph.strong b F (operator_symmetric g hu r τ) X f ode
    (by norm_num : (0:ℝ) < 1/8) fmod
  have jv (t) : graphValue g hu r τ (v t) = (u t).val := hv t
  refine ⟨v,jv,fun t => ?_⟩
  have prod : pair g.vol S (u t) (u t).val = graphBilinear g hu r τ quadraticFiber (v t) (v t) := by
    apply pair_holder g (u t) (L (v t))
    rw [← jv]
    exact PhysicalSource.graph_field_ae g hu r τ (v t)
  have d := flow t
  change HasDerivAt (fun s => (u s).val) (-(graphAction g hu r τ (v t)+(pair g.vol S (u t) (u t).val+p t))) t at d
  simpa only [jv,← prod] using! d

/-- A family of perturbed monopole cylinders with bounded spinor, locally bounded
space-time mass and vanishing local L² defects has a graph-continuous strong solution
as its compact-time physical limit. -/
theorem compact_strong (S : ℝ≥0) (p : C(ℝ,SectionL2 g)) {D : ℝ≥0} (hp : LipschitzWith D p)
    (x : ℕ → C(ℝ,GraphHilbert.Space (operator g hu r τ))) (v : ℕ → C(ℝ,SectionL2 g))
    (dx : ∀ n t, HasDerivAt (fun s => graphValue g hu r τ (x n s)) (v n t) t)
    (spin : ∀ n t, graphValue g hu r τ (x n t) ∈ cap g.vol S)
    (mass : ∀ a b : ℝ, a ≤ b → ∃ C, ∀ n, (∫ t in a..b, ‖graphValue g hu r τ (x n t)‖^2) ≤ C)
    (small : ∀ a b : ℝ, a ≤ b → Tendsto (fun n => ∫ t in a..b, ‖v n t +
      (graphAction g hu r τ (x n t)+(graphBilinear g hu r τ quadraticFiber (x n t) (x n t)+p t))‖^2)
      atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : C(ℝ,GraphHilbert.Space (operator g hu r τ))), StrictMono φ ∧
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n t => graphValue g hu r τ (x (φ n) t))
        (fun t => graphValue g hu r τ (w t)) atTop K) ∧ (∀ t, graphValue g hu r τ (w t) ∈ cap g.vol S) ∧
      ∀ t, HasDerivAt (fun s => graphValue g hu r τ (w s))
        (-(graphAction g hu r τ (w t)+(graphBilinear g hu r τ quadraticFiber (w t) (w t)+p t))) t := by
  let J := graphValue g hu r τ
  let T := graphAction g hu r τ
  let B := graphBilinear g hu r τ quadraticFiber
  let e (n : ℕ) : C(ℝ,SectionL2 g) := ⟨fun t => v n t+(T (x n t)+(B (x n t) (x n t)+p t)),
    (v n).continuous.add ((T.continuous.comp (x n).continuous).add
      (((B.continuous.comp (x n).continuous).clm_apply (x n).continuous).add p.continuous))⟩
  have graph (w) : ‖w‖^2 = ‖J w‖^2+‖T w‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using physical_graph_inner g hu r τ w w
  have eq (n t) : v n t = -(T (x n t) + (pair g.vol S ⟨J (x n t),spin n t⟩ (J (x n t))+p t))+e n t := by
    have quad : pair g.vol S ⟨J (x n t),spin n t⟩ (J (x n t)) = B (x n t) (x n t) :=
      pair_holder g ⟨J (x n t),spin n t⟩ (graphL4 g hu r τ (x n t)) (PhysicalSource.graph_field_ae g hu r τ _)
    rw [quad]
    change _ = -_+(v n t+_)
    abel
  obtain ⟨φ,u,hφ,lim,weak⟩ := CappedCylinder.compact_weak g.vol S J T
    (fun w x => (physical_graph_green g hu r τ w x).symm) (physical_graph_compact g hu r τ)
    graph x v e p spin dx eq mass small
  obtain ⟨w,hw,dw⟩ := recover g hu r τ S u p hp weak
  exact ⟨φ,w,hφ,fun K hK => by simpa only [hw] using lim K hK,fun t => hw t ▸ (u t).property,dw⟩

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalWeakGraph
