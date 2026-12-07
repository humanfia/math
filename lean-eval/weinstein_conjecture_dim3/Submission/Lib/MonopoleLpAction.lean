import Submission.Lib.MonopoleActionArcs
import Mathlib.MeasureTheory.Function.Holder

/-! # The critical action in the Sobolev topology of the physical fields -/

noncomputable section

namespace Submission.Lib.MonopoleLpAction

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame Submission.Lib.FramedExterior
open Submission.Lib.MonopoleActionArcs
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

scoped instance factFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add, ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat]
    using congrArg (fun n : ℝ≥0 => (n : ℝ≥0∞)) h

section Pairings

variable {M : Type*} [MeasurableSpace M] (μ : Measure M)

private abbrev pair2 := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2

private def dot (b f : Fin 3 → Lp ℝ 2 μ) : ℝ := ∑ j, pair2 μ (b j) (f j)

private theorem dot_eq (b f : Fin 3 → Lp ℝ 2 μ) :
    dot μ b f = ∫ x, ∑ j, b j x * f j x ∂μ := by
  have hint (j : Fin 3) : Integrable (fun x => b j x * f j x) μ :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (Lp.memLp (b j)) (Lp.memLp (f j)))
  rw [integral_finsetSum _ (fun j _ => hint j)]
  exact Finset.sum_congr rfl fun j _ => (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral (b j) (f j)

private def momentPair (j : Fin 3) := spinPair.comp (((-Complex.I) • cliffL j).restrictScalars ℝ)

private abbrev momentL (j : Fin 3) := (momentPair j).holderL μ 4 4 2

private theorem momentL_ae (j : Fin 3) (S : Lp Spinor 4 μ) :
    (fun x => momentL μ j S S x) =ᵐ[μ] fun x => moment j (S x) := by
  have h := (momentPair j).coeFn_holder (r := 2) S S
  filter_upwards [h] with x hx
  refine hx.trans ?_
  change spinPair ((-Complex.I) • cliffL j (S x)) (S x) = moment j (S x)
  rw [spinPair_value, cliffL_apply]
  rfl

private theorem analytic_dot {B F : ℝ → Fin 3 → Lp ℝ 2 μ} {y : ℝ}
    (hB : ∀ j, AnalyticAt ℝ (fun t => B t j) y) (hF : ∀ j, AnalyticAt ℝ (fun t => F t j) y) :
    AnalyticAt ℝ (fun t => dot μ (B t) (F t)) y := by
  apply Finset.analyticAt_fun_sum
  intro j _
  exact ((pair2 μ).analyticAt_bilinear _).comp (f := fun t => (B t j, F t j)) ((hB j).prod (hF j))

private theorem analytic_moment {S : ℝ → Lp Spinor 4 μ} {y : ℝ} (hS : AnalyticAt ℝ S y) (j : Fin 3) :
    AnalyticAt ℝ (fun t => momentL μ j (S t) (S t)) y :=
  ((momentL μ j).analyticAt_bilinear _).comp (f := fun t => (S t,S t)) (hS.prod hS)

private theorem derivative_remainder {B : ℝ → Fin 3 → Lp ℝ 2 μ} {S : ℝ → Lp Spinor 4 μ} {y : ℝ}
    (hB : ∀ j, DifferentiableAt ℝ (fun t => B t j) y) (hS : DifferentiableAt ℝ S y) :
    HasDerivAt (fun t => dot μ (B t - B y) (fun j => momentL μ j (S t-S y) (S t-S y))) 0 y := by
  have hs := hS.hasDerivAt.sub_const (S y)
  have hm (j : Fin 3) : HasDerivAt (fun t => momentL μ j (S t-S y) (S t-S y)) 0 y := by
    simpa only [sub_self, map_zero, zero_apply, add_zero] using
      (ContinuousLinearMap.hasDerivAt_of_bilinear (B := momentL μ j) (fun _ => hs) (fun _ => hs))
  have ha (j : Fin 3) : HasDerivAt (fun t => pair2 μ (B t j - B y j)
      (momentL μ j (S t-S y) (S t-S y))) 0 y := by
    simpa only [sub_self, map_zero, zero_apply, add_zero] using
      ContinuousLinearMap.hasDerivAt_of_bilinear (B := pair2 μ)
        (fun _ => (hB j).hasDerivAt.sub_const (B y j)) (fun _ => hm j)
  simpa only [dot, Pi.sub_apply, Finset.sum_const_zero] using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => ha j)

end Pairings

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]

/-- A smooth one-form's frame components as physical L² fields. -/
def potential (P : OneForm I (M := M)) (j : Fin 3) : Lp ℝ 2 g.vol :=
  ContinuousMap.toLp 2 g.vol ℝ (oneRow g P j)

private theorem potential_ae (P : OneForm I (M := M)) (j : Fin 3) :
    (fun x => potential g P j x) =ᵐ[g.vol] fun x => g.frame.components P x j :=
  ContinuousMap.coeFn_toLp g.vol (oneRow g P j)

private def magneticC (F : TwoForm I (M := M)) (j : Fin 3) : C(M,ℝ) :=
  ⟨_, (Submission.Lib.ReebFlow.contMDiff_twoForm_apply F (g.frame.vec (j+1)) (g.frame.vec (j+2))).continuous⟩

private def magnetic (F : TwoForm I (M := M)) (j : Fin 3) : Lp ℝ 2 g.vol :=
  ContinuousMap.toLp 2 g.vol ℝ (magneticC g F j)

private theorem magnetic_ae (F : TwoForm I (M := M)) (j : Fin 3) :
    (fun x => magnetic g F j x) =ᵐ[g.vol] fun x => g.frame.magnetic F x j :=
  ContinuousMap.coeFn_toLp g.vol (magneticC g F j)

private theorem dot_pairing (P : OneForm I (M := M)) (F : TwoForm I (M := M)) :
    dot g.vol (potential g P) (magnetic g F) = pairing g P F := by
  rw [dot_eq]
  apply integral_congr_ae
  filter_upwards [eventually_all.mpr (potential_ae g P), eventually_all.mpr (magnetic_ae g F)] with x hb hf
  simp only [hb, hf]

variable [FiniteDimensional ℝ E]

private theorem field_eq {h : OneForm I (M := M)} {r : ℝ} (hr : 0 ≤ r)
    {u : Configuration I M} (hu : Solves g h r u) {S : Lp Spinor 4 g.vol}
    (hs : (fun x => S x) =ᵐ[g.vol] fun x => Real.sqrt r • u.spinor x) (j : Fin 3) :
    magnetic g u.curvature j = momentL g.vol j S S - r • potential g a j +
      magnetic g (frameExteriorDerivative g.frame h) j := by
  let := FiniteDimensional.completeSpace ℝ E
  let m := momentL g.vol j S S
  let v := potential g a j
  let f := magnetic g (frameExteriorDerivative g.frame h) j
  apply Lp.ext
  filter_upwards [magnetic_ae g u.curvature j, Lp.coeFn_add (m-r • v) f,
    Lp.coeFn_sub m (r • v), Lp.coeFn_smul r v,
    momentL_ae g.vol j S, potential_ae g a j, magnetic_ae g (frameExteriorDerivative g.frame h) j,
    hs] with x hF h₁ h₂ h₃ hm ha hh hS
  change magnetic g u.curvature j x = (m-r • v+f) x
  change (m-r • v+f) x = (m-r • v) x + f x at h₁
  change (m-r • v) x = m x - (r • v) x at h₂
  change (r • v) x = r * v x at h₃
  change m x = _ at hm
  change v x = _ at ha
  change f x = _ at hh
  rw [hF, h₁, h₂, h₃, hm, ha, hh, hS, moment_real_smul, Real.sq_sqrt hr,
    magnetic_eq_curl _ (isExteriorDerivative_frame _ h), hu.2.2.2]
  ring

/-- The energy and critical action are real analytic for analytic L² potentials
and analytic L⁴ physical spinors along solutions. -/
theorem analytic_energy_action {h : OneForm I (M := M)} {ρ : ℝ → ℝ}
    {u : ℝ → Configuration I M} {y : ℝ} (hρ : AnalyticAt ℝ ρ y) (hy : 0 < ρ y)
    (hB : ∀ j, AnalyticAt ℝ (fun t => potential g (u t).potential j) y)
    (S : ℝ → Lp Spinor 4 g.vol) (hS : AnalyticAt ℝ S y)
    (hfields : ∀ᶠ t in 𝓝 y, Solves g h (ρ t) (u t) ∧
      (fun x => S t x) =ᵐ[g.vol] fun x => Real.sqrt (ρ t) • (u t).spinor x) :
    AnalyticAt ℝ (fun t => energy g 0 (u t)) y ∧
      AnalyticAt ℝ (fun t => criticalValue g h (ρ t) (u t)) y := by
  let F (t : ℝ) (j : Fin 3) := momentL g.vol j (S t) (S t) - ρ t • potential g a j +
    magnetic g (frameExteriorDerivative g.frame h) j
  have hF (j : Fin 3) : AnalyticAt ℝ (fun t => F t j) y :=
    ((analytic_moment g.vol hS j).sub (hρ.smul analyticAt_const)).add analyticAt_const
  have agree : ∀ᶠ t in 𝓝 y, F t = magnetic g (u t).curvature := by
    filter_upwards [hfields, hρ.continuousAt.eventually (lt_mem_nhds hy)] with t ⟨ht, hs⟩ hpos
    exact funext fun j => (field_eq g hpos.le ht hs j).symm
  have aq (b : ℝ → OneForm I (M := M)) (hb : ∀ j, AnalyticAt ℝ (fun t => potential g (b t) j) y) :
      AnalyticAt ℝ (fun t => pairing g (b t) (u t).curvature) y := by
    apply (analytic_dot g.vol hb hF).congr
    filter_upwards [agree] with t ht
    rw [ht, dot_pairing]
  have en : AnalyticAt ℝ (fun t => energy g 0 (u t)) y :=
    analyticAt_const.sub (aq (fun _ => a) fun _ => analyticAt_const)
  have ch : AnalyticAt ℝ (fun t => charge g h (u t)) y :=
    (aq (fun t => (u t).potential) hB).sub
      (analyticAt_const.mul (aq (fun _ => h) fun _ => analyticAt_const))
  exact ⟨en, (ch.sub (hρ.mul en)).div analyticAt_const (by norm_num)⟩

private theorem secant_remainder {h : OneForm I (M := M)} {r s : ℝ} {u v : Configuration I M}
    (stokes : StokesPairing g) (hdiv : Submission.Lib.FramedDiracContinuation.DivergenceIdentity g)
    {da : TwoForm I (M := M)} (hda : IsExteriorDerivative I a da) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : Solves g h r u) (hv : Solves g h s v) {T S : Lp Spinor 4 g.vol}
    (hT : (fun x => T x) =ᵐ[g.vol] fun x => Real.sqrt r • u.spinor x)
    (hS : (fun x => S x) =ᵐ[g.vol] fun x => Real.sqrt s • v.spinor x) :
    2 * (criticalValue g h s v - criticalValue g h r u) + (s-r) * (energy g 0 v + energy g 0 u) / 2 =
      dot g.vol (potential g v.potential - potential g u.potential)
        (fun j => momentL g.vol j (S-T) (S-T)) := by
  rw [action_secant g stokes hdiv hda hr hs hu hv, dot_eq]
  apply integral_congr_ae
  filter_upwards [hS, hT, Lp.coeFn_sub S T, eventually_all.mpr (momentL_ae g.vol · (S-T)),
      eventually_all.mpr (fun j => Lp.coeFn_sub (potential g v.potential j) (potential g u.potential j)),
      eventually_all.mpr (potential_ae g u.potential), eventually_all.mpr (potential_ae g v.potential)]
    with x hs' ht' hsub hm hb hu' hv'
  apply Finset.sum_congr rfl
  intro j _
  change _ = (potential g v.potential j - potential g u.potential j) x * _
  simp only [hb, Pi.sub_apply, hv', hu', hm, hsub, hs', ht']

/-- First variation at graph-regular solution curves. The physical spinor
is measured in L⁴ and the potential in L². -/
theorem hasDerivAt_criticalValue (stokes : StokesPairing g)
    (hdiv : Submission.Lib.FramedDiracContinuation.DivergenceIdentity g) {h : OneForm I (M := M)}
    {da : TwoForm I (M := M)} (hda : IsExteriorDerivative I a da)
    {ρ : ℝ → ℝ} {u : ℝ → Configuration I M} {y : ℝ} (hρ : AnalyticAt ℝ ρ y) (hy : 0 < ρ y)
    (hB : ∀ j, AnalyticAt ℝ (fun t => potential g (u t).potential j) y)
    (S : ℝ → Lp Spinor 4 g.vol) (hS : AnalyticAt ℝ S y)
    (hfields : ∀ᶠ t in 𝓝 y, Solves g h (ρ t) (u t) ∧
      (fun x => S t x) =ᵐ[g.vol] fun x => Real.sqrt (ρ t) • (u t).spinor x) :
    HasDerivAt (fun t => criticalValue g h (ρ t) (u t)) (-(energy g 0 (u y)) * deriv ρ y / 2) y := by
  let B (t : ℝ) := potential g (u t).potential
  let A (t : ℝ) := criticalValue g h (ρ t) (u t)
  let E₀ (t : ℝ) := energy g 0 (u t)
  let R (t : ℝ) := dot g.vol (B t-B y) (fun j => momentL g.vol j (S t-S y) (S t-S y))
  have hR : HasDerivAt R 0 y :=
    derivative_remainder g.vol (B := B) (fun j => (hB j).differentiableAt) hS.differentiableAt
  have hen : AnalyticAt ℝ E₀ y := (analytic_energy_action g hρ hy hB S hS hfields).1
  have hd := ((hR.div_const 2).const_add (A y)).sub
    (((hρ.differentiableAt.hasDerivAt.sub_const (ρ y)).fun_mul
      (hen.differentiableAt.hasDerivAt.add_const (E₀ y))).div_const 4)
  have agree : A =ᶠ[𝓝 y] fun t => A y + R t / 2 - (ρ t-ρ y)*(E₀ t+E₀ y)/4 := by
    filter_upwards [hfields, hρ.continuousAt.eventually (lt_mem_nhds hy)] with t ht hp
    have he := secant_remainder g stokes hdiv hda hy.le hp.le hfields.self_of_nhds.1 ht.1
      hfields.self_of_nhds.2 ht.2
    change 2*(A t-A y) + (ρ t-ρ y)*(E₀ t+E₀ y)/2 = R t at he
    linarith
  have hv := hd.congr_of_eventuallyEq (f₁ := A) agree
  have heq : (0:ℝ)/2 -
      (deriv ρ y * (E₀ y + E₀ y) + (ρ y - ρ y) * deriv E₀ y)/4 =
      -(energy g 0 (u y)) * deriv ρ y / 2 := by dsimp only [E₀]; ring
  rwa [heq] at hv

end Submission.Lib.MonopoleLpAction
