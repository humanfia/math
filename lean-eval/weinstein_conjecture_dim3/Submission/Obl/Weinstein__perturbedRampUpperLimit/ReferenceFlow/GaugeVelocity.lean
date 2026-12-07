-- Adapted from this LOT tree, o058/x0145 at 7c38981, GaugeVelocity.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GaugeField

/-! # Covariance of the extended monopole flow under a period and scalar shift -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open MeasureTheory Set UniformSpace
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The physical quadratic source evaluated on the smooth core. -/
def quadraticDomain (v : Domain g) : Domain g := ofSmooth g (v := fun x =>
    fiberEquiv.symm (quadraticFiber (field g v x) (field g v x)))
  (fiberEquiv.symm.contDiff.contMDiff.comp
    ((quadraticFiber.contDiff.contMDiff.comp (field_smooth g v)).clm_apply (field_smooth g v)))

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
theorem quadratic_rows (v : Domain g) (x : M) :
    field g (quadraticDomain g v) x =
      (fun j => -(moment j (field g v x).2.1)/2,
       (∑ j, (field g v x).1 j • (Complex.I • cliff j (field g v x).2.1))+
        (Complex.I*((field g v x).2.2:ℂ)) • (field g v x).2.1,0) := by
  change fiberEquiv.symm (quadraticFiber _ _) = _
  rw [quadraticFiber_apply,fiberEquiv.symm_apply_apply]
  congr 1
  funext j
  have hn (s w : Spinor) : realPair (-s) w = -(realPair s w) := by
    change (star (-s.1)*w.1+star (-s.2)*w.2).re = -(star s.1*w.1+star s.2*w.2).re
    simp only [star_neg,neg_mul,← neg_add,Complex.neg_re]
  simp only [moment,neg_smul,hn,neg_neg]
  ring

theorem dirac_row (v : Domain g) (x : M) :
    (field g (referenceHessian g v + quadraticDomain g v) x).2.1 =
      g.frame.dirac (fun y => (field g v y).1) (fun y => (field g v y).2.1) x +
        (Complex.I*((field g v x).2.2:ℂ)) • (field g v x).2.1 := by
  change (field g (referenceHessian g v) x).2.1 + (field g (quadraticDomain g v) x).2.1 = _
  rw [referenceHessian_blocks,quadratic_rows]
  have e := frame_dirac_perturb g.frame (fun _ _ => 0) (fun y => (field g v y).1)
    (fun y => (field g v y).2.1) 1 x
  simp only [one_mul,zero_add,one_smul] at e
  rw [e]; abel

/-- The actual normalized smooth configuration at a time slice. -/
def shifted (p : harmonicSpace g) (k : ℝ) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (s : ℝ) (v : Domain g) : Domain g :=
  abelianPart g v - harmonicDomain g p - constantScalar g k +
    spinPhase g (slabPhase_smooth hq k s) v

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
theorem shifted_rows (p : harmonicSpace g) (k : ℝ) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (s : ℝ) (v : Domain g) (x : M) :
    field g (shifted g p k hq s v) x =
      ((field g v x).1 - p.val x,slabPhase q k s x • (field g v x).2.1,(field g v x).2.2-k) := by
  apply Prod.ext
  · change ((field g v x).1-p.val x-0)+0 = _
    simp
  · apply Prod.ext
    · change (0-0-(0:Spinor))+(slabPhase q k s x • (field g v x).2.1) = _
      simp
    · change ((field g v x).2.2-0-k)+0 = _
      simp

private theorem reference_scalar (k : ℝ) : referenceHessian g (constantScalar g k) = 0 := by
  apply field_injective g
  funext x
  rw [referenceHessian_blocks]
  have zero := referenceHessian_blocks g 0 x
  rw [map_zero] at zero
  convert zero.symm using 1
  apply Prod.ext
  · funext j
    change _ - g.frame.deriv j (fun _ => k) x = _ - g.frame.deriv j (fun _ => (0:ℝ)) x
    simp only [Frame.deriv,mfderiv_const]; rfl
  · rfl

private theorem shifted_abelian_hessian [ConnectedSpace M] (p : harmonicSpace g) (k : ℝ) {q : M → ℂ}
    (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (s : ℝ) (v : Domain g) :
    abelianPart g (referenceHessian g (shifted g p k hq s v)) = abelianPart g (referenceHessian g v) := by
  have eqn : abelianPart g (shifted g p k hq s v) =
      abelianPart g v-harmonicDomain g p-constantScalar g k := by
    apply field_injective g
    funext x
    change ((field g (shifted g p k hq s v) x).1,0,(field g (shifted g p k hq s v) x).2.2) = _
    rw [shifted_rows]
    change ((field g v x).1-p.val x,(0:Spinor),(field g v x).2.2-k) =
      ((field g v x).1-p.val x-0,0-0-0,(field g v x).2.2-0-k)
    simp
  rw [abelianPart_commutes,eqn,map_sub,map_sub,referenceHessian_harmonic,reference_scalar,sub_zero,sub_zero,
    ← abelianPart_commutes]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
private theorem phase_deriv (p : harmonicSpace g) (k : ℝ) {q : M → ℂ}
    (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (dq : ∀ j x, g.frame.deriv j q x = Complex.I*(p.val x j:ℂ)*q x)
    (s : ℝ) (j : Fin 3) (x : M) :
    g.frame.deriv j (slabPhase q k s) x = -(Complex.I*((-p.val x j:ℝ):ℂ))*slabPhase q k s x := by
  let L := (ContinuousLinearMap.mul ℝ ℂ) (Complex.exp (((k*s:ℝ):ℂ)*Complex.I))
  change g.frame.deriv j (fun y => L (q y)) x = _
  rw [Submission.Lib.FramedWeitzenbock.frame_deriv_linear g.frame L hq,dq]
  dsimp [L,slabPhase]
  push_cast
  ring

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem phase_time {q : M → ℂ} (k s : ℝ) (x : M) :
    HasDerivAt (fun v => slabPhase q k v x) ((Complex.I*(k:ℂ))*slabPhase q k s x) s := by
  apply (((((hasDerivAt_id s).const_mul k).ofReal_comp.mul_const Complex.I).cexp).mul_const (q x)).congr_deriv
  dsimp [slabPhase]
  push_cast
  ring

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem slabPhase_unit {q : M → ℂ} (unit : ∀ x, q x * star (q x) = 1) (k s : ℝ) (x : M) :
    slabPhase q k s x * star (slabPhase q k s x) = 1 := by
  change slabPhase q k s x * (starRingEnd ℂ) (slabPhase q k s x) = 1
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,slabPhase_norm unit,pow_two,one_mul,Complex.ofReal_one]

/-- A harmonic unitary period and a constant scalar correction, with its
rotating spinor phase, carry a pointwise extended solution to another
solution with the same connection forcing. -/
theorem shifted_flow [ConnectedSpace M] (p : harmonicSpace g) (k : ℝ) {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (unit : ∀ x, q x * star (q x) = 1)
    (dq : ∀ j x, g.frame.deriv j q x = Complex.I*(p.val x j:ℂ)*q x)
    (u β : ℝ → Domain g) (pure : ∀ t x, (field g (β t) x).2.1 = 0)
    (ode : ∀ t x, HasDerivAt (fun s => field g (u s) x)
      (field g (-(referenceHessian g (u t)+quadraticDomain g (u t)+β t)) x) t)
    (t : ℝ) (x : M) :
    let v := fun s => shifted g p k hq s (u s)
    HasDerivAt (fun s => field g (v s) x)
      (field g (-(referenceHessian g (v t)+quadraticDomain g (v t)+β t)) x) t := by
  intro v
  let G w := referenceHessian g w+quadraticDomain g w
  let γ := slabPhase q k t
  have sm := (ContinuousLinearMap.fst ℝ Spinor ℝ).contDiff.contMDiff.comp
    ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)).contDiff.contMDiff.comp (field_smooth g (u t)))
  have dhD := dirac_phase g.frame (fun y j => -(p.val y j)) (fun y => (field g (u t) y).1)
    (slabPhase_smooth hq k t) sm (phase_deriv g p k hq dq t) x
  have hc (y : M) : (field g (v t) y).1 = (field g (u t) y).1 - p.val y := congrArg Prod.fst (shifted_rows g p k hq t (u t) y)
  have hs (y : M) : (field g (v t) y).2.1 = γ y • (field g (u t) y).2.1 :=
    congrArg (fun w : Variation => w.2.1) (shifted_rows g p k hq t (u t) y)
  have hz : (field g (v t) x).2.2 = (field g (u t) x).2.2-k :=
    congrArg (fun w : Variation => w.2.2) (shifted_rows g p k hq t (u t) x)
  have dirac : g.frame.dirac (fun y => (field g (v t) y).1) (fun y => (field g (v t) y).2.1) x =
      γ x • g.frame.dirac (fun y => (field g (u t) y).1) (fun y => (field g (u t) y).2.1) x := by
    simp_rw [hc,hs]; exact dhD
  have hab := shifted_abelian_hessian g p k hq t (u t)
  have aEq : (field g (G (v t)) x).1 = (field g (G (u t)) x).1 := by
    change (field g (referenceHessian g (v t)) x).1+(field g (quadraticDomain g (v t)) x).1 =
      (field g (referenceHessian g (u t)) x).1+(field g (quadraticDomain g (u t)) x).1
    have er := congrArg (fun w : Domain g => (field g w x).1) hab
    change (field g (referenceHessian g (v t)) x).1 = (field g (referenceHessian g (u t)) x).1 at er
    rw [er,quadratic_rows,quadratic_rows]
    simp only [hs,γ,moment_unit_phase (slabPhase_unit unit k t x)]
  have zEq : (field g (G (v t)) x).2.2 = (field g (G (u t)) x).2.2 := by
    change (field g (referenceHessian g (v t)) x).2.2+(field g (quadraticDomain g (v t)) x).2.2 =
      (field g (referenceHessian g (u t)) x).2.2+(field g (quadraticDomain g (u t)) x).2.2
    have er := congrArg (fun w : Domain g => (field g w x).2.2) hab
    change (field g (referenceHessian g (v t)) x).2.2 = (field g (referenceHessian g (u t)) x).2.2 at er
    rw [er,quadratic_rows,quadratic_rows]
  let ax := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let sp := (ContinuousLinearMap.fst ℝ Spinor ℝ).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ))
  let sc := (ContinuousLinearMap.snd ℝ Spinor ℝ).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ))
  have ode₀ := ode t x
  have dA := (ax.hasFDerivAt.comp_hasDerivAt t ode₀).sub_const (p.val x)
  have dS := (phase_time (q := q) k t x).smul (sp.hasFDerivAt.comp_hasDerivAt t ode₀)
  have dz := (sc.hasFDerivAt.comp_hasDerivAt t ode₀).sub_const k
  simp_rw [show ∀ s, field g (v s) x = _ from fun s => shifted_rows g p k hq s (u s) x]
  apply (dA.prodMk (dS.prodMk dz)).congr_deriv
  apply Prod.ext
  · change -((field g (G (u t)) x).1+(field g (β t) x).1) = -((field g (G (v t)) x).1+(field g (β t) x).1)
    rw [aEq]
  · apply Prod.ext
    · change γ x • (-((field g (G (u t)) x).2.1+(field g (β t) x).2.1))+
        ((Complex.I*(k:ℂ))*γ x) • (field g (u t) x).2.1 =
        -((field g (G (v t)) x).2.1+(field g (β t) x).2.1)
      dsimp only [G]
      rw [pure,add_zero,dirac_row,dirac_row,dirac,hz,hs,smul_neg,smul_add,smul_smul,smul_smul]
      push_cast
      rw [show Complex.I*(((field g (u t) x).2.2:ℂ)-(k:ℂ))*γ x =
        γ x*(Complex.I*((field g (u t) x).2.2:ℂ))-(Complex.I*(k:ℂ))*γ x by ring,sub_smul]
      abel
    · change -((field g (G (u t)) x).2.2+(field g (β t) x).2.2) = -((field g (G (v t)) x).2.2+(field g (β t) x).2.2)
      rw [zEq]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
