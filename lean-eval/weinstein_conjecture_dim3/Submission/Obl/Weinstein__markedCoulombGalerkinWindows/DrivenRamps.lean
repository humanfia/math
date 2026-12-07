-- Adapted from this LOT tree, o070/x0171 at deb4397, DrivenRamps.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, DrivenRamps.lean.
-- Adapted from this LOT tree, o060/x0156 at d118909, DrivenRamps.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FlowParameters
import Submission.Lib.IsolatedRampIndex.RampFamily

/-! # Complete finite ODE families as capped continuation processes -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RegularizedFlow

open Set Function Filter
open Submission.Lib.IsolatedRampIndex.FiniteIsolation
open scoped Topology NNReal

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace P]

/-- On any segment with constant driver the solution is the time translate
of the corresponding autonomous evolution, also when the clocks run backwards. -/
theorem Evolution.constant_segment {f : ℝ → V → V} {a : V → V} (u : Evolution f)
    (w : Evolution (fun _ => a)) (K : ℝ≥0) (lip : LipschitzWith K a) (s t : ℝ) (x : V)
    (same : ∀ r ∈ uIcc s t, f r = a) : u.path s x t = w.path 0 x (t-s) := by
  let v (r : ℝ) := w.path 0 x (r-s)
  have du (r) (hr : r ∈ uIcc s t) := (u.derivative s x r).congr_deriv (congrFun (same r hr) _)
  have dv (r) : HasDerivAt v (a (v r)) r := by
    simpa only [one_smul,v,Function.comp_def,id_eq] using (w.derivative 0 x (r-s)).scomp r ((hasDerivAt_id r).sub_const s)
  have cu := continuous_iff_continuousAt.mpr fun r => (u.derivative s x r).continuousAt
  have cv := continuous_iff_continuousAt.mpr fun r => (dv r).continuousAt
  have init : u.path s x s = v s := by simp [v,u.start,w.start]
  rcases le_total s t with h|h
  · rw [uIcc_of_le h] at du
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) cu.continuousOn
      (fun r hr => (du r (Ico_subset_Icc_self hr)).hasDerivWithinAt) (fun _ _ => trivial)
      cv.continuousOn (fun r _ => (dv r).hasDerivWithinAt) (fun _ _ => trivial) init (right_mem_Icc.mpr h)
  · rw [uIcc_of_ge h] at du
    exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
      (fun _ _ => lip.lipschitzOnWith) cu.continuousOn
      (fun r hr => (du r (Ioc_subset_Icc_self hr)).hasDerivWithinAt) (fun _ _ => trivial)
      cv.continuousOn (fun r _ => (dv r).hasDerivWithinAt) (fun _ _ => trivial) init (left_mem_Icc.mpr h)

def Evolution.autonomousFlow {a : V → V} (w : Evolution (fun _ => a)) (K : ℝ≥0)
    (lip : LipschitzWith K a) : Flow ℝ V where
  toFun t x := w.path 0 x t
  cont' := (w.continuous 0).comp (continuous_snd.prodMk continuous_fst)
  map_zero' := w.start 0
  map_add' s t x := by
    have eqn := w.constant_segment w K lip t (s+t) (w.path 0 x t) (fun _ _ => rfl)
    rwa [w.compose,add_sub_cancel_right] at eqn

/-- Both the topological process and its differential equation use the same
time maps, including the regularized autonomous flows at the two ends. -/
structure DrivenFamily (a : P → V → V) (f : P → P → ℝ → V → V) (W : ℝ) where
  flow : P → Flow ℝ V
  ramps : RampFamily flow W
  derivative : ∀ p q s x t, HasDerivAt (fun r => (ramps.ramp p q).evolve () s r x)
    (f p q t ((ramps.ramp p q).evolve () s t x)) t
  auto_derivative : ∀ p x t, HasDerivAt (fun r => flow p r x) (a p (flow p t x)) t

variable [CompleteSpace V]

theorem driven_family (a : P → V → V) (f : P → P → ℝ → V → V) (W : ℝ)
    (cf : Continuous (fun z : ((P × P) × ℝ) × V => f z.1.1.1 z.1.1.2 z.1.2 z.2))
    (K B : ℝ≥0) (lip : ∀ p q t, LipschitzWith K (f p q t)) (bound : ∀ p q t x, ‖f p q t x‖ ≤ B)
    (left : ∀ p q t, t ≤ 0 → f p q t = a p) (right : ∀ p q t, W ≤ t → f p q t = a q)
    (diag : ∀ p t, f p p t = a p) : Nonempty (DrivenFamily a f W) := by
  have c (p q : P) (x : V) : Continuous (fun t => f p q t x) :=
    cf.comp (f := fun t => (((p,q),t),x)) ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  let U (p : P × P) := (exists_evolution (f p.1 p.2) K B (lip p.1 p.2) (c p.1 p.2) (bound p.1 p.2)).some
  have cu := continuous_evolution (f := fun (p : P × P) => f p.1 p.2) U cf K (fun p => lip p.1 p.2)
  have la (p : P) : LipschitzWith K (a p) := diag p 0 ▸ lip p p 0
  let A (p : P) := (exists_evolution (fun _ => a p) K B (fun _ => la p) (fun _ => continuous_const)
    (fun _ x => diag p 0 ▸ bound p p 0 x)).some
  let φ (p : P) := (A p).autonomousFlow K (la p)
  let R (p q : P) : RampProcess Unit (φ p) (φ q) W := {
    evolve := fun _ s t x => (U (p,q)).path s x t
    continuous := cu.comp (f := fun z : (Unit × ℝ) × (ℝ × V) => (((p,q),z.1.2,z.2.1),z.2.2)) (by fun_prop)
    refl := fun _ => (U (p,q)).start
    trans := fun _ s t b x => (U (p,q)).compose s x t b
    left := fun _ s t x hs ht => (U (p,q)).constant_segment (A p) K (la p) s t x
      (fun r hr => left p q r (hr.2.trans (max_le hs ht)))
    right := fun _ s t x hs ht => (U (p,q)).constant_segment (A q) K (la q) s t x
      (fun r hr => right p q r ((le_min hs ht).trans hr.1)) }
  refine ⟨⟨φ,⟨R,?_,?_⟩,fun p q s x t => (U (p,q)).derivative s x t,fun p x t => (A p).derivative 0 x t⟩⟩
  · exact cu.comp (f := fun z : (P × P) × ((ℝ × ℝ) × V) => ((z.1,z.2.1),z.2.2)) (by fun_prop)
  · intro p s t x
    exact (U (p,p)).constant_segment (A p) K (la p) s t x (fun r _ => diag p r)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RegularizedFlow
