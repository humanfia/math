import Submission.Lib.CliffordStripTrials
import Submission.Lib.CliffordNewton.Symbol
import Submission.Obl.Clifford__stripSelection.TwoLimit

/-! # Passing the strip conditions to a limit -/

open Filter
open scoped Topology
open Submission.Lib.CliffordAngular.Angular hiding read
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordWindow (center)
open Submission.Lib.CliffordStripTrials
open Submission.Lib.CliffordNewton (Vec read entries)

namespace Submission.Obl.Clifford__stripSelection

variable {L : Filter ℕ} {P : ℕ → Function2} {A : Function2}
  {p : ℕ → ℝ × ℝ} {x : ℝ × ℝ}

theorem TwoLimit.to_shape (hp : Tendsto p L (𝓝 x)) (hx : 0 < x.1)
    (h : TwoLimit L P A (fun i => ((p i).1,(p i).1 * (p i).2)) (x.1,x.1*x.2)) :
    TwoLimit L (fun i => shape (P i)) (shape A) p x := by
  let f (q : ℝ × ℝ) := (q.1,q.1*q.2)
  have hf := TwoLimit.fixed (A := f) hp (contDiffAt_fst.prodMk (contDiffAt_fst.mul contDiffAt_snd))
  have hs := TwoLimit.fixed (A := fun q : ℝ × ℝ => Real.sqrt q.1) hp
    (contDiffAt_fst.sqrt hx.ne')
  exact hs.mul (TwoLimit.comp (P := fun _ => f) (A := f) h hf)

theorem TwoLimit.to_entries (h : TwoLimit L P A p x) :
    Tendsto (fun i => entries (P i) (p i)) L (𝓝 (entries A x)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · exact h.value
  · exact h.first (1,0)
  · exact h.first (0,1)
  · exact h.second (1,0) (1,0)
  · exact (h.second (0,1) (1,0)).add (h.second (1,0) (0,1))
  · exact h.second (0,1) (0,1)

open Cylinder in
set_option maxHeartbeats 2000000 in
theorem continuous_op :
    Continuous (fun a : (ℝ × (ℝ × ℝ)) × Vec =>
      op a.1.1 a.1.2.1 a.1.2.2 (read a.2)) := by
  simp only [op, strip, rAxis, latitude, block, tAxis, Cylinder.prod, Submission.Lib.CliffordNewton.read,
    pair, lower, lengthSq, radial, driftR, halfDeriv]
  fun_prop

/-- The operator may be evaluated at varying scales and grid points. -/
theorem tendsto_op {s : ℕ → ℝ} {l : ℝ} (hs : Tendsto s L (𝓝 l)) (hp : Tendsto p L (𝓝 x))
    (hx : 0 < x.1)
    (h : TwoLimit L P A (fun i => ((p i).1,(p i).1 * (p i).2)) (x.1,x.1*x.2)) :
    Tendsto (fun i => op (s i) (p i).1 (p i).2 (jet (shape (P i)) (p i))) L
      (𝓝 (op l x.1 x.2 (jet (shape A) x))) := by
  have he (f : Function2) (y : ℝ × ℝ) : jet f y = read (entries f y) := rfl
  simp only [he]
  have ht := (continuous_op.tendsto ((l,x),entries (shape A) x)).comp
    ((hs.prodMk_nhds hp).prodMk_nhds (TwoLimit.to_shape hp hx h).to_entries)
  simpa only [Function.comp_def] using ht

theorem limit_margins [L.NeBot] {c : ℝ} (hm : ∀ᶠ i in L, Margins c (P i))
    (h : ∀ y, TwoLimit L P A (fun _ => y) y) : Margins c A := by
  constructor
  · intro r q
    exact tendsto_nhds_unique (h (r,-q)).value
      ((h (r,q)).value.congr' (hm.mono fun i hi => (hi.even r q).symm))
  · intro y hy
    exact ge_of_tendsto (h y).value (hm.mono fun i hi => hi.lower y hy)
  · intro y hy
    have ht := (TwoLimit.fixed (A := Prod.snd) (L := L) (x := y)
      tendsto_const_nhds contDiffAt_snd).mul (h y)
    exact ge_of_tendsto (ht.first (0,1)) (hm.mono fun i hi => hi.slope y hy)
  · intro y hy
    exact le_of_tendsto (((h y).value.pow 2).const_mul |y.2|) (hm.mono fun i hi => hi.upper y hy)
  intro r z hr hr' hz
  have hw := hm.mono fun i hi => hi.window r z hr hr' hz
  have hs := TwoLimit.to_shape (L := L) (x := (r,z)) tendsto_const_nhds hr (h (r,r*z))
  exact ⟨le_of_tendsto (hs.value.sub_const (center (r,z))).abs (hw.mono fun _ hi => hi.1),
    le_of_tendsto (((hs.first (1,0)).sub_const (dr center (r,z))).const_mul
      (2*r*(1-r))).abs (hw.mono fun _ hi => hi.2.1),
    le_of_tendsto ((hs.first (0,1)).sub_const (dt center (r,z))).abs (hw.mono fun _ hi => hi.2.2)⟩

end Submission.Obl.Clifford__stripSelection
