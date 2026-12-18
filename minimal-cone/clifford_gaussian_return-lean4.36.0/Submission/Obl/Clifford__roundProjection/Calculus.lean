import Submission.Obl.Clifford__roundProjection.Trial
import Submission.Obl.Clifford__interiorJetBounds.ChartEqn.Equation

/-! # Differentiating polynomial moments

The angular fields need only be jointly smooth at the sphere. Pull them
back to the compact band to get a common parameter neighborhood for
differentiating the integral.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open Submission.Lib.CliffordProfile Submission.Lib.CliffordRound
open Submission.Lib.CliffordSobolev Submission.Lib.CliffordRotations
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__roundProjection

variable {k n : ℕ}

open Submission.Obl.Clifford__interiorJetBounds.ChartEqn (fd_param)

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Smooth in parameters and position at every point over a single parameter. -/
def Joint (f : D → Fn k) (x : D) : Prop :=
  ∀ p ∈ shell k, ContDiffAt ℝ ∞ (Function.uncurry f) (x,p)

variable {x : D} {f : D → Fn k}

theorem Joint.smooth (h : Joint f x) : Smooth (f x) := fun p hp =>
  (h p hp).comp p (contDiffAt_const.prodMk contDiffAt_id)

theorem Joint.rotate (h : Joint f x) (i : Spin k) : Joint (fun z => rot i (f z)) x := by
  intro p hp
  have hd : ContDiffAt ℝ ∞ (fun z : D × Pt k => Angular.turn i z.2) (x,p) := by
    unfold Angular.turn
    fun_prop
  exact (fd_param (g := f) (h p hp)).clm_apply hd

theorem Joint.operator {Q : Operator k} (P : Patch Q) {r : D → ℝ}
    (h : Joint f x) (hr : ContDiffAt ℝ ∞ r x)
    (hm : ∀ p ∈ shell k, (r x,p,f x p,fun i => rot i (f x) p) ∈ P.K) :
    Joint (fun z => applyOp Q (r z) (f z)) x := by
  intro p hp
  let Z : D × Pt k → Args k :=
    fun z => (r z.1,z.2,f z.1 z.2,fun i => rot i (f z.1) z.2)
  have hZ : ContDiffAt ℝ ∞ Z (x,p) :=
    (hr.comp _ contDiffAt_fst).prodMk (contDiffAt_snd.prodMk
      ((h p hp).prodMk (contDiffAt_pi.mpr fun i => h.rotate i p hp)))
  change ContDiffAt ℝ ∞ (fun z : D × Pt k =>
    (∑ i, ∑ j, Q.A (Z z) i j * rot i (rot j (f z.1)) z.2) + Q.B (Z z)) (x,p)
  exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((A_entry P i j (Z (x,p)) (hm p hp)).comp _ hZ).mul ((h.rotate j).rotate i p hp)).add
      ((P.safe (Z (x,p)) (hm p hp)).2.1.comp _ hZ)

theorem Joint.derivative {g : ℝ → Fn k} (h : Joint g 0) :
    Smooth (fun p => deriv (fun t => g t p) 0) := by
  intro p hp
  have hd : ContDiffAt ℝ ∞ (fun q => fderiv ℝ (fun t => g t q) 0) p := by
    apply ContDiffAt.fderiv (f := fun q t => g t q) (g := fun _ => 0)
      (n := ∞) _ contDiffAt_const (by simp)
    exact (h p hp).comp (p,(0:ℝ)) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact hd.clm_apply (contDiffAt_const (c := (1:ℝ)))

def integrand (f : D → Fn k) (i : Mon k n) (x : D) (p : Pt k) : ℝ :=
  tensor n (Angular.proj p) i * f x (Angular.proj p)

theorem Joint.neighborhood (h : Joint f x) (i : Mon k n) :
    ∃ u : Set D, IsOpen u ∧ x ∈ u ∧
      ContDiffOn ℝ 1 (Function.uncurry (integrand f i)) (u ×ˢ Angular.band (Index k)) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ p ∈ Angular.band (Index k),
      ContDiffAt ℝ 1 (Function.uncurry (integrand f i)) (y,p) := by
    apply Angular.band_compact.eventually_forall_of_forall_eventually
      (P := fun y p => ContDiffAt ℝ 1 (Function.uncurry (integrand f i)) (y,p))
    intro p hp
    have hpos := lt_of_lt_of_le zero_lt_one hp.1
    have hj : ContDiffAt ℝ ∞ (fun z : D × Pt k => Angular.proj z.2) (x,p) :=
      (Angular.proj_smooth (x := p) hpos).comp (f := Prod.snd) (x,p) contDiffAt_snd
    have ht : ContDiffAt ℝ ∞ (Function.uncurry (integrand f i)) (x,p) :=
      ((tensor_diff i).contDiffAt.comp _ hj).mul
        ((h _ (Angular.proj_mem hpos)).comp
          (f := fun z : D × Pt k => (z.1, Angular.proj z.2)) (x,p) (contDiffAt_fst.prodMk hj))
    exact (ht.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)
  obtain ⟨u,hu,ho,hx⟩ := mem_nhds_iff.mp he
  exact ⟨u, ho, hx, fun z hz => (hu hz.1 z.2 hz.2).contDiffWithinAt⟩

theorem Joint.moments_diff (h : Joint f x) (n : ℕ) :
    ContDiffAt ℝ 1 (fun z => moments n (f z)) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  obtain ⟨u,ho,hx,hu⟩ := h.neighborhood i
  have hd := ContDiffOn.parametric_integral (𝕜 := ℝ) (n := 1) (μ := volume)
    (f := integrand f i) ho Angular.band_compact (Subset.refl _) hu
      Angular.band_compact.measure_lt_top.ne
  exact hd.contDiffAt (ho.mem_nhds hx)

theorem Joint.moments_deriv {g : ℝ → Fn k} (h : Joint g 0) (n : ℕ) :
    HasDerivAt (fun t => moments n (g t))
      (moments n (fun p => deriv (fun s => g s p) 0)) 0 := by
  refine hasDerivAt_pi.mpr fun i => ?_
  obtain ⟨u,ho,hx,hu⟩ := h.neighborhood i
  have hd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := integrand g i)
    (ho.mem_nhds hx) Angular.band_compact Angular.band_compact.measure_lt_top.ne
    (Subset.refl _) hu
  have hi : IntegrableOn (fun p => fderiv ℝ (fun t => integrand g i t p) 0)
      (Angular.band (Index k)) := by
    apply ContinuousOn.integrableOn_compact Angular.band_compact
    exact ContinuousOn.uncurry_left
      (f := fun t p => fderiv ℝ (fun s => integrand g i s p) t) 0 hx
      (hu.fderiv_left ho (n := 0)).continuousOn
  have H := hd.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hi] at H
  convert H using 1
  · rfl
  unfold moments avg
  apply setIntegral_congr_fun Angular.band_compact.measurableSet
  intro p hp
  have hq := Angular.proj_mem (lt_of_lt_of_le zero_lt_one hp.1)
  have hs : ContDiffAt ℝ ∞ (fun t => g t (Angular.proj p)) 0 :=
    (h _ hq).comp (f := fun t => (t, Angular.proj p)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  exact ((hs.differentiableAt (by simp)).hasDerivAt.const_mul
    (tensor n (Angular.proj p) i)).deriv.symm

end Submission.Obl.Clifford__roundProjection
