-- Adapted from this LOT tree, o060/x0158 at 0cd0678, KineticWeak.lean.
import Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticTests

/-! # Lower semicontinuity of the full covariant kinetic energy -/

noncomputable section
namespace Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticTests

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open VariationHilbert ReferenceFlow HessianGradient SpectralBands MeasureTheory Set Filter UniformSpace
open scoped Manifold ContDiff Interval Topology NNReal RealInnerProductSpace

section Tests

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem integral_test {x : ℕ → C(ℝ,V)} {y : C(ℝ,V)} (h : Tendsto x atTop (𝓝 y))
    {z : ℝ → V} (cz : Continuous z) (l r : ℝ) :
    Tendsto (fun n => ∫ t in l..r, ⟪x n t,z t⟫) atTop (𝓝 (∫ t in l..r, ⟪y t,z t⟫)) := by
  have c : Continuous (fun f : C(ℝ,V) => ∫ t in l..r, ⟪f t,z t⟫) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_eval.inner (cz.comp continuous_snd)) l r
  exact (c.tendsto y).comp h

theorem parts {u u' z z' : ℝ → V} (du : ∀ t, HasDerivAt u (u' t) t) (dz : ∀ t, HasDerivAt z (z' t) t)
    (cu' : Continuous u') (cz' : Continuous z') (l r : ℝ) :
    (∫ t in l..r, ⟪u' t,z t⟫) = ⟪u r,z r⟫ - ⟪u l,z l⟫ - ∫ t in l..r, ⟪u t,z' t⟫ := by
  have cu := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have cz := continuous_iff_continuousAt.mpr fun t => (dz t).continuousAt
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := l) (b := r) (fun t _ => (du t).inner ℝ (dz t))
    (((cu.inner cz').add (cu'.inner cz)).intervalIntegrable ..)
  rw [intervalIntegral.integral_add (f := fun t => ⟪u t,z' t⟫) (g := fun t => ⟪u' t,z t⟫)
    ((cu.inner cz').intervalIntegrable ..) ((cu'.inner cz).intervalIntegrable ..)] at eqn
  linarith only [eqn]

set_option maxHeartbeats 500000 in
private theorem energy_of_self_test (l r : ℝ) (hlr : l ≤ r) (Y : ℕ → C(ℝ,V)) (y : C(ℝ,V)) {K : ℝ}
    (weak : Tendsto (fun n => ∫ t in l..r, ⟪Y n t,y t⟫) atTop (𝓝 (∫ t in l..r, ⟪y t,y t⟫)))
    (bound : ∀ᶠ n in atTop, (∫ t in l..r, ‖Y n t‖^2) ≤ K) :
    (∫ t in l..r, ‖y t‖^2) ≤ K := by
  let H := ∫ t in l..r, ‖y t‖^2
  have w : Tendsto (fun n => ∫ t in l..r, ⟪Y n t,y t⟫) atTop (𝓝 H) := by
    simpa only [real_inner_self_eq_norm_sq,H] using weak
  have lim := (w.const_mul 2).sub_const H
  rw [show (2:ℝ)*H-H = H by ring] at lim
  apply le_of_tendsto lim
  filter_upwards [bound] with n hn
  have c : Continuous (fun t => 2*⟪Y n t,y t⟫) := ((Y n).continuous.inner y.continuous).const_mul 2
  have d : Continuous (fun t => ‖y t‖^2) := y.continuous.norm.pow 2
  have f : Continuous (fun t => ‖Y n t‖^2) := (Y n).continuous.norm.pow 2
  have e : (∫ t in l..r, 2*⟪Y n t,y t⟫-‖y t‖^2) ≤ ∫ t in l..r, ‖Y n t‖^2 :=
    intervalIntegral.integral_mono_on hlr ((c.sub d).intervalIntegrable ..) (f.intervalIntegrable ..) fun t _ => by
      have v := sq_nonneg ‖Y n t-y t‖
      rw [norm_sub_sq_real] at v
      linarith only [v]
  rw [intervalIntegral.integral_sub (c.intervalIntegrable ..) (d.intervalIntegrable ..),intervalIntegral.integral_const_mul] at e
  exact e.trans hn

end Tests

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private theorem phase_limit {F : ℕ → ℝ × M → Variation} {W : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W)
    {S : ℝ≥0} (cap : ∀ n t, path g (hF n) t ∈ CappedSource.cap g.vol S)
    (cw : ∀ t, path g hW t ∈ CappedSource.cap g.vol S)
    (hc : Tendsto (fun n => path g (hF n)) atTop (𝓝 (path g hW))) :
    Tendsto (fun n => path g (smooth_phase (hF n))) atTop (𝓝 (path g (smooth_phase hW))) := by
  let Y (n : ℕ) : C(ℝ,CappedSource.cap g.vol S) :=
    ⟨fun t => ⟨_,cap n t⟩,(path g (hF n)).continuous.subtype_mk _⟩
  let y : C(ℝ,CappedSource.cap g.vol S) := ⟨fun t => ⟨_,cw t⟩,(path g hW).continuous.subtype_mk _⟩
  have lim : Tendsto Y atTop (𝓝 y) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hc K hK) ε hε] with n hn t ht
    exact hn t ht
  let p : C(CappedSource.cap g.vol S,SectionL2 g) := ⟨_,continuous_cappedPhase g S⟩
  have l := (p.continuous_postcomp.tendsto y).comp lim
  have e (n) : p.comp (Y n) = path g (smooth_phase (hF n)) := ContinuousMap.ext fun t => phase_eq g (hF n) t (cap n t)
  have e₀ : p.comp y = path g (smooth_phase hW) := ContinuousMap.ext fun t => phase_eq g hW t (cw t)
  simpa only [Function.comp_def,e,e₀] using l

private def test (l r : ℝ) {F Z : ℝ × M → Variation} (hF : TimePath.Smooth I F)
    (hZ : TimePath.Smooth I Z) := ∫ t in l..r, ⟪path g (smooth_velocity g hF) t,path g hZ t⟫

private theorem test_parts (l r : ℝ) {F Z : ℝ × M → Variation} (hF : TimePath.Smooth I F) (hZ : TimePath.Smooth I Z)
    (sp : ∀ p, (Z p).2.2 = 0) :
    test g l r hF hZ =
      ⟪path g hF r,path g hZ r⟫ - ⟪path g hF l,path g hZ l⟫ -
      (∫ t in l..r, ⟪path g hF t,path g (TimePath.smooth_dt hZ) t⟫) +
      (∫ t in l..r, ⟪path g hF t,scalarAdjoint g hZ t⟫) +
      ∫ t in l..r, ⟪path g (smooth_phase hF) t,path g hZ t⟫ := by
  simp only [test,test_identity g hF hZ sp]
  have h₁ := (path g (TimePath.smooth_dt hF)).continuous.inner (𝕜 := ℝ) (path g hZ).continuous
  have h₂ := (path g hF).continuous.inner (𝕜 := ℝ) (scalarAdjoint g hZ).continuous
  have h₃ := (path g (smooth_phase hF)).continuous.inner (𝕜 := ℝ) (path g hZ).continuous
  rw [intervalIntegral.integral_add
      (f := fun t => ⟪path g (TimePath.smooth_dt hF) t,path g hZ t⟫ + ⟪path g hF t,scalarAdjoint g hZ t⟫)
      (g := fun t => ⟪path g (smooth_phase hF) t,path g hZ t⟫)
      ((h₁.add h₂).intervalIntegrable ..) (h₃.intervalIntegrable ..),
      intervalIntegral.integral_add (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
      parts (hasDerivAt_path g hF) (hasDerivAt_path g hZ) (path g (TimePath.smooth_dt hF)).continuous
        (path g (TimePath.smooth_dt hZ)).continuous]

/-- Local uniform convergence in physical L² and a fixed spinor cap suffice to
pass both covariant velocity rows weakly to the limit. -/
theorem weak_test (l r : ℝ) {F : ℕ → ℝ × M → Variation} {W Z : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W) (hZ : TimePath.Smooth I Z)
    (sp : ∀ p, (Z p).2.2 = 0) {S : ℝ≥0} (cap : ∀ n t, path g (hF n) t ∈ CappedSource.cap g.vol S)
    (cw : ∀ t, path g hW t ∈ CappedSource.cap g.vol S)
    (hc : Tendsto (fun n => path g (hF n)) atTop (𝓝 (path g hW))) :
    Tendsto (fun n => ∫ t in l..r, ⟪path g (smooth_velocity g (hF n)) t,path g hZ t⟫) atTop
      (𝓝 (∫ t in l..r, ⟪path g (smooth_velocity g hW) t,path g hZ t⟫)) := by
  change Tendsto (fun n => test g l r (hF n) hZ) atTop (𝓝 (test g l r hW hZ))
  simp_rw [test_parts g l r _ hZ sp]
  have ev (t : ℝ) := ((continuous_eval_const t).tendsto (path g hW)).comp hc
  have v (t : ℝ) : Tendsto (fun n => ⟪path g (hF n) t,path g hZ t⟫) atTop
      (𝓝 ⟪path g hW t,path g hZ t⟫) := (ev t).inner tendsto_const_nhds
  exact ((((v r).sub (v l)).sub (integral_test hc (path g (TimePath.smooth_dt hZ)).continuous l r)).add
    (integral_test hc (scalarAdjoint g hZ).continuous l r)).add
    (integral_test (phase_limit g hF hW cap cw hc) (path g hZ).continuous l r)

/-- The limiting kinetic integral on any finite interval keeps the original
bound, including the spinor row. -/
theorem energy (l r : ℝ) (hlr : l ≤ r) {F : ℕ → ℝ × M → Variation} {W : ℝ × M → Variation}
    (hF : ∀ n, TimePath.Smooth I (F n)) (hW : TimePath.Smooth I W)
    {S : ℝ≥0} (cap : ∀ n t, path g (hF n) t ∈ CappedSource.cap g.vol S)
    (cw : ∀ t, path g hW t ∈ CappedSource.cap g.vol S)
    (hc : Tendsto (fun n => path g (hF n)) atTop (𝓝 (path g hW))) {K : ℝ}
    (bound : ∀ᶠ n in atTop, (∫ t in l..r, ‖path g (smooth_velocity g (hF n)) t‖^2) ≤ K) :
    (∫ t in l..r, ‖path g (smooth_velocity g hW) t‖^2) ≤ K := by
  exact energy_of_self_test l r hlr (fun n => path g (smooth_velocity g (hF n))) (path g (smooth_velocity g hW))
    (weak_test g l r hF hW (smooth_velocity g hW) (fun _ => rfl) cap cw hc) bound

end Submission.Obl.Weinstein__expandingSlabGainApproximation.KineticTests
