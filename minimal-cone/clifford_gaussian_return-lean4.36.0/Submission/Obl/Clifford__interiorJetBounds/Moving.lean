import Submission.Lib.CliffordInterior
import Submission.Lib.CliffordElliptic

/-! # Traces of samples in an interior chart

In a chart of `CliffordInterior` a ball element is the germ `R * (V ∘ q) ∘ π`
near the prescribed zeros. A path solution therefore satisfies the scalar
equation of the chart, and an undetected direction satisfies the first
order test of `CliffordElliptic.Eqn.direction`: the curve of zeros at a
fixed base point would otherwise witness `Detected`.
-/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

namespace Submission.Obl.Clifford__interiorJetBounds
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
  Submission.Lib.CliffordGauge Submission.Lib.CliffordInterior
  Submission.Lib.CliffordElliptic

variable {H : Profile} {δ b e t : ℝ} {C : Chart H δ b} {Q : Eqn Y}

/-- The residual at the prescribed zero of a trace graph is the scalar
operator of the chart. -/
def Models {H : Profile} {δ b : ℝ} (C : Chart H δ b) (Q : Eqn Y) : Prop :=
  ∀ (l t : ℝ) (y : Y), y ∈ C.U → ∀ f : Y → ℝ, ContDiffAt ℝ ∞ f y → |f y| < b →
    Submission.Lib.CliffordGauge.residual H l t (fun p => H p + C.R p * f (C.π p)) (C.γ (y, -f y)) =
      Q.eval l y t (oneJet f y) (dd f y)

/-- The reduced operator only sees the germ of the profile. -/
theorem equation_congr {U U' : Profile} {p : Point} (h : U =ᶠ[𝓝 p] U') (l : ℝ) :
    equation l U p = equation l U' p := by
  have hg : gx U =ᶠ[𝓝 p] gx U' := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
    funext i
    simp only [gx, hz]
  have hs : ds U =ᶠ[𝓝 p] ds U' := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
    simp only [ds, hz]
  simp only [equation, normalSq, traceTerm, normalTerm, velocity,
    hg.self_of_nhds, hs.self_of_nhds, hg.fderiv_eq (𝕜 := ℝ), hs.fderiv_eq (𝕜 := ℝ)]

theorem residual_congr {U U' : Profile} {p : Point} (h : U =ᶠ[𝓝 p] U') (l t : ℝ) :
    Submission.Lib.CliffordGauge.residual H l t U p =
      Submission.Lib.CliffordGauge.residual H l t U' p := by
  simp only [Submission.Lib.CliffordGauge.residual, equation_congr h l]

theorem trace_smooth {V : Profile} (hv : InBall H δ V) {y : Y} (hy : y ∈ C.U) :
    ContDiffAt ℝ ∞ (V ∘ C.q) y := by
  have hne : C.q y ∈ ({0}ᶜ : Set Point) := by
    intro h0
    have h2 := C.pos y hy
    rw [show C.q y = 0 from h0] at h2
    exact lt_irrefl _ h2
  exact ((hv.1.1.contDiffAt (isOpen_compl_singleton.mem_nhds hne))).comp y (C.smooth_q y hy)

theorem trace_small {V : Profile} (hv : InBall H δ V) {y : Y} (hy : y ∈ C.U) :
    |V (C.q y)| ≤ 1 := by
  have h := hv.2.2.2 0 (by norm_num) (C.q y) (C.section_mem y hy)
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h

/-- A ball element is constant along the normal coordinate of a chart. -/
theorem trace_value {V : Profile} (hv : InBall H δ V) {y : Y} (hy : y ∈ C.U)
    {h : ℝ} (hh : |h| < b) : V (C.γ (y, h)) = V (C.q y) := by
  have := (C.germ V hv y hy h hh).self_of_nhds
  rw [this, C.scale y hy h hh, C.proj y hy h hh, one_mul]

theorem point_ok {y : Y} (hy : y ∈ C.U) {h : ℝ} (hh : |h| < b) :
    0 ≤ (C.γ (y, h)).2 ∧ C.γ (y, h) ≠ 0 := by
  have h2 : 0 < (C.γ (y, h)).2 := by
    rw [C.height y hy h hh]
    exact C.pos y hy
  refine ⟨h2.le, fun h0 => ?_⟩
  rw [h0] at h2
  exact lt_irrefl _ h2

/-- Near a prescribed zero a combination of the reference profile and
ball elements is the graph profile of the combined trace. -/
theorem germ_two {V W : Profile} (hv : InBall H δ V) (hw : InBall H δ W)
    {y : Y} (hy : y ∈ C.U) {h : ℝ} (hh : |h| < b) (e s : ℝ) :
    (H + e • V + s • W) =ᶠ[𝓝 (C.γ (y, h))]
      fun p => H p + C.R p * (e • (V ∘ C.q) + s • (W ∘ C.q)) (C.π p) := by
  filter_upwards [C.germ V hv y hy h hh, C.germ W hw y hy h hh] with p hp hp'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [hp, hp']
  ring

theorem jet_two {u v : Y → ℝ} {y : Y} (hu : ContDiffAt ℝ ∞ u y) (hv : ContDiffAt ℝ ∞ v y)
    (e s : ℝ) :
    oneJet (e • u + s • v) y = e • oneJet u y + s • oneJet v y ∧
      dd (e • u + s • v) y = e • dd u y + s • dd v y := by
  have hu2 : ContDiffAt ℝ 2 u y := hu.of_le (by simp)
  have hv2 : ContDiffAt ℝ 2 v y := hv.of_le (by simp)
  have du : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u z :=
    (hu2.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have dv : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ v z :=
    (hv2.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hf : fderiv ℝ (e • u + s • v) =ᶠ[𝓝 y] e • fderiv ℝ u + s • fderiv ℝ v := by
    filter_upwards [du, dv] with z hz hz'
    rw [fderiv_add (hz.const_smul e) (hz'.const_smul s), fderiv_const_smul hz,
      fderiv_const_smul hz']
    rfl
  have du' : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have dv' : DifferentiableAt ℝ (fderiv ℝ v) y :=
    (hv2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [oneJet, hf.self_of_nhds, Pi.add_apply, Pi.smul_apply, Prod.smul_mk,
      Prod.mk_add_mk]
  · change fderiv ℝ (fderiv ℝ (e • u + s • v)) y = _
    rw [hf.fderiv_eq, fderiv_add (du'.const_smul e) (dv'.const_smul s),
      fderiv_const_smul du', fderiv_const_smul dv']

/-- The residual of a combination at the zero prescribed by its trace. -/
theorem models_two {V W : Profile} (hm : Models C Q) (hv : InBall H δ V) (hw : InBall H δ W)
    {x : Y} (hx : x ∈ C.U) (e s l t : ℝ)
    (hs : |(e • (V ∘ C.q) + s • (W ∘ C.q)) x| < b) :
    Submission.Lib.CliffordGauge.residual H l t (H + e • V + s • W)
        (C.γ (x, -(e • (V ∘ C.q) + s • (W ∘ C.q)) x)) =
      Q.eval l x t (e • oneJet (V ∘ C.q) x + s • oneJet (W ∘ C.q) x)
        (e • dd (V ∘ C.q) x + s • dd (W ∘ C.q) x) := by
  have hu := trace_smooth hv hx
  have hu' := trace_smooth hw hx
  have hj := jet_two hu hu' e s
  have key := hm l t x hx (e • (V ∘ C.q) + s • (W ∘ C.q))
    ((hu.const_smul e).add (hu'.const_smul s)) hs
  rw [hj.1, hj.2] at key
  rw [← key]
  exact residual_congr (germ_two hv hw hx (by rwa [abs_neg]) e s) _ _

theorem small_zero {V : Profile} (he : 0 < e ∧ e ≤ b / 2) (hv : InBall H δ V)
    {x : Y} (hx : x ∈ C.U) (W : Profile) :
    |(e • (V ∘ C.q) + (0 : ℝ) • (W ∘ C.q)) x| < b := by
  simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, zero_mul,
    add_zero, abs_mul, abs_of_pos he.1]
  nlinarith [trace_small hv hx (C := C), abs_nonneg (V (C.q x)), he.1, he.2]

/-- The trace of a path solution solves the scalar equation of the chart. -/
theorem chart_path {V : Profile} (hm : Models C Q) (he : 0 < e ∧ e ≤ b / 2)
    (hv : InBall H δ V) (hp : OnPath H (e ^ 2) t (H + e • V)) (x : Y) (hx : x ∈ C.U) :
    Q.eval (e ^ 2) x t (e • oneJet (V ∘ C.q) x) (e • dd (V ∘ C.q) x) = 0 := by
  have hsmall := small_zero he hv hx V (C := C)
  have key := models_two hm hv hv hx e 0 (e ^ 2) t hsmall
  have hE : e • oneJet (V ∘ C.q) x + (0 : ℝ) • oneJet (V ∘ C.q) x = e • oneJet (V ∘ C.q) x := by
    simp
  have hD : e • dd (V ∘ C.q) x + (0 : ℝ) • dd (V ∘ C.q) x = e • dd (V ∘ C.q) x := by simp
  have hH : H + e • V + (0 : ℝ) • V = H + e • V := by simp
  rw [hE, hD, hH] at key
  rw [← key]
  generalize hdef : -(e • (V ∘ C.q) + (0 : ℝ) • (V ∘ C.q)) x = h
  have hh : |h| < b := by rw [← hdef, abs_neg]; exact hsmall
  have hpt := point_ok hx hh (C := C)
  apply hp _ hpt.1 hpt.2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [C.value x hx h hh, trace_value hv hx hh, ← hdef]
  simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, zero_mul,
    add_zero]
  ring

/-- The trace of an undetected direction passes the first order test of the
scalar equation, along the zeros over a fixed base point. -/
theorem chart_direction {V W : Profile} (hm : Models C Q) (he : 0 < e ∧ e ≤ b / 2)
    (hv : InBall H δ V) (hp : OnPath H (e ^ 2) t (H + e • V)) (hw : InBall H δ W)
    (hd : ¬ Detected H (e ^ 2) t (H + e • V) W) (x : Y) (hx : x ∈ C.U) :
    deriv (fun s => Q.eval (e ^ 2 + s ^ 2) x t
      (e • oneJet (V ∘ C.q) x + s • oneJet (W ∘ C.q) x)
      (e • dd (V ∘ C.q) x + s • dd (W ∘ C.q) x)) 0 = 0 := by
  by_contra hne
  apply hd
  let hgt : ℝ → ℝ := fun s => -(e • (V ∘ C.q) + s • (W ∘ C.q)) x
  have hcont : Continuous hgt := by
    simp only [hgt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have h0 : |hgt 0| < b := by
    simp only [hgt, abs_neg]
    exact small_zero he hv hx W
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |hgt s| < b :=
    (continuous_abs.comp hcont).continuousAt.eventually (gt_mem_nhds h0)
  refine ⟨fun s => C.γ (x, hgt s), ?_, ?_, ?_⟩
  · have hγ : ContDiffAt ℝ 1 C.γ (x, hgt 0) :=
      (C.smooth_γ x hx (hgt 0) h0).of_le (by simp)
    have hin : ContDiffAt ℝ 1 (fun s : ℝ => (x, hgt s)) 0 := by
      simp only [hgt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact hγ.comp (0 : ℝ) hin
  · filter_upwards [hev] with s hs
    have hpt := point_ok hx hs (C := C)
    refine ⟨hpt.1, hpt.2, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [C.value x hx _ hs, trace_value hv hx hs, trace_value hw hx hs]
    simp only [hgt, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    ring
  · have heq : (fun s => Submission.Lib.CliffordGauge.residual H (e ^ 2 + s ^ 2) t
          (H + e • V + s • W) (C.γ (x, hgt s)))
        =ᶠ[𝓝 (0 : ℝ)] fun s => Q.eval (e ^ 2 + s ^ 2) x t
          (e • oneJet (V ∘ C.q) x + s • oneJet (W ∘ C.q) x)
          (e • dd (V ∘ C.q) x + s • dd (W ∘ C.q) x) := by
      filter_upwards [hev] with s hs
      exact models_two hm hv hw hx e s _ t (by rw [← abs_neg]; exact hs)
    rw [heq.deriv_eq]
    exact hne

end Submission.Obl.Clifford__interiorJetBounds
