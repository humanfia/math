import Submission.Obl.Piccirillo__embedTraceOfTransverseDisk.Core

namespace Submission.Obl.Piccirillo__embedTraceOfTransverseDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory Set Filter Function Topology

private theorem derivative_at_zero_section {F : Plane × Plane → FourSpace} {p : Plane}
    (hf : DifferentiableAt ℝ F (p,0)) :
    fderiv ℝ F (p,0) = (fderiv ℝ (fun x => F (x,0)) p).coprod
      (fderiv ℝ (fun v => F (p,v)) 0) := by
  have h₁ := hf.hasFDerivAt.comp p (f := fun x => (x,(0 : Plane)))
    ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (0 : Plane) p))
  have h₂ := hf.hasFDerivAt.comp (0 : Plane) (f := fun v => (p,v))
    ((hasFDerivAt_const p (0 : Plane)).prodMk (hasFDerivAt_id _))
  rw [show fderiv ℝ (fun x => F (x,0)) p = _ from h₁.fderiv,
    show fderiv ℝ (fun v => F (p,v)) 0 = _ from h₂.fderiv]
  apply ContinuousLinearMap.ext
  rintro ⟨a,b⟩
  simp [ContinuousLinearMap.coprod_apply, ← map_add]

private theorem attach_smooth {J : Knot} {tube : Plane × Plane → R3} (hz : IsZeroFraming J tube)
    {p v : Plane} (hp : 1/2 < radius p ∧ radius p < 2) (hv : ‖v‖ < 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (attach tube) (p,v) := by
  have hv' : radius v < 2 := by
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_lt, abs_lt] at hv
    nlinarith [sq_radius v, mul_pos (sub_pos.mpr hv.1.2) (show 0 < 1+v.1 by linarith [hv.1.1]),
      mul_pos (sub_pos.mpr hv.2.2) (show 0 < 1+v.2 by linarith [hv.2.1])]
  have h₁ := (radius_continuous.comp continuous_fst).continuousAt (x := (p,v))
  have h₂ := (radius_continuous.comp continuous_snd).continuousAt (x := (p,v))
  exact hz.1.contDiffAt ((h₁.eventually_const_lt hp.1).and
    ((h₁.eventually_lt_const hp.2).and (h₂.eventually_lt_const hv')))

/-- Along a product-collared core, the fiber derivative gives a smooth
complementary frame on the boundary circle. -/
theorem boundary_fiber_frame {J : Knot} {tube : Plane × Plane → R3}
    (hz : IsZeroFraming J tube) (d : TransverseSliceDisk J) {u : Plane} (hu : u ∈ circle1)
    (hd : d.disk =ᶠ[𝓝 u] fun p => attach tube (p, 0)) :
    let L (p : Plane) := fderiv ℝ (fun w : Plane => attach tube (p, w)) 0
    ContDiffAt ℝ (⊤ : ℕ∞) L u ∧ Injective ((fderiv ℝ d.disk u).coprod (L u)) := by
  have bounds : 1 / 2 < radius u ∧ radius u < 2 := by
    rw [mem_circle1_radius.mp hu]
    norm_num
  have hs := attach_smooth hz bounds (v := 0) (by simp)
  refine ⟨ContDiffAt.fderiv (f := fun p w => attach tube (p, w))
    (g := fun _ => (0 : Plane)) hs contDiffAt_const (by decide), ?_⟩
  rw [hd.fderiv_eq (𝕜 := ℝ), ← derivative_at_zero_section (hs.differentiableAt (by decide))]
  exact hz.2.2.1 (u, 0) ⟨bounds.1, bounds.2, by norm_num [radius]⟩

/-- A complementary frame matching the fiber derivative on the boundary is sufficient.
A smooth cutoff replaces the linear model by the nonlinear attaching tube. At zero fiber
coordinate the models agree in the transition region and all interpolated derivatives
are invertible there, after the region is made sufficiently small. -/
theorem exists_handle_of_framed_disk {J : Knot} {tube : Plane × Plane → R3}
    (hz : IsZeroFraming J tube) (d : TransverseSliceDisk J)
    (hd : ∀ u ∈ circle1, d.disk =ᶠ[𝓝 u] fun p => attach tube (p,0))
    (N : Plane → Plane →L[ℝ] FourSpace) (hs : ∀ p ∈ disk2, ContDiffAt ℝ (⊤ : ℕ∞) N p)
    (hi : ∀ p ∈ disk2, Injective ((fderiv ℝ d.disk p).coprod (N p)))
    (hb : ∀ u ∈ circle1, N u = fderiv ℝ (fun v : Plane => attach tube (u,v)) 0) :
    ∃ H : Plane × Plane → FourSpace, ContDiffOn ℝ (⊤ : ℕ∞) H twoHandle ∧ InjOn H twoHandle ∧
      (∀ p ∈ twoHandle, Injective (fderiv ℝ H p)) ∧
      ∀ a ∈ zeroHandle, ∀ p ∈ twoHandle, a = H p ↔ p ∈ overlap ∧ a = attach tube p := by
  let L (z : Plane × Plane) := d.disk z.1 + N z.1 z.2
  let G := attach tube
  have lcore (p : Plane) : L (p,0) = d.disk p := by simp [L]
  have ls {p : Plane} (hp : p ∈ disk2) (v : Plane) : ContDiffAt ℝ (⊤ : ℕ∞) L (p,v) :=
    (d.smooth.contDiffAt.comp _ contDiffAt_fst).add (((hs p hp).comp _ contDiffAt_fst).clm_apply contDiffAt_snd)
  have ld {p : Plane} (hp : p ∈ disk2) : fderiv ℝ L (p,0) = (fderiv ℝ d.disk p).coprod (N p) := by
    rw [derivative_at_zero_section ((ls hp 0).differentiableAt (by decide))]
    have hvert := (hasFDerivAt_const (d.disk p) (0 : Plane)).add (N p).hasFDerivAt
    simp only [lcore, show fderiv ℝ (fun v => L (p,v)) 0 = _ from hvert.fderiv, zero_add]
  let mix (q : Plane × ℝ) := fderiv ℝ L (q.1,0) + q.2 • (fderiv ℝ G (q.1,0) - fderiv ℝ L (q.1,0))
  let good := {p : Plane | (1/2 < radius p ∧ radius p < 2) ∧
    L (p,0) = G (p,0) ∧ ∀ s ∈ Icc (0 : ℝ) 1, Injective (mix (p,s))}
  let U := interior good
  have near (u : Plane) (hu : u ∈ circle1) : u ∈ U := by
    have har := mem_circle1_radius.mp hu
    have hdu := mem_disk2_radius.mpr har.le
    have hrad : 1/2 < radius u ∧ radius u < 2 := by rw [har]; norm_num
    have gs := attach_smooth hz hrad (v := 0) (by simp)
    have gd : fderiv ℝ G (u,0) = fderiv ℝ L (u,0) := by
      rw [derivative_at_zero_section (F := G) (gs.differentiableAt (by decide)), ld hdu]
      rw [(hd u hu).fderiv_eq (𝕜 := ℝ), hb u hu]
    have hm : ∀ᶠ p in 𝓝 u, ∀ s ∈ Icc (0 : ℝ) 1, Injective (mix (p,s)) := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro s _
      have z : ContinuousAt (fun q : Plane × ℝ => (q.1,(0 : Plane))) (u,s) := by fun_prop
      have l := ((ls hdu 0).continuousAt_fderiv (by decide)).comp_of_eq z rfl
      have g := (gs.continuousAt_fderiv (by decide)).comp_of_eq z rfl
      have m : ContinuousAt mix (u,s) := l.add (continuousAt_snd.smul (g.sub l))
      apply m (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
      simpa [mix, gd, ld hdu] using hi u hdu
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [radius_continuous.continuousAt.eventually_const_lt hrad.1,
      radius_continuous.continuousAt.eventually_lt_const hrad.2, hd u hu, hm] with p h₁ h₂ he h
    exact ⟨⟨h₁,h₂⟩,(lcore p).trans he,h⟩
  have hclosed : IsClosed circle1 := isClosed_eq
    (by fun_prop : Continuous (fun p : Plane => p.1^2+p.2^2)) continuous_const
  obtain ⟨ψ,hψ,_,hψsupp,hψone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (s := U) (t := circle1) isOpen_interior hclosed (fun p hp => near p hp)
  let ρ (p : Plane) := Real.smoothTransition (3 * ψ p - 1)
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have off {p : Plane} (hp : p ∉ U) : ∀ᶠ q in 𝓝 p, ρ q = 0 := by
    have h : ψ p = 0 := by rwa [← hψsupp, notMem_support] at hp
    filter_upwards [hψ.continuous.continuousAt.eventually_lt_const
      (show ψ p < 1/3 by rw [h]; norm_num)] with q hq
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have atBoundary {p : Plane} (hp : p ∈ circle1) : ∀ᶠ q in 𝓝 p, ρ q = 1 := by
    have h := (hψone p).1 hp
    filter_upwards [hψ.continuous.continuousAt.eventually_const_lt
      (show 2/3 < ψ p by rw [h]; norm_num)] with q hq
    exact Real.smoothTransition.one_of_one_le (by linarith)
  let A (z : Plane × Plane) := L z + ρ z.1 • (G z - L z)
  have eqOff {p : Plane} (hp : p ∉ U) (v : Plane) : A =ᶠ[𝓝 (p,v)] L := by
    filter_upwards [(continuous_fst.continuousAt (x := (p,v))).eventually (off hp)] with q hq
    simp [A, hq]
  have core (p : Plane) : A (p,0) = d.disk p := by
    by_cases hp : p ∈ U
    · have e := (interior_subset hp : p ∈ good).2.1
      simp [A, ← e, lcore]
    · exact ((eqOff hp 0).self_of_nhds).trans (lcore p)
  apply exists_handle_of_core_germ hz (A := A) (by simpa only [core] using d.injOn)
  · rintro ⟨p,v⟩ hp hv
    by_cases h : p ∈ U
    · have gs := attach_smooth hz (interior_subset h : p ∈ good).1 hv
      exact (ls hp v).add ((hρ.contDiffAt.comp _ contDiffAt_fst).smul (gs.sub (ls hp v)))
    · exact (ls hp v).congr_of_eventuallyEq (eqOff h v)
  · intro p hp
    by_cases h : p ∈ U
    · have goodp : p ∈ good := interior_subset h
      have gs := attach_smooth hz goodp.1 (v := 0) (by simp)
      have dl := ((ls hp 0).differentiableAt (by decide)).hasFDerivAt
      have dg := (gs.differentiableAt (by decide)).hasFDerivAt
      have dr := (hρ.differentiable (by decide) p).hasFDerivAt.comp (p,(0 : Plane)) (f := Prod.fst) hasFDerivAt_fst
      have der := dl.add (dr.smul (dg.sub dl))
      have he : fderiv ℝ A (p,0) = mix (p,ρ p) := by
        rw [show fderiv ℝ A (p,0) = _ from der.fderiv]
        apply ContinuousLinearMap.ext
        intro v
        simp [mix, G, goodp.2.1]
      rw [he]
      exact goodp.2.2 _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [(eqOff h 0).fderiv_eq, ld hp]
      exact hi p hp
  · intro p hp h
    rw [core]
    exact lt_of_le_of_ne (d.height_nonneg _ hp) (Ne.symm (mt (d.height_zero _ hp).mp h))
  · intro u hu
    filter_upwards [(continuous_fst.continuousAt (x := (u,(0 : Plane)))).eventually (atBoundary hu)] with z he
    simp [A, he, G]

end Submission.Obl.Piccirillo__embedTraceOfTransverseDisk
