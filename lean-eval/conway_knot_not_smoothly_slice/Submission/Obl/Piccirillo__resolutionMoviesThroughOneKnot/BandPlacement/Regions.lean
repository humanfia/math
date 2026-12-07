-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/BandPlacement/Regions.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/BandPlacement/Regions.lean.
-- Adapted from o030/x0078, branch x0056 at 73d5bfa, Submission/Lib/SpatialBandWindows/Regions.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.BandPlacement.Ambient
import Submission.Obl.Piccirillo__matchSplitRims.Frames

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.BandPlacement
open Submission.Lib

open LeanEval.KnotTheory Set Filter Function Metric MeasureTheory
open Submission.Lib.KnotTrace
open scoped Topology ContDiff unitInterval

noncomputable section

-- The secant integral and its two identities are from x0173 on o073,
-- split s036, braidSpatialBands/DiskMotion.lean.
/-- The rescaled secant of an embedded disk, extended smoothly to its tangent map at scale zero. -/
private def secant (f : Plane → R3) (z : ℝ × Plane) : R3 :=
  ∫ t in (0:ℝ)..1, fderiv ℝ f ((t * z.1) • z.2) z.2

private theorem secant_smooth {f : Plane → R3} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (secant f) := by
  let g (z : ℝ × Plane) (t : ℝ) := fderiv ℝ f ((t*z.1) • z.2) z.2
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hg : ContDiff ℝ ∞ g.uncurry := by
    change ContDiff ℝ ∞ (fun z : (ℝ × Plane) × ℝ => fderiv ℝ f ((z.2 * z.1.1) • z.1.2) z.1.2)
    exact (hd.comp (by fun_prop : ContDiff ℝ ∞ (fun z : (ℝ × Plane) × ℝ => (z.2 * z.1.1) • z.1.2))).clm_apply
      (contDiff_snd.comp contDiff_fst)
  unfold secant
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  exact (ContDiff.parametric_integral (μ := volume) (f := g) isCompact_Icc
      (Ioc_subset_Icc_self (a := (0:ℝ)) (b := 1)) (by simp) hg)

private theorem secant_eq {f : Plane → R3} (hf : ContDiff ℝ ∞ f) (r : ℝ) (x : Plane) :
    r • secant f (r,x) = f (r • x) - f 0 := by
  let g (t : ℝ) := fderiv ℝ f ((t*r) • x) x
  have h (t : ℝ) : HasDerivAt (fun s : ℝ => f ((s*r) • x)) (r • g t) t := by
    have hlin : HasDerivAt (fun s : ℝ => (s*r) • x) (r • x) t := by
      simpa using ((hasDerivAt_id t).mul_const r).smul_const x
    dsimp only [g]
    rw [← map_smul]
    exact (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s*r) • x) t hlin
  have hc : Continuous g := ((hf.continuous_fderiv (by decide)).comp (by fun_prop :
    Continuous (fun s : ℝ => (s*r) • x))).clm_apply continuous_const
  simpa [secant, g, intervalIntegral.integral_smul] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
      ((hc.const_smul r).intervalIntegrable (μ := volume) 0 1)

/-- A spatially embedded compact star-shaped parameter region shrinks to a
scaled copy of its tangent plane inside any prescribed neighborhood. All
parameters, including attaching edges and corner points, are carried exactly. -/
theorem flatten_marked_region {K : Set Plane} (ck : IsCompact K) (zK : 0 ∈ K)
    (radial : ∀ r ∈ Icc (0:ℝ) 1, ∀ x ∈ K, r • x ∈ K)
    {f : Plane → R3} (sf : ContDiff ℝ ∞ f) (fi : InjOn f K)
    (fd : ∀ x ∈ K, Injective (fderiv ℝ f x)) {O : Set R3} (op : IsOpen O) (incl : MapsTo f K O) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), AmbientCarries O K f (fun x => f 0 + r • fderiv ℝ f 0 x) := by
  let I := Icc (0:ℝ) 1
  let G (p : ℝ × (ℝ × Plane)) := f 0 + p.1 • secant f p.2
  have sg : ContDiff ℝ ∞ G := contDiff_const.add (contDiff_fst.smul ((secant_smooth sf).comp contDiff_snd))
  have near : ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ I ×ˢ K, G (r,p) ∈ O :=
    (isCompact_Icc.prod ck).eventually_forall_of_forall_eventually fun p _ =>
      (op.preimage sg.continuous).mem_nhds (by simpa [G] using incl zK)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1)),
    nhdsWithin_le_nhds near] with r hr hr1 good
  have pos : 0 < r := hr
  have rI : r ∈ I := ⟨pos.le, hr1.le⟩
  let B (p : ℝ × Plane) := f (p.1 • p.2)
  have sB : ContDiff ℝ ∞ B := sf.comp (contDiff_fst.smul contDiff_snd)
  have first := smooth_ambient_family ck op B sB (J := Ioc (0:ℝ) 1) isPreconnected_Ioc
    (fun t ht x hx => incl (radial t ⟨ht.1.le,ht.2⟩ x hx))
    (fun t ht x hx y hy he => smul_right_injective _ ht.1.ne'
      (fi (radial _ ⟨ht.1.le,ht.2⟩ _ hx) (radial _ ⟨ht.1.le,ht.2⟩ _ hy) he))
    (fun t ht x hx => by
      have dt := (sf.differentiable (by decide) (t • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)
      rw [show fderiv ℝ (fun y => B (t,y)) x = _ from dt.fderiv]
      intro v w he
      exact smul_right_injective _ ht.1.ne' (fd _ (radial _ ⟨ht.1.le,ht.2⟩ _ hx) he))
    (a := 1) (by simp) (b := r) ⟨pos,hr1.le⟩
  let F (p : ℝ × Plane) := G (r,p)
  have sF : ContDiff ℝ ∞ F := sg.comp (contDiff_const.prodMk contDiff_id)
  have atZero : (fun x => F (0,x)) = fun x => f 0 + r • fderiv ℝ f 0 x := by
    funext x
    simp [F,G,secant]
  have atR : (fun x => F (r,x)) = fun x => f (r • x) := by
    funext x
    change f 0 + r • secant f (r,x) = _
    rw [secant_eq sf]
    abel
  have form {t : ℝ} (ht : t ≠ 0) :
      (fun x => F (t,x)) = fun x => f 0 + r • (t⁻¹ • (f (t • x) - f 0)) := by
    funext x
    simp only [F,G,← secant_eq sf t x,inv_smul_smul₀ ht]
  have second := smooth_ambient_family ck op F sF (J := I) isPreconnected_Icc
    (fun t ht x hx => good (t,x) ⟨ht,hx⟩) (fun t ht => by
      by_cases zero : t = 0
      · subst t
        rw [atZero]
        exact fun x _ y _ eq => fd 0 zK (smul_right_injective _ pos.ne' (add_left_cancel eq))
      rw [form zero]
      intro x hx y hy eq
      apply smul_right_injective _ zero
      apply fi (radial _ ht _ hx) (radial _ ht _ hy)
      exact sub_left_inj.mp (smul_right_injective _ (inv_ne_zero zero)
        (smul_right_injective _ pos.ne' (add_left_cancel eq)))) (fun t ht x hx => by
      by_cases zero : t = 0
      · subst t
        rw [atZero, show fderiv ℝ (fun y => f 0 + r • fderiv ℝ f 0 y) x = _ from
          (((fderiv ℝ f 0).hasFDerivAt.const_smul r).const_add (f 0)).fderiv]
        exact fun _ _ e => fd 0 zK (smul_right_injective _ pos.ne' e)
      rw [form zero]
      have d := (sf.differentiable (by decide) (t • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)
      rw [show fderiv ℝ (fun y => f 0 + r • (t⁻¹ • (f (t • y) - f 0))) x = _ from
        ((((d.sub_const (f 0)).const_smul t⁻¹).const_smul r).const_add (f 0)).fderiv]
      exact fun _ _ e => smul_right_injective _ zero (fd _ (radial _ ht _ hx)
        (smul_right_injective _ (inv_ne_zero zero) (smul_right_injective _ pos.ne' e))))
    rI (a := r) (b := 0) ⟨le_rfl,zero_le_one⟩
  rw [atR,atZero] at second
  exact (show AmbientCarries O K f (fun x => f (r • x)) by simpa [B] using first).trans second

private abbrev AffineFrame := R3 × (Plane →L[ℝ] R3)

private def frameMap (p : AffineFrame) (x : Plane) := p.1 + p.2 x

private def goodFrames (O : Set R3) (K : Set Plane) : Set AffineFrame :=
  {p | Injective p.2 ∧ MapsTo (frameMap p) K O}

private theorem goodFrames_open {K : Set Plane} (ck : IsCompact K) {O : Set R3} (op : IsOpen O) :
    IsOpen (goodFrames O K) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have c : Continuous (fun z : AffineFrame × Plane => frameMap z.1 z.2) := by
    unfold frameMap
    fun_prop
  have near : ∀ᶠ q in 𝓝 p, ∀ x ∈ K, frameMap q x ∈ O :=
    ck.eventually_forall_of_forall_eventually fun x hx => (op.preimage c).mem_nhds (hp.2 hx)
  have inj : ∀ᶠ q in 𝓝 p, Injective q.2 :=
    (ContinuousLinearMap.isOpen_injective.preimage continuous_snd).mem_nhds hp.1
  exact inj.and near

set_option maxHeartbeats 500000 in
private theorem follow_frames {K : Set Plane} (ck : IsCompact K) {O : Set R3} (op : IsOpen O)
    {p q : AffineFrame} (path : JoinedIn (goodFrames O K) p q) :
    AmbientCarries O K (frameMap p) (frameMap q) := by
  obtain ⟨c,hc⟩ := path
  suffices AmbientCarries O K (frameMap (c 0)) (frameMap (c 1)) by simpa using this
  apply PreconnectedSpace.induction₂' (fun a b : unitInterval =>
    AmbientCarries O K (frameMap (c a)) (frameMap (c b))) _ ⟨fun _ _ _ => AmbientCarries.trans⟩
  intro a
  obtain ⟨δ,hδ,inGood⟩ := Metric.mem_nhds_iff.mp ((goodFrames_open ck op).mem_nhds (hc a))
  filter_upwards [c.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (c a) hδ)] with b hb
  let seg (v : ℝ) : AffineFrame := (1-v) • c a + v • c b
  have ok {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : seg v ∈ goodFrames O K :=
    inGood ((convex_ball (c a) δ) (mem_ball_self hδ) hb (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel 1 v))
  let F (z : ℝ × Plane) := frameMap (seg z.1) z.2
  have sc : ContDiff ℝ ∞ (fun v : ℝ => (1-v) • (c a).1 + v • (c b).1) := by fun_prop
  have sd : ContDiff ℝ ∞ (fun v : ℝ => (1-v) • (c a).2 + v • (c b).2) := by fun_prop
  have smoothSeg : ContDiff ℝ ∞ seg := sc.prodMk sd
  have atTime := smoothSeg.comp (contDiff_fst (𝕜 := ℝ) (F := Plane))
  have sm : ContDiff ℝ ∞ F := atTime.fst.add (atTime.snd.clm_apply contDiff_snd)
  have move := smooth_ambient_family ck op F sm (J := Icc (0:ℝ) 1) isPreconnected_Icc
    (fun _ hv => (ok hv).2)
    (fun _ hv _ _ _ _ eq => (ok hv).1 (add_left_cancel eq))
    (fun v hv x _ => by
      rw [show fderiv ℝ (fun y => F (v,y)) x = (seg v).2 from
        ((seg v).2.hasFDerivAt.const_add (seg v).1).fderiv]
      exact (ok hv).1) (a := 0) (by simp) (b := 1) (by simp)
  have h0 : seg 0 = c a := Prod.ext (by simp [seg]) (by apply ContinuousLinearMap.ext; intro x; simp [seg])
  have h1 : seg 1 = c b := Prod.ext (by simp [seg]) (by apply ContinuousLinearMap.ext; intro x; simp [seg])
  simpa only [F,h0,h1] using And.intro move move.symm

/-- Small affine copies of a compact marked region follow any path of their
centers in an open set, with independently prescribed endpoint frames. -/
theorem move_small_frames {K : Set Plane} (ck : IsCompact K) {O : Set R3} (op : IsOpen O)
    {a b : R3} {A B : Plane →L[ℝ] R3} (path : JoinedIn O a b) (hA : Injective A) (hB : Injective B) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), AmbientCarries O K (fun x => a + r • A x) (fun x => b + r • B x) := by
  obtain ⟨c,hc⟩ := path
  obtain ⟨p,hp⟩ := Piccirillo__matchSplitRims.joined_frames A B hA hB
  let F (z : ℝ × (unitInterval × Plane)) := c z.2.1 + z.1 • p z.2.1 z.2.2
  have cF : Continuous F := by unfold F; fun_prop
  have near : ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ (univ : Set unitInterval) ×ˢ K, F (r,z) ∈ O :=
    (isCompact_univ.prod ck).eventually_forall_of_forall_eventually fun z _ =>
      (op.preimage cF).mem_nhds (by simpa [F] using hc z.1)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds near] with r hr incl
  let frame : Path (a,r • A) (b,r • B) := c.prod (p.map (continuous_const_smul r))
  have h := follow_frames ck op (p := (a,r • A)) (q := (b,r • B)) ⟨frame,fun t => ⟨
    fun x y he => hp t (smul_right_injective _ (show 0 < r from hr).ne' he),
    fun x hx => incl (t,x) ⟨trivial,hx⟩⟩⟩
  exact h


end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.BandPlacement
