-- From o045, branch x0112 at 1ed384f, Submission/Obl/Piccirillo__matchSplitRims/CapContraction.lean.
-- Adapted from o030, branch x0056 at 5d6ffe0, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/CapContraction.lean.
import Submission.Obl.Piccirillo__roundUnusedRectangles.RelativeMotion
import Submission.Obl.Piccirillo__roundUnusedRectangles.Frames
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Lift

namespace Submission.Obl.Piccirillo__roundUnusedRectangles

open LeanEval.KnotTheory Set Function Filter
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Lib.KnotTrace
open scoped Topology ContDiff Real unitInterval

private theorem unit_inj : InjOn unitVec (Ico 0 (2 * π)) := by
  intro x hx y hy he
  obtain ⟨k,hk⟩ := (unit_eq_iff ..).mp he
  have hP : 0 < 2*π := by positivity
  rcases lt_trichotomy k 0 with hk' | rfl | hk'
  · have h : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    linarith [mul_le_mul_of_nonneg_right h hP.le, hx.1, hy.2]
  · simpa using hk
  · have h : 1 ≤ (k:ℝ) := by exact_mod_cast hk'
    linarith [mul_le_mul_of_nonneg_right h hP.le, hy.1, hx.2]

private theorem circle_smooth : ContDiff ℝ ∞ unitVec := by
  unfold unitVec
  fun_prop

private theorem angular_deriv (t : ℝ) :
    HasDerivAt unitVec (- Real.sin t, Real.cos t) t :=
  (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)

private theorem angular_nonzero (t : ℝ) : (-Real.sin t, Real.cos t) ≠ (0 : Plane) := by
  rintro he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [Prod.fst_zero, neg_eq_zero, Prod.snd_zero] at hx hy
  nlinarith [Real.sin_sq_add_cos_sq t]

private theorem radial_mem {r : ℝ} (hr : r ∈ Ioc 0 1) (t : ℝ) : r • unitVec t ∈ disk2 := by
  change (r * Real.cos t)^2 + (r * Real.sin t)^2 ≤ 1
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [hr.1, hr.2]

private theorem cap_deriv {f : Plane → R3} (hf : ContDiff ℝ ∞ f) (r t : ℝ) :
    deriv (fun s => f (r • unitVec s)) t =
      fderiv ℝ f (r • unitVec t) (r • (-Real.sin t, Real.cos t)) :=
  ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ((angular_deriv t).const_smul r)).deriv

/-- Concentric circles in the parameter disk give a connected family of regular knots. -/
private noncomputable def radialKnot (f : Plane → R3) (hf : ContDiff ℝ ∞ f) (hi : InjOn f disk2)
    (hd : ∀ x ∈ disk2, Injective (fderiv ℝ f x)) (r : Ioc (0:ℝ) 1) : Knot where
  curve t := f (r.val • unitVec t)
  smooth := hf.comp (circle_smooth.const_smul _)
  periodic t := by rw [unit_periodic t]
  injOn x hx y hy he := unit_inj hx hy (smul_right_injective _ r.property.1.ne'
    (hi (radial_mem r.2 x) (radial_mem r.2 y) he))
  immersion t := by
    rw [cap_deriv hf]
    exact (hd _ (radial_mem r.2 t)).ne ((smul_ne_zero r.2.1.ne' (angular_nonzero t))) |>.trans_eq
      (map_zero _)

/-- The boundary of an embedded cap can be shrunk to any positive concentric
parameter radius by an ambient isotopy fixing every point of a closed set disjoint
from the cap disk. This works with the original circle parametrization. -/
theorem relative_shrink_cap (f : Plane → R3) (hf : ContDiff ℝ ∞ f) (hi : InjOn f disk2)
    (hd : ∀ x ∈ disk2, Injective (fderiv ℝ f x)) {S : Set R3} (hS : IsClosed S)
    (hdis : Disjoint (f '' disk2) S) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    RelativeMotion S (fun t => f (unitVec t)) (fun t => f (r • unitVec t)) := by
  let J := radialKnot f hf hi hd
  have hv (p : Ioc (0:ℝ) 1 × ℝ) : (J p.1).curve p.2 = f (p.1.val • unitVec p.2) := rfl
  have du (p : Ioc (0:ℝ) 1 × ℝ) : deriv (J p.1).curve p.2 =
      fderiv ℝ f (p.1.val • unitVec p.2) (p.1.val • (-Real.sin p.2, Real.cos p.2)) :=
    cap_deriv hf _ _
  have dis (a) : Disjoint (range (J a).curve) S :=
    hdis.mono_left (by rintro _ ⟨t,rfl⟩; exact ⟨_, radial_mem a.2 t, rfl⟩)
  have hJ : Continuous (fun p : Ioc (0:ℝ) 1 × ℝ => (J p.1).curve p.2) := by
    simp_rw [hv]
    exact hf.continuous.comp ((continuous_subtype_val.comp continuous_fst).smul
      (circle_smooth.continuous.comp continuous_snd))
  have hJ' : Continuous (fun p : Ioc (0:ℝ) 1 × ℝ => deriv (J p.1).curve p.2) := by
    simp_rw [du]
    apply Continuous.clm_apply
    · exact (hf.continuous_fderiv (by simp)).comp ((continuous_subtype_val.comp continuous_fst).smul
        (circle_smooth.continuous.comp continuous_snd))
    · fun_prop
  let : PreconnectedSpace (Ioc (0:ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  have h := relative_motion_of_family J S hS dis hJ hJ' ⟨1, by simp⟩ ⟨r, hr⟩
  simpa only [J, radialKnot, one_smul] using h

/-- Identify the parametrized boundaries of a smooth family of cap disks disjoint from S. -/
private theorem boundary_family (G : ℝ × Plane → R3) (hG : ContDiff ℝ ∞ G)
    {S : Set R3} (hS : IsClosed S)
    (hi : ∀ t : unitInterval, InjOn (fun x => G (t,x)) disk2)
    (hd : ∀ (t : unitInterval) (x : Plane), x ∈ disk2 → Injective (fderiv ℝ (fun y => G (t,y)) x))
    (hdis : ∀ (t : unitInterval) (x : Plane), x ∈ disk2 → G (t,x) ∉ S) :
    RelativeMotion S (fun s => G (0, unitVec s)) (fun s => G (1, unitVec s)) := by
  have sm (t : unitInterval) : ContDiff ℝ ∞ (fun x => G (t,x)) :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  let J (t : unitInterval) := radialKnot _ (sm t) (hi t) (hd t) ⟨1, by simp⟩
  have cv (t : unitInterval) : (J t).curve = fun s => G (t,unitVec s) := by
    funext s
    change G (_, (1:ℝ) • _) = _
    rw [one_smul]
  have vc (p : unitInterval × ℝ) : deriv (J p.1).curve p.2 =
      fderiv ℝ G (p.1, unitVec p.2) (0,(-Real.sin p.2,Real.cos p.2)) := by
    rw [cv]
    exact ((hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const _ (p.1:ℝ)).prodMk (angular_deriv _))).deriv
  have hc : Continuous (fun p : unitInterval × ℝ => ((p.1:ℝ), unitVec p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (circle_smooth.continuous.comp continuous_snd)
  have dis (t : unitInterval) : Disjoint (range (J t).curve) S := by
    rw [cv]
    exact disjoint_left.mpr (fun _ ⟨s,hs⟩ => hs ▸ hdis t _
      (by simpa using radial_mem (r := 1) (by simp) s))
  simpa only [cv, (show ((0:unitInterval):ℝ) = 0 from rfl), (show ((1:unitInterval):ℝ) = 1 from rfl)] using
    relative_motion_of_family J S hS dis
      (by simp_rw [cv]; exact hG.continuous.comp hc)
      (by simp_rw [vc]; exact ((hG.continuous_fderiv (by simp)).comp hc).clm_apply (by fun_prop))
      0 1

/-- Interpolate the cap embedding to its affine Taylor polynomial at its center.
The spacetime map is an immersion and an embedding near the entire time segment
over the center, so on every sufficiently small parameter disk the interpolation
is through embedded disks, uniformly in time. -/
theorem relative_cap_tangent (f : Plane → R3) (hf : ContDiff ℝ ∞ f) (hi : InjOn f disk2)
    (hd : ∀ x ∈ disk2, Injective (fderiv ℝ f x)) {S : Set R3} (hS : IsClosed S)
    (hdis : Disjoint (f '' disk2) S) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), RelativeMotion S (fun t => f (unitVec t))
      (fun t => f 0 + r • fderiv ℝ f 0 (unitVec t)) := by
  let A := fderiv ℝ f 0
  let g (z : ℝ × Plane) := f z.2 + z.1 • (f 0 + A z.2 - f z.2)
  let G (z : ℝ × Plane) := (z.1, g z)
  have hg : ContDiff ℝ ∞ g := (hf.comp contDiff_snd).add (contDiff_fst.smul
    ((contDiff_const.add (A.contDiff.comp contDiff_snd)).sub (hf.comp contDiff_snd)))
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk hg
  have zmem : (0:Plane) ∈ disk2 := by norm_num [disk2]
  have hinjA : Injective A := hd _ zmem
  have zero_g (t : ℝ) : g (t,0) = f 0 := by simp [g]
  have dG (t : ℝ) : Injective (fderiv ℝ G (t,0)) := by
    have d := (hf.differentiable (by simp) 0).hasFDerivAt.comp (t,(0:Plane)) (hasFDerivAt_snd (𝕜 := ℝ))
    have da := A.hasFDerivAt.comp (t,(0:Plane)) (hasFDerivAt_snd (𝕜 := ℝ))
    have der := hasFDerivAt_fst.prodMk (d.add (hasFDerivAt_fst.smul (((da.const_add (f 0)).sub d))))
    rw [show fderiv ℝ G (t,0) = _ from der.fderiv]
    rintro ⟨t₁,x⟩ ⟨t₂,y⟩ he
    have hxy := congrArg Prod.snd he
    change A x + ((_) + _) = A y + ((_) + _) at hxy
    simp [A, Function.comp_def] at hxy
    exact Prod.ext (congrArg (Prod.fst : ℝ × R3 → ℝ) he) (hinjA hxy)
  let K := Icc (0:ℝ) 1 ×ˢ ({0} : Set Plane)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hGi : InjOn G K := by
    rintro ⟨t,_⟩ ⟨_,rfl⟩ ⟨s,_⟩ ⟨_,rfl⟩ h
    exact Prod.ext (congrArg (Prod.fst : ℝ × R3 → ℝ) h) rfl
  obtain ⟨W, hW, hKW, hWi⟩ := hGi.exists_isOpen_superset hK (fun _ _ => hG.continuous.continuousAt)
    (by
      rintro ⟨t,p⟩ ⟨_,rfl⟩
      obtain ⟨L, _, hL⟩ := Lib.TraceGluing.local_left_inverse hG.contDiffAt (dG t)
      exact ⟨_, hL, fun _ hp _ hq he => hp.symm.trans ((congrArg L he).trans hq)⟩)
  have dopen : IsOpen {z | Injective (fderiv ℝ G z)} :=
    ContinuousLinearMap.isOpen_injective.preimage (hG.continuous_fderiv (by simp))
  have h0S : f 0 ∉ S := disjoint_left.mp hdis (mem_image_of_mem f zmem)
  obtain ⟨U,V,_,hV,htU,h0V,hUV⟩ := generalized_tube_lemma (isCompact_Icc (a := (0:ℝ)) (b := 1))
    (isCompact_singleton (x := (0:Plane))) ((hW.inter dopen).inter (hS.isOpen_compl.preimage hg.continuous))
    (by rintro ⟨t,p⟩ ⟨ht,rfl⟩; exact ⟨⟨hKW ⟨ht,rfl⟩, dG t⟩, by simpa [zero_g] using h0S⟩)
  have hV0 := hV.mem_nhds (h0V rfl)
  have small : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ disk2, r • x ∈ V := by
    obtain ⟨U',_,hU',_,h0,hD,h⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
      Lib.SliceHandle.disk2_compact (hV.preimage (continuous_fst.smul continuous_snd))
      (by rintro ⟨r,p⟩ ⟨rfl,_⟩; simpa using mem_of_mem_nhds hV0)
    filter_upwards [hU'.mem_nhds (h0 rfl)] with r hr x hx
    exact @h (r,x) ⟨hr,hD hx⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds small,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr hsmall hr1
  have hr' : 0 < r := hr
  have hρ : r ∈ Ioc (0:ℝ) 1 := ⟨hr',hr1.le⟩
  apply (relative_shrink_cap f hf hi hd hS hdis hρ).trans
  let scaled (p : ℝ × Plane) := (p.1,r • p.2)
  have gm (t : unitInterval) {x : Plane} (hx : x ∈ disk2) := @hUV ((t:ℝ),r • x) ⟨htU t.2,hsmall x hx⟩
  have hb := boundary_family (g ∘ scaled) (hg.comp (by dsimp [scaled]; fun_prop)) hS (by
    intro t x hx y hy eq
    have e := hWi (gm t hx).1.1 (gm t hy).1.1 (Prod.ext rfl eq)
    exact smul_right_injective _ hr'.ne' (congrArg Prod.snd e)) (by
    intro t x hx
    let z : ℝ × Plane := (t,r • x)
    have dw := (hasFDerivAt_const (𝕜 := ℝ) (t:ℝ) x).prodMk ((hasFDerivAt_id x).const_smul r)
    have d := (hg.differentiable (by simp) z).hasFDerivAt.comp x dw
    rw [show fderiv ℝ (fun y => (g ∘ scaled) (t,y)) x = _ from d.fderiv]
    intro v w eq
    have e : fderiv ℝ G z (0,r • v) = fderiv ℝ G z (0,r • w) := by
      rw [show fderiv ℝ G z = _ from (hasFDerivAt_fst.prodMk (hg.differentiable (by simp) z).hasFDerivAt).fderiv]
      exact Prod.ext rfl eq
    exact smul_right_injective _ hr'.ne' (congrArg Prod.snd ((gm t hx).1.2 e)))
    (fun t _ hx => (gm t hx).2)
  simpa [g, scaled, A, add_comm, add_left_comm, add_assoc] using hb

private theorem small_ellipses {a b : R3} {A B : Plane →L[ℝ] R3} (ha : Injective A)
    (hb : Injective B) {S : Set R3} (hS : IsClosed S) (path : JoinedIn Sᶜ a b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), RelativeMotion S (fun x => a + r • A (unitVec x))
      (fun x => b + r • B (unitVec x)) := by
  obtain ⟨c,hc⟩ := path
  obtain ⟨P,hP⟩ := joined_frames A B ha hb
  let F (r : ℝ) (t : unitInterval) (x : Plane) := c t + r • P t x
  have spatial : Continuous (fun z : ℝ × (unitInterval × Plane) => F z.1 z.2.1 z.2.2) := by
    dsimp [F]
    fun_prop
  have hdom : IsCompact (univ ×ˢ disk2 : Set (unitInterval × Plane)) :=
    isCompact_univ.prod Lib.SliceHandle.disk2_compact
  obtain ⟨U,V,hU,_,h0,hV,hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    hdom (hS.isOpen_compl.preimage spatial) (by
      rintro ⟨r,t,x⟩ ⟨rfl,_⟩
      simpa [F] using hc t)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds (h0 rfl))] with r hr hUr
  have hr' : r ≠ 0 := (show 0 < r from hr).ne'
  have sm (t : unitInterval) : ContDiff ℝ ∞ (F r t) := contDiff_const.add ((P t).contDiff.const_smul r)
  have hi (t : unitInterval) : Injective (F r t) :=
    fun _ _ eq => hP t (smul_right_injective _ hr' (add_left_cancel eq))
  have df (t : unitInterval) (x : Plane) : fderiv ℝ (F r t) x = r • P t :=
    (((P t).hasFDerivAt.const_smul r).const_add (c t)).fderiv
  have hd (t : unitInterval) (x : Plane) : Injective (fderiv ℝ (F r t) x) := by
    rw [df]
    exact fun _ _ eq => hP t (smul_right_injective _ hr' eq)
  let J (t : unitInterval) := radialKnot (F r t) (sm t) (hi t).injOn (fun x _ => hd t x) ⟨1,by simp⟩
  have hv (t : unitInterval) : (J t).curve = fun s => F r t (unitVec s) := by
    funext s
    change F _ _ ((1:ℝ) • _) = _
    rw [one_smul]
  have hJ' (t : unitInterval) (x : ℝ) :
      deriv (J t).curve x = r • P t (-Real.sin x,Real.cos x) := by
    rw [hv]
    exact (((sm t).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x (angular_deriv x)).deriv.trans
      (DFunLike.congr_fun (df _ _) _)
  have dis (t : unitInterval) : Disjoint (range (J t).curve) S := by
    rw [hv]
    apply disjoint_left.mpr
    rintro y ⟨u,rfl⟩
    exact @hUV (r,t,unitVec u) ⟨hUr,hV ⟨mem_univ _,by simpa using radial_mem (r := 1) (by simp) u⟩⟩
  have hm := relative_motion_of_family J S hS dis
    (by simp_rw [hv]; dsimp [F,unitVec]; fun_prop)
    (by simp_rw [hJ']; fun_prop) 0 1
  simpa only [hv,F,Path.source,Path.target] using hm

/-- Two smooth cap disks in the complement of a closed set have ambient-isotopic
oriented boundary parametrizations whenever their centers lie in the same path
component of the complement. Either parametrization may incorporate an orientation
reversal. The two cap disks may intersect each other. -/
theorem relative_caps_of_joined_centers
    (f g : Plane → R3) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (fi : InjOn f disk2) (gi : InjOn g disk2)
    (fd : ∀ x ∈ disk2, Injective (fderiv ℝ f x)) (gd : ∀ x ∈ disk2, Injective (fderiv ℝ g x))
    {S : Set R3} (hS : IsClosed S) (fs : Disjoint (f '' disk2) S) (gs : Disjoint (g '' disk2) S)
    (hpath : JoinedIn Sᶜ (f 0) (g 0)) :
    RelativeMotion S (fun s => f (unitVec s)) (fun s => g (unitVec s)) := by
  have h0 : (0:Plane) ∈ disk2 := by norm_num [disk2]
  have hu := relative_cap_tangent f hf fi fd hS fs
  have hv := relative_cap_tangent g hg gi gd hS gs
  have hp := small_ellipses (fd 0 h0) (gd 0 h0) hS hpath
  obtain ⟨_,⟨hm,hu,hv⟩⟩ := (hp.and (hu.and hv)).exists
  exact (hu.trans hm).trans hv.symm

end Submission.Obl.Piccirillo__roundUnusedRectangles
