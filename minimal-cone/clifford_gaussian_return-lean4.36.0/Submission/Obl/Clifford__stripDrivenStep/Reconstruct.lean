import Submission.Obl.Clifford__stripDrivenStep.Trace
import Submission.Obl.Clifford__stripDrivenStep.Tube

/-! Smooth reconstruction near the whole triangle by solving directly for the
difference quotient of the amplitude. -/

open Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripDrive (Amplitude)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordWindowChart (compact)
open Submission.Obl.Clifford__radialParametrizations (openAt invertible)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep

abbrev Family := Pair → Pair → ℝ
def EvenFamily (U : ℝ × Pair → ℝ) := ∀ t r q, U (t,r,-q) = U (t,r,q)
def atAmp (p : Pair) (b : ℝ) : Triple := (p.1,p.2*b,p.2*(1-p.1*b^2))
def normalSlope (F : Triple → ℝ) (p : Pair) (b : ℝ) :=
  fderiv ℝ F (atAmp p b) (transv p b)

theorem atAmp_diff (p : Pair) (b : ℝ) : HasDerivAt (atAmp p) (p.2 • transv p b) b := by
  have h := hasDerivAt_id' b
  have hd := (hasDerivAt_const b p.1).prodMk ((h.const_mul p.2).prodMk
    ((((h.pow 2).const_mul p.1).const_sub 1).const_mul p.2))
  convert! hd using 1
  ext <;> simp [transv]; ring_nf; simp

theorem slope_sm {F : Pair → Triple → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun x : Pair × Pair × ℝ => normalSlope (F x.1) x.2.1 x.2.2) := by
  have hd : ContDiff ℝ ∞ (fun x : Pair × Pair × ℝ =>
      fderiv ℝ (F x.1) (atAmp x.2.1 x.2.2)) := by
    exact ContDiff.fderiv (f := fun x : Pair × Pair × ℝ => F x.1)
      (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) (by unfold atAmp; fun_prop) (by simp)
  exact hd.clm_apply (by unfold transv; fun_prop)

theorem slope_mir {F : Triple → ℝ} (hf : ContDiff ℝ ∞ F) (ho : ∀ z, F (mir z) = -F z)
    (p : Pair) (b : ℝ) : normalSlope F (rev p) b = normalSlope F p b := by
  let c (s : ℝ) := atAmp p b + s • transv p b
  let d (s : ℝ) := atAmp (rev p) b + s • transv (rev p) b
  have h (x : Pair) : HasDerivAt (fun s : ℝ => F (atAmp x b+s • transv x b))
      (normalSlope F x b) 0 := by
    have hd : HasDerivAt (fun s : ℝ => atAmp x b+s • transv x b) (transv x b) 0 :=
      by simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (transv x b)).const_add (atAmp x b))
    have he := (hf.differentiable (by simp)
      (atAmp x b+(0:ℝ) • transv x b)).hasFDerivAt.comp_hasDerivAt 0 hd
    rw [zero_smul,add_zero] at he
    exact he
  have he : (fun s => F (d s)) = fun s => -F (c (-s)) := by
    funext s
    rw [← ho]
    congr 1
    ext <;> simp [d,c,rev,atAmp,transv,mir] <;> ring
  have hd : HasDerivAt (fun s => F (d s)) (normalSlope F (rev p) b) 0 := h _
  rw [he] at hd
  have h' : HasDerivAt (fun s => F (c s)) (normalSlope F p b) (-(0:ℝ)) := by
    rw [neg_zero]; exact h _
  simpa using hd.unique (h'.comp 0 (hasDerivAt_id' (0:ℝ)).neg).neg

/-- Solve a scalar equation equal to a translation in the last argument on
the central slice. The solution respects reflection everywhere. -/
theorem implicit_even {f : (Pair × Pair) × ℝ → ℝ} {g : Shape}
    (hf : ContDiff ℝ ∞ f) (hg : Amplitude g)
    (he : ∀ z p b, f ((z,rev p),b) = f ((z,p),b))
    (h0 : ∀ p ∈ domain, ∀ b, f ((0,p),b) = b - g p) :
    ∃ Z : Family, ContDiff ℝ ∞ (Function.uncurry Z) ∧ (∀ z, Amplitude (Z z)) ∧
      (∀ p ∈ domain, Z 0 p = g p) ∧
      ∀ p ∈ domain, ∀ᶠ x in 𝓝 ((0:Pair),p), f (x,Z x.1 x.2) = 0 := by
  let F := fun x : (Pair × Pair) × ℝ => (x.1,f x)
  let j := fun p => (((0:Pair),p),g p)
  let K := j '' domain
  have hc : IsCompact K := compact.image ((continuous_const.prodMk continuous_id).prodMk hg.1.continuous)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hf
  have hj : InjOn F K := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ eq
    have h : p = q := congrArg (fun a => a.1.2) eq
    rw [h]
  have hd : ∀ x ∈ K, Function.Injective (fderiv ℝ F x) := by
    rintro _ ⟨p,hp,rfl⟩
    have hv := (hf.differentiable (by simp) (j p)).hasFDerivAt
    have h := hv.comp_hasDerivAt (g p)
      ((hasDerivAt_const (g p) ((0:Pair),p)).prodMk (hasDerivAt_id' (g p)))
    have h' : fderiv ℝ f (j p) (0,1) = 1 :=
      h.unique (((hasDerivAt_id' _).sub_const (g p)).congr_of_eventuallyEq
        (Eventually.of_forall (h0 _ hp)))
    rw [show fderiv ℝ F (j p) = _ from (hasFDerivAt_fst.prodMk hv).fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,a⟩ ha
    have hv₀ : v = 0 := congrArg Prod.fst ha
    subst v
    have e : fderiv ℝ f (j p) (0,a) = 0 := congrArg Prod.snd ha
    rw [show ((0,a) : (Pair × Pair) × ℝ) = a • ((0,1) : (Pair × Pair) × ℝ) by simp,
      map_smul,h',smul_eq_mul,mul_one] at e
    rw [e]; rfl
  obtain ⟨G,hG,hleft⟩ := inverse_on hc hF hj hd
  let U := fun x : Pair × Pair => (G (x,0)).2
  have hu : ContDiff ℝ ∞ U := (hG.comp (contDiff_id.prodMk contDiff_const)).snd
  have e0 (p) (hp : p ∈ domain) : F (j p) = ((0,p),0) := Prod.ext rfl
    ((h0 p hp _).trans (sub_self _))
  have hU (p) (hp : p ∈ domain) : U (0,p) = g p := by
    unfold U
    rw [← e0 p hp,(hleft _ (mem_image_of_mem j hp)).self_of_nhds]
  have hs (p) (hp : p ∈ domain) : ∀ᶠ x in 𝓝 ((0:Pair),p), f (x,U x) = 0 := by
    have hr : ∀ᶠ y in 𝓝 (((0:Pair),p),(0:ℝ)), F (G y) = y := by
      rw [← e0 _ hp,← openAt hF.contDiffAt (invertible (hd _ (mem_image_of_mem j hp))),eventually_map]
      filter_upwards [hleft _ (mem_image_of_mem j hp)] with y hy
      rw [hy]
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hr] with x hx
    have hx' : (G (x,0)).1 = x := congrArg Prod.fst hx
    exact (congrArg (fun a => f (a,U x)) hx'.symm).trans (congrArg Prod.snd hx)
  let R := fun x : Pair × Pair => (x.1,rev x.2)
  have hR : ContDiff ℝ ∞ R := by unfold R rev; fun_prop
  let Z := fun z p => (U (z,p) + U (z,rev p))/2
  have hz : ContDiff ℝ ∞ (Function.uncurry Z) := (hu.add (hu.comp hR)).div_const _
  have hp' (p : Pair) (hp : p ∈ domain) : rev p ∈ domain := ⟨by simpa [rev] using hp.1,hp.2⟩
  have hrev (p : Pair) (hp : p ∈ domain) : U (0,rev p) = g p := (hU _ (hp' _ hp)).trans (hg.2 _ _)
  refine ⟨Z,hz,fun z => ⟨hz.comp (contDiff_const.prodMk contDiff_id),
    by intros; simp [Z,rev,add_comm]⟩,fun p hp => ?_,?_⟩
  · unfold Z
    rw [hU p hp,hrev p hp]; ring
  intro p hp
  have ht : Tendsto (fun x => (x,U (R x))) (𝓝 ((0:Pair),p)) (𝓝 (j p)) := by
    have hm := tendsto_id.prodMk_nhds ((hu.continuous.comp hR.continuous).tendsto ((0:Pair),p))
    simp only [Function.comp_apply,R,hrev _ hp] at hm
    exact hm
  filter_upwards [hs p hp,hR.continuous.continuousAt.eventually (hs _ (hp' p hp)),
    ht.eventually (hleft _ (mem_image_of_mem j hp))] with x hx hy hl
  change f ((x.1,rev x.2),U (R x)) = 0 at hy
  rw [he] at hy
  change G (x,f (x,U (R x))) = (x,U (R x)) at hl
  rw [hy] at hl
  have eq := congrArg Prod.snd hl
  change U x = U (R x) at eq
  have hz' : Z x.1 x.2 = U x := by change (U x + U (R x))/2 = _; rw [← eq]; ring
  rw [hz',hx]


namespace Tube
variable {A : Shape} {p : Pair} (C : Tube A)

def level (e : ℝ) (V : Shape) (x : Triple) :=
  C.height x + e * T V (C.point x)

theorem level_sm (e : ℝ) {V : Shape} (hv : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (C.level e V) :=
  C.height_sm.add (contDiff_const.mul ((contDiff_snd.mul hv).comp C.point_sm))

theorem level_odd (e : ℝ) {V : Shape} (he : ∀ r q, V (r,-q) = V (r,q)) (x : Triple) :
    C.level e V (mir x) = -C.level e V x := by
  unfold level height T point basePt
  rw [C.symm]
  simp [mir,he]
  ring

theorem level_center (e : ℝ) (V : Shape) (hp : p ∈ domain) :
    C.level e V (data A p) = e * T V p := by
  simp [level,height,point,C.center hp,basePt,pack]

theorem near_center (hp : p ∈ domain) :
    ∀ᶠ y in 𝓝 p, C.pin (data A y) = pack y 0 := by
  have hc : Continuous (fun y => pack y 0) := by unfold pack; fun_prop
  filter_upwards [hc.continuousAt.eventually (C.inv p hp)] with y hy
  rwa [frame_zero] at hy

def trial (e : ℝ) (U : ℝ × Pair → ℝ) (z : Pair) :=
  C.level (e*z.1) (fun p => U (z.2,p))

theorem trial_sm (e : ℝ) {U : ℝ × Pair → ℝ} (hu : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (Function.uncurry (C.trial e U)) := by
  have h := C.point_sm.comp (contDiff_snd (F := Triple) (E := Pair))
  exact (C.height_sm.comp contDiff_snd).add ((contDiff_const.mul contDiff_fst.fst).mul
    (h.snd.mul (hu.comp (contDiff_fst.snd.prodMk h))))

theorem trial_zero (e : ℝ) (U : ℝ × Pair → ℝ) : C.trial e U 0 = C.height := by
  ext; simp [trial,level]

end Tube

def moved (A : Shape) (Z : Family) (z : Pair) : Shape := A + z.1 • Z z

theorem moved_amp {A : Shape} {Z : Family} (h : Amplitude A) (hz : ∀ z, Amplitude (Z z))
    (z : Pair) : Amplitude (moved A Z z) :=
  ⟨h.1.add ((hz z).1.const_smul z.1),fun r q => by simp [moved,h.2,(hz z).2]⟩

theorem moved_sm {A : Shape} {Z : Family} (h : ContDiff ℝ ∞ A)
    (hz : ContDiff ℝ ∞ (Function.uncurry Z)) :
    ContDiff ℝ ∞ (Function.uncurry (moved A Z)) :=
  (h.comp contDiff_snd).add (contDiff_fst.fst.smul hz)

@[simp] theorem moved_zero (A : Shape) (Z : Family) : moved A Z 0 = A := by simp [moved]

theorem sl_der {F : Triple → ℝ} (hf : ContDiff ℝ ∞ F) (p : Pair) (a b t : ℝ) :
    HasDerivAt (fun t : ℝ => F (atAmp p (a+t*b))) (p.2*b * normalSlope F p (a+t*b)) t := by
    have h := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
      ((atAmp_diff p (a+t*b)).scomp t (((hasDerivAt_id' t).mul_const b).const_add a))
    rw [one_mul,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
    rw [mul_left_comm] at h
    rw [mul_assoc]
    exact h

theorem sl_cont {F : Triple → ℝ} (hf : ContDiff ℝ ∞ F) (p : Pair) (a b : ℝ) :
    Continuous (fun t : ℝ => normalSlope F p (a+t*b)) :=
    ((hf.fderiv_right (m := ∞) (by simp)).continuous.comp
      (show Continuous (fun t : ℝ => atAmp p (a+t*b)) by unfold atAmp; fun_prop)).clm_apply
      (by unfold transv; fun_prop)

set_option maxHeartbeats 220000 in
theorem slope_integral {F : Triple → ℝ} (hf : ContDiff ℝ ∞ F) (p : Pair) (a b : ℝ) :
    F (atAmp p (a+b)) - F (atAmp p a) =
      p.2*b * ∫ t : ℝ in 0..1, normalSlope F p (a+t*b) := by
  let f := fun t => F (atAmp p (a+t*b))
  have hd := sl_der hf p a b
  have hc := sl_cont hf p a b
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hd t) ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at he
  simpa only [one_mul,zero_mul,add_zero] using he.symm

theorem reconstruct {A : Shape} (h : Center A) (C : Tube A) (e : ℝ)
    {U : ℝ × Pair → ℝ} (hu : ContDiff ℝ ∞ U) (hu' : EvenFamily U) :
    ∃ Z : Family, ContDiff ℝ ∞ (Function.uncurry Z) ∧ (∀ z, Amplitude (Z z)) ∧
      (∀ p ∈ domain, Z 0 p = -(e * U (0,p))) ∧
      ∀ p ∈ domain, ∀ᶠ x in 𝓝 ((0:Pair),p),
        C.trial e U x.1 (data (moved A Z x.1) x.2) = 0 := by
  let avg (z p : Pair) (b : ℝ) :=
    ∫ t : ℝ in 0..1, normalSlope (C.trial e U z) p (A p + t*(z.1*b))
  let f := fun x : (Pair × Pair) × ℝ => x.2 * avg x.1.1 x.1.2 x.2 + e * U (x.1.1.2,x.1.2)
  have hs : ContDiff ℝ ∞ f := by
    have ha : ContDiff ℝ ∞ (fun x : (Pair × Pair) × ℝ => avg x.1.1 x.1.2 x.2) := by
      have hx := h.amp.1
      let L := fun x : ((Pair × Pair) × ℝ) × ℝ =>
        (x.1.1.1,x.1.1.2,A x.1.1.2+x.2*(x.1.1.1.1*x.1.2))
      have hl : ContDiff ℝ ∞ L := contDiff_fst.fst.fst.prodMk (contDiff_fst.fst.snd.prodMk
        ((hx.comp contDiff_fst.fst.snd).add (contDiff_snd.mul
          (contDiff_fst.fst.fst.fst.mul contDiff_fst.snd))))
      exact ((slope_sm (C.trial_sm e hu)).comp hl).parametric_intervalIntegral
    exact (contDiff_snd.mul ha).add
      (contDiff_const.mul (hu.comp (contDiff_fst.fst.snd.prodMk contDiff_fst.snd)))
  have he (z p : Pair) (b : ℝ) : f ((z,rev p),b) = f ((z,p),b) := by
    have ht : ContDiff ℝ ∞ (C.trial e U z) :=
      (C.trial_sm e hu).comp (contDiff_const.prodMk contDiff_id)
    have hm := slope_mir ht (C.level_odd _ (V := fun p => U (z.2,p)) (hu' z.2))
    have hr : A (rev p) = A p := h.amp.2 _ _
    simp only [f,avg,hr,hm,show U (z.2,rev p) = U (z.2,p) from hu' _ _ _]
  let g : Shape := fun p => -(e*U (0,p))
  have hg : Amplitude g :=
    ⟨(contDiff_const.mul (hu.comp (contDiff_const.prodMk contDiff_id))).neg,
      fun r q => by simp [g,hu' 0]⟩
  have h0 (p) (hp : p ∈ domain) (b : ℝ) : f ((0,p),b) = b - g p := by
    have ht : normalSlope C.height p (A p) = 1 := C.height_deriv h hp
    simp [f,avg,g,C.trial_zero,ht]
  obtain ⟨Z,hZ,ha,hZ0,hsolve⟩ := implicit_even hs hg he h0
  refine ⟨Z,hZ,ha,hZ0,fun p hp => ?_⟩
  filter_upwards [hsolve p hp, continuous_snd.continuousAt.eventually (C.near_center hp)]
    with ⟨z,y⟩ hz hy
  change C.pin (data A y) = pack y 0 at hy
  change Z z y * avg z y (Z z y) + e*U (z.2,y) = 0 at hz
  have ht : ContDiff ℝ ∞ (C.trial e U z) :=
    (C.trial_sm e hu).comp (contDiff_const.prodMk contDiff_id)
  have hl : C.trial e U z (atAmp y (A y)) = e*z.1 * (y.2*U (z.2,y)) := by
    change C.trial e U z (data A y) = _
    simp [Tube.trial,Tube.level,Tube.height,Tube.point,hy,T,basePt,pack]
  have hi : C.trial e U z (data (moved A Z z) y) - C.trial e U z (atAmp y (A y)) =
      y.2*(z.1*Z z y) * avg z y (Z z y) := slope_integral ht y (A y) _
  dsimp only
  linear_combination hi + hl + y.2*z.1*hz

end Submission.Obl.Clifford__stripDrivenStep
