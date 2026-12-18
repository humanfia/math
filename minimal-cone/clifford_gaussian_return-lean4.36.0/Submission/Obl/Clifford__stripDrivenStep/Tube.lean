import Submission.Lib.CliffordStripDrive
import Submission.Lib.CliffordWindowChart
import Submission.Obl.Clifford__radialParametrizations.Inverse
import Submission.Obl.Clifford__polynomialCompactness.Compactness

/-! A transverse coordinate in the three invariants. The section is
renormalized after adding a height. There is no division by q in this map. -/

open Filter Set
open scoped Topology ContDiff
open Submission.Lib.CliffordAngular.Angular (dt)
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive (Amplitude)
open Submission.Lib.CliffordWindowChart (compact LocalChart)
open Submission.Obl.Clifford__radialParametrizations (inverseCompact invertible openAt)
open Submission.Obl.Clifford__polynomialCompactness (smoothCutoff)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep

theorem inverse_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {f : E → E} (hf : ContDiff ℝ ∞ f) (hi : InjOn f K)
    (hd : ∀ x ∈ K, Function.Injective (fderiv ℝ f x)) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, g (f y) = y := by
  obtain ⟨g,hl,hr⟩ := inverseCompact hK hi (Eventually.of_forall fun _ => hf.contDiffAt)
    (fun x hx => invertible (hd x hx))
  have hc := hK.image hf.continuous
  obtain ⟨U,ho,hs,hU⟩ := mem_nhdsSet_iff_exists.mp hr
  obtain ⟨L,hL,h₁,h₂⟩ := exists_compact_between hc ho hs
  have hg : ContDiffOn ℝ ∞ g (interior L) :=
    fun _ hx => (show ContDiffAt ℝ ∞ g _ from (hU (h₂ (interior_subset hx))).2).contDiffWithinAt
  obtain ⟨G,hG,_,he⟩ := smoothCutoff hL hc.isClosed h₁ hg
  refine ⟨G,hG,fun x hx => ?_⟩
  filter_upwards [hf.continuous.continuousAt.eventually (he _ (mem_image_of_mem f hx)),
    (eventually_nhdsSet_iff_forall.mp hl x hx)] with y hy h
  exact hy.symm.trans h

def basePt (z : Triple) : Pair := (z.1,z.2.1)
def pack (p : Pair) (w : ℝ) : Triple := (p.1,p.2,w)
def mir (z : Triple) : Triple := (z.1,-z.2.1,-z.2.2)
def bend (A : Shape) (p : Pair) (w : ℝ) := A p * (p.2*A p+2*w)
def scaleH (w : ℝ) := Real.sqrt (1+w^2)
def frame (A : Shape) (x : Triple) : Triple :=
  let p := basePt x
  let w := x.2.2
  ((p.1+w^2)/(1+w^2),(T A p+w)/scaleH w,(p.2-p.1*bend A p w)/(1+w^2))

theorem scaleH_pos (w : ℝ) : 0 < scaleH w := by unfold scaleH; positivity
theorem scaleH_sq (w : ℝ) : scaleH w ^ 2 = 1+w^2 := Real.sq_sqrt (by positivity)
@[simp] theorem scaleH_zero : scaleH 0 = 1 := by simp [scaleH]
theorem scaleH_sm : ContDiff ℝ ∞ scaleH :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt (by intro; positivity)

variable {A : Shape} {p : Pair}

structure Center (A : Shape) : Prop where
  amp : Amplitude A
  room : Margins (1/100) A

theorem Center.upper (h : Center A) (hp : p ∈ domain) : |p.2| * A p ^ 2 < 1 :=
  (h.room.upper p hp).trans_lt (by norm_num)

theorem Center.slope (h : Center A) (hp : p ∈ domain) : 0 < dt (T A) p :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<1/100) (h.room.slope p hp)

theorem Center.inj (h : Center A) : InjOn (data A) domain := by
  have ht : LocalChart A := ⟨fun _ _ => Eventually.of_forall fun _ => h.amp.1.contDiffAt,
    h.amp.2,fun _ hp => h.slope hp⟩
  obtain ⟨B,hb,he⟩ := ht.extend (fun r q hq hr => h.upper (p := (r,q)) ⟨hq,hr⟩)
  have e (p) (hp : p ∈ domain) :
      Submission.Lib.CliffordTriangle.Triangle.chart B p = basePt (data A p) :=
    Prod.ext rfl (congrArg (p.2 * ·) (he _ hp).eq_of_nhds)
  intro p hp q hq heq
  apply Submission.Lib.CliffordTriangle.Triangle.chart_injective hb
  rw [e p hp,e q hq,heq]

theorem frame_sm (h : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (frame A) := by
  have hh := scaleH_sm
  have ha : ContDiff ℝ ∞ (A ∘ basePt) := h.comp (contDiff_fst.prodMk contDiff_snd.fst)
  have ht : ContDiff ℝ ∞ (fun x : Triple => T A (basePt x)) := contDiff_snd.fst.mul ha
  have hb : ContDiff ℝ ∞ (fun x : Triple => bend A (basePt x) x.2.2) := ha.mul (ht.add (contDiff_const.mul contDiff_snd.snd))
  have hd : ContDiff ℝ ∞ (fun x : Triple => 1+x.2.2^2) := contDiff_const.add (contDiff_snd.snd.pow 2)
  have hn : ∀ x : Triple, 1+x.2.2^2 ≠ 0 := by intro; positivity
  exact ((contDiff_fst.add (contDiff_snd.snd.pow 2)).div hd hn).prodMk
    (((ht.add contDiff_snd.snd).div (hh.comp contDiff_snd.snd) (fun _ => (scaleH_pos _).ne')).prodMk
      ((contDiff_snd.fst.sub (contDiff_fst.mul hb)).div hd hn))

theorem frame_zero (A : Shape) (p : Pair) : frame A (pack p 0) = data A p := by
  simp [frame,pack,basePt,T,D,bend,data]
  ring

theorem frame_mir (h : Amplitude A) (x : Triple) : frame A (mir x) = mir (frame A x) := by
  ext <;> simp [frame,mir,basePt,T,bend,scaleH,h.2] <;> ring

def transv (p : Pair) (b : ℝ) : Triple := (0,1,-2*p.1*b)

set_option maxHeartbeats 800000 in
theorem frame_deriv (h : ContDiff ℝ ∞ A) (p : Pair) (v : Triple) :
    let a := A p
    let da := fderiv ℝ A p (basePt v)
    fderiv ℝ (frame A) (pack p 0) v =
      (v.1, v.2.1*a+p.2*da+v.2.2,
        v.2.1-v.1*(p.2*a^2)-p.1*(v.2.1*a^2+2*a*p.2*da+2*a*v.2.2)) := by
  let z := pack p 0
  have hr := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hq := (hasFDerivAt_fst (𝕜 := ℝ) (p := z.2)).comp z hasFDerivAt_snd
  have hw := (hasFDerivAt_snd (𝕜 := ℝ) (p := z.2)).comp z hasFDerivAt_snd
  have ha := (h.differentiable (by simp) (basePt z)).hasFDerivAt.comp z (hr.prodMk hq)
  have hd := (hw.pow 2).const_add 1
  have hn : 1 + z.2.2 ^ 2 ≠ 0 := by positivity
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt z hd
  have hj := (hasDerivAt_inv (scaleH_pos z.2.2).ne').comp_hasFDerivAt z (hd.sqrt hn)
  have hb := (hr.fun_add (hw.pow 2)).fun_mul hi
  have ht := ((hq.fun_mul ha).fun_add hw).fun_mul hj
  have hu := (hq.fun_sub (hr.fun_mul (ha.fun_mul ((hq.fun_mul ha).fun_add (hw.const_mul 2))))).fun_mul hi
  have H := hb.prodMk (ht.prodMk hu)
  unfold frame
  simp only [div_eq_mul_inv]
  exact (congrArg (fun L : Triple →L[ℝ] Triple => L v) H.fderiv).trans (by
    ext <;> simp [z,pack,ContinuousLinearMap.comp_apply,basePt,scaleH] <;> ring)

theorem frame_regular (h : ContDiff ℝ ∞ A) (hp : p ∈ domain) :
    Function.Injective (fderiv ℝ (frame A) (pack p 0)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v he
  rw [frame_deriv h] at he
  have ⟨hr,ht,hq⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  change v.1 = 0 at hr
  simp only [hr,zero_mul,sub_zero] at ht hq
  have h₀ := (abs_nonneg _).trans hp.1
  have hn : 0 < 1+p.1*A p^2 := by positivity
  have hs : (1+p.1*A p^2)*v.2.1 = 0 := by
    linear_combination hq + 2*p.1*A p * ht
  have hv := (mul_eq_zero.mp hs).resolve_left hn.ne'
  have hb : basePt v = 0 := Prod.ext hr hv
  rw [hb,map_zero,hv] at ht
  exact Prod.ext hr (Prod.ext hv (by simpa using ht))

structure Tube (A : Shape) where
  pin : Triple → Triple
  sm : ContDiff ℝ ∞ pin
  symm : ∀ x, pin (mir x) = mir (pin x)
  inv : ∀ p ∈ domain, ∀ᶠ y in 𝓝 (pack p 0), pin (frame A y) = y

theorem tube_exists (h : Center A) : Nonempty (Tube A) := by
  let K := (fun p => pack p 0) '' domain
  have hc : IsCompact K := compact.image (by unfold pack; fun_prop)
  have hi : InjOn (frame A) K := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ he
    rw [frame_zero,frame_zero] at he
    rw [h.inj hp hq he]
  have hd : ∀ x ∈ K, Function.Injective (fderiv ℝ (frame A) x) := by
    rintro _ ⟨p,hp,rfl⟩
    exact frame_regular h.amp.1 hp
  obtain ⟨g,hg,he⟩ := inverse_on hc (frame_sm h.amp.1) hi hd
  let G (z : Triple) := (1/2:ℝ) • (g z + mir (g (mir z)))
  have hm : ContDiff ℝ ∞ mir := by unfold mir; fun_prop
  refine ⟨⟨G,by unfold G; fun_prop,?_,?_⟩⟩
  · intro x
    ext <;> simp [G,mir]; ring
  intro p hp
  have hq : (p.1,-p.2) ∈ domain := ⟨by simpa using hp.1,hp.2⟩
  have hm' : mir (pack p 0) ∈ K := by
    simpa [pack,mir] using (show pack (p.1,-p.2) 0 ∈ K from ⟨_,hq,rfl⟩)
  filter_upwards [he _ (show pack p 0 ∈ K from ⟨_,hp,rfl⟩),
    hm.continuous.continuousAt.eventually (he _ hm')] with x hx hx'
  unfold G
  rw [← frame_mir h.amp,hx,hx']
  ext <;> simp [mir] <;> ring

namespace Tube
variable (C : Tube A)

theorem center (hp : p ∈ domain) : C.pin (data A p) = pack p 0 := by
  rw [← frame_zero]
  exact (C.inv p hp).self_of_nhds

theorem rightInv (h : Center A) (hp : p ∈ domain) :
    ∀ᶠ x in 𝓝 (data A p), frame A (C.pin x) = x := by
  rw [← frame_zero,← openAt (frame_sm h.amp.1).contDiffAt (invertible (frame_regular h.amp.1 hp)),
    eventually_map]
  filter_upwards [C.inv p hp] with x hx
  rw [hx]

def height (x : Triple) := (C.pin x).2.2
def point (x : Triple) := basePt (C.pin x)

theorem height_sm : ContDiff ℝ ∞ C.height := C.sm.snd.snd
theorem point_sm : ContDiff ℝ ∞ C.point := C.sm.fst.prodMk C.sm.snd.fst

theorem height_deriv (h : Center A) (hp : p ∈ domain) :
    fderiv ℝ C.height (data A p) (transv p (A p)) = 1 := by
  let v : Triple := (0,0,1)
  have hd : fderiv ℝ (frame A) (pack p 0) v = transv p (A p) := by
    rw [frame_deriv h.amp.1]
    have hv : basePt v = 0 := rfl
    rw [hv,map_zero]
    ext <;> simp [v,transv]; ring
  have he : C.height ∘ frame A =ᶠ[𝓝 (pack p 0)] fun x => x.2.2 := by
    filter_upwards [C.inv p hp] with x hx
    simp [height,hx]
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (C.height_sm.differentiable (by simp) _) ((frame_sm h.amp.1).differentiable
    (by simp) _),frame_zero] at he'
  rw [← hd,← ContinuousLinearMap.comp_apply,he']
  have hh := (hasFDerivAt_snd (𝕜 := ℝ) (p := (pack p 0).2)).comp (pack p 0) hasFDerivAt_snd
  exact DFunLike.congr_fun hh.fderiv v
end Tube
end Submission.Obl.Clifford__stripDrivenStep
