import Submission.Lib.TubeGerms
import Submission.Obl.Piccirillo__existsZeroFraming.Collar
import Submission.Obl.Piccirillo__projectVertexStep.CircleLift

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.TubeGerms (flip)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__projectVertexStep (exists_injective_lift lift_add_period)
open scoped ContDiff Topology Real

noncomputable section
private abbrev P := 2 * π
local instance : Fact (0 < P) := ⟨by dsimp [P]; positivity⟩

def circleArg (s : ℝ) : circle1 := ⟨unitVec s,mem_circle.mpr (radius_unit s)⟩

private theorem angle_homeo : ∃ e : AddCircle P ≃ₜ circle1, ∀ s : ℝ, e s = circleArg s := by
  let per : Periodic circleArg P := fun t => Subtype.ext (unit_periodic t)
  let a := per.lift
  have ca : Continuous a := QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
    ((show Continuous unitVec by unfold unitVec; fun_prop).subtype_mk _ : Continuous circleArg)
  have ia : Injective a := by
    intro x y eq
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨k,eq⟩ := (unit_eq_iff s t).mp (congrArg Subtype.val eq)
    change (s : AddCircle P) = t
    rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
    exact ⟨k,by rw [zsmul_eq_mul]; change (k:ℝ)*(2*π) = s-t; linarith⟩
  have sa : Surjective a := fun x => ⟨(angleOf x.val : ℝ),Subtype.ext (unit_of_mem x.2)⟩
  let e := Equiv.ofBijective a ⟨ia,sa⟩
  have ce : Continuous e := ca
  exact ⟨ce.homeoOfEquivCompactToT2,fun _ => rfl⟩

/-- Recover the signed derivative and signed period of a regular angular
change in the real covering coordinate. -/
theorem angular_lift (c : circle1 ≃ₜ circle1)
    (reg : ∀ s, RegularAt (fun x => (c (circleArg x)).val) s) :
    ∃ (f : ℝ → ℝ) (e : ℝ), ContDiff ℝ ∞ f ∧ (e = 1 ∨ e = -1) ∧
    (∀ s, 0 < e * deriv f s) ∧ (∀ s, f (s+P) = f s + e*P) ∧
    ∀ s, unitVec (f s) = (c (circleArg s)).val := by
  obtain ⟨a,ha⟩ := angle_homeo
  let b := (a.trans c).trans a.symm
  obtain ⟨f,hc,hi,hf⟩ := exists_injective_lift b
  have eq (s : ℝ) : unitVec (f s) = (c (circleArg s)).val := by
    have he : a (f s : AddCircle P) = c (circleArg s) := by rw [hf]; simp [b,ha]
    simpa only [ha,circleArg] using congrArg Subtype.val he
  have fs : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun s => by
    obtain ⟨L,hL,inv⟩ := Submission.Lib.TraceGluing.local_left_inverse (unitVec_reg (f s)).smooth
      (unitVec_reg (f s)).inj
    rw [eq] at hL
    apply (hL.comp s (reg s).smooth).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt (x := s) inv] with y hy
    simpa only [comp_apply,← eq] using hy.symm
  have dn (s : ℝ) : deriv f s ≠ 0 := by
    have ir := (reg s).inj
    rw [show (fun x => (c (circleArg x)).val) = unitVec ∘ f from funext fun y => (eq y).symm,
      fderiv_comp _ ((unitVec_reg _).smooth.differentiableAt (by decide))
        (fs.differentiable (by decide) s)] at ir
    have df : Injective (fderiv ℝ f s) := Injective.of_comp (f := fderiv ℝ unitVec (f s)) ir
    exact fun h => one_ne_zero (df (h.trans (map_zero _).symm))
  rcases hc.strictMono_of_inj hi with mono | anti
  · exact ⟨f,1,fs,Or.inl rfl,fun s => by
      rw [one_mul]; exact lt_of_le_of_ne mono.monotone.deriv_nonneg (Ne.symm (dn s)),
      fun s => by rw [one_mul]; exact lift_add_period hc mono b.injective hf s,eq⟩
  · have neg : ∀ s : ℝ, ((-f s : ℝ) : AddCircle P) = -b s := fun s => by rw [AddCircle.coe_neg,hf]
    have hp := lift_add_period hc.neg anti.neg (neg_injective.comp b.injective) neg
    exact ⟨f,-1,fs,Or.inr rfl,fun s => by
      rw [neg_one_mul,neg_pos]; exact lt_of_le_of_ne anti.antitone.deriv_nonpos (dn s),
      fun s => by have := hp s; change -f (s+P) = -f s+P at this; linarith,eq⟩

/-- A smooth family of radius-preserving changes of the angular coordinate. -/
structure Angles (c : circle1 ≃ₜ circle1) where
  sign : Bool
  A : ℝ → Plane → Plane
  smooth : ∀ t p, 0 < radius p → ContDiffAt ℝ ∞ (uncurry A) (t,p)
  regular : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, 0 < radius p → RegularAt (A t) p
  rad : ∀ t p, radius (A t p) = radius p
  on_direction : ∀ t p, 0 < radius p → A t (direction p) = direction (A t p)
  inj : ∀ t ∈ Icc (0:ℝ) 1, Injective (A t)
  start : ∀ p : circle1, A 0 p.val = (c p).val
  finish : ∀ p : Plane, A 1 p = flip sign p

/-- Interpolate angular lifts in the real covering coordinate. The radial
coordinate is fixed and the angular derivative keeps its sign. -/
theorem angles_exist (c : circle1 ≃ₜ circle1)
    (reg : ∀ s, RegularAt (fun x => (c (circleArg x)).val) s) : Nonempty (Angles c) := by
  obtain ⟨f,e,sf,sign,df,pf,cf⟩ := angular_lift c reg
  let ψ (t s : ℝ) := (1-t)*f s + t*(e*s)
  have sψ : ContDiff ℝ ∞ (uncurry ψ) :=
    ((contDiff_const.sub contDiff_fst).mul (sf.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_const.mul contDiff_snd))
  have ee : e*e = 1 := by rcases sign with rfl | rfl <;> norm_num
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (s : ℝ) : 0 < e * deriv (ψ t) s := by
    have hd : HasDerivAt (ψ t) ((1-t)*deriv f s+t*(e*1)) s :=
      (((sf.differentiable (by decide) s).hasDerivAt.const_mul _).add
        (((hasDerivAt_id s).const_mul e).const_mul t))
    rw [hd.deriv,show e*((1-t)*deriv f s+t*(e*1)) = (1-t)*(e*deriv f s)+t*(e*e) by ring,ee,mul_one]
    by_cases hz : t = 0
    · simpa [hz] using df s
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (df s).le)
        (lt_of_le_of_ne ht.1 (Ne.symm hz))
  have inc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Injective (ψ t) := by
    rcases sign with rfl | rfl
    · exact (strictMono_of_deriv_pos (fun x => by simpa using pos t ht x)).injective
    · exact (strictAnti_of_deriv_neg (fun x => by simpa using pos t ht x)).injective
  have per : Periodic (fun s => f s-e*s) P := fun s => by dsimp only; rw [pf]; ring
  have shift (t s : ℝ) (k : ℤ) : ψ t (s+(k:ℝ)*P) = ψ t s + e*((k:ℝ)*P) := by
    have eq := per.int_mul k s
    change f (s+(k:ℝ)*P)-e*(s+(k:ℝ)*P) = f s-e*s at eq
    dsimp [ψ]
    linear_combination (1-t)*eq
  have respect (t : ℝ) {s r : ℝ} (h : unitVec s = unitVec r) :
      unitVec (ψ t s) = unitVec (ψ t r) := by
    obtain ⟨k,h⟩ := (unit_eq_iff s r).mp h
    rw [unit_eq_iff,h,shift]
    rcases sign with rfl | rfl
    · exact ⟨k,by simp [P]⟩
    · exact ⟨-k,by simp [P]⟩
  have reflect (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) {s r : ℝ}
      (h : unitVec (ψ t s) = unitVec (ψ t r)) : unitVec s = unitVec r := by
    obtain ⟨k,hk⟩ := (unit_eq_iff ..).mp h
    apply (unit_eq_iff ..).mpr
    rcases sign with rfl | rfl
    · exact ⟨k,inc t ht (hk.trans (by simpa only [one_mul] using (shift t r k).symm))⟩
    · exact ⟨-k,inc t ht (hk.trans (by simpa only [Int.cast_neg,neg_mul,neg_one_mul,one_mul,neg_neg]
          using (shift t r (-k)).symm))⟩
  let A (t : ℝ) (p : Plane) := polar (radius p,ψ t (angleOf p))
  have ra (t p) : radius (A t p) = radius p := radius_polar (radius_nonneg p) _
  have ap (t : ℝ) {r : ℝ} (hr : 0 < r) (s : ℝ) :
      A t (polar (r,s)) = polar (r,ψ t s) := by
    have h := polar_angle (polar (r,s))
    rw [radius_polar hr.le] at h
    have eq := smul_right_injective Plane hr.ne' (show r • unitVec (angleOf (polar (r,s))) = r • unitVec s from h)
    change polar (radius (polar (r,s)),_) = _
    rw [radius_polar hr.le]
    exact congrArg (r • ·) (respect t eq)
  have on_unit (t s : ℝ) : A t (unitVec s) = unitVec (ψ t s) := by
    simpa only [polar,one_smul] using ap t (r := 1) zero_lt_one s
  have sa (t p) (hr : 0 < radius p) : ContDiffAt ℝ ∞ (uncurry A) (t,p) := by
    obtain ⟨C,rg,_,hc⟩ := Submission.Obl.Piccirillo__existsZeroFraming.polar_inverse p hr
    let G (q : ℝ × Plane) := polar ((C q.2).1,ψ q.1 (C q.2).2)
    have hC := rg.smooth.comp (t,p) contDiffAt_snd
    have sg : ContDiffAt ℝ ∞ G (t,p) := polar_smooth.contDiffAt.comp _
      (hC.fst.prodMk (sψ.contDiffAt.comp _ (contDiffAt_fst.prodMk hC.snd)))
    apply sg.congr_of_eventuallyEq
    filter_upwards [(continuousAt_snd (p := (t,p))).preimage_mem_nhds hc] with q eq
    exact (congrArg (A q.1) eq.1.symm).trans (ap _ eq.2 _)
  have rA (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (p : Plane) (hp : 0 < radius p) : RegularAt (A t) p := by
    let z : Plane := (radius p,angleOf p)
    have hψ : ContDiffAt ℝ ∞ (fun q : Plane => ψ t q.2) z :=
      sψ.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_snd)
    have tri := triangular_snd (p := z) hψ (show deriv (ψ t) z.2 ≠ 0 from
      fun h => (pos t ht _).ne' (by rw [h,mul_zero]))
    have sp : RegularAt (polar ∘ fun q : Plane => (q.1,ψ t q.2)) z := (polar_reg (z := (z.1,ψ t z.2)) hp.ne').comp (f := fun q : Plane => (q.1,ψ t q.2)) tri
    have ev : A t ∘ polar =ᶠ[𝓝 z] polar ∘ (fun q : Plane => (q.1,ψ t q.2)) :=
      ((continuousAt_fst (p := z)).eventually_const_lt (show 0 < z.1 from hp)).mono fun q h => ap _ h _
    exact polar_angle p ▸ regular_of_coords (polar_reg (z := z) hp.ne') (sp.congr ev)
  let b := decide (e = -1)
  refine ⟨⟨b,A,sa,rA,ra,?_,?_,?_,?_⟩⟩
  · intro t p hp
    calc
      A t (direction p) = A t (direction (polar (radius p,angleOf p))) := congrArg (fun z => A t (direction z)) (polar_angle p).symm
      _ = unitVec (ψ t (angleOf p)) := by rw [direction_polar hp,on_unit]
      _ = direction (A t p) := (direction_polar hp _).symm
  · intro t ht p q h
    have hr : radius p = radius q := (ra t p).symm.trans ((congrArg radius h).trans (ra t q))
    by_cases z : radius q = 0
    · exact (radius_eq_zero.mp (hr.trans z)).trans (radius_eq_zero.mp z).symm
    have eq : radius q • unitVec (ψ t (angleOf p)) = radius q • unitVec (ψ t (angleOf q)) := by
      simpa only [A,polar,hr] using h
    have angle := reflect t ht (smul_right_injective Plane z eq)
    calc
      p = polar (radius p,angleOf p) := (polar_angle p).symm
      _ = polar (radius q,angleOf q) := by unfold polar; rw [hr,angle]
      _ = q := polar_angle q
  · intro p
    change radius p.val • unitVec (ψ 0 (angleOf p.val)) = _
    rw [mem_circle.mp p.2,one_smul,show ψ 0 (angleOf p.val) = f (angleOf p.val) by simp [ψ],cf]
    exact congrArg (fun z => (c z).val) (Subtype.ext (unit_of_mem p.2))
  · intro p
    have fact : polar (radius p,e*angleOf p) = flip b (polar (radius p,angleOf p)) := by
      rcases sign with rfl | rfl <;> ext <;> norm_num [b,Submission.Lib.TubeGerms.flip,polar,unitVec]
    simpa only [A,ψ,sub_self,zero_mul,one_mul,zero_add,polar_angle] using fact

end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
