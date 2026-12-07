import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__existsCollaredSliceDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory Set Function Filter Topology
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped Topology ContDiff Real

noncomputable section

def circlePoint (z : Circle) : Plane := ((z : ℂ).re,(z : ℂ).im)

theorem circlePoint_exp (t : ℝ) : circlePoint (Circle.exp t) = unitVec t := by
  simp [circlePoint, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, unitVec]

theorem unit_eq_iff (s t : ℝ) :
    unitVec s = unitVec t ↔ ∃ k : ℤ, s = t + (k : ℝ) * (2 * π) := by
  rw [← circlePoint_exp, ← circlePoint_exp, ← Circle.exp_eq_exp]
  exact (show Injective circlePoint from fun x y he => Subtype.ext
    (Complex.ext (congrArg Prod.fst he) (congrArg Prod.snd he))).eq_iff

theorem unit_periodic : Periodic unitVec (2*π) := fun t => (unit_eq_iff ..).mpr ⟨1,by simp⟩

theorem unitVec_reg (t : ℝ) : RegularAt unitVec t := by
  let i (s : ℝ) : Plane := (1,s)
  have hi : RegularAt i t := regularAt_of_leftInverse (g := Prod.snd) (by dsimp [i]; fun_prop)
    (by fun_prop) (Eventually.of_forall fun _ => rfl)
  apply ((polar_reg (z := i t) (by norm_num [i])).comp hi).congr
  exact Eventually.of_forall fun x => by simp [comp_apply,polar,i]

/-- A continuous strictly increasing lift that induces an injection of circles
takes a full period to exactly one period. -/
private theorem full_turn {f : ℝ → ℝ} (hc : Continuous f) (hm : StrictMono f)
    (he : ∀ x y, unitVec (f x) = unitVec (f y) ↔ unitVec x = unitVec y) (s : ℝ) :
    f (s+2*π) = f s+2*π := by
  let P := 2*π
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨k,hk⟩ := (unit_eq_iff ..).mp ((he _ s).mpr (unit_periodic s))
  change f (s+P) = f s + (k:ℝ)*P at hk
  have hs : s < s+P := lt_add_of_pos_right _ hP
  have hkpos : 0 < (k:ℝ) := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hP.le, hm hs]
  have kpos : 0 < k := by exact_mod_cast hkpos
  suffices k = 1 by simpa only [this,Int.cast_one,one_mul] using hk
  by_contra hn
  have hk₂ : 1 < k := by omega
  have hlt : f s + P < f (s+P) := by
    rw [hk]
    linarith [mul_lt_mul_of_pos_right (show (1:ℝ) < k by exact_mod_cast hk₂) hP]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hs.le hc.continuousOn
    (show f s + P ∈ Icc (f s) (f (s+P)) from ⟨by linarith,hlt.le⟩)
  have st : s < t := hm.lt_iff_lt.mp (by rw [eq]; linarith)
  have ts : t < s+P := hm.lt_iff_lt.mp (eq ▸ hlt)
  obtain ⟨n,hn⟩ := (unit_eq_iff t s).mp ((he t s).mp (by rw [eq]; exact unit_periodic _))
  change t = s+(n:ℝ)*P at hn
  have hnpos : 0 < (n:ℝ) := by
    by_contra! hh
    linarith [mul_nonpos_of_nonpos_of_nonneg hh hP.le]
  have hn₁ : (n:ℝ) < 1 := by
    by_contra! hh
    linarith [mul_le_mul_of_nonneg_right hh hP.le]
  have e₀ : 0 < n := by exact_mod_cast hnpos
  have e₁ : n < 1 := by exact_mod_cast hn₁
  omega

private theorem signed_turn {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f) (hn : ∀ t, deriv f t ≠ 0)
    (he : ∀ x y, unitVec (f x) = unitVec (f y) ↔ unitVec x = unitVec y) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (∀ t, 0 < e * deriv f t) ∧
      ∀ t, f (t+2*π) = f t + e*(2*π) := by
  have hcont := hs.continuous_deriv (by simp)
  by_cases hp : ∀ x, 0 < deriv f x
  · exact ⟨1,Or.inl rfl,by simpa using hp,by simpa using full_turn hs.continuous (strictMono_of_deriv_pos hp) he⟩
  push Not at hp
  obtain ⟨s,hss⟩ := hp
  have hneg (x : ℝ) : deriv f x < 0 := by
    by_contra! hx
    obtain ⟨y,hy⟩ := intermediate_value_univ s x hcont (show 0 ∈ Icc (deriv f s) (deriv f x) from ⟨hss,hx⟩)
    exact hn y hy
  let g (s : ℝ) := - f s
  have gm : StrictMono g := fun _ _ h => neg_lt_neg (strictAnti_of_deriv_neg hneg h)
  have uneg (x y : ℝ) : unitVec (-x) = unitVec (-y) ↔ unitVec x = unitVec y := by
    simp [unitVec]
  refine ⟨-1, Or.inr rfl, fun t => by simpa using hneg t, fun t => ?_⟩
  have h := full_turn hs.continuous.neg gm (fun x y => (uneg _ _).trans (he x y)) t
  dsimp [g] at h
  linarith

/-- Lift a continuous map into the coordinate unit circle to a continuous angle. -/
private theorem continuous_angle (v : ℝ → circle1) (hv : Continuous v) :
    ∃ f : C(ℝ,ℝ), ∀ t, unitVec (f t) = (v t).val := by
  let z (t : ℝ) : ℂ := Complex.equivRealProdCLM.symm (v t).val
  have zc : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp (continuous_subtype_val.comp hv)
  have norm (t : ℝ) : ‖z t‖ = 1 := by
    change ‖Complex.equivRealProd.symm (v t).val‖ = 1
    rw [Complex.equivRealProd_symm_apply,Complex.norm_def,Complex.normSq_add_mul_I,Real.sqrt_eq_one]
    exact (v t).property
  have zm (t : ℝ) : z t ∈ Submonoid.unitSphere ℂ := by simpa [Submonoid.unitSphere] using norm t
  let Z : C(ℝ,Circle) := ⟨fun t => ⟨z t,zm t⟩, zc.subtype_mk zm⟩
  obtain ⟨f,⟨-,hf⟩,-⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts Z 0
    ((Z 0 : ℂ).arg) (Circle.exp_arg _)
  refine ⟨f, fun t => ?_⟩
  rw [← circlePoint_exp, show Circle.exp (f t) = Z t from congrFun hf t]
  exact Complex.equivRealProdCLM.apply_symm_apply _

/-- Parametrize the prescribed core by a smooth signed lift of the boundary
of the given slicing disk. -/
theorem boundary_lift {J : Knot} (D : TransverseSliceDisk J) {tube : Plane × Plane → R3}
    (zf : IsZeroFraming J tube) :
    ∃ (f : ℝ → ℝ) (e : ℝ), ContDiff ℝ ∞ f ∧ (e = 1 ∨ e = -1) ∧
      (∀ t, 0 < e * deriv f t) ∧ (∀ t, f (t+2*π) = f t+e*(2*π)) ∧
      ∀ t, D.disk (unitVec (f t)) = attach tube (unitVec t,0) := by
  let B := D.disk ∘ unitVec
  let j (t : ℝ) : Plane × Plane := (unitVec t,0)
  let C := attach tube ∘ j
  let U := {p : Plane × Plane | 1/2 < radius p.1 ∧ radius p.1 < 2 ∧ radius p.2 < 2}
  obtain ⟨asmooth,ainj,areg,abr,-⟩ := zf
  have uop : IsOpen U := (isOpen_lt (continuous_const (y := (1:ℝ)/2)) (radius_cont.comp continuous_fst)).inter
    ((isOpen_lt (radius_cont.comp continuous_fst) (continuous_const (y := (2:ℝ)))).inter
      (isOpen_lt (radius_cont.comp continuous_snd) (continuous_const (y := (2:ℝ)))))
  have uin (t : ℝ) : j t ∈ U := by
    change 1/2 < radius (unitVec t) ∧ radius (unitVec t) < 2 ∧ radius 0 < 2
    rw [radius_unit,radius_zero]
    norm_num
  have ic (t : ℝ) : unitVec t ∈ circle1 := mem_circle.mpr (radius_unit t)
  have cd : circle1 ⊆ disk2 := fun p hp => mem_disk.mpr (mem_circle.mp hp).le
  have breg (t : ℝ) : RegularAt B t := (RegularAt.mk D.smooth.contDiffAt (D.immersion _ (cd (ic t)))).comp (unitVec_reg t)
  have creg (t : ℝ) : RegularAt C t := by
    have ri : RegularAt (fun p : Plane => (p,(0:Plane))) (unitVec t) :=
      regularAt_of_leftInverse (g := Prod.fst) (by fun_prop) (by fun_prop) (Eventually.of_forall fun _ => rfl)
    exact (RegularAt.mk (asmooth.contDiffAt (uop.mem_nhds (uin t))) (areg _ (uin t))).comp
      (ri.comp (unitVec_reg t))
  have beq (s t : ℝ) : B s = B t ↔ unitVec s = unitVec t :=
    ⟨D.injOn (cd (ic s)) (cd (ic t)),congrArg D.disk⟩
  have ceq (s t : ℝ) : C s = C t ↔ unitVec s = unitVec t :=
    ⟨fun e => congrArg Prod.fst (ainj (uin s) (uin t) e), fun e => congrArg (fun p => attach tube (p,0)) e⟩
  have Cval (t : ℝ) : C t = (tube (unitVec t,0),0) := by simp [C,j,attach,radius_unit]
  have covered (t : ℝ) : C t ∈ D.disk '' circle1 := by
    have mem : tube (unitVec t,0) ∈ (fun p => (D.disk p).1) '' circle1 := by
      rw [D.boundary, ← abr]
      exact ⟨unitVec t,ic t,rfl⟩
    obtain ⟨u,hu,eq⟩ := mem
    exact ⟨u,hu,(Prod.ext eq ((D.height_zero u (cd hu)).mpr hu)).trans (Cval t).symm⟩
  let v (t : ℝ) : circle1 := ⟨invFunOn D.disk circle1 (C t),invFunOn_mem (covered t)⟩
  have image (t : ℝ) : D.disk (v t).val = C t := invFunOn_eq (covered t)
  let emb (p : circle1) := D.disk p.val
  let : CompactSpace circle1 := isCompact_iff_compactSpace.mp circle_compact
  have embed : IsEmbedding emb := ((D.smooth.continuous.comp continuous_subtype_val).isClosedEmbedding
    (fun x y he => Subtype.ext (D.injOn (cd x.property) (cd y.property) he))).isEmbedding
  have vc : Continuous v := embed.isInducing.continuous_iff.mpr <| (continuous_iff_continuousAt.mpr
    fun t => (creg t).smooth.continuousAt).congr (fun t => (image t).symm)
  obtain ⟨f,fl⟩ := continuous_angle v vc
  have matchf (t : ℝ) : B (f t) = C t := (congrArg D.disk (fl t)).trans (image t)
  have fac : B ∘ f = C := funext matchf
  have fs : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun t => by
    obtain ⟨L,ls,le⟩ := Submission.Lib.TraceGluing.local_left_inverse (breg (f t)).smooth (breg (f t)).inj
    rw [matchf] at ls
    apply (ls.comp t (creg t).smooth).congr_of_eventuallyEq
    filter_upwards [f.continuous.continuousAt (x := t) le] with x hx
    simpa only [comp_apply, ← matchf] using hx.symm
  have dn (t : ℝ) : deriv f t ≠ 0 := by
    have cij := (creg t).inj
    rw [← fac, fderiv_comp _ ((breg (f t)).smooth.differentiableAt (by simp))
      (fs.differentiable (by simp) t)] at cij
    have dij : Injective (fderiv ℝ f t) := Injective.of_comp (f := fderiv ℝ B (f t)) cij
    change fderiv ℝ f t 1 ≠ 0
    intro eq
    exact one_ne_zero (dij (eq.trans (map_zero _).symm))
  have eqv (s t : ℝ) : unitVec (f s) = unitVec (f t) ↔ unitVec s = unitVec t := by
    rw [← beq,matchf,matchf,ceq]
  obtain ⟨e,ee,ed,ep⟩ := signed_turn fs dn eqv
  exact ⟨f,e,fs,ee,ed,ep,matchf⟩

end
end Submission.Obl.Piccirillo__existsCollaredSliceDisk
