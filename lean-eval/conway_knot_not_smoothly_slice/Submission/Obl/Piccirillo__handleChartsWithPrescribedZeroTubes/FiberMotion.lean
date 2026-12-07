import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.Linearize

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.PantsBlock (Tube)
open Submission.Lib.TubeGerms
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped ContDiff Topology Real
noncomputable section

private abbrev toC := Complex.equivRealProdCLM.symm
private abbrev fromC := Complex.equivRealProdCLM

private theorem smooth_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : E → ℂ} {x : E} (cl : ContinuousAt l x)
    (se : ContDiffAt ℝ ∞ (fun y => (l y).exp) x) : ContDiffAt ℝ ∞ l x := by
  let g (y : E) := (l y).exp / (l x).exp
  have sg : ContDiffAt ℝ ∞ g x := se.div_const _
  have good : g x ∈ Complex.slitPlane := by simp [g,Complex.exp_ne_zero]
  have sl := ((Complex.contDiffAt_log (n := (⊤ : ℕ∞)) good).restrict_scalars ℝ).comp x sg
  apply (contDiffAt_const (c := l x) |>.add sl).congr_of_eventuallyEq
  have diff : ContinuousAt (fun y => (l y-l x).im) x := Complex.continuous_im.continuousAt.comp (cl.sub continuousAt_const)
  filter_upwards [diff.eventually_const_lt (show -π < (l x-l x).im by simp [Real.pi_pos]),
    diff.eventually_lt_const (show (l x-l x).im < π by simp [Real.pi_pos])] with y hy hy'
  change l y = l x + (g y).log
  dsimp only [g]
  rw [← Complex.exp_sub,Complex.log_exp hy hy'.le]
  abel

private theorem column_formula (A : Plane →L[ℝ] Plane) (w : Plane) :
    toC (A w) = (w.1:ℂ) * toC (A (1,0)) + (w.2:ℂ) * toC (A (0,1)) := by
  conv_lhs =>
    rw [show w = w.1 • ((1,0):Plane)+w.2 • ((0,1):Plane) by ext <;> simp]
  simp only [map_add,map_smul,Complex.real_smul]

private def columns (a b : ℂ) : Plane →L[ℝ] Plane :=
  (fromC : ℂ →L[ℝ] Plane) ∘L
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b)

private theorem columns_apply (a b : ℂ) (w : Plane) :
    toC (columns a b w) = (w.1:ℂ)*a+(w.2:ℂ)*b := by
  change toC (fromC (w.1 • a+w.2 • b)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,Complex.real_smul,Complex.real_smul]

private theorem columns_injective {a z : ℂ} (ha : a ≠ 0) (hz : z.im ≠ 0) :
    Injective (columns a (a*z)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w he
  have eq := congrArg toC he
  change toC (columns a (a*z) w) = toC 0 at eq
  rw [columns_apply,map_zero] at eq
  have e : (w.1:ℂ)+(w.2:ℂ)*z = 0 := (mul_eq_zero.mp (show a*((w.1:ℂ)+(w.2:ℂ)*z) = 0 by
    linear_combination eq)).resolve_left ha
  have ey : w.2*z.im = 0 := by simpa [Complex.mul_im] using congrArg Complex.im e
  have wy := (mul_eq_zero.mp ey).resolve_right hz
  rw [wy] at e
  exact Prod.ext (by simpa using e) wy

structure Frames (q : R3 → TubeParams) (v : Tube) where
  sign : Bool
  B : ℝ → Plane → Plane →L[ℝ] Plane
  smooth : ∀ t p, 1/2 < radius p → radius p < 2 →
    ContDiffAt ℝ ∞ (fun z : ℝ × Plane => B z.1 (direction z.2)) (t,p)
  inj : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ circle1, Injective (B t u)
  start : ∀ u ∈ circle1, B 0 u = normalBlock q v u
  finish : ∀ u ∈ circle1, ∀ w, B 1 u w = flip sign w

namespace RelativeTubes
variable {K : Set R3} {s v : Tube} {q : R3 → TubeParams} (d : RelativeTubes K s v q)
include d

set_option maxHeartbeats 650000 in
theorem frames_exist (hl : HasNormalLog q v) : Nonempty (Frames q v) := by
  classical
  obtain ⟨L,logL⟩ := hl
  let ℓ (p : Plane) := if hp : p ∈ circle1 then L ⟨p,hp⟩ else 0
  let a (p : Plane) := toC (normalBlock q v p (1,0))
  let b (p : Plane) := toC (normalBlock q v p (0,1))
  let z (p : Plane) := b p / a p
  have expL {u : Plane} (hu : u ∈ circle1) : (ℓ u).exp = a u := by
    simpa only [ℓ,dite_eq_left hu,a,normalBlock] using logL ⟨u,hu⟩
  have an {u : Plane} (hu : u ∈ circle1) : a u ≠ 0 := expL hu ▸ Complex.exp_ne_zero _
  have bz {u : Plane} (hu : u ∈ circle1) : z u * a u = b u := div_mul_cancel₀ _ (an hu)
  have zi {u : Plane} (hu : u ∈ circle1) : (z u).im ≠ 0 := by
    intro ez
    have E : ((z u).re : ℂ) = z u := Complex.ext rfl (by simpa using ez.symm)
    have he : normalBlock q v u ((z u).re,0) = normalBlock q v u (0,1) := by
      apply toC.injective
      rw [column_formula]
      change ↑(z u).re * a u + ((0:ℝ):ℂ)*b u = b u
      simpa [E] using bz hu
    have e := congrArg Prod.snd ((d.block_bijective hu).1 he)
    exact zero_ne_one (α := ℝ) e
  have sa {p : Plane} (hp : 1/2 < radius p ∧ radius p < 2) :
      ContDiffAt ℝ ∞ (fun u => a (direction u)) p :=
    toC.contDiff.contDiffAt.comp p ((d.normal_smooth hp).clm_apply contDiffAt_const)
  have sb {p : Plane} (hp : 1/2 < radius p ∧ radius p < 2) :
      ContDiffAt ℝ ∞ (fun u => b (direction u)) p :=
    toC.contDiff.contDiffAt.comp p ((d.normal_smooth hp).clm_apply contDiffAt_const)
  have sz {p : Plane} (hp : 1/2 < radius p ∧ radius p < 2) :
      ContDiffAt ℝ ∞ (fun u => z (direction u)) p :=
    by
      simp only [z,div_eq_mul_inv]
      exact (sb hp).mul ((sa hp).inv (an (direction_mem (lt_trans (by norm_num) hp.1))))
  have sl {p : Plane} (hp : 1/2 < radius p ∧ radius p < 2) :
      ContDiffAt ℝ ∞ (fun u => ℓ (direction u)) p := by
    have pr : 0 < radius p := lt_trans (by norm_num) hp.1
    let V := {u : Plane | 0 < radius u}
    let D (u : V) : circle1 := ⟨direction u.val,direction_mem u.2⟩
    have co : Continuous D := (continuous_iff_continuousAt.mpr
      (fun u : V => (direction_smooth u.2).continuousAt.comp continuous_subtype_val.continuousAt)).subtype_mk _
    let xp : V := ⟨p,pr⟩
    have oV : IsOpen V := isOpen_lt continuous_const radius_cont
    have cl : ContinuousAt (fun u => ℓ (direction u)) p := by
      apply (oV.isOpenEmbedding_subtypeVal.continuousAt_iff (x := xp)).mp
      exact (L.continuous.comp co).continuousAt.congr (Eventually.of_forall
        (fun u => by
          change L ⟨direction u.val,direction_mem u.2⟩ = ℓ (direction u.val)
          simp only [ℓ,dite_eq_left (direction_mem u.2)]))
    apply smooth_log cl
    exact (sa hp).congr_of_eventuallyEq ((radius_cont.continuousAt.eventually_const_lt pr).mono fun _ h => expL (direction_mem h))
  have cz : Continuous (fun u : circle1 => z u.val) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have ss := (sz (p := u.val) (by rw [mem_circle.mp u.2]; norm_num)).continuousAt.comp
      (f := (Subtype.val : circle1 → Plane)) continuous_subtype_val.continuousAt
    simpa only [comp_def,direction_unit (Subtype.prop _)] using ss
  have ca : Continuous circleArg := (show Continuous unitVec by unfold unitVec; fun_prop).subtype_mk _
  let m (t : ℝ) := (z (circleArg t).val).im
  have cm : Continuous m := Complex.continuous_im.comp (cz.comp ca)
  obtain ⟨sg,ee,ep⟩ : ∃ sg : ℝ, (sg=1 ∨ sg= -1) ∧ ∀ u ∈ circle1, 0 < sg*(z u).im := by
    by_cases h : ∀ u ∈ circle1, 0 < (z u).im
    · exact ⟨1,Or.inl rfl,fun u hu => by simpa using h u hu⟩
    push Not at h
    obtain ⟨u,hu,hneg⟩ := h
    refine ⟨-1,Or.inr rfl,fun w hw => ?_⟩
    rw [neg_one_mul,neg_pos]
    by_contra! hpos
    have hm (p : circle1) : m (angleOf p.val) = (z p.val).im := by simp [m,circleArg,unit_of_mem p.2]
    obtain ⟨r,hr⟩ := intermediate_value_univ (angleOf u) (angleOf w) cm
      (show 0 ∈ Icc _ _ from ⟨(hm ⟨u,hu⟩).symm ▸ hneg,(hm ⟨w,hw⟩).symm ▸ hpos⟩)
    exact zi (circleArg r).2 hr
  let A (t : ℝ) (u : Plane) := Complex.exp ((1-(t:ℂ))*ℓ u)
  let Z (t : ℝ) (u : Plane) := (1-(t:ℂ))*z u + (t:ℂ)*((sg:ℂ)*Complex.I)
  let B (t : ℝ) (u : Plane) := columns (A t u) (A t u*Z t u)
  let rev := decide (sg = -1)
  refine ⟨⟨rev,B,?_,?_,?_,?_⟩⟩
  · intro t p hp hq
    have tc : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => (z.1:ℂ)) (t,p) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    have sa' : ContDiffAt ℝ ∞ (fun z : ℝ × Plane => A z.1 (direction z.2)) (t,p) :=
      ((contDiffAt_const.sub tc).mul ((sl ⟨hp,hq⟩).comp (t,p) (f := (Prod.snd : ℝ × Plane → Plane)) contDiffAt_snd)).cexp
    have sz' : ContDiffAt ℝ ∞ (fun p : ℝ × Plane => Z p.1 (direction p.2)) (t,p) :=
      ((contDiffAt_const.sub tc).mul ((sz ⟨hp,hq⟩).comp (t,p) (f := (Prod.snd : ℝ × Plane → Plane)) contDiffAt_snd)).add (tc.mul contDiffAt_const)
    exact contDiffAt_const.clm_comp ((contDiffAt_const.smulRight sa').add (contDiffAt_const.smulRight (sa'.mul sz')))
  · intro t ht u hu
    apply columns_injective (Complex.exp_ne_zero _)
    have im : (Z t u).im = (1-t)*(z u).im+t*sg := by simp [Z,Complex.sub_im,Complex.mul_im]
    have ss : sg*sg = 1 := by rcases ee with rfl | rfl <;> norm_num
    have hp : 0 < sg*(Z t u).im := by
      rw [im,show sg*((1-t)*(z u).im+t*sg) = (1-t)*(sg*(z u).im)+t*(sg*sg) by ring,ss,mul_one]
      by_cases et : t = 0
      · simpa [et] using ep u hu
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (ep u hu).le)
          (lt_of_le_of_ne ht.1 (Ne.symm et))
    exact fun e => hp.ne' (by rw [e,mul_zero])
  · intro u hu
    apply ContinuousLinearMap.ext
    intro w
    apply toC.injective
    change toC (columns _ _ w) = _
    rw [columns_apply,column_formula]
    simp [A,Z,expL hu,mul_comm (a u) (z u),bz hu,a,b]
  · intro u hu w
    apply toC.injective
    change toC (columns _ _ w) = _
    rw [columns_apply]
    rcases ee with rfl | rfl <;>
      apply Complex.ext <;> norm_num [A,Z,rev,Submission.Lib.TubeGerms.flip,Complex.mul_im,Complex.mul_re]

end RelativeTubes
end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
