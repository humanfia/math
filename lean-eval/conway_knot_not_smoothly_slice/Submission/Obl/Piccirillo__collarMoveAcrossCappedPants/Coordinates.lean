import Submission.Obl.Piccirillo__collarMoveAcrossCappedPants.Bend
import Submission.Lib.KirbyReparam
import Submission.Lib.CappedPantsWindow

namespace Submission.Obl.Piccirillo__collarMoveAcrossCappedPants

open Set Filter Function Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.PantsBlock (block Chart)
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped ContDiff

noncomputable section

def green : Plane := (2,0)
def blue : Plane := (-2,0)
abbrev domain := Submission.Lib.CappedPantsWindow.domain

theorem domain_open : IsOpen domain := by
  unfold domain Submission.Lib.CappedPantsWindow.domain
  simp only [ofPred_and]
  apply IsOpen.inter (isOpen_lt (f := fun p : Q => |p.1.2|) (by fun_prop) continuous_const)
  apply IsOpen.inter (isOpen_Ioo.preimage continuous_snd)
  exact (isOpen_lt (radius_cont.comp (by fun_prop)) continuous_const).inter
    (isOpen_lt continuous_const (radius_cont.comp (by fun_prop)))

def wire (p : Q) : Q := (((1+p.2) • (p.1.1-green),p.1.2),depth p.2)
def bend (p : Q) : Q := invFunOn levels raw (wire p)

theorem wire_mem {p : Q} (h : p ∈ domain) : wire p ∈ levels '' raw :=
  exists_level _ h.1 h.2.1

theorem bend_mem {p : Q} (h : p ∈ domain) : bend p ∈ raw :=
  invFunOn_mem (wire_mem h)

theorem bend_eq {p : Q} (h : p ∈ domain) : levels (bend p) = wire p :=
  invFunOn_eq (wire_mem h)

def unDepth (t : ℝ) := Real.sqrt (1-(Real.log t)⁻¹)-1

theorem unDepth_depth {d : ℝ} (h : 0 ≤ d) : unDepth (depth d) = d := by
  rcases h.eq_or_lt with he | hp
  · subst d
    norm_num [unDepth,depth]
  have a : 0 < (1+d)^2-1 := by nlinarith [sq_nonneg d]
  simp only [unDepth,depth,expNegInvGlue,ite_eq_right a.not_ge,Real.log_exp,inv_neg,inv_inv]
  rw [show 1 - -((1+d)^2-1) = (1+d)^2 by ring, Real.sqrt_sq (by linarith)]
  ring

def unpack (q : Q) : Q := ((green + (1+unDepth q.2)⁻¹ • q.1.1,q.1.2),unDepth q.2)

theorem unpack_wire {p : Q} (h : 0 ≤ p.2) : unpack (wire p) = p := by
  have ne : 1+p.2 ≠ 0 := by linarith
  simp [unpack,wire,unDepth_depth h, smul_smul,ne]

theorem wire_regular {p : Q} (hd : 0 < p.2) : RegularAt wire p := by
  apply regularAt_of_leftInverse (g := unpack)
  · unfold wire depth
    fun_prop
  · have a : 0 < (1+p.2)^2-1 := by nlinarith [sq_nonneg p.2]
    have l : Real.log (depth p.2) = -((1+p.2)^2-1)⁻¹ := by
      simp [depth,expNegInvGlue,a.not_ge]
    have t0 : depth p.2 ≠ 0 := (depth_pos hd).ne'
    have hl : Real.log (depth p.2) ≠ 0 := by rw [l]; exact neg_ne_zero.mpr (inv_ne_zero a.ne')
    have sq : 1-(Real.log (depth p.2))⁻¹ ≠ 0 := by rw [l,inv_neg,inv_inv]; linarith
    have hu : 1 + unDepth (depth p.2) ≠ 0 := by rw [unDepth_depth hd.le]; linarith
    apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
    have ds : ContDiffAt ℝ ∞ unDepth (depth p.2) := by
      unfold unDepth
      fun_prop (disch := assumption)
    unfold unpack
    have a' : ContDiffAt ℝ ∞ (fun z : Q => unDepth z.2) (wire p) := ds.comp (wire p) (f := Prod.snd) contDiffAt_snd
    fun_prop (disch := exact hu)
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (lt_mem_nhds hd)] with q hq
    exact unpack_wire (le_of_lt hq)

theorem bend_regular {p : Q} (h : p ∈ domain) : RegularAt bend p :=
  ((inverse_chart raw_open levels_inj (fun _ => levels_regular)).2 _ (wire_mem h)).comp
    (wire_regular h.2.1.1)

theorem bend_inj : InjOn bend domain := by
  intro x hx y hy he
  have e := (bend_eq hx).symm.trans ((congrArg levels he).trans (bend_eq hy))
  exact (unpack_wire hx.2.1.1.le).symm.trans ((congrArg unpack e).trans (unpack_wire hy.2.1.1.le))

def thick (k : ℝ) := (1 + 15 * step (9/8) (3/2) k) / 16

theorem thick_bounds (k : ℝ) : 0 < thick k ∧ thick k ≤ 1 := by
  have h := step_range (9/8) (3/2) k
  dsimp [thick]; constructor <;> linarith [h.1,h.2]

theorem thick_near {k : ℝ} (h : k ≤ 9/8) : thick k = 1/16 := by
  rw [thick,step_zero (by norm_num) h]; norm_num

theorem thick_far {k : ℝ} (h : 3/2 ≤ k) : thick k = 1 := by
  rw [thick,step_one (by norm_num) h]; norm_num

theorem thick_smooth : ContDiff ℝ ∞ thick := by
  unfold thick step
  fun_prop

def hand (q : Q) : Plane × Plane := (q.2⁻¹ • q.1.1,(16*(q.2-1),q.1.2))
def fromHand (p : Plane × Plane) : Q :=
  (((1+p.2.1/16) • p.1,p.2.2),1+p.2.1/16)

def baseCoord (q : Q) : Q :=
  ((green + q.2 • direction (hand q).1,thick q.2 * q.1.2),1-radius (hand q).1)

def fromBase (p : Q) : Q := 
  (((1-p.2) • (p.1.1-green),p.1.2 / thick (radius (p.1.1-green))), radius (p.1.1-green))

theorem hand_smooth {q : Q} (h : 0 < q.2) : ContDiffAt ℝ ∞ hand q := by
  unfold hand; fun_prop (disch := positivity)

theorem fromHand_hand {q : Q} (h : 0 < q.2) : fromHand (hand q) = q := by
  simp [fromHand,hand,smul_smul,h.ne']

theorem hand_regular {q : Q} (h : 0 < q.2) : RegularAt hand q := by
  apply regularAt_of_leftInverse (g := fromHand) (hand_smooth h)
  · unfold fromHand; fun_prop
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (lt_mem_nhds h)] with z hz
    exact fromHand_hand hz

theorem baseCoord_smooth {q : Q} (hk : 0 < q.2) (h : 0 < radius (hand q).1) :
    ContDiffAt ℝ ∞ baseCoord q := by
  have sh := (hand_smooth hk).fst
  have s₁ := (direction_smooth h).comp q sh
  have s₂ := (radius_smooth h).comp q sh
  unfold baseCoord
  exact ((contDiffAt_const.add (contDiffAt_snd.smul s₁)).prodMk
    ((thick_smooth.contDiffAt.comp _ contDiffAt_snd).mul contDiffAt_fst.snd)).prodMk
    (contDiffAt_const.sub s₂)

theorem base_radius {q : Q} (hk : 0 < q.2) (h : 0 < radius (hand q).1) :
    radius ((baseCoord q).1.1-green) = q.2 := by
  simp [baseCoord,radius_smul,mem_circle.mp (direction_mem h), abs_of_pos hk]

theorem fromBase_base {q : Q} (hk : 0 < q.2) (h : 0 < radius (hand q).1) :
    fromBase (baseCoord q) = q := by
  unfold fromBase
  rw [base_radius hk h]
  simp [baseCoord,← smul_assoc,smul_eq_mul,mul_comm (radius _),mul_smul,smul_direction,
    hand,hk.ne',(thick_bounds q.2).1.ne']

theorem fromBase_smooth {p : Q} (hk : 0 < radius (p.1.1-green)) : ContDiffAt ℝ ∞ fromBase p := by
  have k : ContDiffAt ℝ ∞ (fun z : Q => radius (z.1.1-green)) p :=
    (radius_smooth hk).comp p (f := fun z : Q => z.1.1-green) (by fun_prop)
  have m := thick_smooth.contDiffAt.comp p k
  unfold fromBase
  fun_prop (disch := exact (thick_bounds _).1.ne')

theorem baseCoord_regular {q : Q} (hk : 0 < q.2) (h : 0 < radius (hand q).1) :
    RegularAt baseCoord q := by
  apply regularAt_of_leftInverse (g := fromBase) (baseCoord_smooth hk h)
  · apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
    exact fromBase_smooth ((base_radius hk h).symm ▸ hk)
  · have a := (radius_cont.continuousAt.comp (hand_smooth hk).fst.continuousAt)
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (lt_mem_nhds hk),
      a.preimage_mem_nhds (lt_mem_nhds h)] with z k r
    exact fromBase_base k r

end
end Submission.Obl.Piccirillo__collarMoveAcrossCappedPants
