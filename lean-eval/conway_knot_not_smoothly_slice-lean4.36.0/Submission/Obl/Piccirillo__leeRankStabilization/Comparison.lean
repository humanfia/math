import Submission.Obl.Piccirillo__leeRankStabilization.Reduction
import Submission.Obl.Piccirillo__leeRankStabilization.Close

namespace Submission.Obl.Piccirillo__leeRankStabilization
open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
noncomputable section
open scoped Classical
namespace Curl
variable (C : Curl)

local instance (d : Diagram) : Fintype (State d) := Fintype.ofFinite _
local instance (d : Diagram) : Fintype (Enhancement d) := Fintype.ofFinite _

private theorem weight_eval (x : C.Vec) (o : Bool) :
    C.small.readout (fun a => C.weight a * x a) o =
      (-1 : ℚ) ^ ones (oriented C.d) * C.small.readout x o := by
  unfold Cube.readout
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change row o a * (C.weight a * x a) = _ * (row o a * x a)
  by_cases h : a.1 = oriented C.d
  · simp [weight,h,mul_left_comm]
  · simp [row,h]

private theorem same_color_vanishes (u : Bool) (h b g : C.Vec) (hu : u = C.neg)
    (hc : ∀ z, C.big.diff u (C.packet h b g) z = 0) (o : Bool) :
    C.small.readout b o = -rootSign C.right.val o * C.small.readout g o := by
  let y := b + C.dot g
  have he : (fun z => C.weight z * y z) = - C.small.diff u h := by
    funext z
    have hh := hc (z,none)
    rw [diff_h,ite_eq_left hu] at hh
    change C.weight z * (b z + C.dot g z) = -C.small.diff u h z
    linarith
  have hv := C.weight_eval y o
  rw [he] at hv
  have hz : C.small.readout (-C.small.diff u h) o = 0 := by
    rw [show C.small.readout (-C.small.diff u h) o = -C.small.readout (C.small.diff u h) o by simp [Cube.readout],
      C.eval_diff,neg_zero]
  rw [hz] at hv
  have hzero := (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ (by norm_num))
  have hv' : C.small.readout y o = C.small.readout b o + C.small.readout (C.dot g) o := by
    simp [y,Cube.readout,mul_add,Finset.sum_add_distrib]
  rw [hv',C.eval_dot] at hzero
  linarith

private theorem factor_b (o : Bool) :
    factor C.d.strands o C.neg = -factor C.d.strands o (!C.neg) * rootSign C.right.val o := by
  have he : rootSign C.d.strands o = -rootSign C.right.val o := (congrArg (fun i => rootSign i o) C.right_succ).symm.trans (root_succ C.right.val o)
  cases C.neg <;> simp [factor,he]

def scale (u o : Bool) : ℚ := (if u = C.neg then 2 else 1) * factor C.d.strands o (!C.neg)

theorem scale_ne (u o : Bool) : C.scale u o ≠ 0 := by
  unfold scale factor; split_ifs <;> simp [*]

theorem eval_reduce (u : Bool) (h b g : C.Vec)
    (hc : ∀ z, C.big.diff u (C.packet h b g) z = 0) (o : Bool) :
    C.big.readout (C.packet h b g) o = C.scale u o * C.small.readout (C.reduce u b g) o := by
  rw [C.eval_packet,C.factor_b]
  by_cases hu : u = C.neg
  · rw [C.same_color_vanishes u h b g hu hc]
    simp only [scale,reduce,ite_eq_left hu]
    linear_combination (factor C.d.strands o (!C.neg) * C.small.readout g o) * (root_sq C.right.val o)
  · simp only [scale,reduce,ite_eq_right hu,one_mul,Cube.read_sub,C.eval_dot]
    ring

private theorem mem_big (u : Bool) (k : ℤ) (y : Bool → ℚ) :
    y ∈ reached C.new u k ↔ C.big.Realizes u k y := by
  let _ : Fintype (Enhancement C.new) := Fintype.ofFinite _
  have h : 0 < C.new.word.length := by simp
  rw [mem_nonempty h]
  exact (Cube.realizes_pull (fullData C.new h) C.states u k y).symm

/-- The two filtered coordinate images are related by an invertible diagonal scaling. -/
theorem image_eq (u : Bool) (k : ℤ) :
    (reached C.d u k).map (Matrix.diagonal (C.scale u)).mulVecLin = reached C.new u k := by
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨x,hs,hc,hr⟩ := (mem_cut ..).mp hw
    apply (C.mem_big ..).mpr
    have hc' := C.cycle_section u x hc
    refine ⟨C.packet 0 (C.second u x) x,C.support_section u k x hs,hc',funext fun o => ?_⟩
    rw [C.eval_reduce u _ _ _ hc',C.reduce_section,hr]
    exact (Matrix.mulVec_diagonal (C.scale u) w o).symm
  · intro hy
    obtain ⟨v,hs,hc,rfl⟩ := (C.mem_big ..).mp hy
    obtain ⟨h,b,g,rfl⟩ := C.exists_packet v
    let x := C.reduce u b g
    refine ⟨C.small.readout x,(mem_cut ..).mpr ⟨x,C.support_reduce u k h b g hs,C.cycle_reduce u h b g hc,rfl⟩,
      funext fun o => ?_⟩
    exact (Matrix.mulVec_diagonal (C.scale u) _ o).trans (C.eval_reduce u h b g hc o).symm

theorem rank_eq (u : Bool) (k : ℤ) : rank C.d u k = rank C.new u k := by
  rw [rank_reached,rank_reached,← C.image_eq]
  apply LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ _ _)
  intro x y he
  funext o
  apply mul_left_cancel₀ (C.scale_ne u o)
  exact (Matrix.mulVec_diagonal (C.scale u) x o).symm.trans ((congrFun he o).trans
    (Matrix.mulVec_diagonal (C.scale u) y o))

end Curl
end
end Submission.Obl.Piccirillo__leeRankStabilization
