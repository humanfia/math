import Submission.Obl.Piccirillo__leeRankStabilization.Image
import Submission.Obl.Piccirillo__leeRankStabilization.Blocks

namespace Submission.Obl.Piccirillo__leeRankStabilization
open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open scoped Classical
noncomputable section

namespace Curl
variable (C : Curl)

abbrev small := cutData C.d
abbrev big := (fullData C.new (by simp)).pull C.states
abbrev Vec := State C.d → ℚ

local instance (d : Diagram) : Fintype (State d) := Fintype.ofFinite _

def packet (h b g : C.Vec) : State C.d × Option Bool → ℚ
  | (a,none) => h a
  | (a,some t) => if t = C.neg then b a else g a

@[simp] theorem packet_h (h b g : C.Vec) (a : State C.d) : C.packet h b g (a,none) = h a := rfl
@[simp] theorem packet_b (h b g : C.Vec) (a : State C.d) : C.packet h b g (a,some C.neg) = b a := by
  simp [packet]
@[simp] theorem packet_g (h b g : C.Vec) (a : State C.d) : C.packet h b g (a,some (!C.neg)) = g a := by
  simp [packet]

theorem exists_packet (x : State C.d × Option Bool → ℚ) : ∃ h b g, C.packet h b g = x := by
  refine ⟨fun a => x (a,none),fun a => x (a,some C.neg),fun a => x (a,some (!C.neg)),?_⟩
  funext ⟨a,l⟩
  cases l with
  | none => rfl
  | some t => cases hn : C.neg <;> cases t <;> simp [packet,hn]

theorem sum_packet (f : State C.d × Option Bool → ℚ) :
    ∑ a, f a = ∑ a, f (a,none) + (∑ a, f (a,some C.neg)) + ∑ a, f (a,some (!C.neg)) := by
  cases C.neg <;> simp [Fintype.sum_prod_type,Fintype.sum_option,Finset.sum_add_distrib,add_comm,add_assoc,add_left_comm]

def dot (x : C.Vec) : C.Vec := fun a => x (flip C.markNode a)
def weight (z : State C.d) : ℚ := (-1 : ℚ) ^ ones z.1

private theorem signed_hh (u : Bool) (z a : State C.d) :
    coeffAt C.big.D u (z,none) (a,none) = coeffAt entry u z a := by
  cases u <;> apply coefficient_hh

private theorem signed_vv (u : Bool) (z a : State C.d) (b c : Bool) :
    coeffAt C.big.D u (z,some b) (a,some c) = if b = c then coeffAt entry u z a else 0 := by
  cases u
  · exact (C.coefficient_vv a z c b).trans (if_congr eq_comm rfl rfl)
  · exact C.coefficient_vv z a b c

private theorem signed_hv (u : Bool) (z a : State C.d) (t : Bool) :
    coeffAt C.big.D u (z,none) (a,some t) = if u = C.neg then C.cross z a t else 0 := by
  cases u
  · change coefficient (C.ext a (some t)) (C.ext z none) = _
    rw [coefficient_vh,C.cross_symm a z]
    exact if_congr eq_comm rfl rfl
  · change coefficient (C.ext z none) (C.ext a (some t)) = _
    rw [coefficient_hv]
    exact if_congr eq_comm rfl rfl

private theorem signed_vh (u : Bool) (z a : State C.d) (t : Bool) :
    coeffAt C.big.D u (z,some t) (a,none) = if u = C.neg then 0 else C.cross z a t := by
  cases u
  · change coefficient (C.ext a none) (C.ext z (some t)) = _
    rw [coefficient_hv,C.cross_symm a z]
    cases C.neg <;> rfl
  · change coefficient (C.ext z (some t)) (C.ext a none) = _
    rw [coefficient_vh]
    cases C.neg <;> rfl

private theorem cross_sum (z : State C.d) (t : Bool) (x : C.Vec) :
    ∑ a, C.cross z a t * x a = C.weight z * x (C.act t z) := by
  simp [cross,ite_mul,weight]

theorem diff_h (u : Bool) (h b g : C.Vec) (z : State C.d) :
    C.big.diff u (C.packet h b g) (z,none) = C.small.diff u h z +
      (if u = C.neg then C.weight z * (b z + C.dot g z) else 0) := by
  delta Cube.diff
  rw [C.sum_packet]
  simp only [signed_hh,signed_hv,packet_h,packet_b,packet_g]
  by_cases hu : u = C.neg <;> simp [hu,C.cross_sum,act,dot,mul_add,add_assoc]
  all_goals rfl

theorem diff_b (u : Bool) (h b g : C.Vec) (z : State C.d) :
    C.big.diff u (C.packet h b g) (z,some C.neg) = C.small.diff u b z +
      (if u = C.neg then 0 else C.weight z * h z) := by
  delta Cube.diff
  rw [C.sum_packet]
  simp only [signed_vh,signed_vv,packet_h,packet_b,packet_g]
  by_cases hu : u = C.neg <;> simp [hu,C.cross_sum,act,add_comm]
  all_goals rfl

theorem diff_g (u : Bool) (h b g : C.Vec) (z : State C.d) :
    C.big.diff u (C.packet h b g) (z,some (!C.neg)) = C.small.diff u g z +
      (if u = C.neg then 0 else C.weight z * C.dot h z) := by
  delta Cube.diff
  rw [C.sum_packet]
  simp only [signed_vh,signed_vv,packet_h,packet_b,packet_g]
  by_cases hu : u = C.neg <;> simp [hu,C.cross_sum,act,dot,add_comm]
  all_goals rfl

theorem eval_packet (h b g : C.Vec) (o : Bool) :
    C.big.readout (C.packet h b g) o = factor C.d.strands o C.neg * C.small.readout b o +
      factor C.d.strands o (!C.neg) * C.small.readout g o := by
  unfold Cube.readout
  rw [C.sum_packet]
  change (∑ a, fullRow _ o (C.ext a none) * _) + (∑ a, fullRow _ o (C.ext a (some C.neg)) * _) +
    (∑ a, fullRow _ o (C.ext a (some (!C.neg))) * _) = _
  simp only [fullRow_ext,Option.elim_none,Option.elim_some,packet_b,packet_g,zero_mul,Finset.sum_const_zero,zero_add,
    Finset.mul_sum,mul_assoc]
  rfl

theorem diff_dot (x : C.Vec) (u : Bool) (z : State C.d) :
    C.small.diff u (C.dot x) z = C.small.diff u x (flip C.markNode z) := by
  let e := flipEquiv C.markNode
  rw [Cube.diff,← e.sum_comp]
  change (∑ a, coeffAt entry u z (flip _ a) * x (flip _ (flip _ a))) = _
  simp only [flip_flip]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (· * x a) (by simpa only [small,cutData,flip_flip] using coeffAt_flip C.markNode u (flip C.markNode z) a)

theorem eval_dot (x : C.Vec) (o : Bool) :
    C.small.readout (C.dot x) o = rootSign C.right.val o * C.small.readout x o := by
  let e := flipEquiv C.markNode
  rw [Cube.readout,← e.sum_comp]
  change (∑ a, row o (flip _ a) * x (flip _ (flip _ a))) = _
  simp only [flip_flip,row_flip,mul_assoc]
  delta Cube.readout
  rw [Finset.mul_sum]
  rfl

theorem eval_diff (x : C.Vec) (u o : Bool) : C.small.readout (C.small.diff u x) o = 0 := by
  change (∑ z, row o z * ∑ a, coeffAt entry u z a * x a) = _
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,row_boundary C.valid,zero_mul,Finset.sum_const_zero]

end Curl
end
end Submission.Obl.Piccirillo__leeRankStabilization
