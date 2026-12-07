import Submission.Obl.Piccirillo__leeRankStabilization.Equations

namespace Submission.Obl.Piccirillo__leeRankStabilization
open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
noncomputable section
open scoped Classical

namespace Cube
variable {I : Type} [Fintype I] (X : Cube I)

@[simp] theorem diff_zero (u : Bool) (z : I) : X.diff u 0 z = 0 := by simp [diff]
@[simp] theorem diff_neg (u : Bool) (x : I → ℚ) (z : I) : X.diff u (-x) z = -X.diff u x z := by simp [diff]
theorem diff_sub (u : Bool) (x y : I → ℚ) (z : I) :
    X.diff u (x-y) z = X.diff u x z - X.diff u y z := by simp [diff,mul_sub,Finset.sum_sub_distrib]
theorem read_sub (x y : I → ℚ) (o : Bool) :
    X.readout (x-y) o = X.readout x o - X.readout y o := by simp [readout,mul_sub,Finset.sum_sub_distrib]

end Cube
namespace Curl
variable (C : Curl)
local instance (d : Diagram) : Fintype (State d) := Fintype.ofFinite _

/-- Select the balanced tensor label on projection. For the opposite
differential the projection also subtracts the marked X action on the other label. -/
def reduce (u : Bool) (b g : C.Vec) := if u = C.neg then g else g - C.dot b
def second (u : Bool) (x : C.Vec) : C.Vec := if u = C.neg then -C.dot x else 0

@[simp] theorem dot_zero : C.dot 0 = 0 := rfl
@[simp] theorem reduce_section (u : Bool) (x : C.Vec) : C.reduce u (C.second u x) x = x := by
  by_cases hu : u = C.neg <;> simp [reduce,second,hu]

theorem faces {P : State C.d × Option Bool → Prop} (hh : ∀ a, P (a,none))
    (hb : ∀ a, P (a,some C.neg)) (hg : ∀ a, P (a,some (!C.neg))) : ∀ i, P i := by
  rintro ⟨a,_ | t⟩
  · exact hh a
  · by_cases h : t = C.neg
    · subst t; exact hb a
    · have h' : t = !C.neg := by cases t <;> cases hn : C.neg <;> simp_all
      rw [h']; exact hg a

theorem cycle_section (u : Bool) (x : C.Vec) (hx : ∀ z, C.small.diff u x z = 0) :
    ∀ z, C.big.diff u (C.packet 0 (C.second u x) x) z = 0 := by
  refine C.faces ?_ ?_ ?_ <;> intro z
  all_goals first | rw [diff_h] | rw [diff_b] | rw [diff_g]
  all_goals by_cases hu : u = C.neg <;> simp [second,hu,C.diff_dot,hx,dot]
  all_goals subst u; apply hx

theorem cycle_reduce (u : Bool) (h b g : C.Vec)
    (hx : ∀ z, C.big.diff u (C.packet h b g) z = 0) :
    ∀ z, C.small.diff u (C.reduce u b g) z = 0 := by
  intro z
  have hg := hx (z,some (!C.neg))
  rw [diff_g] at hg
  by_cases hu : u = C.neg
  · simpa only [reduce,ite_eq_left hu,add_zero] using hg
  have hb := hx (flip C.markNode z,some C.neg)
  rw [diff_b,ite_eq_right hu] at hb
  rw [reduce,ite_eq_right hu,Cube.diff_sub,diff_dot]
  rw [ite_eq_right hu] at hg
  change C.small.diff u g z + C.weight z * h (flip C.markNode z) = 0 at hg
  change C.small.diff u b (flip C.markNode z) + C.weight z * h (flip C.markNode z) = 0 at hb
  linarith

@[simp] theorem hom_v (a : State C.d) (t : Bool) : C.big.hom (a,some t) = deg a := by
  change homDegree (C.ext _ _) = _
  rw [deg_ext]
  simp [lastBit]

theorem shade_g (u : Bool) (a : State C.d) :
    shade u (C.big.quant (a,some (!C.neg))) = shade u (q a) := by
  apply congrArg (shade u)
  change quantumDegree (C.ext _ _) = _
  rw [q_ext]
  cases hn : C.neg <;> simp [lastBit,hn] <;> omega

theorem shade_b (u : Bool) (a : State C.d) :
    shade u (C.big.quant (a,some C.neg)) = shade u (q a) + (if u = C.neg then 2 else -2) := by
  change shade u (quantumDegree (C.ext _ _)) = _
  rw [q_ext]
  cases u <;> cases hn : C.neg <;> simp [shade,lastBit,hn] <;> omega

theorem shade_flip (u : Bool) (a : State C.d) :
    shade u (q a) - 2 ≤ shade u (q (flip C.markNode a)) ∧
    shade u (q (flip C.markNode a)) ≤ shade u (q a) + 2 := by
  have := q_flip C.markNode a
  cases u <;> simp [shade] <;> omega

theorem support_section (u : Bool) (k : ℤ) (x : C.Vec) (hx : C.small.Supported u k x) :
    C.big.Supported u k (C.packet 0 (C.second u x) x) := by
  unfold Cube.Supported
  refine C.faces ?_ ?_ ?_
  · intro a ha; exact (ha rfl).elim
  · intro a ha
    rw [packet_b] at ha
    by_cases hu : u = C.neg
    · have hn : x (flip C.markNode a) ≠ 0 := by simpa [second,hu,dot] using ha
      obtain ⟨hd,hq⟩ := hx _ hn
      change k ≤ shade u (q (flip _ a)) at hq
      rw [hom_v,shade_b,ite_eq_left hu]
      exact ⟨hd,hq.trans (C.shade_flip u a).2⟩
    · exact (ha (by simp [second,hu])).elim
  · intro a ha
    rw [packet_g] at ha
    rw [hom_v,shade_g]
    exact hx a ha

theorem support_reduce (u : Bool) (k : ℤ) (h b g : C.Vec)
    (hx : C.big.Supported u k (C.packet h b g)) : C.small.Supported u k (C.reduce u b g) := by
  intro a ha
  by_cases hg : g a ≠ 0
  · have hs := hx (a,some (!C.neg)) (by rwa [packet_g])
    rwa [hom_v,shade_g] at hs
  · have hg' := not_ne_iff.mp hg
    by_cases hu : u = C.neg
    · exact (ha (by simp [reduce,hu,hg'])).elim
    · have hb : b (flip C.markNode a) ≠ 0 := by simpa [reduce,hu,hg',dot] using ha
      have hs := hx (flip C.markNode a,some C.neg) (by rwa [packet_b])
      rw [hom_v,deg_flip,shade_b,ite_eq_right hu] at hs
      change deg a = 0 ∧ k ≤ shade u (q a)
      have := (C.shade_flip u a).2
      exact ⟨hs.1,by omega⟩

end Curl
end
end Submission.Obl.Piccirillo__leeRankStabilization
