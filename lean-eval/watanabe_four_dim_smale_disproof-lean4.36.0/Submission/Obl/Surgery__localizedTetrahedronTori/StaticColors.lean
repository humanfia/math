import Submission.Obl.Surgery__localizedTetrahedronTori.StaticPairs
import Submission.Obl.Surgery__localizedTetrahedronTori.ColoredPage

/-! The inverse stationary selector in the common raw coordinates.
Its support is in the unfilled body for each individual selected point.
A family member retaining a given leaf differs from the cut only inside
the page with the other two leaves filled. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.StaticDeletions
open PairChoice TypeIPush Set Metric Function
open Submission.Lib.StaticSurgeryCoordinates
open scoped ContDiff Manifold unitInterval
noncomputable section

namespace Family
variable {M : Model} (K : Family M)

def clearance : LeafColor → Space → ℝ
  | .mark, x => ‖x.2‖
  | .peg, x => ‖x.2.fst-1‖
  | .tunnel, x => ‖x.2.fst-(-1)‖

def radius (_ : Family M) : LeafColor → ℝ
  | .mark => M.r/2
  | _ => M.r

private theorem radius_le (c : LeafColor) : K.radius c ≤ M.r := by
  cases c with
  | mark => change M.r/2 ≤ M.r; linarith [M.positive]
  | peg | tunnel => exact le_rfl

private theorem continuous_clearance (c : LeafColor) : Continuous (clearance c) := by
  cases c
  · exact continuous_snd.norm
  all_goals exact (((WithLp.continuous_fst 2 ℂ ℝ).comp continuous_snd).sub continuous_const).norm

private theorem apart {c d : LeafColor} (h : c ≠ d) (x : Space) :
    1 ≤ clearance c x + clearance d x := by
  have h₁ (v : ℂ) (hv : ‖v‖ = 1) : 1 ≤ ‖x.2.fst-v‖ + ‖x.2‖ := by
    have h := norm_sub_norm_le v x.2.fst
    rw [hv,norm_sub_rev v] at h
    linarith [WithLp.norm_fst_le ℂ x.2]
  have hp := h₁ 1 (by simp)
  have hn := h₁ (-1) (by simp)
  have ht := norm_sub_le_norm_sub_add_norm_sub (1:ℂ) x.2.fst (-1)
  rw [norm_sub_rev (1:ℂ) x.2.fst,show ‖(1:ℂ)-(-1)‖ = 2 by norm_num] at ht
  cases c <;> cases d <;> simp_all only [ne_eq,not_true_eq_false,clearance] <;> linarith

def slab (_ : Family M) : Set Space := Icc 0 1 ×ˢ closedBall 0 M.R
def filledExcept (c : LeafColor) : Set Space := K.slab ∩ {x | K.radius c ≤ clearance c x}
def holeDemand (c : LeafColor) : Set Space := K.slab ∩ {x | clearance c x ≤ K.radius c}
theorem compact_slab : IsCompact K.slab := isCompact_Icc.prod (isCompact_closedBall ..)
theorem compact_filledExcept (c : LeafColor) : IsCompact (K.filledExcept c) :=
  K.compact_slab.inter_right (isClosed_le continuous_const (continuous_clearance c))
theorem compact_holeDemand (c : LeafColor) : IsCompact (K.holeDemand c) :=
  K.compact_slab.inter_right (isClosed_le (continuous_clearance c) continuous_const)

theorem raw_body : K.body = K.slab ∩ {x | ∀ c, K.radius c ≤ clearance c x} := by
  ext x
  constructor
  · rintro ⟨ht,hx,hp,hn,hm⟩
    refine ⟨⟨ht,mem_closedBall_zero_iff.mpr hx⟩,?_⟩
    intro c; cases c <;> assumption
  · rintro ⟨⟨ht,hx⟩,h⟩
    exact ⟨ht,mem_closedBall_zero_iff.mp hx,h .peg,h .tunnel,h .mark⟩

def coloredRooms : LeafRooms Space where
  body := K.body
  enlarged := K.filledExcept
  demand := K.holeDemand
  inside c _ h := by rw [K.raw_body] at h; exact ⟨h.1,h.2 c⟩
  compact := K.compact_holeDemand
  disjoint := by
    intro c d h
    apply disjoint_left.mpr
    intro x hx hy
    have hc : clearance c x ≤ K.radius c := hx.2
    have hd : clearance d x ≤ K.radius d := hy.2
    linarith [apart h x,K.radius_le c,K.radius_le d,M.small]
  retained := by
    intro c d h x hx
    refine ⟨hx.1,?_⟩
    have hc : clearance c x ≤ K.radius c := hx.2
    change K.radius d ≤ clearance d x
    linarith [apart h x,K.radius_le c,K.radius_le d,M.small]

def raw (p : ℝ × ℝ × ℝ) : Equiv.Perm Space := K.exterior.trans (K.extMap p.1 p.2.1).toEquiv.symm

private theorem raw_eq {p : ℝ × ℝ × ℝ} {x : Space} (h : K.extMap p.1 p.2.1 x = K.exterior x) :
    K.raw p x = x := (K.extMap p.1 p.2.1).symm_apply_eq.mpr h.symm

private theorem chosen_fix (c : LeafColor) (p : ℝ × ℝ × ℝ) (hp : c.protects p.1 p.2.1)
    {x : Space} (hx : clearance c x ≤ K.radius c) (t : I) :
    K.perm (BallMotion.coords (ramp p.1,ramp p.2.1,t)) x.2 = x.2 := by
  obtain ⟨m,b,s⟩ := p
  cases c with
  | mark =>
    change m = 1 at hp
    subst m; rw [ramp_one]
    exact K.mark _ t x.2 (by change ‖x.2‖ ≤ M.r/2 at hx; linarith [M.positive])
  | peg =>
    change b = 1 at hp
    subst b; rw [ramp_one]
    exact K.tunnel true _ t x.2 (by
      change ‖x.2.fst-1‖ ≤ M.r at hx; change ‖x.2.fst-1‖ ≤ 2*M.r; linarith [M.positive])
  | tunnel =>
    change m = 0 ∨ b = 0 at hp
    have h : ‖x.2.fst-(-1)‖ ≤ 2*M.r := by change ‖x.2.fst-(-1)‖ ≤ M.r at hx; linarith [M.positive]
    rcases hp with rfl | rfl
    · rw [ramp_zero]; exact K.common _ t x.2 (-1) (Or.inr rfl) h
    · rw [ramp_zero]; exact K.tunnel false _ t x.2 h

theorem raw_outside_slab (p : ℝ × ℝ × ℝ) {x : Space} (hx : x ∉ K.slab) : K.raw p x = x := by
  apply K.raw_eq
  by_cases h : x.1 ∈ Icc (1/3:ℝ) (2/3)
  · apply K.fixed_near_height false p.1 p.2.1 h
    have hf : x.2 ∉ closedBall 0 M.R := fun h' ↦ hx ⟨⟨by linarith [h.1],by linarith [h.2]⟩,h'⟩
    rw [mem_closedBall_zero_iff,not_le] at hf
    exact fun t ↦ K.far _ _ (by linarith [M.positive])
  · exact K.fixed_away_height false p.1 p.2.1 h

theorem raw_fix (c : LeafColor) (p : ℝ × ℝ × ℝ) (hp : c.protects p.1 p.2.1)
    {x : Space} (hx : clearance c x ≤ K.radius c) : K.raw p x = x := by
  apply K.raw_eq
  by_cases h : x.1 ∈ Icc (1/3:ℝ) (2/3)
  · exact K.fixed_near_height false p.1 p.2.1 h (K.chosen_fix c p hp hx)
  · exact K.fixed_away_height false p.1 p.2.1 h

theorem raw_protects (c : LeafColor) (p : ℝ × ℝ × ℝ) (hp : c.protects p.1 p.2.1)
    {x : Space} (hx : x ∉ K.filledExcept c) : K.raw p x = x := by
  by_cases h : x ∈ K.slab
  · exact K.raw_fix c p hp (le_of_lt (lt_of_not_ge (fun he ↦ hx ⟨h,he⟩)))
  · exact K.raw_outside_slab p h

theorem exterior_demand (c : LeafColor) {x : Space} (hx : x ∈ K.holeDemand c) : K.exterior x = x := by
  obtain ⟨⟨h,_⟩,hc⟩ := hx
  have he : M.push x.2 = x.2 := by
    apply M.push_collar
    cases c with
    | mark => exact Or.inr (Or.inr (Or.inr (by change ‖x.2‖ ≤ M.r/2 at hc; linarith [M.positive])))
    | peg => exact Or.inr (Or.inl (by change ‖x.2.fst-1‖ ≤ M.r at hc; linarith [M.positive]))
    | tunnel => exact Or.inr (Or.inr (Or.inl (by change ‖x.2.fst-(-1)‖ ≤ M.r at hc; linarith [M.positive])))
  refine Prod.ext rfl ?_
  change (if x.1 ≤ 1/2 then Equiv.refl _ else K.ballMotion.perm (level (2-x.1))) x.2 = x.2
  rw [level_right (by linarith [h.2] : 2/3 ≤ 2-x.1)]
  split_ifs
  · rfl
  · exact (DFunLike.congr_fun (K.finish 0 0) x.2).trans he

end Family
end
end Submission.Obl.Surgery__localizedTetrahedronTori.StaticDeletions
