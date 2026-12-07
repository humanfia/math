import Submission.Obl.Surgery__localizedTetrahedronTori.ColoredPage
import Submission.Obl.Surgery__localizedTetrahedronTori.PagePair

/-! The actual three drilled holes of the suspended moving page give the
three leaf colors. The support for paths retaining a color fills exactly
the other two holes. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.CoherentDeletions
open PairChoice TypeIISurface Set Metric
open scoped ContDiff

noncomputable section
namespace Motion
variable (K : Motion)

def clearance : LeafColor → Space → ℝ
  | .mark, x => ‖x.2-mark‖
  | .peg, x => ‖x.2-peg‖
  | .tunnel, x => ‖x.2.fst‖

def radius : LeafColor → ℝ
  | .mark => K.r/2
  | _ => K.r

theorem radius_le (c : LeafColor) : K.radius c ≤ K.r := by
  cases c with
  | mark => change K.r/2 ≤ K.r; linarith [K.positive]
  | peg | tunnel => exact le_rfl

private theorem continuous_clearance (c : LeafColor) : Continuous (clearance c) := by
  cases c
  · exact (continuous_snd.sub continuous_const).norm
  · exact (continuous_snd.sub continuous_const).norm
  · exact ((WithLp.continuous_fst 2 ℂ ℝ).comp continuous_snd).norm

private theorem separate_clearances {c d : LeafColor} (h : c ≠ d) (x : Space) :
    1 ≤ clearance c x + clearance d x := by
  have ha (v : V) (hv : ‖v.fst‖ = 1) : 1 ≤ ‖x.2-v‖ + ‖x.2.fst‖ := by
    have hh := norm_sub_norm_le v.fst x.2.fst
    rw [hv,norm_sub_rev v.fst] at hh
    have hp : ‖x.2.fst-v.fst‖ ≤ ‖x.2-v‖ := WithLp.norm_fst_le ℂ (x.2-v)
    linarith
  have hm := ha mark (by change ‖(1:ℂ)‖ = 1; simp)
  have hp := ha peg (by change ‖(1:ℂ)‖ = 1; simp)
  have hmp := norm_sub_le_norm_sub_add_norm_sub mark x.2 peg
  rw [norm_sub_rev mark x.2] at hmp
  have he : 1 ≤ ‖mark-peg‖ :=
    le_trans (by change 1 ≤ ‖(1:ℝ)-0‖; norm_num) (WithLp.norm_snd_le ℂ (mark-peg))
  cases c <;> cases d <;> simp_all only [ne_eq,not_true_eq_false,clearance] <;> linarith

def filledExcept (c : LeafColor) : Set Space := K.carrier ∩ {x | K.radius c ≤ clearance c x}
def holeDemand (c : LeafColor) : Set Space := K.carrier ∩ {x | clearance c x ≤ K.radius c}

theorem compact_filledExcept (c : LeafColor) : IsCompact (K.filledExcept c) :=
  K.carrier_compact.inter_right (isClosed_le continuous_const (continuous_clearance c))

theorem compact_holeDemand (c : LeafColor) : IsCompact (K.holeDemand c) :=
  K.carrier_compact.inter_right (isClosed_le (continuous_clearance c) continuous_const)

theorem raw_body : K.body = K.carrier ∩ {x | ∀ c, K.radius c ≤ clearance c x} := by
  ext x
  constructor
  · intro h
    refine ⟨⟨h.1,mem_closedBall_zero_iff.mpr h.2.1⟩,?_⟩
    intro c
    cases c with
    | mark => exact h.2.2.2.2
    | peg => exact h.2.2.2.1
    | tunnel => exact h.2.2.1
  · rintro ⟨⟨ht,hx⟩,h⟩
    exact ⟨ht,mem_closedBall_zero_iff.mp hx,h .tunnel,h .peg,h .mark⟩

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
    linarith [separate_clearances h x,K.radius_le c,K.radius_le d,K.small]
  retained := by
    intro c d h x hx
    refine ⟨hx.1,?_⟩
    have hc : clearance c x ≤ K.radius c := hx.2
    change K.radius d ≤ clearance d x
    linarith [separate_clearances h x,K.radius_le c,K.radius_le d,K.small]

theorem fix_color (c : LeafColor) (p : ℝ × ℝ × ℝ) (hp : c.protects p.1 p.2.1)
    {x : Space} (hx : clearance c x ≤ K.radius c) : K.path p x = x := by
  obtain ⟨m,b,t⟩ := p
  cases c with
  | mark =>
    change m = 1 at hp
    subst m; exact K.path_mark _ _ (by change ‖x.2-mark‖ ≤ K.r/2 at hx; linarith [K.positive])
  | peg =>
    change b = 1 at hp
    subst b; exact K.path_peg _ _ (by change ‖x.2-peg‖ ≤ K.r at hx; linarith [K.positive])
  | tunnel =>
    change m = 0 ∨ b = 0 at hp
    have hd : ‖x.2.fst‖ ≤ 2*K.r := by change ‖x.2.fst‖ ≤ K.r at hx; linarith [K.positive]
    rcases hp with rfl | rfl
    · exact (K.path_common b t x).trans (K.path_tunnel 0 t hd)
    · exact K.path_tunnel _ _ hd

def colored : ColoredPage Space where
  toLeafRooms := K.coloredRooms
  path p := K.path p
  smooth := K.smooth_path
  injective p := (K.path p).injective
  endpoint := K.monodromy
  start := K.path_start
  finish := K.path_finish
  exterior x hx := by
    change x ∉ K.body at hx
    by_cases hc : x ∈ K.carrier
    · right
      rw [K.raw_body] at hx
      have h : ¬ ∀ c, K.radius c ≤ clearance c x := fun h ↦ hx ⟨hc,h⟩
      obtain ⟨c,hc'⟩ := not_forall.mp h
      exact ⟨c,hc,(lt_of_not_ge hc').le⟩
    · exact Or.inl fun p ↦ K.path_supported p hc
  fixed_demand c p hp x hx := K.fix_color c p hp hx.2
  fixed_outside c p hp x hx := by
    by_cases hc : x ∈ K.carrier
    · exact K.fix_color c p hp (le_of_lt (lt_of_not_ge (fun h ↦ hx ⟨hc,h⟩)))
    · exact K.path_supported p hc

end Motion
end
end Submission.Obl.Surgery__localizedTetrahedronTori.CoherentDeletions
