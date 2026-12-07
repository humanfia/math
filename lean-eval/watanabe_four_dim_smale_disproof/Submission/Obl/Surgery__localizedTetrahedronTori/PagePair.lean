import Submission.Obl.Surgery__localizedTetrahedronTori.DeletionPath
import Submission.Obl.Surgery__localizedTetrahedronTori.PairChoice

/-! A two-point homotopy of the actual drilled moving page, relative to its
exterior. Points in different holes use a common ambient diffeomorphism.
Even a single exterior endpoint is fixed throughout. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.CoherentDeletions
namespace Motion

open TypeIISurface Set Metric PairChoice
open scoped ContDiff

noncomputable section

variable (K : Motion)

private def height : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
private def hole (c : V) : ContDiffBump c := ⟨K.r,2*K.r,K.positive,by linarith [K.positive]⟩

def flag (c : V) (x : Space) := height x.1 * K.hole c x.2

theorem smooth_flag (c : V) : ContDiff ℝ ∞ (K.flag c) :=
  (height.contDiff.comp contDiff_fst).mul ((K.hole c).contDiff.comp contDiff_snd)

theorem flag_one {c : V} {x : Space} (hx : x.1 ∈ Icc (0:ℝ) 1) (hc : ‖x.2-c‖ ≤ K.r) :
    K.flag c x = 1 := by
  have h := height.one_of_mem_closedBall (x := x.1) (mem_closedBall_zero_iff.mpr
    (show ‖x.1‖ ≤ 1 by rw [Real.norm_of_nonneg hx.1]; exact hx.2))
  rw [flag,h,one_mul]
  exact (K.hole c).one_of_mem_closedBall (mem_closedBall.mpr (by rwa [dist_eq_norm]))

theorem flag_zero {c : V} {x : Space} (h : 2*K.r ≤ ‖x.2-c‖) : K.flag c x = 0 := by
  rw [flag,(K.hole c).zero_of_le_dist (x := x.2) (by rwa [dist_eq_norm]),mul_zero]

theorem flag_compact (c : V) : HasCompactSupport (K.flag c) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : ℝ) 2).prod (isCompact_closedBall c (2*K.r)))
  intro x hx
  constructor
  · apply mem_closedBall.mpr
    by_contra! h
    exact hx (by rw [flag,height.zero_of_le_dist h.le,zero_mul])
  · apply mem_closedBall.mpr
    by_contra! h
    exact hx (K.flag_zero (dist_eq_norm x.2 c ▸ h.le))

private theorem marks_apart : (1:ℝ) ≤ ‖mark-peg‖ := by
  exact le_trans (by change (1:ℝ) ≤ ‖(1:ℝ)-0‖; norm_num)
    (WithLp.norm_snd_le ℂ (mark-peg))

theorem flags_separated (x : Space) : K.flag mark x = 0 ∨ K.flag peg x = 0 := by
  rcases le_or_gt (2*K.r) ‖x.2-mark‖ with h | h
  · exact Or.inl (K.flag_zero h)
  · right
    apply K.flag_zero
    have hs := norm_sub_le_norm_sub_add_norm_sub mark x.2 peg
    rw [norm_sub_rev mark x.2] at hs
    linarith [K.small,marks_apart]

private theorem away_from_axis {c x : V} (hc : ‖c.fst‖ = 1) (hx : ‖x.fst‖ ≤ K.r) :
    2*K.r ≤ ‖x-c‖ := by
  have h := norm_sub_norm_le c.fst x.fst
  rw [hc,norm_sub_rev] at h
  have h' : ‖x.fst-c.fst‖ ≤ ‖x-c‖ := WithLp.norm_fst_le ℂ (x-c)
  linarith [K.small]

def choice : Choice Space where
  path p x := K.path p x
  smooth := K.smooth_path
  injective p := (K.path p).injective
  mark := K.flag mark
  peg := K.flag peg
  smooth_mark := K.smooth_flag _
  smooth_peg := K.smooth_flag _
  separated := K.flags_separated

/-- The compact unfilled body, in suspension, tunnel, peg and marked-ball coordinates. -/
def body : Set Space :=
  {x | x.1 ∈ Icc 0 1 ∧ ‖x.2‖ ≤ K.R ∧ K.r ≤ ‖x.2.fst‖ ∧
    K.r ≤ ‖x.2-peg‖ ∧ K.r/2 ≤ ‖x.2-mark‖}

theorem compact_body : IsCompact K.body := by
  apply K.carrier_compact.of_isClosed_subset
  · simp only [body,Set.ofPred_and]
    exact (isClosed_Icc.preimage continuous_fst).inter ((isClosed_le continuous_snd.norm continuous_const).inter
      ((isClosed_le continuous_const (((WithLp.continuous_fst 2 ℂ ℝ).comp continuous_snd).norm)).inter
        ((isClosed_le continuous_const ((continuous_snd.sub continuous_const).norm)).inter
          (isClosed_le continuous_const ((continuous_snd.sub continuous_const).norm)))))
  · exact fun _ h ↦ ⟨h.1,mem_closedBall_zero_iff.mpr h.2.1⟩

theorem outside {x : Space} (hx : x ∉ K.body) : K.choice.fixedExterior x := by
  by_cases hh : x.1 ∈ Icc (0:ℝ) 1
  · by_cases hfar : ‖x.2‖ ≤ K.R
    · by_cases ht : K.r ≤ ‖x.2.fst‖
      · by_cases hp : K.r ≤ ‖x.2-peg‖
        · have hm : ‖x.2-mark‖ < K.r/2 := lt_of_not_ge fun h ↦ hx ⟨hh,hfar,ht,hp,h⟩
          have hs : ‖x.2-mark‖ ≤ K.r := by linarith [K.positive]
          exact Or.inr (Or.inl ⟨K.flag_one hh hs,fun b t ↦ K.path_mark b t hs⟩)
        · have h := (lt_of_not_ge hp).le
          exact Or.inr (Or.inr (Or.inl ⟨K.flag_one hh h,fun m t ↦
            K.path_peg m t (by linarith [K.positive] : ‖x.2-peg‖ ≤ 2*K.r)⟩))
      · have ha : ‖x.2.fst‖ ≤ K.r := (lt_of_not_ge ht).le
        have hm : ‖mark.fst‖ = 1 := by change ‖(1:ℂ)‖ = 1; simp
        have hp : ‖peg.fst‖ = 1 := by change ‖(1:ℂ)‖ = 1; simp
        have ha' : ‖x.2.fst‖ ≤ 2*K.r := by linarith [K.positive]
        exact Or.inr (Or.inr (Or.inr ⟨K.flag_zero (K.away_from_axis hm ha),
          K.flag_zero (K.away_from_axis hp ha),fun b t ↦ (K.path_common b t x).trans (K.path_tunnel 0 t ha'),
          fun m t ↦ K.path_tunnel m t ha'⟩))
    · exact Or.inl fun p ↦ K.path_far _ _ _ (by linarith [K.positive] : K.R-K.r ≤ ‖x.2‖)
  · have h : x.1 < 0 ∨ 1 < x.1 := by simpa only [mem_Icc,not_and_or,not_le] using hh
    exact Or.inl fun p ↦ K.path_seam _ _ _ (h.imp (by intro; linarith) (by intro; linarith))

theorem pair_fixed_off_body {x y : Space} (hx : x ∉ K.body) (hy : y ∉ K.body) (t : ℝ) :
    K.choice.pair (t,x,y) = (x,y) := K.choice.pair_fixed _ (K.outside hx) (K.outside hy)

theorem pair_finish (p : Space × Space) :
    K.choice.pair (1,p) = (K.monodromy p.1,K.monodromy p.2) :=
  Prod.ext (K.path_finish ..) (K.path_finish ..)

end
end Motion
end Submission.Obl.Surgery__localizedTetrahedronTori.CoherentDeletions
