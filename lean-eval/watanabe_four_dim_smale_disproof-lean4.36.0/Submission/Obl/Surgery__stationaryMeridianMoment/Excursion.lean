import Submission.Obl.Surgery__stationaryMeridianMoment.Coordinates
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.StaticVertexFields

/-! Close the three selected inverse paths with their common return. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Excursion

open Submission.Lib.SurgeryVertex Submission.Lib.StaticSurgeryCoordinates
open Area.StaticVertexFields Coordinates Set Filter
open scoped ContDiff Topology unitInterval
noncomputable section

variable (S : Stationary) (F : S.Flags)

def reverse (p : Page) : V := (S.perm (0,0,level (2-p.1))).symm p.2

theorem smooth_reverse : ContDiff ℝ ∞ (reverse S) := by
  apply S.smooth_inv.comp (f := fun p : Page ↦ ((0,0,level (2-p.1)),p.2))
  exact (contDiff_const.prodMk (contDiff_const.prodMk
    (smooth_level.comp (contDiff_const.sub contDiff_fst)))).prodMk contDiff_snd

private theorem reverse_finish_of {p : Page} (h : p.1 ≤ 4/3) :
    reverse S p = (S.push.move 1).symm p.2 := by
  unfold reverse
  rw [level_right (by linarith : 2/3 ≤ 2-p.1)]
  exact congrArg (fun e : Equiv.Perm V ↦ e.symm p.2) (S.finish 0 0)

def point (c : Leaf) (p : Page) := if p.1 ≤ 1 then S.position F true p c else reverse S p

theorem lower (c : Leaf) {p : Page} (hp : p.1 ≤ 4/3) :
    point S F c p = S.position F true p c := by
  unfold point
  split_ifs with h
  · rfl
  · rw [position_true,level_right (by linarith),reverse_finish_of S hp]
    exact (trajectory_one S F c p).symm

theorem upper (c : Leaf) {p : Page} (hp : 2/3 ≤ p.1) : point S F c p = reverse S p := by
  unfold point
  split_ifs with h
  · rw [position_true,level_right hp,reverse_finish_of S (by linarith)]
    exact trajectory_one S F c p
  · rfl

theorem lower_germ {p : Page} (hp : p.1 < 4/3) :
    ∀ᶠ q in 𝓝 p, ∀ c, point S F c q = S.position F true q c := by
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q h c
  exact lower S F c h.le

theorem upper_germ {p : Page} (hp : 2/3 < p.1) :
    ∀ᶠ q in 𝓝 p, ∀ c, point S F c q = reverse S q := by
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q h c
  exact upper S F c h.le

theorem smooth_point (c : Leaf) : ContDiff ℝ ∞ (point S F c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.1 < 4/3
  · exact (position_smooth S F true c).contDiffAt.congr_of_eventuallyEq
      ((lower_germ S F hp).mono fun _ h ↦ h c)
  · exact (smooth_reverse S).contDiffAt.congr_of_eventuallyEq
      ((upper_germ S F (by linarith : 2/3 < p.1)).mono fun _ h ↦ h c)

theorem far (c : Leaf) {p : Page} (hp : S.push.R-S.push.r ≤ ‖p.2‖) : point S F c p = p.2 := by
  unfold point
  split_ifs
  · exact trajectory_far S F c ⟨_,level_mem _⟩ p hp
  · apply (S.perm _).symm_apply_eq.mpr
    exact (S.far (0,0,⟨_,level_mem _⟩) p.2 hp).symm

theorem start (c : Leaf) (v : V) : point S F c (0,v) = v := by
  rw [lower S F c (by norm_num), position_true,level_left (by norm_num)]
  exact trajectory_zero S F c _

theorem finish (c : Leaf) (v : V) : point S F c (2,v) = v := by
  rw [upper S F c (by norm_num),reverse,level_left (by norm_num)]
  exact congrArg (fun e : Equiv.Perm V ↦ e.symm v) (S.start 0 0)

/-- Throughout a deleted hole, all three choices read the spatial point
itself, on an open neighborhood and for every value of the motion clock. -/
theorem off_germ {p : Page} (ht : p.1 ∈ Icc 0 1)
    (hp : p ∉ body false S.push.r S.push.R) :
    ∀ᶠ q in 𝓝 p, ∀ (c : Leaf) (t : I), trajectory S F c t q = q.2 := by
  by_cases hf : S.push.R-S.push.r < ‖p.2‖
  · filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hf)]
      with q hq c t
    exact trajectory_far S F c t q hq.le
  have hslab : p ∈ slab S.push.R := ⟨ht,mem_closedBall_zero_iff.mpr (by linarith [S.push.positive])⟩
  obtain ⟨d,hd⟩ : ∃ d, clearance false d p.2 < radius S.push.r d := by
    by_contra! h
    exact hp ⟨hslab,h⟩
  filter_upwards [F.germ d p hslab hd.le, ((clearance_cont d).comp continuous_snd).continuousAt.eventually
    (gt_mem_nhds hd)] with q hflags hq c t
  apply trajectory_wall S F c d t q hflags
  cases d <;> dsimp [clearance,radius,wallCollar] at hq ⊢ <;> linarith [S.push.positive]

theorem common_off {p : Page} (h₀ : 0 ≤ p.1) (hp : p ∉ body false S.push.r S.push.R) :
    ∃ g : Page → V, ContDiff ℝ ∞ g ∧ ∀ᶠ q in 𝓝 p, ∀ c, point S F c q = g q := by
  by_cases h : 2/3 < p.1
  · exact ⟨_,smooth_reverse S,upper_germ S F h⟩
  refine ⟨Prod.snd,contDiff_snd,?_⟩
  filter_upwards [off_germ S F ⟨h₀,by linarith⟩ hp,lower_germ S F (p := p) (by linarith)]
    with q hq he c
  exact (he c).trans (hq c ⟨_,level_mem _⟩)

def swept (c : Leaf) : Set V := (fun tp : ℝ × Page ↦ trajectory S F c tp.1 tp.2) ''
  (Icc 0 1 ×ˢ body false S.push.r S.push.R)

theorem compact_swept (c : Leaf) : IsCompact (swept S F c) :=
  (isCompact_Icc.prod (compact_body S)).image (trajectory_smooth S F c).continuous

private theorem gap (c : Leaf) : ∃ δ > 0, ∀ v ∈ swept S F c, 2*δ < clearance false c v := by
  by_cases hn : (swept S F c).Nonempty
  · obtain ⟨v,hv,hmin⟩ := (compact_swept S F c).exists_isMinOn hn (clearance_cont c).continuousOn
    have hp : 0 < clearance false c v := by
      obtain ⟨⟨t,p⟩,⟨ht,hp⟩,rfl⟩ := hv
      exact trajectory_clear S F c ⟨_,ht⟩ ((show 0 < radius S.push.r c by
        cases c <;> simp [radius,S.push.positive]).trans_le (hp.2 c))
    exact ⟨_,div_pos hp (by norm_num : (0:ℝ) < 4),fun w hw ↦ by linarith [show clearance false c v ≤ clearance false c w from hmin hw]⟩
  · exact ⟨1,one_pos,fun w hw ↦ (hn ⟨w,hw⟩).elim⟩

def epsilon (c : Leaf) := (gap S F c).choose
theorem pos (c : Leaf) : 0 < epsilon S F c := (gap S F c).choose_spec.1
theorem safe {p : Page} (hp : p ∈ body false S.push.r S.push.R) (c : Leaf) (t : I) :
    2*epsilon S F c < clearance false c (trajectory S F c t p) :=
  (gap S F c).choose_spec.2 _ ⟨((t:ℝ),p),⟨t.2,hp⟩,rfl⟩

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Excursion
