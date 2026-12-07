import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.Region

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface LeanEval.KnotTheory Set Metric Function Filter
open scoped ContDiff Topology

namespace SaddleBox

variable {D : Set Plane} {F : Plane → R3 × ℝ} {p : Plane} (B : SaddleBox D F p)

/-- A closed coordinate neighborhood containing the height change. Its
width and the excess beyond either foot tend to zero together. -/
def tube (a t : ℝ) : Set Plane :=
  {z ∈ closedBall (0:Plane) B.size | z.2^2 ≤ 4*t^2 ∧ z.1^2 ≤ a^2+2*t^2}

def piece (a t : ℝ) : Set Plane :=
  B.bandPoint '' {z ∈ B.tube a t | a^2 ≤ raisedHeight (a^2) t (t^2) z.swap}

theorem compact_tube (a t : ℝ) : IsCompact (B.tube a t) := by
  change IsCompact (closedBall (0:Plane) B.size ∩ ({z : Plane | z.2^2 ≤ 4*t^2} ∩ {z : Plane | z.1^2 ≤ a^2+2*t^2}))
  exact (isCompact_closedBall _ _).inter_right ((isClosed_le (continuous_snd.pow 2) continuous_const).inter
    (isClosed_le (continuous_fst.pow 2) continuous_const))

theorem compact_piece (a t : ℝ) : IsCompact (B.piece a t) := by
  have sh : ContDiff ℝ ∞ (raisedHeight (a^2) t (t^2)) :=
    ((contDiff_snd.pow 2).sub (contDiff_fst.pow 2)).add (saddleLift_smooth ..)
  exact ((B.compact_tube a t).inter_right (isClosed_le continuous_const
    (sh.continuous.comp continuous_swap))).image B.smooth_bandPoint.continuous

theorem piece_subset_U (a t : ℝ) : B.piece a t ⊆ B.U :=
  fun _ ⟨_,hz,he⟩ => he ▸ B.band_inside hz.1.1

theorem tube_limit {a : ℝ} (ha : 0 < a) {z : Plane} (hz : z ∈ B.tube a 0) :
    z.1 ∈ Icc (-a) a ∧ z.2 = 0 := by
  have bound := hz.2
  obtain ⟨hs,hv⟩ := bound
  exact ⟨⟨by nlinarith,by nlinarith⟩,by nlinarith [sq_nonneg z.2]⟩

/-- Every open neighborhood of the limiting segment eventually contains
the full support box, uniformly in the transverse parameter. -/
theorem tube_shrinks {a : ℝ} {O : Set Plane} (op : IsOpen O) (sub : B.tube a 0 ⊆ O) :
    ∀ᶠ t : ℝ in 𝓝 0, B.tube a t ⊆ O := by
  have compact := isCompact_closedBall (0:Plane) B.size
  have result : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ closedBall (0:Plane) B.size,
      z.2^2 ≤ 4*t^2 → z.1^2 ≤ a^2+2*t^2 → z ∈ O := by
    apply compact.eventually_forall_of_forall_eventually
    intro z hz
    let A : Set (ℝ × Plane) := {w | w.2.2^2 ≤ 4*w.1^2 ∧ w.2.1^2 ≤ a^2+2*w.1^2}
    have cA : IsClosed A := by
      change IsClosed ({w : ℝ × Plane | w.2.2^2 ≤ 4*w.1^2} ∩ {w : ℝ × Plane | w.2.1^2 ≤ a^2+2*w.1^2})
      apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
    by_cases ok : ((0:ℝ),z) ∈ A
    · have good := (op.preimage (continuous_snd (X := ℝ))).mem_nhds (x := ((0:ℝ),z)) (sub ⟨hz,ok⟩)
      filter_upwards [good] with w hw using fun _ _ => hw
    · filter_upwards [cA.isOpen_compl.mem_nhds ok] with w h using fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim
  exact result.mono fun _ hw _ hz => hw _ hz.1 hz.2.1 hz.2.2

theorem movie_band_height {a t : ℝ} {z : Plane} (hz : z ∈ closedBall (0:Plane) B.size) :
    (B.movie (a^2) t (t^2) (B.bandPoint z)).2 =
      (F p).2 + raisedHeight (a^2) t (t^2) z.swap := by
  rw [B.on_source (B.band_inside hz)]
  change (F p).2 + raisedHeight _ _ _ (B.coord (B.point z.swap)) = _
  rw [B.right (swap_mem hz)]

theorem change_in_tube {a t : ℝ} (_ha : 0 < a) (ht : 0 < t) (width : 4*t^2 < a^2)
    (room : 3*a^2 < B.size^2) {x : Plane} (ne : B.correction (a^2) t (t^2) x ≠ 0) :
    ∃ z ∈ B.tube a t, B.bandPoint z = x := by
  have hx : x ∈ B.U := by
    by_contra hn
    exact ne (indicator_of_notMem hn _)
  have inside := mt (saddleLift_zero (r := a^2) ht (sq_pos_of_pos ht) (z := B.coord x))
    ((B.correction_on hx).symm ▸ ne)
  push Not at inside
  refine ⟨B.bandCoord x,⟨?_,inside.1.le,inside.2.le⟩,B.band_left hx⟩
  rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff]
  change |(B.coord x).2| ≤ B.size ∧ |(B.coord x).1| ≤ B.size
  have pos := B.size_pos
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [inside.1,inside.2]

theorem upper_decomposition {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (width : 4*t^2 < a^2)
    (room : 3*a^2 < B.size^2) :
    upperRegion D F ((F p).2 + a^2) ∪ B.piece a t =
      upperRegion D (B.movie (a^2) t (t^2)) ((F p).2+a^2) := by
  ext x
  constructor
  · rintro (hx | ⟨z,hz,rfl⟩)
    · refine ⟨hx.1,hx.2.trans (le_add_of_nonneg_right ?_)⟩
      by_cases inU : x ∈ B.U
      · rw [B.correction_on inU]
        exact (saddleLift_mem (sq_pos_of_pos ha) (sq_pos_of_pos ht) _).1
      · exact le_of_eq (indicator_of_notMem inU _).symm
    · refine ⟨interior_subset (B.inDomain (B.band_inside hz.1.1)),?_⟩
      rw [B.movie_band_height hz.1.1]
      linarith [hz.2]
  · intro hx
    by_cases old : x ∈ upperRegion D F ((F p).2+a^2)
    · exact Or.inl old
    · have ne : B.correction (a^2) t (t^2) x ≠ 0 := by
        intro zero
        apply old
        refine ⟨hx.1,?_⟩
        have high := hx.2
        change _ ≤ (F x).2 + B.correction (a^2) t (t^2) x at high
        simpa only [zero,add_zero] using high
      obtain ⟨z,hz,rfl⟩ := B.change_in_tube ha ht width room ne
      apply Or.inr
      have high := hx.2
      rw [B.movie_band_height hz.1] at high
      exact ⟨z,⟨hz,le_of_add_le_add_left high⟩,rfl⟩

theorem mark_decomposition {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (width : 4*t^2 < a^2)
    (room : 3*a^2 < B.size^2) :
    levelMark D (B.movie (a^2) t (t^2)) ((F p).2+a^2) ⊆
      levelMark D F ((F p).2+a^2) ∪ B.piece a t := by
  intro x hx
  by_cases zero : B.correction (a^2) t (t^2) x = 0
  · exact Or.inl ⟨hx.1,by simpa [movie,zero] using hx.2⟩
  · obtain ⟨z,hz,rfl⟩ := B.change_in_tube ha ht width room zero
    have high := hx.2
    rw [B.movie_band_height hz.1] at high
    exact Or.inr ⟨z,⟨hz,(add_left_cancel high).ge⟩,rfl⟩

end SaddleBox
end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
