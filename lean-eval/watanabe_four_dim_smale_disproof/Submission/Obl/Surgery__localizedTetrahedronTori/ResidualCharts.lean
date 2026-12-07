import Mathlib

/-! A coordinate permutation can jump along a compact surgery body.
Off this body it has ordinary diffeomorphism germs. Compact support lets
one carry an entire neighborhood of the body across the jump. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.ResidualCharts
open Set Filter Topology Function Metric
open scoped ContDiff Manifold
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Cut (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  perm : Equiv.Perm X
  body : Set X
  room : Set X
  compact_body : IsCompact body
  compact_room : IsCompact room
  inside : body ⊆ room
  fixed : EqOn perm id roomᶜ
  regular : ∀ x ∉ body, ∃ e : X ≃ₘ[ℝ] X, perm =ᶠ[𝓝 x] e

namespace Cut
variable (A B : Cut X)

theorem fixed_germ {x : X} (hx : x ∉ A.room) : A.perm =ᶠ[𝓝 x] id :=
  A.fixed.eventuallyEq_of_mem (A.compact_room.isClosed.isOpen_compl.mem_nhds hx)

theorem preserves {x : X} (h : x ∈ A.room) : A.perm x ∈ A.room := by
  by_contra hn
  have he : A.perm x = x := A.perm.injective (A.fixed hn)
  exact hn (he.symm ▸ h)

theorem symm_fixed {x : X} (hx : x ∉ A.room) : A.perm.symm x = x :=
  A.perm.symm_apply_eq.mpr (A.fixed hx).symm

theorem symm_fixed_germ {x : X} (hx : x ∉ A.room) : A.perm.symm =ᶠ[𝓝 x] id := by
  filter_upwards [A.compact_room.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact A.symm_fixed hy

theorem inverse_germ {e : X ≃ₘ[ℝ] X} {x : X} (h : A.perm =ᶠ[𝓝 x] e) :
    A.perm.symm =ᶠ[𝓝 (A.perm x)] e.symm := by
  have he := h.self_of_nhds
  rw [he]
  have hc : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [Diffeomorph.symm_apply_apply] using (e.symm.continuous.continuousAt (x := e x)).tendsto
  filter_upwards [hc h] with y hy
  exact A.perm.symm_apply_eq.mpr (hy.trans (e.apply_symm_apply y)).symm

theorem inverse_regular {x : X} (hx : x ∉ A.body) :
    ∃ e : X ≃ₘ[ℝ] X, A.perm.symm =ᶠ[𝓝 (A.perm x)] e := by
  obtain ⟨e,he⟩ := A.regular x hx
  exact ⟨_,A.inverse_germ he⟩

/-- The image of a closed set away from the whole jump set is closed,
including when it is unbounded. -/
theorem closed_image [ProperSpace X] {K : Set X} (hK : IsClosed K) (avoid : Disjoint K A.body) :
    IsClosed (A.perm '' K) := by
  have hc : ContinuousOn A.perm K := by
    intro x hx
    obtain ⟨e,he⟩ := A.regular x (disjoint_left.mp avoid hx)
    exact (e.continuous.continuousAt.congr_of_eventuallyEq he).continuousWithinAt
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  let D := A.room ∪ closedBall z 1
  have hD : IsCompact D := A.compact_room.union (isCompact_closedBall z 1)
  have hp : IsCompact (A.perm '' (D ∩ K)) :=
    (hD.inter_right hK).image_of_continuousOn (hc.mono inter_subset_right)
  have hz' : z ∉ A.perm '' (D ∩ K) := fun h ↦ hz ((image_mono inter_subset_right) h)
  filter_upwards [hp.isClosed.isOpen_compl.mem_nhds hz',ball_mem_nhds z zero_lt_one] with y hy hball
  rintro ⟨x,hx,rfl⟩
  by_cases h : x ∈ D
  · exact hy ⟨x,⟨h,hx⟩,rfl⟩
  · have e : A.perm x = x := A.fixed (fun h' ↦ h (Or.inl h'))
    exact h (Or.inr (ball_subset_closedBall (e ▸ hball)))

theorem open_image_near_body [ProperSpace X] {U : Set X} (hU : IsOpen U) (inU : A.body ⊆ U) :
    IsOpen (A.perm '' U) := by
  rw [← isClosed_compl_iff,← A.perm.image_compl]
  exact A.closed_image hU.isClosed_compl (disjoint_left.mpr (fun _ h h' ↦ h (inU h')))

/-- Any constant germ along the entire raw body survives at each point
of its image; continuity on the jump itself is unnecessary. -/
theorem plateau [ProperSpace X] {Y : Type*} {f : X → Y} {v : Y}
    (h : ∀ x ∈ A.body, f =ᶠ[𝓝 x] fun _ ↦ v) {x : X} (hx : x ∈ A.body) :
    (f ∘ A.perm.symm) =ᶠ[𝓝 (A.perm x)] fun _ ↦ v := by
  let U := interior {z | f z = v}
  have sub : A.body ⊆ U := fun z hz ↦ mem_interior_iff_mem_nhds.mpr (h z hz)
  filter_upwards [(A.open_image_near_body isOpen_interior sub).mem_nhds ⟨x,sub hx,rfl⟩] with z hz
  obtain ⟨w,hw,rfl⟩ := hz
  change f (A.perm.symm (A.perm w)) = v
  rw [Equiv.symm_apply_apply]
  exact interior_subset (s := {z | f z = v}) hw

theorem commute (dis : Disjoint A.room B.room) (x : X) :
    A.perm (B.perm x) = B.perm (A.perm x) := by
  by_cases h : x ∈ A.room
  · rw [B.fixed (disjoint_left.mp dis h),B.fixed (disjoint_left.mp dis (A.preserves h))]
    rfl
  · by_cases k : x ∈ B.room
    · rw [A.fixed h,A.fixed (disjoint_right.mp dis (B.preserves k))]
      rfl
    · simp only [A.fixed h,B.fixed k,id_eq]

/-- The two raw coordinate changes have disjoint support. -/
def join (dis : Disjoint A.room B.room) : Cut X where
  perm := B.perm.trans A.perm
  body := A.body ∪ B.body
  room := A.room ∪ B.room
  compact_body := A.compact_body.union B.compact_body
  compact_room := A.compact_room.union B.compact_room
  inside := union_subset_union A.inside B.inside
  fixed := by
    intro x h
    have ha : x ∉ A.room := fun k ↦ h (Or.inl k)
    have hb : x ∉ B.room := fun k ↦ h (Or.inr k)
    change A.perm (B.perm x) = x
    rw [B.fixed hb,id_eq,A.fixed ha,id_eq]
  regular := by
    intro x hx
    by_cases h : x ∈ B.room
    · obtain ⟨d,hd⟩ := B.regular x (fun k ↦ hx (Or.inr k))
      refine ⟨d,?_⟩
      filter_upwards [A.fixed_germ (disjoint_right.mp dis h),hd] with y hy he
      change A.perm (B.perm y) = d y
      rw [A.commute B dis,hy,id_eq,he]
    · obtain ⟨d,hd⟩ := A.regular x (fun k ↦ hx (Or.inl k))
      refine ⟨d,?_⟩
      filter_upwards [B.fixed_germ h,hd] with y hy he
      change A.perm (B.perm y) = d y
      rw [hy,id_eq,he]

theorem join_left (dis : Disjoint A.room B.room) {x : X} (hx : x ∉ B.room) :
    (A.join B dis).perm x = A.perm x := by
  change A.perm (B.perm x) = A.perm x
  rw [B.fixed hx,id_eq]

theorem join_right (dis : Disjoint A.room B.room) {x : X} (hx : x ∉ A.room) :
    (A.join B dis).perm x = B.perm x := by
  change A.perm (B.perm x) = B.perm x
  rw [A.commute B dis,A.fixed hx,id_eq]

theorem inverse_join_left (dis : Disjoint A.room B.room) {x : X} (hx : x ∉ B.room) :
    (A.join B dis).perm.symm =ᶠ[𝓝 x] A.perm.symm := by
  filter_upwards [B.fixed_germ hx] with y hy
  apply (A.join B dis).perm.symm_apply_eq.mpr
  change y = A.perm (B.perm (A.perm.symm y))
  rw [A.commute B dis,A.perm.apply_symm_apply,hy,id_eq]

theorem inverse_join_right (dis : Disjoint A.room B.room) {x : X} (hx : x ∉ A.room) :
    (A.join B dis).perm.symm =ᶠ[𝓝 x] B.perm.symm := by
  filter_upwards [A.fixed_germ hx] with y hy
  apply (A.join B dis).perm.symm_apply_eq.mpr
  change y = A.perm (B.perm (B.perm.symm y))
  rw [B.perm.apply_symm_apply,hy,id_eq]

/-- A switched-off cut has the identity coordinate on the same ambient room. -/
def idle : Cut X where
  perm := Equiv.refl X
  body := ∅
  room := A.room
  compact_body := isCompact_empty
  compact_room := A.compact_room
  inside := empty_subset _
  fixed _ _ := rfl
  regular _ _ := ⟨Diffeomorph.refl _ _ _,EventuallyEq.rfl⟩

def toggle (b : Bool) : Cut X := if b then A else A.idle

theorem toggle_room (b : Bool) : (A.toggle b).room = A.room := by cases b <;> rfl

theorem toggle_body (b : Bool) : (A.toggle b).body = if b then A.body else ∅ := by cases b <;> rfl


end Cut
end
end Submission.Obl.Surgery__localizedTetrahedronTori.ResidualCharts
