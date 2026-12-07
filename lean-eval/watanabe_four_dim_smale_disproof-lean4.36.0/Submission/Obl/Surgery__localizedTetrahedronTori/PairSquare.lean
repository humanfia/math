import Submission.Obl.Surgery__localizedTetrahedronTori.PairChoice

/-! The two moving pages act directly on distinct pairs. On the mixed
product each page sees a constant opposite leaf color and hence depends
only on its own point and its own time. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PairSquare
open PairChoice Set Function
open scoped ContDiff

noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Page (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  room : Set X
  F : Choice X
  endpoint : X → X
  start : ∀ m b x, F.path (m,b,0) x = x
  finish : ∀ m b x, F.path (m,b,1) x = endpoint x
  outside : ∀ x ∉ room, F.fixedExterior x

namespace Page
variable (A B : Page X)

def point (t : ℝ) (x y : X) := (A.F.pair (t,x,y)).1

theorem point_start (x y : X) : A.point 0 x y = x := A.start .. 
theorem point_finish (x y : X) : A.point 1 x y = A.endpoint x := A.finish ..
theorem point_fixed {x : X} (hx : x ∉ A.room) (y : X) (t : ℝ) : A.point t x y = x :=
  A.F.fixed_left (A.outside x hx) y t

theorem point_snd (t : ℝ) (x y : X) : (A.F.pair (t,x,y)).2 = A.point t y x :=
  (congrArg Prod.fst (A.F.pair_swap t (x,y))).symm

theorem point_ne (t : ℝ) {x y : X} (h : x ≠ y) : A.point t x y ≠ A.point t y x :=
  (A.point_snd t x y) ▸ A.F.pair_distinct t (p := (x,y)) h

theorem fixes {x : X} (hx : x ∉ A.room) : A.endpoint x = x :=
  (A.point_finish x x).symm.trans (A.point_fixed hx x 1)

theorem injective : Injective A.endpoint := by
  have h : A.endpoint = A.F.path (0,0,1) := funext fun x ↦ (A.finish ..).symm
  rw [h]; apply A.F.injective

theorem maps_room {x : X} (hx : x ∈ A.room) : A.endpoint x ∈ A.room := by
  by_contra h
  exact h ((A.injective (A.fixes h)).symm ▸ hx)

/-- The paths used on opposite bare rooms preserve disjoint enlarged
pages retaining their common linked leaf. -/
structure Across (L : Set X) : Prop where
  image : ∀ t, ∀ x ∈ A.room, ∀ y ∈ B.room, A.point t x y ∈ L
  partner : ∀ t x, ∀ y ∈ B.room, ∀ z ∈ B.room, A.point t x y = A.point t x z

def endpointAt (s t : ℝ) (x y : X) := A.point s x y + B.point t x y - x
def square (z : (ℝ × ℝ) × X × X) : X × X :=
  (A.endpointAt B z.1.1 z.1.2 z.2.1 z.2.2, A.endpointAt B z.1.1 z.1.2 z.2.2 z.2.1)

theorem smooth_point : ContDiff ℝ ∞ (fun z : ℝ × X × X ↦ A.point z.1 z.2.1 z.2.2) :=
  contDiff_fst.comp A.F.smooth_pair

theorem smooth_square : ContDiff ℝ ∞ (A.square B) := by
  have hA : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × X × X ↦ A.point z.1.1 z.2.1 z.2.2) :=
    A.smooth_point.comp (f := fun z : (ℝ × ℝ) × X × X ↦ (z.1.1,z.2)) ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hB : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × X × X ↦ B.point z.1.2 z.2.1 z.2.2) :=
    B.smooth_point.comp (f := fun z : (ℝ × ℝ) × X × X ↦ (z.1.2,z.2)) ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have h : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × X × X ↦ A.endpointAt B z.1.1 z.1.2 z.2.1 z.2.2) :=
    (hA.add hB).sub (contDiff_fst.comp contDiff_snd)
  have swap : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × X × X ↦ (z.1,z.2.2,z.2.1)) :=
    contDiff_fst.prodMk ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  exact h.prodMk (h.comp (f := fun z : (ℝ × ℝ) × X × X ↦ (z.1,z.2.2,z.2.1)) swap)

theorem swap (q : ℝ × ℝ) (p : X × X) : A.square B (q,p.swap) = (A.square B (q,p)).swap := rfl

private theorem only_first {x : X} (hx : x ∉ B.room) (y : X) (s t : ℝ) :
    A.endpointAt B s t x y = A.point s x y := by
  rw [endpointAt,B.point_fixed hx,add_sub_cancel_right]

private theorem only_second {x : X} (hx : x ∉ A.room) (y : X) (s t : ℝ) :
    A.endpointAt B s t x y = B.point t x y := by
  rw [endpointAt,A.point_fixed hx,add_sub_cancel_left]

theorem distinct {L P : Set X} (dis : Disjoint A.room B.room) (apart : Disjoint L P)
    (ab : A.Across B L) (ba : B.Across A P)
    (q : ℝ × ℝ) {p : X × X} (h : p.1 ≠ p.2) :
    (A.square B (q,p)).1 ≠ (A.square B (q,p)).2 := by
  obtain ⟨x,y⟩ := p
  change A.endpointAt B q.1 q.2 x y ≠ A.endpointAt B q.1 q.2 y x
  have cross {x y : X} (hx : x ∈ A.room) (hy : y ∈ B.room) :
      A.endpointAt B q.1 q.2 x y ≠ A.endpointAt B q.1 q.2 y x := by
    rw [A.only_first B (disjoint_left.mp dis hx),A.only_second B (disjoint_right.mp dis hy)]
    exact fun he ↦ disjoint_left.mp apart (ab.image _ _ hx _ hy) (he ▸ ba.image _ _ hy _ hx)
  by_cases hx : x ∈ A.room
  · by_cases hy : y ∈ B.room
    · exact cross hx hy
    · rw [A.only_first B (disjoint_left.mp dis hx),A.only_first B hy]
      exact A.point_ne _ h
  · by_cases hy : y ∈ A.room
    · by_cases hx' : x ∈ B.room
      · exact (cross hy hx').symm
      · rw [A.only_first B hx',A.only_first B (disjoint_left.mp dis hy)]
        exact A.point_ne _ h
    · rw [A.only_second B hx,A.only_second B hy]
      exact B.point_ne _ h

theorem first_zero (t : ℝ) (p : X × X) : A.square B ((0,t),p) = B.F.pair (t,p) := by
  have h (x y : X) : A.endpointAt B 0 t x y = B.point t x y := by
    rw [endpointAt,A.point_start,add_sub_cancel_left]
  exact Prod.ext (h ..) ((h ..).trans (B.point_snd ..).symm)

theorem second_zero (s : ℝ) (p : X × X) : A.square B ((s,0),p) = A.F.pair (s,p) := by
  have h (x y : X) : A.endpointAt B s 0 x y = A.point s x y := by
    rw [endpointAt,B.point_start,add_sub_cancel_right]
  exact Prod.ext (h ..) ((h ..).trans (A.point_snd ..).symm)

private theorem first_endpoint (dis : Disjoint A.room B.room) {P : Set X} (ba : B.Across A P)
    (t : ℝ) (x y : X) : A.endpointAt B 1 t x y = B.point t (A.endpoint x) (A.endpoint y) := by
  by_cases hx : x ∈ A.room
  · rw [A.only_first B (disjoint_left.mp dis hx),A.point_finish,
      B.point_fixed (disjoint_left.mp dis (A.maps_room hx))]
  · rw [A.only_second B hx,A.fixes hx]
    by_cases hy : y ∈ A.room
    · exact ba.partner t x y hy _ (A.maps_room hy)
    · rw [A.fixes hy]

theorem first_seam (dis : Disjoint A.room B.room) {P : Set X} (ba : B.Across A P)
    (t : ℝ) (p : X × X) :
    A.square B ((1,t),p) = A.square B ((0,t),Prod.map A.endpoint A.endpoint p) := by
  rw [A.first_zero]
  refine Prod.ext (A.first_endpoint B dis ba ..) ?_
  exact (A.first_endpoint B dis ba t p.2 p.1).trans (B.point_snd ..).symm

theorem exchange_axes (s t : ℝ) (p : X × X) :
    A.square B ((s,t),p) = B.square A ((t,s),p) := by simp [square,endpointAt,add_comm]

theorem second_seam (dis : Disjoint A.room B.room) {L : Set X} (ab : A.Across B L)
    (s : ℝ) (p : X × X) :
    A.square B ((s,1),p) = A.square B ((s,0),Prod.map B.endpoint B.endpoint p) := by
  rw [A.exchange_axes B s 1,A.exchange_axes B s 0,B.first_seam A dis.symm ab]

theorem avoiding_first (q : ℝ × ℝ) {p : X × X} (hx : p.1 ∉ A.room) (hy : p.2 ∉ A.room) :
    A.square B (q,p) = B.F.pair (q.2,p) :=
  Prod.ext (A.only_second B hx ..) ((A.only_second B hy ..).trans (B.point_snd ..).symm)

theorem avoiding_second (q : ℝ × ℝ) {p : X × X} (hx : p.1 ∉ B.room) (hy : p.2 ∉ B.room) :
    A.square B (q,p) = A.F.pair (q.1,p) := by
  rw [A.exchange_axes B q.1 q.2 p]
  exact B.avoiding_first A _ hx hy

/-- On the full mixed product these two factors use independent spatial
points and independent times. -/
theorem mixed_product (dis : Disjoint A.room B.room) {L P : Set X}
    (ab : A.Across B L) (ba : B.Across A P) {x₀ y₀ x y : X}
    (hx₀ : x₀ ∈ A.room) (hy₀ : y₀ ∈ B.room) (hx : x ∈ A.room) (hy : y ∈ B.room)
    (s t : ℝ) :
    A.square B ((s,t),x,y) = (A.point s x y₀,B.point t y x₀) :=
  Prod.ext ((A.only_first B (disjoint_left.mp dis hx) ..).trans (ab.partner s x y hy y₀ hy₀))
    ((A.only_second B (disjoint_right.mp dis hy) ..).trans (ba.partner t y x hx x₀ hx₀))

end Page
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PairSquare
