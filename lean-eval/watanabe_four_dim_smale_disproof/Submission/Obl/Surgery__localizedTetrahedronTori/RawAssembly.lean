import Mathlib

/-! Raw coordinates for all four surgeries. Each active vertex contributes
only the displacement of input points lying in its own unfilled room.
Different vertices may use different ambient trajectories on a mixed pair.
Their singly-drilled images are disjoint. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.RawAssembly
open Set Function
noncomputable section

variable {I X : Type*} [Fintype I] [AddCommGroup X]
variable {T : I → Type*}

structure Action (T X : Type*) where
  room : Set X
  point : T → X → X → X
  outside : ∀ t x, x ∉ room → ∀ y, point t x y = x
  distinct : ∀ t {x y}, x ≠ y → point t x y ≠ point t y x

structure System (T : I → Type*) (X : Type*) where
  vertex : (i : I) → Action (T i) X
  disjoint : Pairwise (fun i j ↦ Disjoint (vertex i).room (vertex j).room)
  apart : ∀ i j, i ≠ j → ∀ s t x y, x ∈ (vertex i).room → y ∈ (vertex j).room →
    (vertex i).point s x y ≠ (vertex j).point t y x
  partner : ∀ i j, i ≠ j → ∀ t x y z, y ∈ (vertex j).room → z ∈ (vertex j).room →
    (vertex i).point t x y = (vertex i).point t x z

namespace System
variable (V : System T X)
abbrev room (i : I) := (V.vertex i).room

def point (q : ∀ i, T i) (x y : X) := x + ∑ i, ((V.vertex i).point (q i) x y - x)
def pair (q : ∀ i, T i) (p : X × X) := (V.point q p.1 p.2,V.point q p.2 p.1)

theorem one_room (q : ∀ i, T i) (i : I) {x : X} (hx : x ∈ V.room i) (y : X) :
    V.point q x y = (V.vertex i).point (q i) x y := by
  rw [point,Finset.sum_eq_single i]
  · abel
  · intro j _ h
    rw [(V.vertex j).outside _ _ (disjoint_left.mp (V.disjoint h.symm) hx),sub_self]
  · simp

theorem only_room (q : ∀ i, T i) (i : I) {x : X} (hx : ∀ j ≠ i, x ∉ V.room j) (y : X) :
    V.point q x y = (V.vertex i).point (q i) x y := by
  rw [point,Finset.sum_eq_single i]
  · abel
  · intro j _ h
    rw [(V.vertex j).outside _ _ (hx j h),sub_self]
  · simp

theorem no_room (q : ∀ i, T i) {x : X} (hx : ∀ i, x ∉ V.room i) (y : X) : V.point q x y = x := by
  simp [point,fun i ↦ (V.vertex i).outside (q i) x (hx i) y]

theorem distinct (q : ∀ i, T i) {p : X × X} (hp : p.1 ≠ p.2) :
    (V.pair q p).1 ≠ (V.pair q p).2 := by
  change V.point q p.1 p.2 ≠ V.point q p.2 p.1
  by_cases hx : ∃ i, p.1 ∈ V.room i
  · obtain ⟨i,hi⟩ := hx
    rw [V.one_room q i hi]
    by_cases hy : ∃ j, p.2 ∈ V.room j
    · obtain ⟨j,hj⟩ := hy
      rw [V.one_room q j hj]
      by_cases h : i = j
      · subst j; exact (V.vertex i).distinct _ hp
      · exact V.apart i j h _ _ _ _ hi hj
    · rw [V.only_room q i (fun j _ hj ↦ hy ⟨j,hj⟩)]
      exact (V.vertex i).distinct _ hp
  · by_cases hy : ∃ j, p.2 ∈ V.room j
    · obtain ⟨j,hj⟩ := hy
      rw [V.one_room q j hj,V.only_room q j (fun i _ hi ↦ hx ⟨i,hi⟩)]
      exact (V.vertex j).distinct _ hp
    · rwa [V.no_room q (not_exists.mp hx),V.no_room q (not_exists.mp hy)]

theorem swap (q : ∀ i, T i) (p : X × X) : V.pair q p.swap = (V.pair q p).swap := rfl

variable [DecidableEq I]

theorem point_avoids {i : I} (q : ∀ i, T i) (t : T i) {x : X} (hx : x ∉ V.room i) (y : X) :
    V.point (Function.update q i t) x y = V.point q x y := by
  apply congrArg (x + ·)
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j; rw [(V.vertex i).outside _ x hx,(V.vertex i).outside _ x hx]
  · rw [Function.update_of_ne h]

theorem avoids {i : I} (q : ∀ i, T i) (t : T i) {p : X × X} (hx : p.1 ∉ V.room i)
    (hy : p.2 ∉ V.room i) : V.pair (Function.update q i t) p = V.pair q p :=
  Prod.ext (V.point_avoids q t hx _) (V.point_avoids q t hy _)

/-- On an ordered pair of different rooms, the two positions depend on
just their own clock and spatial variable. -/
theorem edge (q : ∀ i, T i) {i j : I} (h : i ≠ j) {x y x₀ y₀ : X}
    (hx : x ∈ V.room i) (hy : y ∈ V.room j) (hx₀ : x₀ ∈ V.room i) (hy₀ : y₀ ∈ V.room j) :
    V.pair q (x,y) = ((V.vertex i).point (q i) x y₀,(V.vertex j).point (q j) y x₀) :=
  Prod.ext ((V.one_room q i hx y).trans (V.partner i j h _ _ y y₀ hy hy₀))
    ((V.one_room q j hy x).trans (V.partner j i h.symm _ _ x x₀ hx hx₀))

/-- The time endpoints of one vertex clock give its true deck law on the
entire pair space, including pairs sitting in other rooms. -/
theorem seam (q : ∀ i, T i) (i : I) (lo hi : T i) (g : X → X) (hin : Injective g)
    (h₀ : ∀ x y, (V.vertex i).point lo x y = x)
    (h₁ : ∀ x y, (V.vertex i).point hi x y = g x) (p : X × X) :
    V.pair (Function.update q i hi) p = V.pair (Function.update q i lo) (Prod.map g g p) := by
  have fixed (x : X) (hx : x ∉ V.room i) : g x = x :=
    (h₁ x x).symm.trans ((V.vertex i).outside _ x hx x)
  have in_room {x : X} (hx : x ∈ V.room i) : g x ∈ V.room i := by
    by_contra h
    exact h ((hin (fixed (g x) h)).symm ▸ hx)
  have he (x y : X) : V.point (Function.update q i hi) x y =
      V.point (Function.update q i lo) (g x) (g y) := by
    by_cases hx : x ∈ V.room i
    · rw [V.one_room _ i hx,V.one_room _ i (in_room hx),Function.update_self,Function.update_self,h₀,h₁]
    · rw [fixed x hx,V.point_avoids q hi hx,V.point_avoids q lo hx]
      by_cases hy : y ∈ V.room i
      · apply congrArg (x + ·)
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i
        · subst j; rw [(V.vertex i).outside _ x hx,(V.vertex i).outside _ x hx]
        · rw [V.partner j i h (q j) x y (g y) hy (in_room hy)]
      · rw [fixed y hy]
  exact Prod.ext (he ..) (he ..)

end System
end
end Submission.Obl.Surgery__localizedTetrahedronTori.RawAssembly
