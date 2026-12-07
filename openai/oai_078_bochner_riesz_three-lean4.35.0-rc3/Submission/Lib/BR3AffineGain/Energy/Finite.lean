import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

-- Adapted from same-workspace o005, x0114 39f5d59, Submission/Obl/br3_ren_wang/CollisionRounding.lean.

/-!
Finite collision counts under changes of partition. These elementary lemmas
keep the multiplicities of rounded real coordinates explicit.
-/

namespace Submission.Lib.BR3AffineGain.Energy

open Finset

/-- A nonnegative integer matrix with at most `L` nonzero entries in each row
has row collision mass at most `L` times its column collision mass. -/
theorem row_collision_le_column_collision {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset X) (T : Finset Y) (w : X → Y → ℕ) (L : ℕ)
    (hdegree : ∀ x ∈ S, (T.filter (fun y => w x y ≠ 0)).card ≤ L) :
    (∑ x ∈ S, (∑ y ∈ T, w x y) ^ 2) ≤
      L * ∑ y ∈ T, (∑ x ∈ S, w x y) ^ 2 := by
  have hrow (x : X) (hx : x ∈ S) :
      (∑ y ∈ T, w x y) ^ 2 ≤ L * ∑ y ∈ T, w x y ^ 2 := by
    let U := T.filter (fun y => w x y ≠ 0)
    have hs : (∑ y ∈ U, w x y) = ∑ y ∈ T, w x y :=
      sum_filter_ne_zero _
    calc
      _ = (∑ y ∈ U, w x y) ^ 2 := by rw [hs]
      _ ≤ U.card * ∑ y ∈ U, w x y ^ 2 := by
        simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) U (fun _ => 1) (w x)
      _ ≤ L * ∑ y ∈ T, w x y ^ 2 :=
        Nat.mul_le_mul (hdegree x hx) (sum_le_sum_of_subset (filter_subset _ _))
  calc
    _ ≤ ∑ x ∈ S, L * ∑ y ∈ T, w x y ^ 2 := sum_le_sum hrow
    _ = L * ∑ y ∈ T, ∑ x ∈ S, w x y ^ 2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ _ := Nat.mul_le_mul_left L (sum_le_sum (fun y _ =>
      sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.zero_le _)))

/-- The collision count of a label on a finite set. -/
noncomputable def collisions {X Y : Type*} [DecidableEq Y]
    (S : Finset X) (f : X → Y) : ℕ := by
  classical
  exact ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card

theorem collisions_eq_sum_sq {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset X) (f : X → Y) :
    collisions S f = ∑ y ∈ S.image f, (S.filter (fun x => f x = y)).card ^ 2 := by
  classical
  unfold collisions
  rw [card_eq_sum_card_fiberwise
    (s := (S ×ˢ S).filter (fun p => f p.1 = f p.2))
    (f := fun p : X × X => f p.1) (t := S.image f)
    (fun p hp => mem_image_of_mem f (mem_product.mp (mem_filter.mp hp).1).1)]
  apply sum_congr rfl
  intro y hy
  have heq : (((S ×ˢ S).filter (fun p => f p.1 = f p.2)).filter
      (fun p => f p.1 = y)) =
      (S.filter (fun x => f x = y)) ×ˢ (S.filter (fun x => f x = y)) := by
    ext p
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, h⟩, h₃⟩
      exact ⟨⟨h₁, h₃⟩, ⟨h₂, h.symm.trans h₃⟩⟩
    · rintro ⟨⟨h₁, h₃⟩, ⟨h₂, h₄⟩⟩
      exact ⟨⟨⟨h₁, h₂⟩, h₃.trans h₄.symm⟩, h₃⟩
  rw [heq, card_product, sq]

/-- If each `f`-fiber meets at most `L` labels of `g`, passing from `f` to `g`
can reduce collision count by at most `L`. -/
theorem collisions_le_of_fiber_image {X Y Z : Type*}
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (S : Finset X) (f : X → Y) (g : X → Z) (L : ℕ)
    (hL : ∀ y ∈ S.image f, ((S.filter (fun x => f x = y)).image g).card ≤ L) :
    collisions S f ≤ L * collisions S g := by
  classical
  let F := S.image f
  let G := S.image g
  let w (y : Y) (z : Z) := ((S.filter (fun x => f x = y)).filter
    (fun x => g x = z)).card
  have hrow (y : Y) : (∑ z ∈ G, w y z) = (S.filter (fun x => f x = y)).card := by
    exact (card_eq_sum_card_fiberwise (f := g) (t := G)
      (fun x hx => mem_image_of_mem g (mem_filter.mp hx).1)).symm
  have hcol (z : Z) : (∑ y ∈ F, w y z) = (S.filter (fun x => g x = z)).card := by
    have heq (y : Y) : w y z = ((S.filter (fun x => g x = z)).filter
        (fun x => f x = y)).card := by
      unfold w
      congr 1
      ext x
      simp only [mem_filter, and_left_comm, and_comm]
    simp_rw [heq]
    exact (card_eq_sum_card_fiberwise (f := f) (t := F)
      (fun x hx => mem_image_of_mem f (mem_filter.mp hx).1)).symm
  have hdegree (y : Y) (hy : y ∈ F) : (G.filter (fun z => w y z ≠ 0)).card ≤ L := by
    refine (card_le_card ?_).trans (hL y hy)
    intro z hz
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero (mem_filter.mp hz).2)
    exact mem_image.mpr ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  have h := row_collision_le_column_collision F G w L hdegree
  simp_rw [hrow, hcol] at h
  simpa only [collisions_eq_sum_sq, F, G] using h

/-- A map with fibers of size at most `K` contributes at most `K²` to the
collision count of any label on its image. -/
theorem collisions_comp_le {X Y Z : Type*}
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (S : Finset X) (f : X → Y) (g : Y → Z) (K : ℕ)
    (hK : ∀ y ∈ S.image f, (S.filter (fun x => f x = y)).card ≤ K) :
    collisions S (g ∘ f) ≤ K ^ 2 * collisions (S.image f) g := by
  classical
  have hbound (z : Z) : (S.filter (fun x => g (f x) = z)).card ≤
      K * ((S.image f).filter (fun y => g y = z)).card := by
    rw [card_eq_sum_card_fiberwise (f := f)
      (t := (S.image f).filter (fun y => g y = z))
      (fun x hx => mem_filter.mpr
        ⟨mem_image_of_mem f (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)]
    calc
      _ ≤ ∑ _y ∈ (S.image f).filter (fun y => g y = z), K := by
        apply sum_le_sum
        intro y hy
        have hsub : ((S.filter (fun x => g (f x) = z)).filter
            (fun x => f x = y)) ⊆ S.filter (fun x => f x = y) := by
          intro x hx
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,
            (mem_filter.mp hx).2⟩
        exact (card_le_card hsub).trans (hK y (mem_filter.mp hy).1)
      _ = _ := by simp [Nat.mul_comm]
  rw [collisions_eq_sum_sq, collisions_eq_sum_sq]
  have himage : S.image (g ∘ f) = (S.image f).image g := image_image.symm
  rw [himage, mul_sum]
  apply sum_le_sum
  intro z hz
  have hb := Nat.mul_le_mul (hbound z) (hbound z)
  simpa only [Function.comp_apply, sq, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hb

end Submission.Lib.BR3AffineGain.Energy
