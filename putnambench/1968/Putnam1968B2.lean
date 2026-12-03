import Mathlib

open Finset Polynomial

/--
Let $G$ be a finite group (with a multiplicative operation), and $A$ be a subset of $G$ that contains more than half of $G$'s elements. Prove that every element of $G$ can be expressed as the product of two elements of $A$.
-/
theorem putnam_1968_b2
{G : Type*}
[Group G]
(hG : Finite G)
(A : Set G)
(hA : A.ncard > (Nat.card G : ℚ)/2)
: ∀ g : G, ∃ x ∈ A, ∃ y ∈ A, g = x * y := by
  classical
  letI := hG
  intro g
  let B : Set G := (fun y : G => g * y⁻¹) '' A
  have hBcard : B.ncard = A.ncard := by
    dsimp [B]
    refine Set.ncard_image_of_injective A ?_
    intro a b h
    have h' : a⁻¹ = b⁻¹ := mul_left_cancel h
    simpa using congrArg Inv.inv h'
  have hcard : Nat.card G < A.ncard + B.ncard := by
    rw [hBcard]
    have hq : (Nat.card G : ℚ) < (A.ncard + A.ncard : ℕ) := by
      norm_num at hA ⊢
      linarith
    exact_mod_cast hq
  obtain ⟨z, hzA, hzB⟩ :=
    Set.nonempty_inter_of_lt_ncard_add_ncard (s := A) (t := B) hcard
  rcases hzB with ⟨y, hyA, rfl⟩
  refine ⟨g * y⁻¹, hzA, y, hyA, ?_⟩
  simp [mul_assoc]
