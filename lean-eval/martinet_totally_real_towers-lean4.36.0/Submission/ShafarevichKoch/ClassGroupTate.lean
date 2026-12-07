import Submission.ShafarevichKoch.ClassNumberCoprime
import Submission.ShafarevichKoch.CoprimeTate

/-!
# Coprime Tate vanishing for the terminal ideal class group

The frozen class-number hypothesis and the `3`-group hypothesis make
multiplication by the Galois-group order bijective on the additive ideal class
group.  The explicit low-degree Tate calculations then give the two vanishing
statements required around the class-group term in the idèle descent.
-/

namespace Submission.ShafarevichKoch

noncomputable section

private theorem additive_nsmul_bijective_of_pow_bijective
    {A : Type} [CommGroup A] (n : ℕ)
    (h : Function.Bijective (fun a : A => a ^ n)) :
    Function.Bijective (fun a : Additive A => n • a) := by
  constructor
  · intro x y hxy
    change x.toMul = y.toMul
    apply h.1
    simpa only [toMul_nsmul] using congrArg Additive.toMul hxy
  · intro x
    obtain ⟨y, hy⟩ := h.2 x.toMul
    refine ⟨Additive.ofMul y, ?_⟩
    change y ^ n = x.toMul
    exact hy

variable (F L : Type)
  [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]

/-- Group-order multiplication is bijective on the additive ideal class group
under the terminal hypotheses. -/
theorem classGroup_card_nsmul_bijective
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hclass : ¬ 3 ∣ NumberField.classNumber L) :
    Function.Bijective
      (fun c : classGroupRep F L => Fintype.card (L ≃ₐ[F] L) • c) := by
  change Function.Bijective
    (fun c : Additive (ClassGroup (NumberField.RingOfIntegers L)) =>
      Fintype.card (L ≃ₐ[F] L) • c)
  apply additive_nsmul_bijective_of_pow_bijective
  simpa only [Nat.card_eq_fintype_card] using
    classGroup_pow_card_bijective (L ≃ₐ[F] L) L hP hclass

/-- The terminal ideal class group has vanishing Tate cohomology in degree
`-1`. -/
theorem isZero_classGroup_tate_neg_one
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hclass : ¬ 3 ∣ NumberField.classNumber L) :
    CategoryTheory.Limits.IsZero
      (tateCohomology (classGroupRep F L) (-1)) :=
  isZero_tate_neg_one_of_card_nsmul_bijective
    (classGroupRep F L) (classGroup_card_nsmul_bijective F L hP hclass)

/-- The terminal ideal class group has vanishing Tate cohomology in degree
`-2`. -/
theorem isZero_classGroup_tate_neg_two
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hclass : ¬ 3 ∣ NumberField.classNumber L) :
    CategoryTheory.Limits.IsZero
      (tateCohomology (classGroupRep F L) (-2)) :=
  isZero_tate_neg_two_of_card_nsmul_bijective
    (classGroupRep F L) (classGroup_card_nsmul_bijective F L hP hclass)

end


end Submission.ShafarevichKoch
