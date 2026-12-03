-- Adapted from this LOT tree, o242/x1074 at 9b45f530, Submission/Obl/hs304_translated_pole_localization_data/NeutralImageRange.lean.
import Submission.Obl.hs304_reduced_stage_chain.NativeWittEquivalence
import Submission.Lib.HS304WittTransport.WittEquivalence

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304SignatureAlgebra

noncomputable section

section NativeRange

variable {J K J' K' : Type*}
  [Category* J] [Category* K] [Category* J'] [Category* K']
  [Preadditive J] [Preadditive K] [Preadditive J'] [Preadditive K']
  [HasShift J ℤ] [HasShift K ℤ] [HasShift J' ℤ] [HasShift K' ℤ]
  [HasZeroObject J] [HasZeroObject K] [HasZeroObject J'] [HasZeroObject K']
  [∀ n : ℤ, (shiftFunctor J n).Additive] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [∀ n : ℤ, (shiftFunctor J' n).Additive] [∀ n : ℤ, (shiftFunctor K' n).Additive]
  [Pretriangulated J] [Pretriangulated K] [Pretriangulated J'] [Pretriangulated K']
  [HasBinaryBiproducts J] [HasBinaryBiproducts K]
  [HasBinaryBiproducts J'] [HasBinaryBiproducts K']
  {DJ : Duality J} {DK : Duality K} {DJ' : Duality J'} {DK' : Duality K'}

/-- Classes with a representative whose image has an actual lagrangian.
This is the intrinsic range appearing in the proposed localization input;
stable neutrality in the larger category is not substituted for it. -/
def neutralImageClasses (i : ExactDualityFunctor DJ DK) : Set (WittGroup DJ) :=
  {x | ∃ A : DJ.Form, wittClass DJ A = x ∧ (i.mapForm A).IsNeutral}

/-- An equivalence square preserves the intrinsic actual-neutral image
range in both directions. The inverse direction lifts a displayed form and
reflects its lagrangian, rather than using only the induced group inverse. -/
theorem neutralImageClasses_iff_of_equivalences
    (i : ExactDualityFunctor DJ DK) (i' : ExactDualityFunctor DJ' DK')
    (F : ExactDualityFunctor DJ DJ') (G : ExactDualityFunctor DK DK')
    [F.functor.IsEquivalence] [G.functor.IsEquivalence]
    (square : ∀ A : DJ.Form,
      (i'.mapForm (F.mapForm A)).Isometry (G.mapForm (i.mapForm A)))
    (x : WittGroup DJ) :
    nativeMapWittGroup F x ∈ neutralImageClasses i' ↔ x ∈ neutralImageClasses i := by
  constructor
  · rintro ⟨A, hA, ⟨L⟩⟩
    let B := Submission.Lib.HS304WittTransport.inverseNativeForm F A
    let e := Submission.Lib.HS304WittTransport.inverseNativeFormIsometry F A
    have hB : wittClass DJ B = x := by
      apply (nativeMapWittGroup_bijective_of_equivalence F).injective
      rw [nativeMapWittGroup_class]
      exact (nativeWittClass_isometry DJ' e).trans hA
    refine ⟨B, hB, Submission.Lib.HS304WittTransport.inverseImage_neutral G (i.mapForm B) ?_⟩
    let e' := nativeMapIsometry i'.toDualityFunctor e
    exact ⟨lagrangianOfIsometry
      (isometryTrans (isometrySymm e') (square B)) L⟩
  · rintro ⟨A, hA, ⟨L⟩⟩
    refine ⟨F.mapForm A, ?_, ?_⟩
    · rw [← nativeMapWittGroup_class, hA]
    · exact ⟨lagrangianOfIsometry (isometrySymm (square A))
        (nativeMapLagrangian G (i.mapForm A) L)⟩

/-- A boundary characterized by actual-neutral image forms has the same
range after every actual equivalence square. -/
theorem boundaryRange_invariant_of_equivalences
    (i : ExactDualityFunctor DJ DK) (i' : ExactDualityFunctor DJ' DK')
    (F : ExactDualityFunctor DJ DJ') (G : ExactDualityFunctor DK DK')
    [F.functor.IsEquivalence] [G.functor.IsEquivalence]
    (square : ∀ A : DJ.Form,
      (i'.mapForm (F.mapForm A)).Isometry (G.mapForm (i.mapForm A)))
    {Q Q' : Type*} [AddCommGroup Q] [AddCommGroup Q']
    (δ : Q →+ WittGroup DJ) (δ' : Q' →+ WittGroup DJ')
    (hδ : ∀ x, x ∈ δ.range ↔ x ∈ neutralImageClasses i)
    (hδ' : ∀ x, x ∈ δ'.range ↔ x ∈ neutralImageClasses i')
    (x : WittGroup DJ) :
    nativeMapWittGroup F x ∈ δ'.range ↔ x ∈ δ.range := by
  rw [hδ', hδ]
  exact neutralImageClasses_iff_of_equivalences i i' F G square x

end NativeRange

section PointwiseKernel

variable {Q J K P : Type*} [AddCommGroup Q] [AddCommGroup J]
  [AddCommGroup K] [AddCommGroup P]

/-- Per-form twists suffice for kernel exactness when the boundary range
is intrinsically invariant. Uniformity of the chosen twist is unnecessary. -/
theorem exact_of_pointwise_twisted_boundary
    (δ : Q →+ J) (i : J →+ K) (s : P →+ J)
    (complex : ∀ q, i (δ q) = 0)
    (point_injective : Function.Injective (i.comp s))
    (twist : ∀ x : J, i x = 0 → ∃ φ : J ≃+ J,
      (∀ y, φ y ∈ δ.range ↔ y ∈ δ.range) ∧ i (φ x) = 0 ∧
        ∃ b : P, φ x - s b ∈ δ.range) :
    Function.Exact δ i := by
  intro x
  constructor
  · intro hx
    obtain ⟨φ, hrange, hzero, b, hdiff⟩ := twist x hx
    have hkill : ∀ y ∈ δ.range, i y = 0 := by
      rintro _ ⟨q, rfl⟩
      exact complex q
    have hbzero : i (s b) = 0 := by
      have h := hkill _ hdiff
      rw [map_sub, hzero, zero_sub, neg_eq_zero] at h
      exact h
    have hb : b = 0 := point_injective (hbzero.trans (i.comp s).map_zero.symm)
    have hφ : φ x ∈ δ.range := by
      simpa only [hb, map_zero, sub_zero] using hdiff
    exact (hrange x).mp hφ
  · rintro ⟨q, rfl⟩
    exact complex q

end PointwiseKernel

section NativePointwiseKernel

variable {J K : Type*} [Category* J] [Category* K]
  [Preadditive J] [Preadditive K] [HasShift J ℤ] [HasShift K ℤ]
  [HasZeroObject J] [HasZeroObject K]
  [∀ n : ℤ, (shiftFunctor J n).Additive] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated J] [Pretriangulated K]
  [HasBinaryBiproducts J] [HasBinaryBiproducts K]
  {DJ : Duality J} {DK : Duality K}
  {Q P : Type*} [AddCommGroup Q] [AddCommGroup P]

/-- Kernel exactness from the actual-neutral boundary range and a
possibly different actual exact equivalence for each kernel class.
The point summand is tested by its original map into the larger group. -/
theorem exact_of_native_pointwise_twists
    (i : ExactDualityFunctor DJ DK) (δ : Q →+ WittGroup DJ)
    (s : P →+ WittGroup DJ)
    (range : ∀ x, x ∈ δ.range ↔ x ∈ neutralImageClasses i)
    (point_injective : Function.Injective ((nativeMapWittGroup i).comp s))
    (twist : ∀ x : WittGroup DJ, nativeMapWittGroup i x = 0 →
      ∃ (F : ExactDualityFunctor DJ DJ) (G : ExactDualityFunctor DK DK),
        F.functor.IsEquivalence ∧ G.functor.IsEquivalence ∧
        Nonempty (∀ A : DJ.Form,
          (i.mapForm (F.mapForm A)).Isometry (G.mapForm (i.mapForm A))) ∧
        ∃ b : P, nativeMapWittGroup F x - s b ∈ neutralImageClasses i) :
    Function.Exact δ (nativeMapWittGroup i) := by
  refine exact_of_pointwise_twisted_boundary δ (nativeMapWittGroup i) s ?_ point_injective ?_
  · intro q
    obtain ⟨A, hA, hN⟩ := (range (δ q)).mp ⟨q, rfl⟩
    rw [← hA, nativeMapWittGroup_class]
    exact nativeWittClass_neutral DK hN
  · intro x hx
    obtain ⟨F, G, hF, hG, ⟨square⟩, b, hdiff⟩ := twist x hx
    letI := hF
    letI := hG
    have comm : (nativeMapWittGroup i).comp (nativeMapWittGroup F) =
        (nativeMapWittGroup G).comp (nativeMapWittGroup i) := by
      apply nativeWitt_hom_ext
      intro A
      simp only [AddMonoidHom.comp_apply, nativeMapWittGroup_class]
      exact nativeWittClass_isometry DK (square A)
    refine ⟨nativeWittEquivalence F, ?_, ?_, b, (range _).mpr hdiff⟩
    · intro y
      exact boundaryRange_invariant_of_equivalences i i F G square δ δ range range y
    · change nativeMapWittGroup i (nativeMapWittGroup F x) = 0
      have h := DFunLike.congr_fun comm x
      simpa only [AddMonoidHom.comp_apply, hx, map_zero] using h

end NativePointwiseKernel

end
end Submission.Obl.hs304_reduced_stage_chain
