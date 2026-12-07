import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.Smooth
import Submission.Lib.CuspidalTorsion
import Submission.Lib.SmoothCurveExtension.CurveExtension
namespace Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.CuspidalTorsion
universe u
variable {K : Type u} [Field K] [CharZero K] {A B : AbelianScheme (Spec (.of K))}
noncomputable section
/-- A prime-order point under a quotient with connected fibers gives a point of
the same order either on the quotient or on the abelian kernel. -/
theorem torsion_on_quotient_or_kernel (q : A.group ⟶ B.group)
    [GeometricallyConnected q.hom.hom.left] (hq : q.hom.hom ≠ 1) {ℓ : ℕ}
    (hp : ℓ.Prime) (hP : HasPointOfOrder A ℓ) :
    HasPointOfOrder B ℓ ∨
      ∃ (H : AbelianScheme (Spec (.of K))) (i : H.group ⟶ A.group),
        IsClosedImmersion i.hom.hom.left ∧ ¬ Surjective i.hom.hom.left ∧ HasPointOfOrder H ℓ := by
  let : Fact ℓ.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := hP
  have ⟨hpow, hne⟩ := orderOf_eq_prime_iff.mp hP
  by_cases h : P ≫ q.hom.hom = 1
  swap
  · exact Or.inl ⟨_, orderOf_eq_prime (by rw [← pow_comp, hpow, one_comp]) h⟩
  right
  let := B.commutative
  let H := equalizer q (1 : A.group ⟶ B.group)
  let i := equalizer.ι q (1 : A.group ⟶ B.group)
  let j := i.hom.hom
  let f := q.hom.hom
  have hj : Mono j := (Grp.forget _).map_mono i
  have hjf : j ≫ f = 1 := by
    simpa [j,i,f] using congrArg (fun g : H ⟶ B.group ↦ g.hom.hom) (equalizer.condition q 1)
  let E := isLimitOfHasEqualizerOfPreservesLimit (Grp.forget _) q 1
  have sq : IsPullback j (toUnit H.X) f η[B.group.X] := by
    apply IsPullback.mk'
    · exact hjf
    · intro T u v huv _
      exact (cancel_mono j).mp huv
    · intro T a b e
      have ha : a ≫ (Grp.forget _).map q = a ≫ (Grp.forget _).map (1 : A.group ⟶ B.group) := by
        rw [Subsingleton.elim b (toUnit T)] at e
        change a ≫ f = a ≫ (1 : A.group.X ⟶ B.group.X)
        rw [comp_one]
        exact e
      let c := Fork.ofι a ha
      exact ⟨E.lift c, E.fac c WalkingParallelPair.zero, Subsingleton.elim _ _⟩
  let sq' := sq.map (Over.forget _)
  have hs : Smooth H.X.hom := MorphismProperty.of_isPullback (P := @Smooth) sq' (smooth_surjection q)
  have hc : GeometricallyConnected H.X.hom :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq' ‹GeometricallyConnected q.hom.hom.left›
  have := B.proper
  have hci : IsClosedImmersion j.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq'.flip
      (inferInstanceAs (IsClosedImmersion η[B.group.X].left))
  have := A.proper
  have hpr : IsProper H.X.hom := by rw [← j.w]; infer_instance
  let := A.commutative
  have hcomm : IsCommMonObj H.X := by
    constructor
    apply (cancel_mono j).mp
    simp [IsMonHom.mul_hom, ← BraidedCategory.braiding_naturality_assoc]
  let D : AbelianScheme (Spec (.of K)) := ⟨H, hs, hpr, hc, hcomm⟩
  refine ⟨D, i, hci, ?_, ?_⟩
  · intro hsur
    have : Surjective j.left := hsur
    have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A
    have := GeometricallyIntegral.isIntegral_of_subsingleton A.group.X.hom
    exact hq (Submission.Lib.SmoothCurveExtension.restrict_injective j (hjf.trans (comp_one j).symm))
  · let z := sq.lift P (toUnit _) h
    have hz : z ≫ j = P := sq.lift_fst ..
    refine ⟨z, orderOf_eq_prime ?_ ?_⟩
    · apply (cancel_mono j).mp
      rw [pow_comp, hz, hpow, one_comp]
    · intro e
      exact hne (by rw [← hz, e, one_comp])
end
end Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
