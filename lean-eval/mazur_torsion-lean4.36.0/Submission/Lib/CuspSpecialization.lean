-- Adapted from: here:o007
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Submission.Lib.CuspSpecialization.Torsion
namespace Submission.Lib.CuspSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
universe u
/-- Two points over a local ring which specialize to the same residue-field point and
have the same image under an unramified morphism coincide. The diagonal is open, so
its preimage contains the whole local spectrum as soon as it contains the closed point. -/
theorem hom_eq_of_unramified_at_specialization {X J : Scheme.{u}} (f : X ⟶ J)
    [FormallyUnramified f] [LocallyOfFiniteType f] {R : Type u} [CommRing R] [IsLocalRing R]
    (x c : Spec (.of R) ⟶ X)
    (hred : Spec.map (CommRingCat.ofHom (residue R)) ≫ x =
      Spec.map (CommRingCat.ofHom (residue R)) ≫ c)
    (him : x ≫ f = c ≫ f) : x = c := by
  let h := pullback.lift x c him
  let r := Spec.map (CommRingCat.ofHom (residue R))
  have ht : r ≫ h = (r ≫ x) ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · simp [h]
    · simpa [h] using hred.symm
  have hm : h (closedPoint R) ∈ (pullback.diagonal f).opensRange := by
    let o := closedPoint (ResidueField R)
    refine ⟨(r ≫ x) o, ?_⟩
    have he := congrArg (fun g : Spec (.of (ResidueField R)) ⟶ _ => g o) ht
    change h (r o) = (pullback.diagonal f) ((r ≫ x) o) at he
    have hr : r o = closedPoint R := PrimeSpectrum.comap_residue R o
    exact (hr ▸ he).symm
  have hRange : Set.range h ⊆ Set.range (pullback.diagonal f) := by
    rintro _ ⟨s, rfl⟩
    exact ((specializes_closedPoint s).map h.continuous).mem_open
      (pullback.diagonal f).opensRange.isOpen hm
  let l := IsOpenImmersion.lift (pullback.diagonal f) h hRange
  have hl : l ≫ pullback.diagonal f = h := IsOpenImmersion.lift_fac _ _ _
  have hx := congrArg (· ≫ pullback.fst f f) hl
  have hc := congrArg (· ≫ pullback.snd f f) hl
  simp [h] at hx hc
  exact hx.symm.trans hc
/-- It is enough to have an unramified map on one open neighborhood of the cusp c. -/
theorem hom_eq_of_unramified_near_cusp {X J : Scheme.{u}} (f : X ⟶ J) (U : X.Opens)
    [FormallyUnramified (U.ι ≫ f)] [LocallyOfFiniteType (U.ι ≫ f)]
    {R : Type u} [CommRing R] [IsLocalRing R] (x c : Spec (.of R) ⟶ X)
    (hc : c (closedPoint R) ∈ U)
    (hred : Spec.map (CommRingCat.ofHom (residue R)) ≫ x =
      Spec.map (CommRingCat.ofHom (residue R)) ≫ c)
    (him : x ≫ f = c ≫ f) : x = c := by
  let r := Spec.map (CommRingCat.ofHom (residue R))
  have same : x (closedPoint R) = c (closedPoint R) := by
    let s := closedPoint (ResidueField R)
    change r ≫ x = r ≫ c at hred
    have he := congrArg (fun g : Spec (.of (ResidueField R)) ⟶ X => g s) hred
    change x (r s) = c (r s) at he
    simpa only [show r s = closedPoint R from PrimeSpectrum.comap_residue R s] using he
  have liftRange (t : Spec (.of R) ⟶ X) (ht : t (closedPoint R) ∈ U) :
      Set.range t ⊆ Set.range U.ι := by
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨_, ((specializes_closedPoint s).map t.continuous).mem_open U.isOpen ht⟩, rfl⟩
  let x' := IsOpenImmersion.lift U.ι x (liftRange x (same ▸ hc))
  let c' := IsOpenImmersion.lift U.ι c (liftRange c hc)
  have h₁ : x' ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  have h₂ : c' ≫ U.ι = c := IsOpenImmersion.lift_fac _ _ _
  have he : x' = c' := by
    apply hom_eq_of_unramified_at_specialization (U.ι ≫ f)
    · rw [← cancel_mono U.ι, Category.assoc, Category.assoc, h₁, h₂]
      exact hred
    · rwa [← Category.assoc, ← Category.assoc, h₁, h₂]
  exact h₁.symm.trans ((congrArg (· ≫ U.ι) he).trans h₂)
end Submission.Lib.CuspSpecialization
