import Submission.Obl.hs304_semialgebraic_unit_push.RadialPolynomial

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_unit_push

open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SphereWittInputs

/-- An actual radial parameterization pulls a polynomial sphere graph back
to a polynomial graph on its polyhedral source. -/
theorem polynomialSet_sphereGraph_radial_model {d : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ))
    (hK : PolynomialSet (Fin (d + 1)) K.space)
    (hpos : ∀ x ∈ K.space, 0 < ∑ k : Fin (d + 1), x k ^ 2)
    (e : ↥K.space ≃ₜ (TestSpace.sphere d).top)
    (he : ∀ (y : ↥K.space) (i : Fin (d + 1)),
      (e y).val i = y.val i / Real.sqrt (∑ k : Fin (d + 1), y.val k ^ 2))
    (g : C((TestSpace.sphere d).top, (TestSpace.sphere d).top))
    (hg : PolynomialSet (Fin (d + 1) ⊕ Fin (d + 1))
      {x | ∃ y : (TestSpace.sphere d).top,
        (∀ i, x (Sum.inl i) = y.val i) ∧
        ∀ i, x (Sum.inr i) = (g y).val i}) :
    PolynomialSet (Fin (d + 1) ⊕ Fin (d + 1))
      (sphereGraph K (g.comp (e : C(↥K.space, (TestSpace.sphere d).top)))) := by
  have hp := polynomialSet_coordinate_preimage
    (Sum.inl : Fin (d + 1) → Fin (d + 1) ⊕ Fin (d + 1)) hK
  have hq := polynomialSet_radial_preimage (d + 1) (d + 1) hg
  convert hp.inter hq using 1
  ext x
  change (∃ y : ↥K.space,
      (∀ i, x (Sum.inl i) = y.val i) ∧
      ∀ i, x (Sum.inr i) = (g (e y)).val i) ↔
    (fun i => x (Sum.inl i)) ∈ K.space ∧
      (0 < ∑ k : Fin (d + 1), x (Sum.inl k) ^ 2) ∧
      ∃ y : (TestSpace.sphere d).top,
        (∀ i, radialCoordinates (d + 1) (d + 1) x (Sum.inl i) = y.val i) ∧
        ∀ i, radialCoordinates (d + 1) (d + 1) x (Sum.inr i) = (g y).val i
  constructor
  · rintro ⟨y, hsrc, htgt⟩
    have hxy : (fun i => x (Sum.inl i)) = y.val := funext hsrc
    refine ⟨hxy ▸ y.property, ?_, e y, ?_, ?_⟩
    · simpa only [hsrc] using hpos y.val y.property
    · intro i
      simp only [radialCoordinates, Sum.elim_inl]
      rw [he, ← hxy]
    · exact htgt
  · rintro ⟨hsrc, hposx, y, heq, hval⟩
    let z : ↥K.space := ⟨fun i => x (Sum.inl i), hsrc⟩
    have hez : e z = y := by
      apply Subtype.ext
      ext i
      exact (he z i).trans (heq i)
    refine ⟨z, fun _ => rfl, ?_⟩
    intro i
    rw [hez]
    exact hval i

end Submission.Obl.hs304_semialgebraic_unit_push
