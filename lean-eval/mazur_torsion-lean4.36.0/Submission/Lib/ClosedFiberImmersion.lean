-- Adapted from: here:o053
import Mathlib
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Lib.ClosedFiberImmersion
open AlgebraicGeometry CategoryTheory Limits
universe u
/-- Every open in a proper scheme over a local ring containing the full closed fiber is the whole scheme. -/
theorem opens_eq_top_of_closed_fiber {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [UniversallyClosed f] (U : X.Opens)
    (h : ∀ x, f x = IsLocalRing.closedPoint R → x ∈ U) : U = ⊤ := by
  let V : (Spec (.of R)).Opens := ⟨_, (f.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  have htop : V = ⊤ := (IsLocalRing.closedPoint_mem_iff _).mp (by
    rintro ⟨x, hx, e⟩
    exact hx (h x e))
  apply top_unique
  intro x _
  have hx : f x ∈ V := htop ▸ TopologicalSpace.Opens.mem_top _
  exact by_contra fun hn ↦ hx ⟨x, hn, rfl⟩
/-- Over the spectrum of a local ring, a morphism from a proper source to a
separated target is finite if its closed fiber is quasi-finite. -/
theorem finite_of_quasi_finite_closed_fiber {R : Type u} [CommRing R] [IsLocalRing R]
    {X Y : Over (Spec (.of R))} (f : X ⟶ Y) [IsProper X.hom] [IsSeparated Y.hom]
    (hf : LocallyQuasiFinite ((Over.pullback ((Spec (.of R)).fromSpecResidueField
      (IsLocalRing.closedPoint R))).map f).left) : IsFinite f.left := by
  let s : Spec (.of R) := IsLocalRing.closedPoint R
  let j := (Spec (.of R)).fromSpecResidueField s
  let f' := ((Over.pullback j).map f).left
  have hp : IsProper (f.left ≫ Y.hom) := f.w ▸ ‹IsProper X.hom›
  have := IsProper.of_comp f.left Y.hom
  have sq := Submission.Lib.GroupHomExtension.base_change_square j f
  have : QuasiCompact f' := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have : LocallyQuasiFinite f.left := by
    apply f.left.quasiFiniteLocus_eq_top_iff.mp
    apply opens_eq_top_of_closed_fiber X.hom
    intro x hx
    have hy : f.left x ∈ Set.range (Y.hom.fiberι s) := by
      rw [Y.hom.range_fiberι s]
      exact (congrArg (fun g : X.left ⟶ Spec (.of R) ↦ g x) f.w).trans hx
    obtain ⟨y, hy⟩ := hy
    have he := Scheme.image_preimage_eq_of_isPullback sq ({y} : Set (Y.hom.fiber s))
    change X.hom.fiberι s '' (f' ⁻¹' {y}) = f.left ⁻¹' (Y.hom.fiberι s '' {y}) at he
    rw [Set.image_singleton, hy] at he
    have hfinite : (f.left ⁻¹' {f.left x}).Finite := he ▸ (f'.finite_preimage_singleton y).image _
    have : Finite (f.left.fiber (f.left x)) := (f.left.fiberHomeo _).finite_iff.mpr hfinite
    exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f.left
open scoped TensorProduct
end Submission.Lib.ClosedFiberImmersion
