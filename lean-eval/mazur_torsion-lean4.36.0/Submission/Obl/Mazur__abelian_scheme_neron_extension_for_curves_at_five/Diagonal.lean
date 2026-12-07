import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.AffineChart
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.OpenMaps
namespace Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.GroupHomExtension TensorProduct IsLocalRing
open scoped CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
private theorem uniformizer_mem_iff_closed {π : R} (hp : Irreducible π) (z : PrimeSpectrum R) :
    π ∈ z.asIdeal ↔ z = closedPoint R := by
  constructor
  · intro hz
    apply PrimeSpectrum.ext
    exact (le_maximalIdeal z.isPrime.ne_top).antisymm (by
      rw [hp.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]; exact hz)
  · rintro rfl
    change π ∈ maximalIdeal R
    rw [hp.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self _
private theorem diagonal_chart {X B : Over (Spec (.of R))} [Smooth X.hom] [GeometricallyIntegral X.hom]
    [IsIntegral X.left] [IsIntegral (X ⊗ X).left] [B.left.IsSeparated] [LocallyOfFiniteType B.hom]
    {A : Type u} [CommRing A] [Algebra R A]
    (j : chartOver R A ⟶ X) [IsOpenImmersion j.left] (x : PrimeSpectrum A)
    (G : X.left.Opens)
    (hg : ∀ y : X.left, X.hom y ∈ Set.range (specAlg (A := R) (B := K)) → y ∈ G)
    (hv : ∀ y : X.left, ValuationRing (X.left.presheaf.stalk y) → y ∈ G)
    (p : (X ⊗ X).left.PartialMap B.left) [p.IsOver (X ⊗ X).hom B.hom]
    {D : CommRingCat.{u}} (w : Spec D ⟶ B.left) [IsOpenImmersion w]
    (hG : ∀ y ∈ G, ∃ h : (diag X).left y ∈ p.domain,
      p.hom ⟨_, h⟩ ∈ Set.range w) :
    (diag X).left (j.left x) ∈ p.toRationalMap.domain ∧
      ∃ y ∈ G, X.hom y = X.hom (j.left x) := by
  have : Nonempty (Spec (.of A)) := ⟨x⟩
  have : IsDomain A := (affine_isIntegral_iff (.of A)).mp (isIntegral_of_isOpenImmersion j.left)
  have : Smooth (specAlg (A := R) (B := A)) := by
    change Smooth (chartOver R A).hom
    rw [← j.w]; infer_instance
  have hsm : (algebraMap R A).Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp ‹_›
  have : Algebra.Smooth R A := (RingHom.smooth_algebraMap).mp hsm
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  let a := algebraMap R A π
  have hj (z : PrimeSpectrum A) : X.hom (j.left z) = specAlg (A := R) (B := A) z :=
    congrArg (fun m : (chartOver R A).left ⟶ _ => m z) j.w
  have hg' (z : PrimeSpectrum A) (hz : a ∉ z.asIdeal) : j.left z ∈ G := by
    apply hg; rw [hj]
    exact (dvr_generic_range R K hp _).mpr hz
  by_cases hx : a ∈ x.asIdeal
  swap
  · exact ⟨p.le_domain_toRationalMap (hG _ (hg' _ hx)).choose, _, hg' _ hx, rfl⟩
  have hprime := chart_uniformizer_prime j hp x hx
  have hlocal (z : PrimeSpectrum A) (hz : a ∉ z.asIdeal ∨ z.asIdeal = Ideal.span {a}) :
      j.left z ∈ G := hz.elim (hg' _) fun h =>
        hv _ (valuative_chart_point j.left z h)
  let z : PrimeSpectrum A := ⟨Ideal.span {a}, (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime⟩
  constructor
  swap
  · refine ⟨_, hlocal z (Or.inr rfl), ?_⟩
    rw [hj, hj]
    exact ((uniformizer_mem_iff_closed hp _).mp (Ideal.mem_span_singleton_self a)).trans
      ((uniformizer_mem_iff_closed hp _).mp hx).symm
  let C := A ⊗[R] A
  let s : C →ₐ[A] A :=
    ⟨(Algebra.TensorProduct.lmul' R (S := A)).toRingHom, fun a => by
      change Algebra.TensorProduct.lmul' R (a ⊗ₜ[R] 1) = a
      simp⟩
  let k : Spec (.of C) ⟶ (X ⊗ X).left := (pullbackSpecIso R A A).inv ≫ (j ⊗ₘ j).left
  have : IsOpenImmersion (j ⊗ₘ j).left := by rw [Over.tensorHom_left]; infer_instance
  have : IsOpenImmersion k := by unfold k; infer_instance
  have : Nonempty (Spec (.of C)) := ⟨PrimeSpectrum.comap s x⟩
  have : IsDomain C := (affine_isIntegral_iff (.of C)).mp (isIntegral_of_isOpenImmersion k)
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A C
  have he : Spec.map (CommRingCat.ofHom s.toRingHom) ≫ k = j.left ≫ (diag X).left := by
    rw [show k = (pullbackSpecIso R A A).inv ≫ (j ⊗ₘ j).left from rfl, ← Category.assoc,
      ← diagonal_SpecMap R A]
    exact congrArg Over.Hom.left (diag_naturality j)
  have he' (z : PrimeSpectrum A) : k (PrimeSpectrum.comap s z) = (diag X).left (j.left z) :=
    congrArg (fun f : Spec (.of A) ⟶ _ => f z) he
  rw [← he']
  apply mem_domain_along_affine_section s hprime (X ⊗ X).hom B.hom p k w
  intro y hy
  simpa only [he'] using hG _ (hlocal y hy)
theorem diagonal_extension {X B : Over (Spec (.of R))} [Smooth X.hom] [GeometricallyIntegral X.hom]
    [IsIntegral X.left] [IsIntegral (X ⊗ X).left] [B.left.IsSeparated] [LocallyOfFiniteType B.hom]
    (G : X.left.Opens)
    (hg : ∀ y : X.left, X.hom y ∈ Set.range (specAlg (A := R) (B := K)) → y ∈ G)
    (hv : ∀ y : X.left, ValuationRing (X.left.presheaf.stalk y) → y ∈ G)
    (p : (X ⊗ X).left.PartialMap B.left) [p.IsOver (X ⊗ X).hom B.hom]
    {D : CommRingCat.{u}} (w : Spec D ⟶ B.left) [IsOpenImmersion w]
    (hG : ∀ y ∈ G, ∃ h : (diag X).left y ∈ p.domain,
      p.hom ⟨_, h⟩ ∈ Set.range w) (x : X.left) :
    (diag X).left x ∈ p.toRationalMap.domain ∧ ∃ y ∈ G, X.hom y = X.hom x := by
  obtain ⟨A,k,hk,⟨y,rfl⟩,-⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := X.left) (x := x) (U := ⊤) trivial
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (k ≫ X.hom)
  let : Algebra R A := φ.hom.toAlgebra
  let j : chartOver R A ⟶ X := Over.homMk k hφ.symm
  have : IsOpenImmersion j.left := hk
  exact diagonal_chart j y G hg hv p w hG
end
end Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
