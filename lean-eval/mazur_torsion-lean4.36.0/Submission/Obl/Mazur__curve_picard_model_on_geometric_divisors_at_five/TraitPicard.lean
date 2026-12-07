import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.VerticalDivisor
import Submission.Lib.CurvePicardDiagonal.IdealStalk
import Submission.Lib.ValuativeHomExtension
import Mathlib.AlgebraicGeometry.Geometrically.Integral
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace TraitPicard
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open VerticalDivisor
universe u
noncomputable section
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
private abbrev globalMap := (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop
omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem fromSpec_chart {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f = Spec.map (globalMap f ≫ X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op) := by
  rw [Spec.map_comp, ← hU.fromSpec_toSpecΓ, Category.assoc]
  congr 1
  rw [globalMap, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]
omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem basic_parameter (r : R) :
    X.basicOpen (globalMap f r) = f ⁻¹ᵁ PrimeSpectrum.basicOpen r := by
  rw [← basicOpen_eq_of_affine (R := .of R) r, Scheme.preimage_basicOpen]
  rfl
private abbrev closedInclusion (R : Type u) [CommRing R] [IsLocalRing R] :=
  Spec.map (CommRingCat.ofHom (residue R))
private theorem closed_range (r : R) (hr : Irreducible r) :
    Set.range (pullback.fst f (closedInclusion R)) = (X.basicOpen (globalMap f r) : Set X)ᶜ := by
  rw [Scheme.Pullback.range_fst, basic_parameter]
  change _ ⁻¹' Set.range (PrimeSpectrum.comap (residue R)) = _
  rw [range_comap_of_surjective _ _ (residue_surjective (R := R)),
    ker_residue, hr.maximalIdeal_eq, PrimeSpectrum.zeroLocus_span]
  ext x
  change ({r} : Set R) ⊆ (f x).asIdeal ↔ ¬ r ∉ (f x).asIdeal
  simp
private theorem open_range (r : R) (hr : Irreducible r) :
    Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) =
      (X.basicOpen (globalMap f r) : Set X) := by
  rw [Scheme.Pullback.range_fst, basic_parameter]
  apply congrArg (Set.preimage (f : X → Spec (.of R)))
  ext q
  have hi : (Spec.map (CommRingCat.ofHom (algebraMap R K)) (closedPoint K)).asIdeal = ⊥ := by
    change (maximalIdeal K).comap (algebraMap R K) = ⊥
    rw [maximalIdeal_eq_bot]
    exact RingHom.injective_iff_ker_eq_bot _ |>.mp (IsFractionRing.injective R K)
  constructor
  · rintro ⟨w,rfl⟩
    obtain rfl := Subsingleton.elim w (closedPoint K)
    change r ∉ _; rw [hi, Ideal.mem_bot]; exact hr.ne_zero
  · intro hq
    refine ⟨closedPoint K, PrimeSpectrum.ext (hi.trans ?_)⟩
    by_contra hne
    have hm := q.isPrime.isMaximal (Ne.symm hne)
    have he := eq_maximalIdeal hm
    exact hq (he ▸ hr.maximalIdeal_eq ▸ Ideal.subset_span (Set.mem_singleton r))
private theorem prime_on_chart [IsIntegral X] {r : R} (hr : Irreducible r)
    (hne : globalMap f r ≠ 0) [IsIntegral (pullback f (closedInclusion R) : Scheme.{u})]
    {U : X.Opens} (hU : IsAffineOpen U) (hm : ∃ x ∈ U, x ∉ X.basicOpen (globalMap f r)) :
    Prime (restrictGlobal (globalMap f r) U) := by
  obtain ⟨x,hx,hx'⟩ := hm
  let A := Γ(X,U)
  let φ := globalMap f ≫ X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op
  let j := pullback.fst f (closedInclusion R)
  let Y := pullback hU.fromSpec j
  let a := pullback.fst hU.fromSpec j
  let b := pullback.snd hU.fromSpec j
  have hci : IsClosedImmersion (closedInclusion R) := .spec_of_surjective _ (residue_surjective (R := R))
  have hxj : x ∈ Set.range j := (closed_range f r hr).symm ▸ hx'
  let p := hU.primeIdealOf ⟨x,hx⟩
  have hp : p ∈ Set.range a := by
    rw [Scheme.Pullback.range_fst]
    change hU.fromSpec (hU.primeIdealOf ⟨x,hx⟩) ∈ Set.range j
    rwa [hU.fromSpec_primeIdealOf]
  have : Nonempty Y := ⟨hp.choose⟩
  have : IsIntegral Y := isIntegral_of_isOpenImmersion b
  have hker : specIdeal A a.ker = (maximalIdeal R).map φ.hom := by
    rw [← ker_comap_of_isPullback (IsPullback.of_hasPullback hU.fromSpec j),
      ← ker_comap_of_isPullback (IsPullback.of_hasPullback f (closedInclusion R)),
      ← Scheme.IdealSheafData.comap_comp, fromSpec_chart f hU, specIdeal_comap,
      specIdeal_ker]
    exact congrArg (Ideal.map φ.hom) (ker_residue (R := R))
  rw [hr.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at hker
  have : Nonempty U := ⟨_,hx⟩
  have hn : φ r ≠ 0 := ((map_ne_zero_iff _ (map_injective_of_isIntegral X
    (homOfLE le_top : U ⟶ ⊤))).mpr hne)
  apply (Ideal.span_singleton_prime hn).mp
  rw [← hker]
  change ((a.ker.ideal ⟨⊤,isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso A).inv.hom).IsPrime
  rw [Scheme.Hom.ker_apply]
  have : Nonempty (a ⁻¹ᵁ ⊤ : Y.Opens) := ⟨hp.choose, trivial⟩
  have : IsDomain Γ(Y,a ⁻¹ᵁ ⊤) := IsIntegral.component_integral _
  have := RingHom.ker_isPrime (a.app ⊤).hom
  exact Ideal.comap_isPrime _ _
/-- The generic fiber is the complement of a global prime parameter, and
the special fiber has a single point specializing to every point of its support. -/
theorem vertical_parameter [IsIntegral X] [GeometricallyIntegral f] :
    ∃ (p : Γ(X,⊤)) (z : X), p ≠ 0 ∧
      Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) = (X.basicOpen p : Set X) ∧
      z ∉ X.basicOpen p ∧ (∀ x ∉ X.basicOpen p, z ⤳ x) ∧
      ∀ (U : X.Opens), IsAffineOpen U → (∃ x ∈ U, x ∉ X.basicOpen p) → Prime (restrictGlobal p U) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let j := pullback.fst f i
  let Y := pullback f (closedInclusion R)
  let s := pullback.fst f (closedInclusion R)
  have : IsIntegral (pullback f i : Scheme.{u}) := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := f)) _ _
  have : IsIntegral Y := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := f)) _ _
  have := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
  obtain ⟨r,hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  let p := globalMap f r
  have hopen := open_range (K := K) f r hr
  have hclosed := closed_range f r hr
  have hp : p ≠ 0 := by
    intro h
    have hy : j (genericPoint (pullback f i : Scheme.{u})) ∈ X.basicOpen p := by
      change _ ∈ (X.basicOpen p : Set X)
      rw [← hopen]
      exact Set.mem_range_self _
    simp [h] at hy
  let z := s (genericPoint Y)
  have hz : z ∉ X.basicOpen p := by
    change z ∈ (X.basicOpen p : Set X)ᶜ
    rw [← hclosed]
    exact Set.mem_range_self _
  refine ⟨p,z,hp,hopen,hz,?_,fun U hU hx ↦ prime_on_chart f hr hp hU hx⟩
  intro x hx
  obtain ⟨y,rfl⟩ := (hclosed.symm ▸ hx : x ∈ Set.range s)
  exact (genericPoint_specializes y).map s.continuous
theorem pull_injective [IsIntegral X] [GeometricallyIntegral f] :
    Function.Injective (Picard.pull (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))))) := by
  obtain ⟨p,z,hp,hopen,hz,hgen,hprime⟩ := vertical_parameter (K := K) f
  let t := Units.mk0 (X.germToFunctionField ⊤ p)
    ((map_ne_zero_iff _ (X.germToFunctionField_injective ⊤)).mpr hp)
  have := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
  exact VerticalDivisor.pull_injective p t rfl hprime _ hopen z hz hgen
end
end TraitPicard
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
