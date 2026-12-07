import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartPoles
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PencilCoordinates
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionComponent
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace CompactPoles
open AlgebraicGeometry CategoryTheory Limits Polynomial
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.FiniteProjectiveLineFiber
open Mazur__normalized_finite_j_open_smooth
open PencilCoordinates EtalePencil ChartPoles
open scoped Polynomial
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Proj (grading R)) [IsFinite q]
variable {D : Scheme.{u}} (i : D ⟶ Y) [IsOpenImmersion i]
variable (a : D ⟶ Spec (.of R[X])) [Etale a] (ha : i ≫ q = a ≫ affineChart R)
variable (c : Spec (.of R) ⟶ D) (hc : c ≫ a = zeroSection R)
include ha
omit [IsDomain R] [IsNoetherianRing R] [IsIntegral Y] [IsFinite q] [IsOpenImmersion i] [Etale a] in
private theorem in_chart : Set.range i ⊆ (U q : Set Y) := by
  rintro _ ⟨x,rfl⟩
  change q (i x) ∈ L₁ R
  rw [show q (i x) = affineChart R (a x) from congr($(ha) x)]
  change affineChart R (a x) ∈ (L₁ R : Set _)
  rw [← range_chart R]
  exact Set.mem_range_self _
omit [IsNoetherianRing R] [IsIntegral Y] [IsFinite q] [IsOpenImmersion i] in
private theorem overlap_nonempty [Nonempty D] : Nonempty (U q ⊓ V q : Y.Opens) := by
  let η := genericPoint (Spec (.of R[X]))
  have hh : η ∈ Set.range a :=
    ((genericPoint_spec (Spec (.of R[X]))).mem_open_set_iff a.isOpenMap.isOpen_range).mpr
      (by simpa using Set.range_nonempty a)
  obtain ⟨x,hx⟩ := hh
  refine ⟨⟨i x, in_chart q i a ha (Set.mem_range_self x), ?_⟩⟩
  change q (i x) ∈ L₀ R
  rw [show q (i x) = affineChart R (a x) from congr($(ha) x), hx]
  change η ∈ affineChart R ⁻¹ᵁ L₀ R
  rw [preimage_other_chart]
  rw [show η = (⟨⊥,inferInstance⟩ : PrimeSpectrum R[X]) from genericPoint_eq_bot_of_affine _]
  exact Polynomial.X_ne_zero
include hc
omit [IsDomain R] [IsNoetherianRing R] [IsIntegral Y] [IsFinite q] [IsOpenImmersion i] [Etale a] in
private theorem section_disjoint : Disjoint (Set.range (c ≫ i)) (V q : Set Y) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,rfl⟩
  change (c ≫ i ≫ q) z ∉ L₀ R
  rw [ha, ← Category.assoc, hc]
  exact zero_not_other R z
/-- The order can be chosen in any unbounded set of positive integers. The
numerator of the resulting function is a unit along the designated section,
even after passage to the closed fiber. -/
theorem functions :
    ∃ (e : Γ(Y,U q)) (k : ℕ) (_hU : Nonempty (U q)),
      (∀ y ∈ Set.range (c ≫ i), ∀ hy : y ∈ U q, IsUnit (Y.presheaf.germ _ y hy e)) ∧
      ∀ n ≥ k, ∃ (F : Y.functionField) (z : Γ(Y,U q)), HasPoles (Set.range (c ≫ i)) F ∧
        F * Y.germToFunctionField (U q) (t q) ^ n =
          Y.germToFunctionField (U q) (e ^ n + t q * z) := by
  let := openScalars (structMap q) (U q)
  let hU := (coordAffine R 1).preimage q
  let a₀ := Spec.map (CommRingCat.ofHom (aeval (R := R) (t q)).toRingHom)
  have hr : Set.range i ⊆ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact in_chart q i a ha
  let j := IsOpenImmersion.lift hU.fromSpec i hr
  have hj : j ≫ hU.fromSpec = i := IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (IsOpenImmersion.lift _ _ _))
  have := openImmersion_affineChart R
  have ht : j ≫ a₀ = a := by
    apply (cancel_mono (affineChart R)).mp
    rw [Category.assoc, spec_parameter, ← Category.assoc, hj, ha]
  have : Etale (j ≫ a₀) := ht ▸ inferInstanceAs (Etale a)
  have hzero : c ≫ j ≫ a₀ = zeroSection R := by rw [ht,hc]
  obtain ⟨e,d,hed,he⟩ := SectionComponent.separator_of_etale_lift (t q) j c hzero
  let Z := Set.range (c ≫ i)
  have hZU : Z ⊆ (U q : Set Y) := (Set.range_comp_subset_range (g := i) (f := c)).trans (in_chart q i a ha)
  have hZV : Disjoint Z (V q : Set Y) := section_disjoint q i a ha c hc
  have cut (y : Y) (hy : y ∈ U q) (hyV : y ∉ V q) :
      IsUnit (Y.presheaf.germ _ y hy e) ↔ y ∈ Z := by
    let p := hU.primeIdealOf ⟨y,hy⟩
    have hp : t q ∈ p.asIdeal := by
      by_contra hn
      have h' := (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨y,hy⟩ (t q)).mpr hn
      rw [← overlap_t q] at h'
      exact hyV h'.2
    rw [← Y.mem_basicOpen e y hy, hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨y,hy⟩,
      he p hp]
    have hpy : hU.fromSpec p = y := hU.fromSpec_primeIdealOf _
    refine ⟨?_,?_⟩
    · rintro ⟨b,hb⟩
      refine ⟨b, ?_⟩
      exact (congr($(hj.symm) (c b))).trans ((congrArg hU.fromSpec hb).trans hpy)
    · rintro ⟨b,hb⟩
      refine ⟨b,hU.fromSpec.isOpenEmbedding.injective ?_⟩
      exact (congr($(hj) (c b))).trans (hb.trans hpy.symm)
  have : Nonempty D := ⟨c (genericPoint (Spec (.of R)))⟩
  have hw := overlap_nonempty q i a ha
  have hu : Nonempty (U q) := ⟨⟨hw.some.val,hw.some.property.1⟩⟩
  have hv : Nonempty (V q) := ⟨⟨hw.some.val,hw.some.property.2⟩⟩
  obtain ⟨k,hk⟩ := functions_of_large_order (structMap q) hU (cover_pull q) (noetherian_overlap q)
    (t q) e d (overlap_t q) hed Z hZU hZV cut
  exact ⟨e,k,hu,fun y h hy ↦ (cut y hy (Set.disjoint_left.mp hZV h)).mpr h,hk⟩
end
end CompactPoles
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
