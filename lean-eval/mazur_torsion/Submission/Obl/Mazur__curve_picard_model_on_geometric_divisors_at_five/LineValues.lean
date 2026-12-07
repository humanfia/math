import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PencilCoordinates
open AlgebraicGeometry CategoryTheory Polynomial
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.FiniteProjectiveLineFiber
open scoped Polynomial
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace LineValues
open Mazur__normalized_finite_j_open_smooth PencilCoordinates
universe u
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
abbrev val₁ (f : R →+* B) (a : B) : Spec (.of B) ⟶ Proj (grading R) :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom f a)) ≫ affineChart R
abbrev val₀ (f : R →+* B) (a : B) : Spec (.of B) ⟶ Proj (grading R) :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom f a)) ≫ finiteLineMap R
theorem val₁_base (f : R →+* B) (a : B) :
    val₁ f a ≫ structureMap R = Spec.map (CommRingCat.ofHom f) := by
  rw [val₁,Category.assoc,affineChart_structureMap,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ eval₂_C ..))
theorem val₀_base (f : R →+* B) (a : B) :
    val₀ f a ≫ structureMap R = Spec.map (CommRingCat.ofHom f) := by
  rw [val₀,Category.assoc,finiteLineMap_structureMap,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ eval₂_C ..))
theorem val₁_pull (h : B →+* A) (f : R →+* B) (a : B) :
    Spec.map (CommRingCat.ofHom h) ≫ val₁ f a = val₁ (h.comp f) (h a) := by
  rw [val₁,val₁,← Category.assoc,← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (Polynomial.ringHom_ext (by simp) (by simp))
theorem val₀_pull (h : B →+* A) (f : R →+* B) (a : B) :
    Spec.map (CommRingCat.ofHom h) ≫ val₀ f a = val₀ (h.comp f) (h a) := by
  rw [val₀,val₀,← Category.assoc,← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (Polynomial.ringHom_ext (by simp) (by simp))
theorem preimage₀ : finiteLineMap R ⁻¹ᵁ L₁ R = PrimeSpectrum.basicOpen (Polynomial.X : R[X]) := by
  rw [finiteLineMap,Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (coordMem R 0) zero_lt_one (coordMem R 1) zero_lt_one]
  change PrimeSpectrum.basicOpen ((finiteLineEquiv R) (jRatio R)) = _
  rw [finiteLineEquiv_ratio]
theorem val₁_mem (f : R →+* B) (a : B) (x : Spec (.of B)) : val₁ f a x ∈ L₁ R := by
  rw [← SetLike.mem_coe, ← range_chart]
  exact ⟨_,rfl⟩
theorem val₀_mem_iff (f : R →+* B) (a : B) (x : Spec (.of B)) :
    val₀ f a x ∈ L₁ R ↔ a ∉ x.asIdeal := by
  change Spec.map (CommRingCat.ofHom (eval₂RingHom f a)) x ∈ finiteLineMap R ⁻¹ᵁ L₁ R ↔ _
  rw [preimage₀]
  change eval₂ f a Polynomial.X ∉ x.asIdeal ↔ _
  rw [eval₂_X]
/-- Inverse values in the two polynomial coordinate charts define the same
morphism to the projective line. -/
theorem overlap (f : R →+* B) (a b : B) (h : a * b = 1) : val₁ f a = val₀ f b := by
  let P := Proj (grading R)
  let W := L₁ R ⊓ L₀ R
  have hW : IsAffineOpen W := by
    change IsAffineOpen (L₁ R ⊓ L₀ R)
    rw [basicOpen_ratioSection (coordMem R 1) (coordMem R 0)]
    exact (coordAffine R 1).basicOpen _
  let q := val₁ f a
  have hr : Set.range q ⊆ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]
    rintro _ ⟨x,rfl⟩
    refine ⟨val₁_mem f a x,?_⟩
    change Spec.map (CommRingCat.ofHom (eval₂RingHom f a)) x ∈ affineChart R ⁻¹ᵁ L₀ R
    rw [preimage_other_chart]
    change eval₂ f a Polynomial.X ∉ x.asIdeal
    rw [eval₂_X]
    exact fun ha ↦ x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem x.asIdeal ha (isUnit_iff_exists_inv.mpr ⟨b,h⟩))
  let l := IsOpenImmersion.lift hW.fromSpec q hr
  let e := Spec.preimage l
  let r₁ := P.presheaf.map (homOfLE (inf_le_left : W ≤ L₁ R)).op
  let r₀ := P.presheaf.map (homOfLE (inf_le_right : W ≤ L₀ R)).op
  let d₁ := CommRingCat.ofHom (sections₁ R).toRingHom
  let d₀ := CommRingCat.ofHom (coordSectionsEquiv R (finiteLineEquiv R)).toRingHom
  let d₀i := CommRingCat.ofHom (coordSectionsEquiv R (finiteLineEquiv R)).symm.toRingHom
  have he : Spec.map e ≫ hW.fromSpec = q := by rw [Spec.map_preimage]; exact IsOpenImmersion.lift_fac ..
  have h1 : r₁ ≫ e = d₁ ≫ CommRingCat.ofHom (eval₂RingHom f a) := by
    apply Spec.map_injective
    apply (cancel_mono (coordAffine R 1).fromSpec).mp
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, (coordAffine R 1).map_fromSpec hW,
      he, sections₁_chart]
  let ψ := d₀i ≫ r₀ ≫ e
  have h0 : q = Spec.map ψ ≫ finiteLineMap R := by
    have hd : Spec.map d₀ ≫ (coordAffine R 0).fromSpec = finiteLineMap R := coordSectionsEquiv_fromSpec R _
    have hi : d₀ ≫ d₀i = 𝟙 _ := by ext x; exact (coordSectionsEquiv R _).symm_apply_apply x
    rw [← hd, ← Category.assoc, ← Spec.map_comp]
    change q = Spec.map (d₀ ≫ d₀i ≫ r₀ ≫ e) ≫ _
    rw [← Category.assoc d₀,hi,Category.id_comp,Spec.map_comp,Category.assoc,
      (coordAffine R 0).map_fromSpec hW,he]
  have hscalar : CommRingCat.ofHom (algebraMap R R[X]) ≫ ψ = CommRingCat.ofHom f := by
    apply Spec.map_injective
    rw [Spec.map_comp,← finiteLineMap_structureMap,← Category.assoc,← h0]
    exact val₁_base f a
  have hval : ψ Polynomial.X = b := by
    have hr₁ : e (r₁ (t₁ R)) = a := by
      change (r₁ ≫ e) _ = _
      rw [h1]
      change eval₂ f a (sections₁ R (t₁ R)) = _
      rw [sections₁_t,eval₂_X]
    have hr₀ : ψ Polynomial.X = e (r₀ (t₀ R)) := by
      change e (r₀ ((coordSectionsEquiv R (finiteLineEquiv R)).symm Polynomial.X)) = _
      rw [(coordSectionsEquiv R (finiteLineEquiv R)).symm_apply_eq.mpr (finiteLineSections_j R).symm]
    have hrec := congrArg e (reciprocal_ratioSections (coordMem R 1) (coordMem R 0))
    rw [map_mul,map_one] at hrec
    change e (r₁ (t₁ R)) * e (r₀ (t₀ R)) = 1 at hrec
    rw [hr₁,← hr₀] at hrec
    exact (isUnit_iff_exists_inv.mpr ⟨b,h⟩).mul_left_cancel (hrec.trans h.symm)
  have hψ : ψ = CommRingCat.ofHom (eval₂RingHom f b) := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      exact (congr($(hscalar) r)).trans (eval₂_C ..).symm
    · exact hval.trans (eval₂_X ..).symm
  rw [show val₁ f a = q from rfl,h0,hψ]
end
end LineValues
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
