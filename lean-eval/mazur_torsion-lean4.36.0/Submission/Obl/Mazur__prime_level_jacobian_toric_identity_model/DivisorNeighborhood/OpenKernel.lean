import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.CartierPowers
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.CurvePicardDiagonal
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
noncomputable section
universe u
theorem ker_power_on_open {X : Scheme.{u}} {B K T : CommRingCat.{u}}
    (j : Spec B ⟶ X) [IsOpenImmersion j] (f : B ⟶ K) (g : B ⟶ T)
    [IsClosedImmersion (Spec.map f ≫ j)] [IsClosedImmersion (Spec.map g ≫ j)]
    (n : ℕ) (h : RingHom.ker g.hom = (RingHom.ker f.hom)^n) :
    (Spec.map g ≫ j).ker = (Spec.map f ≫ j).ker ^ n := by
  let restr {D : CommRingCat} (q : B ⟶ D) [IsClosedImmersion (Spec.map q ≫ j)] :
      (Spec.map q ≫ j).ker.comap j = (Spec.map q).ker :=
    ker_comap_of_isPullback (show IsPullback (Spec.map q) (𝟙 _) j (Spec.map q ≫ j) from
      IsPullback.of_vert_isIso_mono ⟨by simp⟩)
  have outside {D : CommRingCat} (q : B ⟶ D) [IsClosedImmersion (Spec.map q ≫ j)]
      (x : X) (hx : x ∉ Set.range j) : stalkIdeal (Spec.map q ≫ j).ker x = ⊤ := by
    apply stalkIdeal_eq_top
    change x ∉ ((Spec.map q ≫ j).ker.support : Set _)
    rw [Scheme.Hom.support_ker,(Spec.map q ≫ j).isClosedEmbedding.isClosed_range.closure_eq]
    rintro ⟨z,rfl⟩
    exact hx ⟨Spec.map q z,rfl⟩
  apply SectionIdeal.stalk_ext
  intro x
  rw [stalkIdeal_pow]
  by_cases hx : x ∈ Set.range j
  · obtain ⟨z,rfl⟩ := hx
    let E := (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv
    apply E.idealComapOrderIso.symm.injective
    change (stalkIdeal (Spec.map g ≫ j).ker (j z)).map (j.stalkMap z).hom =
      ((stalkIdeal (Spec.map f ≫ j).ker (j z))^n).map (j.stalkMap z).hom
    rw [Ideal.map_pow,←stalkIdeal_comap,←stalkIdeal_comap,restr,restr]
    simp only [stalkIdeal,Spec.fromSpecStalk_eq,specIdeal_comap,specIdeal_ker,h,Ideal.map_pow]
  · rw [outside g x hx,outside f x hx,Ideal.top_pow]
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
