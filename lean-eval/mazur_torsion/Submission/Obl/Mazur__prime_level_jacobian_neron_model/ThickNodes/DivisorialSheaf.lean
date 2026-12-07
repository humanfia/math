-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/DivisorialSheaf.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.HullDescent
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.PrimeDivisor
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Mazur__curve_picard_model_on_geometric_divisors_at_five
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {A : Type*} [CommRing A]
theorem hull_principal (d : A) : divHull (Ideal.span {d}) = Ideal.span {d} := by
  refine le_antisymm (fun z hz ↦ ?_) (le_divHull _)
  apply Ideal.mem_span_singleton.mpr
  simpa using hz d 1 (fun r hr ↦ by simpa using Ideal.mem_span_singleton.mp hr)
variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
/-- Take the divisorial hull on affine opens. Flat restriction makes this an ideal sheaf. -/
def hullSheaf (I : X.IdealSheafData) : X.IdealSheafData where
  ideal U := divHull (I.ideal U)
  map_ideal_basicOpen U f := by
    let V := X.basicOpen f
    by_cases hV : Nonempty V
    · have : Nonempty U.val := ⟨_, X.basicOpen_le f hV.some.prop⟩
      let := X.algebra_section_section_basicOpen f
      have := U.prop.isLocalization_basicOpen f
      have := IsLocalization.flat Γ(X,V) (Submonoid.powers f)
      have := IsLocallyNoetherian.component_noetherian (X := X) U
      change (divHull (I.ideal U)).map (algebraMap Γ(X,U.val) Γ(X,V)) = _
      rw [hull_map]
      exact congrArg divHull (I.map_ideal_basicOpen U f)
    · have he : V = ⊥ := eq_bot_iff.mpr (fun x hx ↦ (hV ⟨x,hx⟩).elim)
      have : Subsingleton Γ(X,V) := he.symm ▸ inferInstanceAs (Subsingleton Γ(X,⊥))
      exact Subsingleton.elim (α := Ideal Γ(X,V)) _ _
omit [IsIntegral X] [IsLocallyNoetherian X] in
private theorem stalk_affine (I : X.IdealSheafData) (U : X.affineOpens) {x : X} (hx : x ∈ U.val) :
    stalkIdeal I x = (I.ideal U).map (X.presheaf.germ U.val x hx).hom := by
  rw [stalkIdeal_fromSpec _ U.prop hx,SectionIdeal.affine_ideal _ U]
theorem stalk_hull_power (I : X.IdealSheafData) (n : ℕ) (x : X) :
    stalkIdeal (hullSheaf (I^n)) x = divHull ((stalkIdeal I x)^n) := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let z : U := ⟨x,hx⟩
  have : Nonempty U := ⟨z⟩
  let := X.presheaf.algebra_section_stalk z
  have := hU.isLocalization_stalk z
  have := IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf z).asIdeal.primeCompl
  have := IsLocallyNoetherian.component_noetherian (X := X) ⟨U,hU⟩
  rw [stalk_affine _ ⟨U,hU⟩ hx,stalk_affine I ⟨U,hU⟩ hx]
  change (divHull ((I.ideal ⟨U,hU⟩)^n)).map (algebraMap Γ(X,U) (X.presheaf.stalk x)) = _
  rw [hull_map,Ideal.map_pow]
  rfl
omit [IsLocallyNoetherian X] in
theorem nonzero_stalks (I : X.IdealSheafData) (hη : stalkIdeal I (genericPoint X) ≠ ⊥) (x : X) :
    stalkIdeal I x ≠ ⊥ := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hηU := ((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open U.isOpen hx
  rw [stalk_affine _ ⟨U,hU⟩ hx]
  intro hb
  have e := (Ideal.map_eq_bot_iff_of_injective (germ_injective_of_isIntegral X x hx)).mp hb
  apply hη
  rw [stalk_affine _ ⟨U,hU⟩ hηU,e,Ideal.map_bot]
/-- A pointwise bound for the Cartier index gives a Cartier divisor of exactly
that multiple on the whole scheme. -/
theorem cartier_fixed (I : X.IdealSheafData) (hη : stalkIdeal I (genericPoint X) ≠ ⊥)
    (n : ℕ) (hc : ∀ x : X, (divHull ((stalkIdeal I x)^n)).IsPrincipal) :
    CartierIdeal.IsCartier (hullSheaf (I^n)) := by
  refine ⟨fun x ↦ PrimeDivisor.generator_near _ _ ((stalk_hull_power I n x).symm ▸ hc x),fun x ↦ ?_⟩
  obtain ⟨d,hd⟩ := (hc x).principal
  change divHull ((stalkIdeal I x)^n) = Ideal.span {d} at hd
  refine ⟨d,(isRegular_iff_ne_zero.mpr ?_).left,(stalk_hull_power I n x).trans hd⟩
  intro h
  have inc := le_divHull ((stalkIdeal I x)^n)
  rw [hd,h,Ideal.span_singleton_zero] at inc
  exact (pow_ne_zero _ (nonzero_stalks I hη x)) (eq_bot_iff.mpr inc)
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
