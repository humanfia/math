import Submission.Obl.Mazur__hecke_translate_unramified_stalk.Translate
import Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory IsLocalRing MonObj PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.CuspCotangentMap
open Submission.Lib.CuspTangent Submission.Lib.CuspVelocity
noncomputable section
private theorem unramified_of_nonzero_pointed_germ {p : ℕ} [Fact p.Prime]
    {A : AbelianScheme base} (f : chart p ⟶ A.group.X) (hf : infinity p ≫ f = η[A.group.X])
    (u : originStalk A) (hu : cuspTangent p (pointedCuspMap f hf u) ≠ 0) :
    (f.left.stalkMap (cuspPoint p)).hom.FormallyUnramified := by
  have h : f.left (cuspPoint p) = origin A :=
    congrArg (fun s : Over.mk (𝟙 base) ⟶ A.group.X ↦ s.left (closedPoint BaseRing)) hf
  have detect {y : A.group.X.left} (hy : f.left (cuspPoint p) = y)
      (b : A.group.X.left.presheaf.stalk y)
      (hb : cuspTangent p (pullGerm f.left (cuspPoint p) hy b) ≠ 0) :
      (f.left.stalkMap (cuspPoint p)).hom.FormallyUnramified := by
    subst y
    exact unramified_stalk_of_q_direction f
      (tangent_finrank_of_unramified_parameter p (parameter_unramified p)) b hb
  exact detect h u hu
/-- One coefficient on the specified quotient suffices. The Hecke formula is
applied to its pullback to the given integral Albanese. -/
theorem unramified_translate_of_quotient_expansion {p : ℕ} [Fact p.Prime] (hp : 13 < p)
    {J : AbelianScheme base} (a : chart p ⟶ J.group.X) (ha : IsAlbanese (infinity p) J a)
    {A : AbelianScheme base} (π : J.group.X ⟶ A.group.X) [IsMonHom π]
    (h : ∃ u : originStalk A, invariantExpansion (a ≫ π) u ≠ 0) :
    ∃ t : J.group.X ⟶ J.group.X, IsMonHom t ∧
      ((a ≫ t ≫ π).left.stalkMap (cuspPoint p)).hom.FormallyUnramified := by
  obtain ⟨u, hu⟩ := h
  rw [invariantExpansion_comp] at hu
  let b := originMap π u
  obtain ⟨n, hn⟩ := exists_coeff_ne_zero_iff_ne_zero.mpr hu
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h₀ ↦ hn (h₀ ▸
    ((coeff_zero_eq_constantCoeff_apply _).trans (invariantExpansion_constant a b)))
  obtain ⟨t, ht, hcoeff⟩ :=
    Submission.Mazur.hecke_endomorphism_first_coefficient p Fact.out hp J a ha n hpos
  have hf : infinity p ≫ (a ≫ t) ≫ π = η[A.group.X] := by
    rw [← Category.assoc, ← Category.assoc, ha.1, IsMonHom.one_hom, IsMonHom.one_hom]
  refine ⟨t, ht, ?_⟩
  rw [← Category.assoc]
  apply unramified_of_nonzero_pointed_germ ((a ≫ t) ≫ π) hf u
  rwa [← invariantExpansion_coeff_one, invariantExpansion_comp, hcoeff]
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
