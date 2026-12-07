import Mathlib
import ChallengeDeps
import Submission.Seed.LeanCondensed.Projects.FreeCondensed.LocalInjectivity

/-!
# Descent for maps out of free light condensed abelian groups on light profinite sets

* `freeSectEquiv`: maps `ℤ[S] ⟶ M` are sections of `M` over `S`;
* `free_hom_ext_of_finite_cover`: maps out of `ℤ[U]` agreeing on the members of a finite jointly
  surjective family are equal;
* `free_desc`: a map out of `ℤ[X]` that agrees on the two projections of the kernel pair of an
  effective epimorphism `X ⟶ B` descends to `ℤ[B]`.
-/

open CategoryTheory Limits LightCondensed Opposite

namespace Submission.Obl.dsol_m_cube_projection_isIso

set_option backward.isDefEq.respectTransparency false in
/-- Maps out of `ℤ[S]` are sections over `S`. -/
noncomputable def freeSectEquiv (S : LightProfinite.{0}) (M : LightCondAb) :
    ((free ℤ).obj S.toCondensed ⟶ M) ≃ ((forget ℤ).obj M).obj.obj (op S) :=
  ((freeForgetAdjunction ℤ).homEquiv _ _).trans (coherentTopology LightProfinite).yonedaEquiv

set_option backward.isDefEq.respectTransparency false in
lemma freeSectEquiv_naturality {S S' : LightProfinite.{0}} (t : S' ⟶ S) {M : LightCondAb}
    (φ : (free ℤ).obj S.toCondensed ⟶ M) :
    freeSectEquiv S' M ((free ℤ).map (lightProfiniteToLightCondSet.map t) ≫ φ) =
      ((forget ℤ).obj M).obj.map t.op (freeSectEquiv S M φ) := by
  simp only [freeSectEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left]
  exact (GrothendieckTopology.yonedaEquiv_naturality _ _ _).symm

lemma sheaf_ext_of_finite_cover {F : LightCondSet.{0}} {U : LightProfinite.{0}} {α : Type}
    [Finite α] (V : α → LightProfinite.{0}) (π : ∀ a, V a ⟶ U)
    (hsurj : ∀ u : U, ∃ a, ∃ v : V a, π a v = u)
    (x y : F.obj.obj (op U)) (h : ∀ a, F.obj.map (π a).op x = F.obj.map (π a).op y) :
    x = y := by
  have hS : Sieve.ofArrows V π ∈ coherentTopology LightProfinite U := by
    apply coherentTopology.mem_sieves_of_hasEffectiveEpiFamily
    haveI := LightCondAb.effectiveEpiFamily_of_jointly_surjective V π hsurj
    exact ⟨α, inferInstance, V, π, inferInstance, fun a => Sieve.ofArrows_mk V π a⟩
  have hsh := ((isSheaf_iff_isSheaf_of_type _ F.obj).mp F.property) _ hS
  apply hsh.isSeparatedFor.ext
  intro Y f hf
  obtain ⟨a, g, rfl⟩ := (Sieve.mem_ofArrows_iff V π f).mp hf
  simp only [op_comp, Functor.map_comp_apply, h a]

lemma free_hom_ext_of_finite_cover {M : LightCondAb} {U : LightProfinite.{0}} {α : Type}
    [Finite α] (V : α → LightProfinite.{0}) (π : ∀ a, V a ⟶ U)
    (hsurj : ∀ u : U, ∃ a, ∃ v : V a, π a v = u)
    (φ ψ : (free ℤ).obj U.toCondensed ⟶ M)
    (h : ∀ a, (free ℤ).map (lightProfiniteToLightCondSet.map (π a)) ≫ φ =
      (free ℤ).map (lightProfiniteToLightCondSet.map (π a)) ≫ ψ) : φ = ψ := by
  apply (freeSectEquiv U M).injective
  apply sheaf_ext_of_finite_cover V π hsurj
  intro a
  rw [← freeSectEquiv_naturality, ← freeSectEquiv_naturality, h a]

lemma free_desc {X B : LightProfinite.{0}} (π : X ⟶ B) [EffectiveEpi π] (c : PullbackCone π π)
    (hc : IsLimit c) {M : LightCondAb} (φ : (free ℤ).obj X.toCondensed ⟶ M)
    (h : (free ℤ).map (lightProfiniteToLightCondSet.map c.fst) ≫ φ =
      (free ℤ).map (lightProfiniteToLightCondSet.map c.snd) ≫ φ) :
    ∃ ψ : (free ℤ).obj B.toCondensed ⟶ M,
      (free ℤ).map (lightProfiniteToLightCondSet.map π) ≫ ψ = φ := by
  let x := freeSectEquiv X M φ
  have hx : ((forget ℤ).obj M).obj.map c.fst.op x = ((forget ℤ).obj M).obj.map c.snd.op x := by
    simp only [x]
    rw [← freeSectEquiv_naturality, ← freeSectEquiv_naturality, h]
  have hbij := (LightCondensed.equalizerCondition ((forget ℤ).obj M)).bijective_mapToEqualizer_pullback' c hc
  obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
  refine ⟨(freeSectEquiv B M).symm y, ?_⟩
  apply (freeSectEquiv X M).injective
  rw [freeSectEquiv_naturality, Equiv.apply_symm_apply]
  exact congrArg Subtype.val hy

end Submission.Obl.dsol_m_cube_projection_isIso
