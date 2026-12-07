-- Adapted from this LOT tree, o098/x0233 at 5ba9177, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/LevelCrossings/SectionEquations.lean.
-- Adapted from this tree, o097/x0221, NodalCurve/SectionEquations.lean at 8059307.
import Submission.Lib.CurvePicardDiagonal.UniversalClass
import Submission.Lib.CuspDivisorFiber
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.SectionEquations
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.CurvePicardDiagonal
open Submission.Lib.GeometricDivisors
open Submission.Lib.CuspDivisorFiber (pullSection_fst)
open Scheme.IdealSheafData
universe u
noncomputable section
variable {S T X Y : Scheme.{u}}
theorem generator_comap (g : X ⟶ Y) (I : Y.IdealSheafData) (x : X)
    (h : HasGeneratorAt I (g x)) : HasGeneratorAt (I.comap g) x := by
  obtain ⟨U,hx,a,ha⟩ := h
  refine ⟨g ⁻¹ᵁ U,hx,g.app U a,fun y hy ↦ ?_⟩
  rw [stalkIdeal_comap,ha (g y) hy,Ideal.map_span,Set.image_singleton]
  exact congrArg (fun t ↦ Ideal.span {t}) (g.germ_stalkMap_apply U y hy a)
private def sectionGraph (f : X ⟶ S) (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) : X ⟶ pullback f f :=
  pullback.lift (𝟙 X) (f ≫ s) (by rw [Category.id_comp,Category.assoc,hs,Category.comp_id])
private theorem section_square (f : X ⟶ S) (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) :
    IsPullback s s (sectionGraph f s hs) (pullback.diagonal f) := by
  have hg₁ : sectionGraph f s hs ≫ pullback.fst f f = 𝟙 X := pullback.lift_fst ..
  have hg₂ : sectionGraph f s hs ≫ pullback.snd f f = f ≫ s := pullback.lift_snd ..
  refine ⟨⟨pullback.hom_ext ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun t ↦ t.fst ≫ f) ?_ ?_ ?_⟩⟩
  · simp [sectionGraph]
  · simp only [Category.assoc,hg₂,pullback.diagonal_snd,Category.comp_id]
    rw [← Category.assoc,hs,Category.id_comp]
  · intro t
    have h₁ := congrArg (· ≫ pullback.fst f f) t.condition
    have h₂ := congrArg (· ≫ pullback.snd f f) t.condition
    simp only [Category.assoc,hg₁,pullback.diagonal_fst,Category.comp_id] at h₁
    simp only [Category.assoc,hg₂,pullback.diagonal_snd,Category.comp_id] at h₂
    exact (Category.assoc ..).trans (h₂.trans h₁.symm)
  · intro t
    have h₂ := congrArg (· ≫ pullback.snd f f) t.condition
    simpa only [Category.assoc,hg₂,pullback.diagonal_snd,Category.comp_id] using h₂
  · intro t l h₁ _
    rw [← h₁,Category.assoc,hs,Category.comp_id]
private theorem generator_of_smooth (f : X ⟶ S) [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) (x : X) : HasGeneratorAt s.ker x := by
  rw [← ker_comap_of_isPullback (section_square f s hs)]
  exact generator_comap (sectionGraph f s hs) _ x (diagonal_hasGeneratorAt f _)
/-- A section lying in a smooth relative curve inside a separated scheme is
locally principal on the entire scheme. -/
theorem generator_on_open (f : X ⟶ S) [IsSeparated f] (s : S ⟶ X) (hs : s ≫ f = 𝟙 _)
    (U : X.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ f)] (hU : Set.range s ⊆ U)
    (x : X) : HasGeneratorAt s.ker x := by
  have : IsClosedImmersion (s ≫ f) := hs ▸ inferInstanceAs (IsClosedImmersion (𝟙 S))
  have : IsClosedImmersion s := .of_comp s f
  by_cases h : x ∈ Set.range s
  · obtain ⟨z,rfl⟩ := h
    let hU' : Set.range s ⊆ Set.range U.ι := U.range_ι ▸ hU
    let t := IsOpenImmersion.lift U.ι s hU'
    have ht : t ≫ U.ι = s := IsOpenImmersion.lift_fac ..
    have hw : t ≫ U.ι ≫ f = 𝟙 S := by rw [← Category.assoc, ht, hs]
    have sq : IsPullback t (𝟙 S) U.ι s := IsPullback.of_vert_isIso_mono ⟨ht.trans (Category.id_comp s).symm⟩
    have hg := generator_of_smooth (U.ι ≫ f) t hw (t z)
    rw [← ker_comap_of_isPullback sq] at hg
    exact (congrArg (fun a : S ⟶ X ↦ a z) ht) ▸ hasGeneratorAt_of_openImmersion U.ι s.ker _ hg
  · apply hasGeneratorAt_of_notMem
    change x ∉ (s.ker.support : Set X)
    rwa [Scheme.Hom.support_ker,s.isClosedEmbedding.isClosed_range.closure_eq]
/-- The ideal of a section commutes scheme-theoretically with an arbitrary
change of base. -/
theorem section_baseChange {C : Over S} [IsSeparated C.hom] (s : Over.mk (𝟙 S) ⟶ C) (j : T ⟶ S) :
    s.left.ker.comap (pullback.fst C.hom j) = (pullSection j s).left.ker := by
  have hs : s.left ≫ C.hom = 𝟙 S := s.w
  have : IsClosedImmersion (s.left ≫ C.hom) := (congrArg (fun f : S ⟶ S ↦ IsClosedImmersion f) hs).mpr inferInstance
  have : IsClosedImmersion s.left := .of_comp s.left C.hom
  apply ker_comap_of_isPullback (g := j)
  let t : T ⟶ pullback C.hom j := (pullSection j s).left
  have ht : t ≫ pullback.fst C.hom j = j ≫ s.left := pullSection_fst j s
  have hb : t ≫ pullback.snd C.hom j = 𝟙 T := (pullSection j s).w
  have base (c : PullbackCone (pullback.fst C.hom j) s.left) :
      (c.fst ≫ pullback.snd C.hom j) ≫ j = c.snd := by
    rw [Category.assoc,← pullback.condition,← Category.assoc,c.condition,Category.assoc,hs]
    exact Category.comp_id _
  change IsPullback t j _ _
  refine ⟨⟨ht⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ c.fst ≫ pullback.snd C.hom j) ?_ base ?_⟩⟩
  · intro c
    apply pullback.hom_ext
    · rw [Category.assoc,ht,← Category.assoc _ j,base,c.condition]
    · rw [Category.assoc,hb,Category.comp_id]
  · intro c l h₁ _
    rw [← h₁,Category.assoc,hb,Category.comp_id]
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.SectionEquations
