module

-- Adapted from: here:o087
-- Original proof by session x0309, commit 8491c96.

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.RingTheory.Finiteness.Cardinality

public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace Submission.Lib.HS304FiniteResolutions

open CategoryTheory

variable (R : Type) [CommRing R] [IsNoetherianRing R]

/-- The usual inclusion of finitely generated modules into all modules. -/
abbrev fgForget : FGModuleCat.{0} R ⥤ ModuleCat.{0} R :=
  forget₂ (FGModuleCat R) (ModuleCat R)

/-- A projective module remains projective within the category of finite modules. -/
theorem fg_projective_of_underlying (P : FGModuleCat.{0} R) [Projective P.obj] :
    Projective P where
  factors {E X} f e _ := by
    have : Epi e.hom := inferInstanceAs (Epi ((fgForget R).map e))
    obtain ⟨g, hg⟩ := Projective.factors f.hom e.hom
    refine ⟨⟨g⟩, ?_⟩
    exact (fgForget R).map_injective hg

/-- Finite free covers give enough projectives in the category of finite modules. -/
theorem fg_enoughProjectives : EnoughProjectives (FGModuleCat.{0} R) where
  presentation M := by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
    have : Epi (ModuleCat.ofHom f) := (ModuleCat.epi_iff_surjective _).mpr hf
    refine ⟨{
      p := FGModuleCat.of R (Fin n → R)
      projective := fg_projective_of_underlying R _
      f := FGModuleCat.ofHom f
      epi := ?_
    }⟩
    exact (fgForget R).epi_of_epi_map (show Epi ((fgForget R).map (FGModuleCat.ofHom f)) from by
      change Epi (ModuleCat.ofHom f)
      infer_instance)

/-- A projective finite module is a retract of a finite free module, so the
inclusion into all modules preserves projectives. -/
theorem fgForget_preservesProjectiveObjects :
    (fgForget R).PreservesProjectiveObjects where
  projective_obj {P} hP := by
    let := hP
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R P
    let Q : FGModuleCat R := FGModuleCat.of R (Fin n → R)
    let cover : Q ⟶ P := FGModuleCat.ofHom f
    have : Epi (ModuleCat.ofHom f) := (ModuleCat.epi_iff_surjective _).mpr hf
    have : Epi cover := (fgForget R).epi_of_epi_map (show Epi ((fgForget R).map cover) from by
      change Epi (ModuleCat.ofHom f)
      infer_instance)
    let sectionMap : P ⟶ Q := Projective.factorThru (𝟙 P) cover
    have hsection : sectionMap ≫ cover = 𝟙 P := Projective.factorThru_comp (𝟙 P) cover
    have hret : Retract P.obj Q.obj := {
      i := sectionMap.hom
      r := cover.hom
      retract := by
        have h := congrArg (fun g : P ⟶ P => (fgForget R).map g) hsection
        exact h
    }
    exact hret.projective

/-- A finite module over a Noetherian ring has a resolution by finite projective modules. -/
def finiteProjectiveResolution (M : ModuleCat.{0} R) [Module.Finite R M] :
    ProjectiveResolution M := by
  letI := fg_enoughProjectives R
  letI := fgForget_preservesProjectiveObjects R
  let Mf : FGModuleCat R := ⟨M, show Module.Finite R M from inferInstance⟩
  exact (fgForget R).mapProjectiveResolution (ProjectiveResolution.of Mf)

/-- Every term of the chosen projective resolution is finite over the ring. -/
theorem finiteProjectiveResolution_finite (M : ModuleCat.{0} R) [Module.Finite R M] (n : ℕ) :
    Module.Finite R ((finiteProjectiveResolution R M).complex.X n) := by
  letI := fg_enoughProjectives R
  letI := fgForget_preservesProjectiveObjects R
  change Module.Finite R (((ProjectiveResolution.of
    (⟨M, show Module.Finite R M from inferInstance⟩ : FGModuleCat R)).complex.X n).obj)
  infer_instance

end Submission.Lib.HS304FiniteResolutions
