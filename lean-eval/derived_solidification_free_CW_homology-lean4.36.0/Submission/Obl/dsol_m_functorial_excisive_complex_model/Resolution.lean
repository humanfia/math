import Submission.Obl.dsol_gen_free_resolution.Resolution
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Functor

namespace Submission.Obl.dsol_m_functorial_excisive_complex_model

open Submission.Obl.dsol_gen_free_resolution

local instance : HasColimitsOfSize.{0, 0} LightCondAb :=
  Sheaf.instHasColimitsOfSize

local instance {J : Type} [SmallCategory J] (F : J ⥤ LightCondAb) : HasColimit F := by
  let : HasColimitsOfShape J LightCondAb := HasColimitsOfSize.has_colimits_of_shape J
  exact HasColimitsOfShape.has_colimit F

/-- The free cover sends a section to its image, without making choices of lifts. -/
def coverMap {M N : LightCondAb} (f : M ⟶ N) : freeCover M ⟶ freeCover N :=
  Sigma.desc fun j ↦ Sigma.ι (coverFamily N) ⟨j.1, f.hom.app _ j.2⟩

@[reassoc (attr := simp)]
lemma coverMap_ι {M N : LightCondAb} (f : M ⟶ N) (j : CoverIndex M) :
    Sigma.ι (coverFamily M) j ≫ coverMap f =
      Sigma.ι (coverFamily N) ⟨j.1, f.hom.app _ j.2⟩ := by
  simp [coverMap]

/-- A strictly functorial free cover of every light condensed group. -/
def coverFunctor : LightCondAb ⥤ LightCondAb where
  obj := freeCover
  map := coverMap
  map_id M := by
    apply Sigma.hom_ext
    intro j
    simp only [coverMap_ι]
    cases j
    rfl
  map_comp f g := by
    apply Sigma.hom_ext
    intro j
    simp

/-- The free cover comes with its natural augmentation. -/
def coverπ : coverFunctor ⟶ 𝟭 LightCondAb where
  app := freeCoverπ
  naturality {M N} f := by
    apply Sigma.hom_ext
    intro j
    delta freeCoverπ
    simp only [coverFunctor, coverMap_ι_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
    apply (freeYonedaEquiv (testObject j.1) N).injective
    simp [freeYonedaEquiv_comp]

def freeLeftResolution : Abelian.LeftResolution (𝟭 LightCondAb) where
  F := coverFunctor
  π := coverπ
  epi_π_app := freeCoverπ_epi

/-- The strict resolution functor, in nonnegative chain degrees. -/
abbrev chainResolutionFunctor : LightCondAb ⥤ ChainComplex LightCondAb ℕ :=
  freeLeftResolution.chainComplexFunctor

/-- The natural map from the resolution to the complex in degree zero. -/
def chainAugmentation : chainResolutionFunctor ⟶ ChainComplex.single₀ LightCondAb where
  app M := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨(freeLeftResolution.chainComplexXZeroIso M).hom ≫ freeCoverπ M, by
      have h := freeLeftResolution.map_chainComplex_d_1_0 M
      dsimp only [Functor.id_map] at h
      change (freeLeftResolution.chainComplex M).d 1 0 ≫
        (freeLeftResolution.chainComplexXZeroIso M).hom ≫ freeCoverπ M = 0
      rw [h]
      simp [freeLeftResolution, coverπ]⟩
  naturality {M N} f := by
    apply (ChainComplex.toSingle₀Equiv _ _).injective
    apply Subtype.ext
    change (chainResolutionFunctor.map f).f 0 ≫
      ((freeLeftResolution.chainComplexXZeroIso N).hom ≫ freeCoverπ N) =
      ((freeLeftResolution.chainComplexXZeroIso M).hom ≫ freeCoverπ M) ≫ f
    delta chainResolutionFunctor Abelian.LeftResolution.chainComplexFunctor
    simpa [freeLeftResolution, coverπ, coverFunctor, Category.assoc] using coverπ.naturality f

lemma chainResolution_free (M : LightCondAb) (n : ℕ) :
    FreeCoproduct ((chainResolutionFunctor.obj M).X n) := by
  obtain _ | _ | n := n
  · exact (freeCover_freeCoproduct M).of_iso
      (freeLeftResolution.chainComplexXZeroIso M).symm
  · exact (freeCover_freeCoproduct _).of_iso
      (freeLeftResolution.chainComplexXOneIso M).symm
  · exact (freeCover_freeCoproduct _).of_iso
      (freeLeftResolution.chainComplexXIso M n).symm

lemma chainAugmentation_quasiIso (M : LightCondAb) :
    QuasiIso (chainAugmentation.app M) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · dsimp
      refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
        ⟨exact_kernelFreeDifferential (freeCoverπ M), freeCoverπ_epi M⟩
      refine ShortComplex.isoMk (freeLeftResolution.chainComplexXOneIso M)
        (freeLeftResolution.chainComplexXZeroIso M) (Iso.refl _) ?_ ?_
      · have h := freeLeftResolution.map_chainComplex_d_1_0 M
        dsimp only [Functor.id_map] at h
        rw [← cancel_mono (freeLeftResolution.chainComplexXZeroIso M).inv]
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        delta chainResolutionFunctor Abelian.LeftResolution.chainComplexFunctor
        delta kernelFreeDifferential
        simpa [freeLeftResolution, coverπ, Category.assoc] using h.symm
      · simp [chainAugmentation]
    · change (chainResolutionFunctor.obj M).d 0 0 = 0
      exact (chainResolutionFunctor.obj M).shape 0 0 (by simp)
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · exact freeLeftResolution.exactAt_map_chainComplex_succ M n
    · apply ChainComplex.exactAt_succ_single_obj

/-- Reindex the resolution in cohomological degrees zero and below. -/
abbrev resolutionFunctor : LightCondAb ⥤ CochainComplex LightCondAb ℤ :=
  chainResolutionFunctor ⋙ ComplexShape.embeddingDownNat.extendFunctor LightCondAb

/-- Extension by zero identifies the two single-degree functors naturally. -/
def extendSingleZeroIso :
    ChainComplex.single₀ LightCondAb ⋙
      ComplexShape.embeddingDownNat.extendFunctor LightCondAb ≅
        CochainComplex.singleFunctor LightCondAb 0 :=
  NatIso.ofComponents (fun M ↦ extendSingleIso _ M 0 0 (by simp)) (by
    intro M N f
    apply HomologicalComplex.Hom.ext
    funext n
    by_cases hn : n = 0
    · subst n
      simp [CochainComplex.singleFunctor, single_map_f_self, extendSingleIso_hom_f, extendMap_f _ _ (show
        ComplexShape.embeddingDownNat.f 0 = 0 by simp)]
    · exact (isZero_single_obj_X (.up ℤ) 0 N n hn).eq_of_tgt _ _)

/-- The augmentation is natural before taking any localization. -/
def resolutionπ : resolutionFunctor ⟶ CochainComplex.singleFunctor LightCondAb 0 :=
  whiskerRight chainAugmentation _ ≫ extendSingleZeroIso.hom

lemma resolutionπ_quasiIso (M : LightCondAb) : QuasiIso (resolutionπ.app M) := by
  have := chainAugmentation_quasiIso M
  dsimp [resolutionπ]
  infer_instance

lemma resolution_strictlyLE (M : LightCondAb) :
    CochainComplex.IsStrictlyLE (resolutionFunctor.obj M) 0 := by
  change CochainComplex.IsStrictlyLE
    ((chainResolutionFunctor.obj M).extend ComplexShape.embeddingDownNat) 0
  infer_instance

lemma resolution_free (M : LightCondAb) (n : ℤ) :
    FreeCoproduct ((resolutionFunctor.obj M).X n) := by
  classical
  by_cases hn : ∃ i : ℕ, ComplexShape.embeddingDownNat.f i = n
  · obtain ⟨i, hi⟩ := hn
    exact (chainResolution_free M i).of_iso
      ((chainResolutionFunctor.obj M).extendXIso ComplexShape.embeddingDownNat hi).symm
  · exact freeCoproduct_of_isZero
      ((chainResolutionFunctor.obj M).isZero_extend_X ComplexShape.embeddingDownNat n
        (by simpa only [not_exists] using hn))

end Submission.Obl.dsol_m_functorial_excisive_complex_model
