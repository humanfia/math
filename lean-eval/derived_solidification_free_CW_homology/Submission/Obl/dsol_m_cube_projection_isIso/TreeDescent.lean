import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_m_cube_projection_isIso.Tree
import Submission.Obl.dsol_m_cube_projection_isIso.FreeDescent

/-!
# `ℤ[ℕ∪∞] ⟶ ℤ[tree]/ℤ[ends]`

The projection `treeProj : tree ⟶ ℕ∪∞` is surjective and injective away from the ends, so the
quotient map `ℤ[tree] ⟶ ℤ[tree]/ℤ[cantor]` descends along `ℤ[treeProj]` (`treeDesc`). It sends
the `n`-th finite point of `ℕ∪∞` to the class of the `n`-th node and kills `∞`.
-/

open CategoryTheory Limits OnePoint LightProfinite LightCondensed
  LightCondensed.Solid.ProjectiveGeneratorProof

namespace Submission.Obl.dsol_m_cube_projection_isIso

/-- The free light condensed abelian group on a light profinite set, as a functor. -/
noncomputable abbrev freeLP : LightProfinite.{0} ⥤ LightCondAb := lightProfiniteToLightCondSet ⋙ free ℤ

/-- The quotient `ℤ[tree]/ℤ[cantor]`. -/
noncomputable def treeQuot : LightCondAb := cokernel (freeLP.map cantorIncl)

/-- The projection `ℤ[tree] ⟶ ℤ[tree]/ℤ[cantor]`. -/
noncomputable def treeQuotπ : freeLP.obj tree ⟶ treeQuot := cokernel.π _

@[reassoc (attr := simp)]
lemma cantorIncl_treeQuotπ : freeLP.map cantorIncl ≫ treeQuotπ = 0 := cokernel.condition _

/-- The kernel pair of `treeProj`. -/
noncomputable abbrev treeKer : LightProfinite.{0} := CompHausLike.pullback treeProj treeProj

/-- The diagonal part of the kernel pair. -/
def treeKerDiag : Set treeKer :=
  {z | CompHausLike.pullback.fst treeProj treeProj z = CompHausLike.pullback.snd treeProj treeProj z}

/-- The part of the kernel pair over `∞`. -/
def treeKerInfty : Set treeKer :=
  {z | treeProj (CompHausLike.pullback.fst treeProj treeProj z) = (∞ : OnePoint ℕ)}

lemma isClosed_treeKerDiag : IsClosed treeKerDiag :=
  isClosed_eq (CompHausLike.pullback.fst treeProj treeProj).hom.hom.continuous
    (CompHausLike.pullback.snd treeProj treeProj).hom.hom.continuous

lemma isClosed_treeKerInfty : IsClosed treeKerInfty :=
  isClosed_eq ((treeProj.hom.hom.continuous).comp
    (CompHausLike.pullback.fst treeProj treeProj).hom.hom.continuous) continuous_const

/-- The two closed pieces of the kernel pair. -/
def treeKerPiece : Fin 2 → Set treeKer := ![treeKerDiag, treeKerInfty]

lemma isClosed_treeKerPiece (i : Fin 2) : IsClosed (treeKerPiece i) := by
  fin_cases i
  · exact isClosed_treeKerDiag
  · exact isClosed_treeKerInfty

lemma treeKerPiece_cover (z : treeKer) : ∃ i, z ∈ treeKerPiece i := by
  obtain ⟨⟨x, y⟩, h⟩ := z
  rcases treeProj_eq x y h with hxy | hx
  · exact ⟨0, show _ ∈ treeKerDiag from hxy⟩
  · exact ⟨1, show _ ∈ treeKerInfty from hx⟩

/-- The ends component of a tree point. -/
noncomputable def treeEnd : tree ⟶ cantor :=
  ConcreteCategory.ofHom ⟨fun p => ((p : treeSet).1.2 : ℕ → Bool),
    continuous_snd.comp continuous_treeVal⟩

lemma treeQuot_kernel_pair :
    freeLP.map (CompHausLike.pullback.fst treeProj treeProj) ≫ treeQuotπ =
      freeLP.map (CompHausLike.pullback.snd treeProj treeProj) ≫ treeQuotπ := by
  let V : Fin 2 → LightProfinite.{0} := fun i =>
    LightCondAb.closedSubLightProfinite (treeKerPiece i) (isClosed_treeKerPiece i)
  let ιV : (i : Fin 2) → V i ⟶ treeKer := fun i =>
    LightCondAb.closedSubLightProfiniteι (treeKerPiece i) (isClosed_treeKerPiece i)
  apply free_hom_ext_of_finite_cover V ιV
  · intro z
    obtain ⟨i, hi⟩ := treeKerPiece_cover z
    exact ⟨i, ⟨z, hi⟩, rfl⟩
  · intro i
    simp only [freeLP, Functor.comp_map]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp_assoc, ← Functor.map_comp]
    fin_cases i
    · have hD : ιV 0 ≫ CompHausLike.pullback.fst treeProj treeProj =
          ιV 0 ≫ CompHausLike.pullback.snd treeProj treeProj := by
        ext ⟨z, hz⟩
        exact hz
      simp only [Fin.zero_eta, Fin.isValue] at hD ⊢
      rw [hD]
    · have h1 : ιV 1 ≫ CompHausLike.pullback.fst treeProj treeProj =
          (ιV 1 ≫ CompHausLike.pullback.fst treeProj treeProj ≫ treeEnd) ≫ cantorIncl := by
        ext ⟨z, hz⟩
        exact eq_cantorIncl_of_proj _ hz
      have h2 : ιV 1 ≫ CompHausLike.pullback.snd treeProj treeProj =
          (ιV 1 ≫ CompHausLike.pullback.snd treeProj treeProj ≫ treeEnd) ≫ cantorIncl := by
        ext ⟨z, hz⟩
        obtain ⟨⟨x, y⟩, hxy⟩ := z
        exact eq_cantorIncl_of_proj _ (hxy ▸ hz)
      simp only [Fin.mk_one, Fin.isValue] at h1 h2 ⊢
      rw [h1, h2]
      have h3 := cantorIncl_treeQuotπ
      simp only [freeLP, Functor.comp_map] at h3
      simp only [Functor.map_comp, Category.assoc, h3, comp_zero]

lemma exists_treeDesc : ∃ j : freeLP.obj ℕ∪{∞} ⟶ treeQuot, freeLP.map treeProj ≫ j = treeQuotπ := by
  haveI : EffectiveEpi treeProj :=
    (LightProfinite.effectiveEpi_iff_surjective _).mpr treeProj_surjective
  exact free_desc treeProj (CompHausLike.pullback.cone treeProj treeProj)
    (CompHausLike.pullback.isLimit treeProj treeProj) treeQuotπ treeQuot_kernel_pair

/-- The descended map `ℤ[ℕ∪∞] ⟶ ℤ[tree]/ℤ[cantor]`. -/
noncomputable def treeDesc : freeLP.obj ℕ∪{∞} ⟶ treeQuot := Classical.choose exists_treeDesc

@[reassoc (attr := simp)]
lemma treeProj_treeDesc : freeLP.map treeProj ≫ treeDesc = treeQuotπ :=
  Classical.choose_spec exists_treeDesc

lemma P_map_treeDesc : P_map ≫ treeDesc = 0 := by
  let c0 : ptLP ⟶ cantor := ConcreteCategory.ofHom ⟨fun _ => fun _ => false, continuous_const⟩
  have h : LightCondensed.ι = c0 ≫ cantorIncl ≫ treeProj := by
    ext x
    rfl
  change freeLP.map LightCondensed.ι ≫ treeDesc = 0
  rw [h, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, treeProj_treeDesc,
    cantorIncl_treeQuotπ, comp_zero]

end Submission.Obl.dsol_m_cube_projection_isIso
