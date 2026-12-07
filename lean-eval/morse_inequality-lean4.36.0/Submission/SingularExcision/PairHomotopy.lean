import Submission.SingularExcision.CriticalCells

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Submission.RelativeSingular

noncomputable def homotopyEquivAbsoluteHomologyIso
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    AbsoluteSingularHomology (TopCat.of X) n ≅
      AbsoluteSingularHomology (TopCat.of Y) n where
  hom := absoluteHomologyMap (TopCat.ofHom e.toFun) n
  inv := absoluteHomologyMap (TopCat.ofHom e.invFun) n
  hom_inv_id := by
    let H : TopCat.Homotopy
        (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 _) :=
      Classical.choice e.left_inv
    change HomologicalComplex.homologyMap
        (realSingularChainMap (TopCat.ofHom e.toFun)) n ≫
      HomologicalComplex.homologyMap
        (realSingularChainMap (TopCat.ofHom e.invFun)) n = 𝟙 _
    rw [← HomologicalComplex.homologyMap_comp,
      ← RealSingularChainFunctor.map_comp]
    simpa using TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      H (ModuleCat.of ℝ ℝ) n
  inv_hom_id := by
    let H : TopCat.Homotopy
        (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 _) :=
      Classical.choice e.right_inv
    change HomologicalComplex.homologyMap
        (realSingularChainMap (TopCat.ofHom e.invFun)) n ≫
      HomologicalComplex.homologyMap
        (realSingularChainMap (TopCat.ofHom e.toFun)) n = 𝟙 _
    rw [← HomologicalComplex.homologyMap_comp,
      ← RealSingularChainFunctor.map_comp]
    simpa using TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      H (ModuleCat.of ℝ ℝ) n

noncomputable instance homotopyEquiv_pairChainMap_quasiIso
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    QuasiIso (realSingularChainMap (TopCat.ofHom e.toFun)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (homotopyEquivAbsoluteHomologyIso e n).isIso_hom

lemma relativeChainMap_quasiIso_of_pair_components
    {X Y : TopPair} (φ : X ⟶ Y)
    [QuasiIso (pairSubspaceChainMap φ)]
    [QuasiIso (pairTotalChainMap φ)] :
    QuasiIso (relativeChainMap φ) := by
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃
    (relativeShortComplexMap φ) (relativeShortExact X) (relativeShortExact Y)
    (by change QuasiIso (pairSubspaceChainMap φ); infer_instance)
    (by change QuasiIso (pairTotalChainMap φ); infer_instance)

noncomputable def relativeHomologyIsoOfPairComponents
    {X Y : TopPair} (φ : X ⟶ Y)
    [QuasiIso (pairSubspaceChainMap φ)]
    [QuasiIso (pairTotalChainMap φ)] (n : ℕ) :
    RelativeSingularHomology X n ≅ RelativeSingularHomology Y n := by
  letI : QuasiIso (relativeChainMap φ) :=
    relativeChainMap_quasiIso_of_pair_components φ
  haveI : QuasiIsoAt (relativeChainMap φ) n :=
    (quasiIso_iff (relativeChainMap φ)).mp inferInstance n
  haveI : IsIso (HomologicalComplex.homologyMap (relativeChainMap φ) n) :=
    (quasiIsoAt_iff_isIso_homologyMap (relativeChainMap φ) n).mp inferInstance
  exact asIso (HomologicalComplex.homologyMap (relativeChainMap φ) n)

end

end Submission.SingularExcision
