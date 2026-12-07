import Submission.Lib.ModTwoCech
import Submission.Lib.SmoothGoodCover

theorem Submission.Weinstein.finiteGoodOpenRefinement :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M]
      [I.Boundaryless] (U : Submission.Lib.ModTwoCech.Cover M),
      ∃ (V : Submission.Lib.ModTwoCech.Cover M) (r : Fin V.size → Fin U.size),
        (∀ i, V.patch i ⊆ U.patch (r i)) ∧ Submission.Lib.ModTwoCech.Cover.IsGood V := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ U
  exact Submission.Lib.SmoothGoodCover.exists_good_refinement I U
