import Submission.Lib.HS304CharacterGeometry.Basic
import Submission.Lib.HS304TestTopology.OpenRestriction
import Submission.Obl.hs304_compact_source_germ_calculus.TestSpaces

/-! A neighbourhood in a Euclidean chart contains an actual smaller ball. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

variable {d : ℕ}

/-- The actual inclusion between two specified Euclidean open test spaces. -/
def euclideanOpenInclusion
    (U V : Opens (EuclideanSpace ℝ (Fin d))) (hVU : V ≤ U) :
    C((TestSpace.euclideanOpen d V).top, (TestSpace.euclideanOpen d U).top) :=
  ⟨Set.inclusion hVU, continuous_inclusion hVU⟩

theorem euclideanOpenInclusion_open
    (U V : Opens (EuclideanSpace ℝ (Fin d))) (hVU : V ≤ U) :
    IsOpenEmbedding (euclideanOpenInclusion U V hVU) :=
  IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal
    V.isOpen.isOpenEmbedding_subtypeVal

/-- An arbitrary neighbourhood of a point of an open Euclidean test space
contains a positive-radius ball, with its literal inclusion into that test. -/
theorem exists_ball_refinement
    (U : Opens (EuclideanSpace ℝ (Fin d))) (N : Opens (TestSpace.euclideanOpen d U).top)
    (x : (TestSpace.euclideanOpen d U).top) (hx : x ∈ N) :
    ∃ (r : ℝ) (_hr : 0 < r)
      (hVU : (⟨Metric.ball x.val r, Metric.isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin d))) ≤ U),
      Set.range (euclideanOpenInclusion U ⟨Metric.ball x.val r, Metric.isOpen_ball⟩ hVU) ⊆ N := by
  let O : Set (EuclideanSpace ℝ (Fin d)) := (Subtype.val : U → _) '' (N : Set (TestSpace.euclideanOpen d U).top)
  have hO : IsOpen O := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ N.isOpen
  have hxO : x.val ∈ O := ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO x.val hxO
  have hVU : (⟨Metric.ball x.val r, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin d))) ≤ U := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hball hy
    exact z.property
  refine ⟨r, hr, hVU, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hball y.property
  exact (show z = euclideanOpenInclusion U _ hVU y from Subtype.ext hzy) ▸ hz

/-- The inclusion of a neighbourhood, retaining its specified actual test space. -/
def neighbourhoodInclusion (X : TestSpace) (N : Opens X.top) :
    C((openSpace X N).top, X.top) :=
  Submission.Obl.hs304_compact_source_germ_calculus.openTestInclusion X N

theorem neighbourhoodInclusion_open (X : TestSpace) (N : Opens X.top) :
    IsOpenEmbedding (neighbourhoodInclusion X N) :=
  Submission.Obl.hs304_compact_source_germ_calculus.openTestInclusion_isOpenEmbedding X N

/-- Factor a map whose range lies in a specified open neighbourhood. -/
def neighbourhoodFactor {X V : TestSpace} (N : Opens X.top)
    (i : C(V.top, X.top)) (hN : Set.range i ⊆ N) :
    C(V.top, (openSpace X N).top) :=
  ⟨fun y => ⟨i y, hN ⟨y, rfl⟩⟩, i.continuous.subtype_mk _⟩

theorem neighbourhoodFactor_open {X V : TestSpace} (N : Opens X.top)
    (i : C(V.top, X.top)) (hN : Set.range i ⊆ N) (hi : IsOpenEmbedding i) :
    IsOpenEmbedding (neighbourhoodFactor N i hN) :=
  IsOpenEmbedding.of_comp _ (neighbourhoodInclusion_open X N) hi

@[simp] theorem neighbourhoodInclusion_comp_factor {X V : TestSpace} (N : Opens X.top)
    (i : C(V.top, X.top)) (hN : Set.range i ⊆ N) :
    (neighbourhoodInclusion X N).comp (neighbourhoodFactor N i hN) = i := rfl

/-- Composing a smaller open chart with the original chart retains its
open embedding and has image contained in that of the original chart. -/
theorem chart_comp_range {X U V : TestSpace} (k : C(U.top, X.top))
    (hk : IsOpenEmbedding k) (i : C(V.top, U.top)) (hi : IsOpenEmbedding i) :
    IsOpenEmbedding (k.comp i) ∧ Set.range (k.comp i) ⊆ Set.range k := by
  refine ⟨hk.comp hi, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨i y, rfl⟩

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
