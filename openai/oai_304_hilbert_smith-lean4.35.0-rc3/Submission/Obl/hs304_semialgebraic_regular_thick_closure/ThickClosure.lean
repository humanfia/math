import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_semialgebraic_regular_thick_closure.Regularity
import Submission.Obl.hs304_semialgebraic_regular_thick_closure.Conversion

/-!
# The thick closure of generic finite constant cohomology

If every semialgebraic generator on the sphere `S^d` has bounded finite constant
cohomology on some chart ball inside every nonempty open set, then every finite
family of objects of the semialgebraic thick envelope has bounded finite constant
cohomology on one common chart ball. The chart balls are images of Euclidean balls
under actual open embeddings; those inside a given open set are supplied by the
hypothesis itself, applied to the zero generator.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_regular_thick_closure

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open scoped ZeroObject

noncomputable section

local instance thickClosureDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The Euclidean ball test space. -/
abbrev ballSpace (d : ℕ) (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) : TestSpace :=
  TestSpace.euclideanOpen d ⟨Metric.ball center radius, Metric.isOpen_ball⟩

/-- The frozen regularity data on the chart `i`. -/
def BallData {d : ℕ} {center : EuclideanSpace ℝ (Fin d)} {radius : ℝ}
    (i : C((ballSpace d center radius).top, (TestSpace.sphere d).top))
    (hi : Topology.IsOpenEmbedding i) (A : Ambient (TestSpace.sphere d).top) : Prop :=
  (∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r →
    IsZero ((openSheafRestriction i hi).obj (cohomologySheaf _ A r))) ∧
  ∀ r : ℤ, ∃ V : FGModuleCat.{0} ℝ,
    Nonempty (((openSheafRestriction i hi).obj (cohomologySheaf _ A r)) ≅
      (constantSheaf (Opens.grothendieckTopology (ballSpace d center radius).top)
        (ModuleCat.{0} ℝ)).obj ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V))

/-- The frozen regularity data is regularity on the image of the chart. -/
theorem ballData_iff {d : ℕ} {center : EuclideanSpace ℝ (Fin d)} {radius : ℝ}
    (i : C((ballSpace d center radius).top, (TestSpace.sphere d).top))
    (hi : Topology.IsOpenEmbedding i) (A : Ambient (TestSpace.sphere d).top) :
    BallData i hi A ↔ RegOn A (imageOpen i hi ⊤) := by
  constructor
  · rintro ⟨⟨a, b, hab⟩, hc⟩
    refine ⟨⟨a, b, fun r hr => (isZero_pullback_iff i hi _).mp (hab r hr)⟩, fun r => ?_⟩
    obtain ⟨V, ⟨e⟩⟩ := hc r
    have : Module.Finite ℝ ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V) := V.2
    exact (isConstOn_pullback_iff i hi _).mp ((isConstOn_constSheaf _).ofIso e.symm)
  · rintro ⟨⟨a, b, hab⟩, hc⟩
    refine ⟨⟨a, b, fun r hr => (isZero_pullback_iff i hi _).mpr (hab r hr)⟩, fun r => ?_⟩
    obtain ⟨ι, _, s, hs⟩ := (isConstOn_pullback_iff i hi _).mpr (hc r)
    exact ⟨FGModuleCat.of ℝ (ι → ℝ), nonempty_iso_constSheaf _ s hs⟩

theorem imageOpen_top_coe {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : ((imageOpen i hi ⊤ : Opens X.top) : Set X.top) =
      Set.range i := by
  ext x
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, Set.mem_univ _, rfl⟩

/-- The images of chart balls. -/
def chartBalls (d : ℕ) : Set (Opens (TestSpace.sphere d).top) :=
  {W | ∃ (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) (_ : 0 < radius)
    (i : C((ballSpace d center radius).top, (TestSpace.sphere d).top))
    (hi : Topology.IsOpenEmbedding i), W = imageOpen i hi ⊤}

theorem chartBalls_nonempty (d : ℕ) :
    ∀ W ∈ chartBalls d, (W : Set (TestSpace.sphere d).top).Nonempty := by
  rintro _ ⟨center, radius, hr, i, hi, rfl⟩
  exact ⟨i ⟨center, Metric.mem_ball_self hr⟩, ⟨_, Set.mem_univ _, rfl⟩⟩

theorem chartBalls_preconnected (d : ℕ) :
    ∀ W ∈ chartBalls d, _root_.IsPreconnected (W : Set (TestSpace.sphere d).top) := by
  rintro _ ⟨center, radius, hr, i, hi, rfl⟩
  rw [imageOpen_top_coe]
  have hball : _root_.IsPreconnected (Metric.ball center radius) :=
    (convex_ball center radius).isPreconnected
  have : PreconnectedSpace (ballSpace d center radius).top :=
    Subtype.preconnectedSpace hball
  rw [← Set.image_univ]
  exact isPreconnected_univ.image _ i.continuous.continuousOn

/-- The frozen generator hypothesis. -/
def GeneratorHypothesis (d : ℕ) : Prop :=
  ∀ A : Ambient (TestSpace.sphere d).top, semialgebraicGenerators d A →
    ∀ V : Set (TestSpace.sphere d).top, IsOpen V → V.Nonempty →
      ∃ (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) (_hr : 0 < radius)
        (i : C((ballSpace d center radius).top, (TestSpace.sphere d).top))
        (hi : Topology.IsOpenEmbedding i), Set.range i ⊆ V ∧ BallData i hi A

/-- The chart balls form a ball family once the zero generator is regular inside every
nonempty open set. -/
def chartBallFamily (d : ℕ) (hgen : GeneratorHypothesis d) :
    BallFamily (TestSpace.sphere d).top where
  balls := chartBalls d
  nonempty := chartBalls_nonempty d
  preconnected := chartBalls_preconnected d
  exists_le V hV := by
    obtain ⟨center, radius, hr, i, hi, hrange, -⟩ :=
      hgen 0 (Or.inl rfl) (V : Set _) V.isOpen hV
    refine ⟨imageOpen i hi ⊤, ⟨center, radius, hr, i, hi, rfl⟩, ?_⟩
    intro x hx
    rw [← SetLike.mem_coe, imageOpen_top_coe] at hx
    exact hrange hx

theorem genReg_of_generator (d : ℕ) (hgen : GeneratorHypothesis d)
    (A : Ambient (TestSpace.sphere d).top) (hA : semialgebraicGenerators d A) :
    GenReg (chartBallFamily d hgen) A := by
  intro V hV
  obtain ⟨center, radius, hr, i, hi, hrange, hdata⟩ := hgen A hA (V : Set _) V.isOpen hV
  refine ⟨imageOpen i hi ⊤, ⟨center, radius, hr, i, hi, rfl⟩, ?_, (ballData_iff i hi A).mp hdata⟩
  intro x hx
  rw [← SetLike.mem_coe, imageOpen_top_coe] at hx
  exact hrange hx

theorem sphere_nonempty (d : ℕ) : (Set.univ : Set (TestSpace.sphere d).top).Nonempty :=
  ⟨⟨EuclideanSpace.single 0 1, by simp⟩, Set.mem_univ _⟩

/-- The thick closure: finite families of semialgebraic objects have a common regular
chart ball. -/
theorem thick_closure (d : ℕ) (hgen : GeneratorHypothesis d)
    (O : Finset (TestCategory (TestSpace.sphere d).top))
    (hO : ∀ A ∈ O, semialgebraicObjects d A.obj) :
    ∃ (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) (_hr : 0 < radius)
      (i : C((ballSpace d center radius).top, (TestSpace.sphere d).top))
      (hi : Topology.IsOpenEmbedding i), ∀ A ∈ O, BallData i hi A.obj := by
  have hreg : ∀ A ∈ O, GenReg (chartBallFamily d hgen) A.obj := fun A hA =>
    genReg_of_triangEnvelope (chartBallFamily d hgen) (semialgebraicGenerators d)
      (genReg_of_generator d hgen) A.obj (hO A hA)
  obtain ⟨W, hW, -, hWO⟩ := exists_common_ball (chartBallFamily d hgen) O
    (fun A : TestCategory (TestSpace.sphere d).top => A.obj)
    hreg ⊤ (by simpa using sphere_nonempty d)
  obtain ⟨center, radius, hr, i, hi, rfl⟩ := hW
  exact ⟨center, radius, hr, i, hi, fun A hA => (ballData_iff i hi A.obj).mpr (hWO A hA)⟩

end

end Submission.Obl.hs304_semialgebraic_regular_thick_closure
