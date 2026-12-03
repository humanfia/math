import Submission.Obl.hs304_semialgebraic_generator_regular_ball.ChartBall
import Submission.Obl.hs304_semialgebraic_generator_regular_ball.Boundedness
import Submission.Obl.hs304_semialgebraic_generator_regular_ball.FiniteConstant

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generator_regular_ball

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open scoped ZeroObject

noncomputable section

local instance reductionDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance reductionRestrictionAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

local instance reductionSheafRestrictionAdditive {X U : TopCat.{0}} (i : U ⟶ X)
    (hi : Topology.IsOpenEmbedding i) : (hi.sheafPullback (ModuleCat.{0} ℝ)).Additive where
  map_add := by intros; rfl

/-- The exact chart-ball conclusion, abbreviated for the reduction lemmas. -/
def RegularBallIn (d : ℕ) (A : Ambient (TestSpace.sphere d).top)
    (V : Set (TestSpace.sphere d).top) : Prop :=
  ∃ (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) (_hr : 0 < radius),
    let U := TestSpace.euclideanOpen d ⟨Metric.ball center radius, Metric.isOpen_ball⟩
    ∃ (i : C(U.top, (TestSpace.sphere d).top)) (hi : Topology.IsOpenEmbedding i),
      Set.range i ⊆ V ∧
      (∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r →
        IsZero ((openSheafRestriction i hi).obj
          (cohomologySheaf (TestSpace.sphere d).top A r))) ∧
      ∀ r : ℤ, IsFiniteConstantSheaf ((openSheafRestriction i hi).obj
        (cohomologySheaf (TestSpace.sphere d).top A r))

/-- A regular nonempty open can be replaced by a literal Euclidean chart ball
inside the original prescribed region. -/
theorem regularBallIn_of_regular_open (d : ℕ) (A : Ambient (TestSpace.sphere d).top)
    (hbounded : ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r →
      IsZero (cohomologySheaf (TestSpace.sphere d).top A r))
    (V : Set (TestSpace.sphere d).top) (W : Opens (TestSpace.sphere d).top)
    (hWV : (W : Set (TestSpace.sphere d).top) ⊆ V)
    (hne : (W : Set (TestSpace.sphere d).top).Nonempty)
    (hWF : ∀ r : ℤ, FiniteConstantOn (cohomologySheaf (TestSpace.sphere d).top A r) W) :
    RegularBallIn d A V := by
  obtain ⟨c, r, hr, i, hi, hiW⟩ :=
    sphere_exists_chart_ball d (W : Set (TestSpace.sphere d).top) W.isOpen hne
  refine ⟨c, r, hr, i, hi, hiW.trans hWV, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := hbounded
    exact ⟨a, b, fun q hq => (openSheafRestriction i hi).map_isZero (hab q hq)⟩
  · intro q
    exact (hWF q).restrict (TopCat.ofHom i) hi hiW

/-- One-degree-at-a-time generic regularity implies the full bounded
finite-constant chart-ball conclusion. -/
theorem regularBallIn_of_degreewise_generic (d : ℕ)
    (A : Ambient (TestSpace.sphere d).top) (hA : semialgebraicGenerators d A)
    (hgen : ∀ r : ℤ, ∀ V : Opens (TestSpace.sphere d).top,
      (V : Set (TestSpace.sphere d).top).Nonempty →
      ∃ W : Opens (TestSpace.sphere d).top,
        W ≤ V ∧ (W : Set (TestSpace.sphere d).top).Nonempty ∧
        FiniteConstantOn (cohomologySheaf (TestSpace.sphere d).top A r) W)
    (V : Set (TestSpace.sphere d).top) (hV : IsOpen V) (hne : V.Nonempty) :
    RegularBallIn d A V := by
  have hb := semialgebraicGenerator_bounded d A hA
  obtain ⟨W, hWV, hW, hWF⟩ := finiteConstantOn_bounded_family
    (cohomologySheaf (TestSpace.sphere d).top A) hb hgen ⟨V, hV⟩ hne
  exact regularBallIn_of_regular_open d A hb V W hWV hW hWF

/-- Zero objects satisfy the full regular-ball conclusion on every nonempty
open region. No semialgebraic hypothesis is needed for this case. -/
theorem regularBallIn_of_isZero (d : ℕ) (A : Ambient (TestSpace.sphere d).top)
    (hA : IsZero A) (V : Set (TestSpace.sphere d).top) (hV : IsOpen V)
    (hne : V.Nonempty) : RegularBallIn d A V := by
  have hz (q : ℤ) : IsZero (cohomologySheaf (TestSpace.sphere d).top A q) :=
    (DerivedCategory.Plus.homologyFunctor (RealSheaf (TestSpace.sphere d).top) q).map_isZero hA
  refine regularBallIn_of_regular_open d A ⟨0, 0, fun q _ => hz q⟩ V ⟨V, hV⟩
    (fun _ hx => hx) hne ?_
  intro q
  apply isFiniteConstantSheaf_of_isZero
  exact ((⟨V, hV⟩ : Opens (TestSpace.sphere d).top).isOpenEmbedding.sheafPullback
    (ModuleCat.{0} ℝ)).map_isZero (hz q)

/-- The only geometric premise in this reduction concerns one cohomology
sheaf of one literal semialgebraic map at a time. Isomorphic generator
representatives and zero are handled here. -/
theorem regularBallIn_of_map_degreewise_generic
    (hmap : ∀ (d N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
      (_hK : Set.Finite K.faces) (f : C(↥K.space, (TestSpace.sphere d).top)),
      PolynomialSet (Fin N ⊕ Fin (d + 1)) (sphereGraph K f) →
      ∀ (r : ℤ) (V : Opens (TestSpace.sphere d).top),
        (V : Set (TestSpace.sphere d).top).Nonempty →
        ∃ W : Opens (TestSpace.sphere d).top,
          W ≤ V ∧ (W : Set (TestSpace.sphere d).top).Nonempty ∧
          FiniteConstantOn (cohomologySheaf (TestSpace.sphere d).top
            ((derivedPush (TopCat.ofHom f)).obj
              (realConstantComplex (TopCat.of ↥K.space))) r) W) :
    ∀ (d : ℕ) (A : Ambient (TestSpace.sphere d).top), semialgebraicGenerators d A →
      ∀ (V : Set (TestSpace.sphere d).top), IsOpen V → V.Nonempty → RegularBallIn d A V := by
  intro d A hA V hV hne
  rcases hA with hzero | ⟨N, K, hK, f, hgraph, ⟨e⟩⟩
  · subst A
    exact regularBallIn_of_isZero d 0 (isZero_zero _) V hV hne
  · have hA : semialgebraicGenerators d A :=
      Or.inr ⟨N, K, hK, f, hgraph, ⟨e⟩⟩
    apply regularBallIn_of_degreewise_generic d A hA ?_ V hV hne
    intro r U hU
    obtain ⟨W, hWU, hW, hWF⟩ := hmap d N K hK f hgraph r U hU
    refine ⟨W, hWU, hW, ?_⟩
    exact hWF.of_iso ((W.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℝ)).mapIso
      ((DerivedCategory.Plus.homologyFunctor (RealSheaf (TestSpace.sphere d).top) r).mapIso e))

end
end Submission.Obl.hs304_semialgebraic_generator_regular_ball
