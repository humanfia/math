import Submission.ChowFiniteCover
import Submission.ChowEnvelopeProjective
import Submission.ProjectiveClosedImmersion

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits

namespace Submission.Chow

noncomputable section

open Submission.ProjectiveMorphisms

variable {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℚ))

namespace Envelope

noncomputable abbrev dimension (E : Envelope g) : ℕ :=
  (topChartFactorization E.sourceFactorization).dimension

noncomputable def absoluteImmersion (E : Envelope g) :
    E.source ⟶ Submission.ProjectiveSpace.scheme ℚ E.dimension :=
  topChartImmersion E.sourceFactorization

instance absoluteImmersion_isClosedImmersion (E : Envelope g) :
    IsClosedImmersion E.absoluteImmersion :=
  topChartImmersion_isClosedImmersion E.sourceFactorization

lemma absoluteImmersion_fac (E : Envelope g) :
    E.absoluteImmersion ≫
        Submission.ProjectiveSpace.toSpec ℚ E.dimension =
      E.modification ≫ g :=
  topChartImmersion_fac E.sourceFactorization

/-- The graph of the modification and its absolute projective embedding. -/
noncomputable def relativeGraph (E : Envelope g) :
    E.source ⟶
      pullback g
        (Submission.ProjectiveSpace.toSpec ℚ E.dimension) :=
  pullback.lift E.modification E.absoluteImmersion
    (E.absoluteImmersion_fac.symm)

@[reassoc]
lemma relativeGraph_fst (E : Envelope g) :
    E.relativeGraph ≫
        pullback.fst g
          (Submission.ProjectiveSpace.toSpec ℚ E.dimension) =
      E.modification :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma relativeGraph_snd (E : Envelope g) :
    E.relativeGraph ≫
        pullback.snd g
          (Submission.ProjectiveSpace.toSpec ℚ E.dimension) =
      E.absoluteImmersion :=
  pullback.lift_snd _ _ _

instance relativeGraph_isClosedImmersion [IsSeparated g]
    (E : Envelope g) :
    IsClosedImmersion E.relativeGraph := by
  haveI : IsClosedImmersion
      (E.relativeGraph ≫
        pullback.snd g
          (Submission.ProjectiveSpace.toSpec ℚ E.dimension)) := by
    rw [E.relativeGraph_snd]
    infer_instance
  exact IsClosedImmersion.of_comp E.relativeGraph
    (pullback.snd g
      (Submission.ProjectiveSpace.toSpec ℚ E.dimension))

/-- The relative projective factorization of the Chow modification obtained
from its absolute embedding by graphing over the base. -/
noncomputable def modificationFactorization [IsNoetherian X] [IsSeparated g]
    (E : Envelope g) :
    Factorization E.modification := by
  let F :=
    closedPullbackFactorization g E.dimension E.relativeGraph
  exact E.relativeGraph_fst ▸ F

/-- The line twist on the Chow source induced by its absolute projective
embedding. -/
noncomputable def twist (E : Envelope g) (d : ℤ) : E.source.Modules :=
  (Scheme.Modules.pullback E.absoluteImmersion).obj
    (Submission.ProjectiveSpace.twist ℚ E.dimension d)

end Envelope

end

end Submission.Chow
