import Submission.ChowEnvelopeCoherence
import Submission.ProperDevissage

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits

namespace Submission.Chow.Envelope

noncomputable section

variable {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℚ))
variable [IsNoetherian X] [IsSeparated g]

omit [AlgebraicGeometry.IsNoetherian X] [IsSeparated g] in
theorem twist_isFinitePresentation
    (E : Submission.Chow.Envelope g) (d : ℤ) :
    (Submission.Chow.Envelope.twist (g := g) E d).IsFinitePresentation := by
  exact
    Submission.ProjectiveTwistPullbackCoherence.isFinitePresentation
      ℚ E.dimension E.absoluteImmersion d

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 500000 in
set_option maxRecDepth 4000 in
theorem exists_good_chowSheaf
    (E : Submission.Chow.Envelope g) :
    ∃ d : ℤ,
      let T := Submission.Chow.Envelope.twist (g := g) E d
      let A := (Scheme.Modules.pushforward E.modification).obj T
      A.IsFinitePresentation ∧
        Submission.ProperDevissage.Good g A := by
  obtain ⟨d, hpos⟩ :=
    exists_twist_higherDirectImage_isZero (g := g) E
  refine ⟨d, ?_, ?_⟩
  · exact chowSheaf_isFinitePresentation (g := g) E d
  · intro n
    let T := Submission.Chow.Envelope.twist (g := g) E d
    let A := (Scheme.Modules.pushforward E.modification).obj T
    haveI : T.IsFinitePresentation :=
      twist_isFinitePresentation (g := g) E d
    haveI : A.IsFinitePresentation :=
      chowSheaf_isFinitePresentation (g := g) E d
    letI hTmodule : Module ℚ (T.sheaf.H n) :=
      Submission.sheafCohomologyModule
        (E.modification ≫ g) T n
    letI hAmodule : Module ℚ (A.sheaf.H n) :=
      Submission.sheafCohomologyModule g A n
    haveI : Module.Finite ℚ (T.sheaf.H n) :=
      Submission.ProperDevissage.good_of_isProjective
        (E.modification ≫ g) ⟨E.sourceFactorization⟩ T n
    let eT :=
      Submission.HigherDirectImage.objGlobalSectionsAddEquivSheafH_Q
        (E.modification ≫ g) T n
    let eA :=
      Submission.HigherDirectImage.objGlobalSectionsAddEquivSheafH_Q
        g A n
    let eComp :=
      Submission.HigherDirectImage.compObjGlobalSectionsLinearEquiv_Q
        E.modification g T hpos n
    let e : T.sheaf.H n ≃+ A.sheaf.H n :=
      eT.symm.trans (eComp.toAddEquiv.trans eA)
    let eLinear : T.sheaf.H n ≃ₗ[ℚ] A.sheaf.H n :=
      e.toLinearEquiv (map_rat_smul e)
    exact Module.Finite.equiv eLinear

end

end Submission.Chow.Envelope
