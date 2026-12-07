import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.IncomingOnLaw
import Submission.Obl.br3_forced_root_gap_rate_improvement.PhysicalFloorAt

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

/-- Uniform continuation of all-row-floor tests carrying their actual
incoming coordinates on a specified sample law. -/
def AfterFloorContinuation (γ β α κ h t ε outTol ν : ℝ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → 1200 * δ / h ≤ ν / 10 →
      ∀ (B : ClassBounds) (hB : B.Valid) (Cin : ℝ), 1 ≤ Cin → 2 * h ≤ B.Hhi →
      ∃ (Bₑ : ClassBounds) (Cb ε₀ : ℝ), Bₑ.Valid ∧ 1 ≤ Cb ∧ 0 < ε₀ ∧
      ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ → T.system.t = t →
        T.rootBound = PacketSystem.rootLevel T.system γ → PacketSystem.RootGap T.system γ α κ →
        T.HasPhysicalFloorAt (4 * B.Hhi + 4) → T.deficit γ β ≤ δ →
      ∀ kin a : ℝ, 0 ≤ kin → 0 ≤ a → a ≤ 2 * ν →
      ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (x : ExtendedLaw T.system T.aperture Ω), x.physicalTable = T.law →
      ∀ {Key : Type} [DecidableEq Key] (key : Ω → Key) (fine : Ω → ℤ),
        (∀ ω, 0 < x.probability ω →
          fiberMass x.probability (fun z => (fine z, key z)) (fine ω, key ω) ≤
            T.system.ε ^ (kin - a) * fiberMass x.probability key (key ω)) →
        (kin = 0 ∨ Nonempty (IncomingGeometry x key fine a h Cin)) →
      ∃ U : ScoreTest, U.Valid Bₑ γ ∧ PacketSystem.SameInput T.system U.system ∧
        U.system.t = t - 2 * h ∧ U.rootBound = T.rootBound ∧
        U.deficit γ β ≤ outTol ∧ HasGeometricCredit U (kin + (4 * β - 2 * γ) * h - ε) outTol h Cb

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
