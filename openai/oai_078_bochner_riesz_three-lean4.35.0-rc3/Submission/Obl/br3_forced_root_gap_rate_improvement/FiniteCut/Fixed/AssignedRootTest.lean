-- Adapted from this LOT tree, obligation o060, session x0568, commit d286eaef7fc8a792cb438b28444aef30f52fd5f2
-- Source: Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Direct/AssignedRootTest.lean
-- Earlier attributions retained; existing owned canonical-score/refinement and
-- reference-cap modules are imported in place of duplicated local lemmas.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed.AssignedTable

/- Generalized from this LOT tree, o150 session x0544, branch x0544
at 4282d90, FiniteCut/RetainedClassTest.lean. The original provenance is:
LOT o133 session x0474, branch x0474,
270e36b1bcdeda3392531c0a2273622a918162ae, RetainedClassTest.lean;
geometric key realization extracted there from RootClassTest, adapted
from LOT o084 session x0311, a2d0eb6615d19eed2d988d06fd83f5d325a07bc9,
Submission/Obl/br3_gevrey_unit_population_moment/Prelim/RootCompare.lean.
Here the actual geometric family is SUPPLIED, never chosen again. The
retained scalar inequality is imported from accepted BR3PacketFinite. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed

open scoped BigOperators Classical
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

/-- A retained uniform query uses the EXACT prechosen family. Its rows
are uniform on `ret`, and every positive column is the literal assigned
key of its atom. In particular, its frames and depths are never reselected. -/
theorem retained_assigned_root_query {Key : Type*} {n k : ℕ}
    {V X : Fin n → E2} {co : Fin n → ℂ} {ε ℓ γ H ξ g mk : ℝ}
    (hℓ : 0 < ℓ) (pop whole ret : Finset (Fin n))
    (hwhole : whole ⊆ pop) (hret : ret ⊆ whole) (hne : ret.Nonempty)
    (E : Fin n → Key) (κ : Fin k → Key) (hinj : Function.Injective κ)
    (hcov : ∀ T ∈ whole, ∃ j, κ j = E T)
    (U : Fin k → E2 →ₗᵢ[ℝ] E2) (z w : Fin k → E2) (b a : Fin k → ℝ)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ H)
    (hgeom : ∀ T ∈ whole, ∀ j, E T = κ j →
      InRect (U j) (z j) (ε ^ b j) (ε ^ a j) (V T) ∧
      InRect (U j) (w j) (ε ^ b j) (ε ^ a j) (X T))
    (weight : Key → ℝ) (hweight : ∀ j, apWeight γ (b j) (a j) = weight (κ j))
    (hfib : ∀ T ∈ whole, pop.filter (fun y => E y = E T) ⊆ whole ∧
      g - ξ - weight (E T) < Real.log ((pop.filter (fun y => E y = E T)).card : ℝ) / ℓ)
    (hmk : 0 < mk) (hco : ∀ T ∈ ret, mk * Real.exp (-(ξ * ℓ)) < ‖co T‖ ^ 2) :
    let q := keyTable ret E κ
    (∀ T j, 0 ≤ q T j) ∧ (∑ T, ∑ j, q T j) = 1 ∧
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ H) ∧
      (∀ T j, 0 < q T j → T ∈ ret ∧ E T = κ j) ∧
      (∀ T j, 0 < q T j → co T ≠ 0 ∧
        InRect (U j) (z j) (ε ^ b j) (ε ^ a j) (V T) ∧
        InRect (U j) (w j) (ε ^ b j) (ε ^ a j) (X T)) ∧
      (∀ T, (∑ j, q T j) = if T ∈ ret then 1 / (ret.card : ℝ) else 0) ∧
      Real.log (whole.card : ℝ) + (3 / 2) * Real.log mk + (1 / 2) * g * ℓ -
        (3 / 2) * Real.log ((whole.card : ℝ) / ret.card) ≤
          rootScoreNat q co γ ℓ b a + 2 * ξ * ℓ := by
  obtain ⟨hq, hsum, hassign, hnonzero, hrow, hscore⟩ :=
    Submission.Lib.BR3AssignedRows.retained_assigned_packet_query hℓ pop whole ret hwhole hret hne
      E κ hinj hcov (fun j => apWeight γ (b j) (a j)) weight hweight hfib hmk hco
  refine ⟨hq, hsum, hshape, hassign, ?_, hrow, ?_⟩
  · intro T j hTj
    exact ⟨hnonzero T j hTj, hgeom T (hret (hassign T j hTj).1) j (hassign T j hTj).2⟩
  · rw [Submission.Lib.BR3PacketScore.packetScoreNat_eq_frozen _ hq] at hscore
    exact hscore

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Fixed
