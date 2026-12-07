-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/RootReverseInformation.lean
-- Earlier attributions are retained. Native o110 PacketSystem is unchanged.

import Submission.Lib.BR3RootAlignment.ReverseInformation
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.ResampledRootEntropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.RootCoarseningLists

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace PacketSystem

/-- The physical reverse alignment information bound. The finite rounded
coarsening and its resampling are constructed here from the actual root
grid and aperture frames. Literal source strips and original cap counts
supply both entropy costs, with a single precision before all systems,
grids and full stochastic sample laws. -/
theorem exists_root_reverse_information_precision {R C η : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, 0 < S.ε → S.ε < min ε₀ 1 →
      ∀ γ g j : ℝ, 0 ≤ j →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
        ((activeRootCap S U z w 0 j).card : ℝ) ≤
          (1 / S.ε) ^ (g - apWeight γ 0 j)) →
      ∀ {Ω D M : Type} [Fintype Ω] [Fintype D] [Fintype M]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [MeasurableSpace D] [MeasurableSingletonClass D]
        [MeasurableSpace M] [MeasurableSingletonClass M]
        (p : Ω → ℝ) (atom : Ω → Fin S.n) (oldD : Ω → D) (cell : Fin S.n → M)
        (frame : D → E2 →ₗᵢ[ℝ] E2) (zv zx : D → E2),
        (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 →
        (∀ ω, 0 < p ω → S.co (atom ω) ≠ 0) →
        (∀ i i', cell i = cell i' →
          Cut.rootGridKey (S.ε ^ j) (S.V i) (S.X i) =
            Cut.rootGridKey (S.ε ^ j) (S.V i') (S.X i')) →
        (∀ ω, 0 < p ω → ‖S.V (atom ω)‖ ≤ R ∧ ‖S.X (atom ω)‖ ≤ R) →
        (∀ ω, 0 < p ω →
          |(frame (oldD ω) (S.V (atom ω) - zv (oldD ω))) 1| ≤ C * S.ε ^ j ∧
          |(frame (oldD ω) (S.X (atom ω) - zx (oldD ω))) 1| ≤ C * S.ε ^ j) →
        information (tableMeasure p) atom oldD (fun ω => cell (atom ω)) ≤
          (g - (1 - γ) * j + η) * S.ℓ - conditional (tableMeasure p) atom oldD := by
  classical
  obtain ⟨ε₁, hε₁, hsourceEntropy⟩ :=
    exists_resampled_root_entropy_precision (η := η / 2) (by positivity)
  let L : ℝ := 4 * Real.log (2 * ⌈R + C + 4⌉₊ + 1 : ℕ)
  obtain ⟨ε₂, hε₂, hlistCost⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := L) (show 0 < η / 2 by positivity)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro S hε hsmall γ g j hj hcounts Ω D M _ _ _ _ _ _ _ _ _
    p atom oldD cell frame zv zx hp hsum hsource hcell hdomain hstrip
  have hsmall₁ : S.ε < min ε₁ 1 := lt_min
    ((hsmall.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
    (hsmall.trans_le (min_le_right _ _))
  have hsmall₂ : S.ε < min ε₂ 1 := lt_min
    ((hsmall.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
    (hsmall.trans_le (min_le_right _ _))
  have hε1 : S.ε < 1 := hsmall.trans_le (min_le_right _ _)
  have hell : 0 < S.ℓ := Real.log_pos (one_lt_one_div hε hε1)
  let label (v : D × Fin S.n) := Cut.rootNormalLabel (S.ε ^ j) (frame v.1)
    (Cut.rootGridKey (S.ε ^ j) (S.V v.2) (S.X v.2))
  let labels : Finset Cut.RootNormalLabel := Finset.univ.image label
  let Q := {q // q ∈ labels}
  letI : MeasurableSpace Q := ⊤
  let coarse (ω : Ω) : Q := ⟨label (oldD ω, atom ω),
    Finset.mem_image_of_mem label (Finset.mem_univ _)⟩
  let decode : Q → Cut.RootNormalLabel := Subtype.val
  have hdecode (ω : Ω) : decode (coarse ω) =
      Cut.rootNormalLabel (S.ε ^ j) (frame (oldD ω))
        (Cut.rootGridKey (S.ε ^ j) (S.V (atom ω)) (S.X (atom ω))) := rfl
  have hU := hsourceEntropy S hε hsmall₁ γ g j hj hcounts p atom cell coarse decode
    (fun ω => frame (oldD ω)) hp hsum hsource hcell (fun ω _ => hdecode ω)
  have hK := Cut.root_coarsening_conditional_entropy p hp hsum atom oldD coarse S.V S.X
    frame zv zx decode Subtype.val_injective hε hε1.le hj hR hC
    (fun ω _ => hdecode ω) hdomain hstrip
  have hcost : L ≤ (η / 2) * S.ℓ :=
    (div_le_iff₀ hell).mp (hlistCost S.ε hε hsmall₂).le
  have hreverse := Submission.Lib.BR3RootAlignment.Cut.information_le_resampled_entropy p hp hsum atom oldD cell coarse
  dsimp only at hU hreverse
  have hU' : conditional (tableMeasure
    (Submission.Lib.BR3PacketAssembly.resampledTable p (fun ω => cell (atom ω)) coarse))
      (fun z => atom z.1) Prod.snd ≤ (g - (1 - γ) * j + η / 2) * S.ℓ := by
    convert hU using 1
    simp only [tableMeasure, Submission.Lib.BR3PacketAssembly.resampledTable,
      Submission.Lib.BR3PacketCredit.resampledLaw, Submission.Lib.BR3PacketCredit.resampleKernel,
      Submission.Lib.BR3Transport.fiberMass]
    congr!
  change conditional (tableMeasure p) coarse oldD ≤ L at hK
  linarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
