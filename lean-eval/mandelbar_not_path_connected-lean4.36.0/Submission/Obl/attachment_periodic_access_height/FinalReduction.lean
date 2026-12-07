import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RelativeAssembly
import Submission.Obl.attachment_periodic_access_height.EndRepelling

/-!
# o064 from attachment data and the position of the strip end

`core_of_attachment_data_cycle`: the core statement of o064 follows from

* `hdata`: at every Mandelbar point of `commonLandingLocus ∩ closure (Mandelbar \ commonLandingLocus)`
  there is `z` with simple parabolic `Data c z`, `c ∈ frontier H`, and both rays `371/1023`,
  `404/1023` landing at `z`;
* `hcycle`: the left end `P` of the middle strip `{|Im| < |t|}` (`t ≠ 0` the critical height) is not
  on the marked cycle `{z, f z, …, f⁴ z}`.

The end is then on the frontier of the filled Julia set (`stripEnd_mem_frontier`) and repelling
(`repelling_of_frontier_not_cycle`), which is all `core_of_attachment_data_repelling` needs.
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.parabolic_basin_jordan_boundary (markedCycle)

namespace Submission.Obl.attachment_periodic_access_height

theorem repelling_of_stripEnd {c z : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ} (hD : Data c z)
    (hA : Att c z Φ U) {h : ℝ} (hh : 0 < h) {P : ℂ} (hend : IsStripEnd c Φ U h P)
    (hP : (Tantibar c)^[10] P = P) (hPc : P ∉ markedCycle c z) :
    1 < ‖deriv ((Tantibar c)^[10]) P‖ :=
  repelling_of_frontier_not_cycle hD hP (stripEnd_mem_frontier hD hA hh hend hP) hPc

theorem core_of_attachment_data_cycle
    (hdata : ∀ H : Set ℂ, H = connectedComponentIn AttractingFive cW →
      ∀ c ∈ Mandelbar, c ∈ commonLandingLocus → c ∈ closure (Mandelbar \ commonLandingLocus) →
        ∃ z : ℂ, Data c z ∧ c ∈ frontier H ∧
          Tendsto (ray (bchart c) 371) atBot (𝓝 z) ∧ Tendsto (ray (bchart c) 404) atBot (𝓝 z))
    (hcycle : ∀ (c z : ℂ) (Φ : ℂ → ℂ) (U : Set ℂ) (t₀ : ℝ) (P : ℂ), c ∈ Mandelbar → Data c z →
      Att c z Φ U → (∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀) → t₀ ≠ 0 →
      (Tantibar c)^[10] P = P → IsStripEnd c Φ U |t₀| P → P ∉ markedCycle c z) :
    CoreStatement :=
  core_of_attachment_data_repelling hdata
    (fun c z Φ U t₀ P hcM hD hA ht₀ ht0 hP hend =>
      repelling_of_stripEnd hD hA (abs_pos.mpr ht0) hend hP
        (hcycle c z Φ U t₀ P hcM hD hA ht₀ ht0 hP hend))

end Submission.Obl.attachment_periodic_access_height
