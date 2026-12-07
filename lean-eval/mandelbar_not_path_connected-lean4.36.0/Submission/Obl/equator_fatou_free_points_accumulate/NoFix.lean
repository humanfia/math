import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.NoFixCases
import Submission.Obl.equator_fatou_free_points_accumulate.NoFixRepelling

/-!
# No fixed point of `f` on the frontier of the characteristic component

Combines the attracting/parabolic cases (`noFix_of_repelling`) with the repelling case
(`repelling_fixed_not_frontier`), and deduces that the closures of the five cycle components are
pairwise disjoint.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- **No fixed point of `f` lies on `∂U₁`.** -/
theorem noFix_char {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hg : MapsTo ((Tantibar c)^[5]) (fcomp c c) (fcomp c c)) :
    ∀ q : ℂ, Tantibar c q = q → q ∉ frontier (fcomp c c) :=
  noFix_of_repelling hinj hfix hper hd hd2 ht
    (fun _ hq hqfr hμ => repelling_fixed_not_frontier hinj hfix hper hd hd2 ht hg hq hqfr hμ)

/-- **Distinct Fatou components have disjoint closures.** -/
theorem fcomp_closures_disjoint_of_dynamics {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hg : MapsTo ((Tantibar c)^[5]) (fcomp c c) (fcomp c c))
    {v w : ℂ} (hv : v ∈ interior (filledJulia c)) (hw : w ∈ interior (filledJulia c))
    (hne : fcomp c v ≠ fcomp c w) :
    Disjoint (closure (fcomp c v)) (closure (fcomp c w)) :=
  fcomp_closures_disjoint hinj hfix hper hd hd2 ht hg
    (cycle_closures_disjoint_of_noFix hinj hfix hper hd hd2 ht hg
      (noFix_char hinj hfix hper hd hd2 ht hg)) hv hw hne

end Submission.Obl.equator_fatou_free_points_accumulate
