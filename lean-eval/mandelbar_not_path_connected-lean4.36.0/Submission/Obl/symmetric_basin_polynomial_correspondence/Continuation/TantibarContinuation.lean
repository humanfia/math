import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.GraphContinuationConnected
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SimpleRamification
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.Dynamics

open Set Filter Function Topology Metric
open LeanEval.ComplexAnalysis
open scoped ContDiff Manifold ComplexConjugate

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- Boundary accumulation extends an analytic conjugacy identity to a germ. -/
theorem conjugacy_germ_of_boundary {F G E : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hG : AnalyticAt ℂ G (E z)) (hE : AnalyticAt ℂ E z)
    (hfix : F z = z) (hzcl : z ∈ closure U) (hznot : z ∉ U)
    (he : ∀ w ∈ U, E (F w) = G (E w)) :
    ∀ᶠ w in 𝓝 z, E (F w) = G (E w) := by
  have hleft : AnalyticAt ℂ (fun w => E (F w)) z :=
    (show AnalyticAt ℂ E (F z) by simpa only [hfix] using hE).comp hF
  have hright : AnalyticAt ℂ (fun w => G (E w)) z := hG.comp hE
  have hfreq : ∃ᶠ w in 𝓝[≠] z, E (F w) = G (E w) := by
    rw [frequently_nhdsWithin_iff]
    apply (mem_closure_iff_frequently.mp hzcl).mono
    intro w hw
    exact ⟨he w hw, fun h => hznot (h ▸ hw)⟩
  exact (hleft.eventually_eq_or_eventually_ne hright).resolve_right hfreq

/-- The actual return-map data fit the primitive quadratic continuation
construction at every parameter in the initial graph domain. -/
noncomputable def tantibarContinuationData (c z : ℂ) (E : ℂ → ℂ) (V : Set ℂ)
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hVo : IsOpen V) (hzV : z ∈ V) (hE : AnalyticOnNhd ℂ E V) : GraphContinuationData where
  F := (Tantibar c)^[10]
  G := (Tantibar (conj c))^[10]
  E := E
  domain := V
  open_domain := hVo
  point := z
  point_mem := hzV
  differentiable_F := fun t => ((return_map_regular c).1 t (mem_univ t)).differentiableAt
  differentiable_G := fun t => ((return_map_regular (conj c)).1 t (mem_univ t)).differentiableAt
  analytic_E := hE
  first_order := by
    intro n t ht
    have hpow : ((Tantibar c)^[10])^[n] = (Tantibar c)^[2 * (5 * n)] := by
      rw [← iterate_mul]
      congr 1
      omega
    rw [hpow]
    exact tantibar_even_iterate_order_one_or_two c hinj (5 * n) t

/-- The return fixed point supplied by period five is fixed by the
holomorphic ten-step return. -/
theorem tantibar_return_fixed {c z : ℂ} (hfix : (Tantibar c)^[5] z = z) :
    (Tantibar c)^[10] z = z := by
  have h : (((Tantibar c)^[5])^[2]) z = z :=
    (show IsFixedPt ((Tantibar c)^[5]) z from hfix).iterate 2
  simpa only [← iterate_mul, Nat.reduceMul] using h

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
