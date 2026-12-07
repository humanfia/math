import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.PolynomialFiberDegree
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.ProjectionRegular

open Set Filter Function Topology Metric
open LeanEval.ComplexAnalysis
open scoped ContDiff Manifold ComplexConjugate

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- The normalized forward graph, with the data needed by the global
uniformization and properness argument. -/
structure ParabolicContinuationSurface (c z : ℂ) (E : ℂ → ℂ) (V : Set ℂ) where
  space : TopologicalSpace.Opens PowerCurveGerm
  countable : SecondCountableTopology space
  connected : IsConnected (space : Set PowerCurveGerm)
  point : space
  first_at_point : point.val.val.1.1 = z
  regular_at_point : mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun g : space => g.val.val.1.1) point ≠ 0
  first_holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun g : space => g.val.val.1.1)
  second_holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun g : space => g.val.val.1.2)
  map : space → space
  map_holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω map
  map_fixed : map point = point
  finite_valence : ∀ y (K : Finset space), (∀ x ∈ K, map x = y) → K.card ≤ 1024 * 1024
  semiconjugacy : ∀ g, (map g).val.val.1 =
    Prod.map ((Tantibar c)^[10]) ((Tantibar (conj c))^[10]) g.val.val.1
  graph : ∀ w ∈ V, ∃ g : space, g.val.val.1.1 = w ∧ g.val.val.1.2 = E w

/-- The surface construction from a conjugacy germ; the covering or
uniformization theorem is deliberately not part of these data. -/
theorem exists_parabolic_continuation_surface (c z : ℂ) (E : ℂ → ℂ) (V : Set ℂ)
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hVo : IsOpen V) (hVc : IsConnected V) (hzV : z ∈ V)
    (hE : AnalyticOnNhd ℂ E V)
    (he : ∀ᶠ w in 𝓝 z, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w)) :
    Nonempty (ParabolicContinuationSurface c z E V) := by
  let D := tantibarContinuationData c z E V hinj hVo hzV hE
  have hDF : D.F D.point = D.point := tantibar_return_fixed hfix
  have hDo : IsOpenMap D.F := (return_map_regular c).2.1
  have hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun g : D.surface => g.val.val.1.1) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).contDiff.contMDiff.comp D.contMDiff_eval
  have hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun g : D.surface => g.val.val.1.2) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).contDiff.contMDiff.comp D.contMDiff_eval
  refine ⟨{
    space := D.surface
    countable := inferInstance
    connected := D.isConnected_surface hVc hDF hDo he
    point := D.pointOf 0 D.point D.point_mem
    first_at_point := ?_
    regular_at_point := D.mfderiv_first_ne_zero
    first_holomorphic := hp
    second_holomorphic := hq
    map := D.shift
    map_holomorphic := D.contMDiff_shift
    map_fixed := D.shift_fixes_point hDF hDo he
    finite_valence := D.finite_valence_shift _ (tantibar_return_product_fiber_bound c)
    semiconjugacy := D.shift_eval
    graph := ?_ }⟩
  · change (((D.family 0).lift D.point).val).1.1 = z
    rw [D.family_lift_val 0 D.point_mem]
    rfl
  · intro w hw
    refine ⟨D.pointOf 0 w hw, ?_, ?_⟩
    · change (((D.family 0).lift w).val).1.1 = w
      rw [D.family_lift_val 0 hw]
      rfl
    · change (((D.family 0).lift w).val).1.2 = E w
      rw [D.family_lift_val 0 hw]
      rfl

/-- The hypotheses of the frozen obligation supply the local conjugacy
used by the normalized surface construction. -/
theorem exists_basin_continuation_surface (c z : ℂ) (U V : Set ℂ) (E : ℂ → ℂ)
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hUo : IsOpen U) (hz : z ∈ frontier U)
    (hVo : IsOpen V) (hVc : IsConnected V) (hUV : closure U ⊆ V)
    (hE : AnalyticOnNhd ℂ E V)
    (he : ∀ w ∈ U, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w)) :
    Nonempty (ParabolicContinuationSurface c z E V) := by
  have hzcl : z ∈ closure U := frontier_subset_closure hz
  have hznot : z ∉ U := by
    have h := hz.2
    rwa [hUo.interior_eq] at h
  have hzV := hUV hzcl
  apply exists_parabolic_continuation_surface c z E V hinj hfix hVo hVc hzV hE
  exact conjugacy_germ_of_boundary ((return_map_regular c).1 z (mem_univ z))
    ((return_map_regular (conj c)).1 (E z) (mem_univ _)) (hE z hzV)
    (tantibar_return_fixed hfix) hzcl hznot he

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
