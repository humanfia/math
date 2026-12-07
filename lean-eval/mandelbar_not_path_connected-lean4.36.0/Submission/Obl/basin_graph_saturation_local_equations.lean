import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.basin_graph_saturation_local_equations.LocalEquations
import Submission.Obl.basin_graph_saturation_local_equations.RegularImages
import Submission.Obl.basin_graph_saturation_local_equations.Reflection
import Submission.Obl.basin_graph_saturation_local_equations.Projection
import Submission.Obl.basin_graph_saturation_local_equations.EntireExtension
import Submission.Obl.basin_graph_saturation_local_equations.RatioBound
import Submission.Obl.basin_graph_saturation_local_equations.HalfPlane
import Submission.Obl.basin_graph_saturation_local_equations.EntireConstruction
import Submission.Obl.basin_graph_saturation_local_equations.BoettcherConj
import Submission.Obl.basin_graph_saturation_local_equations.GoodDiscMain
import Submission.Obl.basin_graph_saturation_local_equations.BoxCovering
import Submission.Obl.basin_graph_saturation_local_equations.Horodisc
import Submission.Obl.basin_graph_saturation_local_equations.FixedAngles
import Submission.Obl.basin_graph_saturation_local_equations.JuliaDensity
set_option linter.unusedVariables false

open Submission.Obl.basin_graph_saturation_local_equations
open LeanEval.ComplexAnalysis

/-!
# `Submission.basin_graph_saturation_local_equations`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.basin_graph_saturation_local_equations`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/basin_graph_saturation_local_equations/`
belong to this obligation.
-/

theorem Submission.basin_graph_saturation_local_equations : ∀ c z : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → ∀ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) → ∀ E : OpenPartialHomeomorph ℂ ℂ, (closure U ⊆ E.source ∧ IsConnected E.source ∧ E.target = (starRingEnd ℂ) '' E.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => E w) E.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => E.symm w) E.target ∧ (fun w : ℂ => E w) '' U = (starRingEnd ℂ) '' U ∧ E z = starRingEnd ℂ z ∧ (∀ w : ℂ, w ∈ E.source → starRingEnd ℂ (E (starRingEnd ℂ (E w))) = w) ∧ (∀ w : ℂ, w ∈ U → E (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 w) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (E w))) → ∀ V : Set ℂ, (IsOpen V ∧ IsConnected V ∧ Bornology.IsBounded V ∧ IsConnected Vᶜ ∧ closure U ⊆ V ∧ V ⊆ E.source ∧ closure (connectedComponentIn (Set.preimage (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) V) c) ⊆ V ∧ ∀ w : ℂ, (∀ n : ℕ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w ∈ connectedComponentIn (Set.preimage (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) V) c) → w ∈ closure U) → ∀ C : Set (ℂ × ℂ), C = closure (⋃ n : ℕ, (Nat.iterate (Prod.map (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10)) n) '' ((fun w : ℂ => (w, E w)) '' V)) → (∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ, (x, y) ∈ C → ‖x‖ ≤ r → ‖y‖ ≤ s) → ∀ p : ℂ × ℂ, p ∈ C → ∃ h : (ℂ × ℂ) → ℂ, AnalyticAt ℂ h p ∧ Filter.Eventually (fun q : ℂ × ℂ => (q ∈ C ↔ h q = 0)) (nhds p) ∧ ¬ Filter.Eventually (fun y : ℂ => h (p.1, y) = 0) (nhds p.2) := by
  intro c z hinj hperiod hminimal hderiv hderiv2 hconv U hUdef hU E hE V hV C hCdef hbound
  obtain ⟨hcU, hUo, hUc, hUb, hzU, hUmap⟩ := hU
  obtain ⟨hclUES, hESconn, hEtarget, hEana, hEsyma, hEimage, hEz, hEinv, hEcomm⟩ := hE
  obtain ⟨hVo, hVc, hVb, hVcomp, hclUV, hVES, hVcompact, hVfilled⟩ := hV
  have hFa : AnalyticOnNhd ℂ (Nat.iterate (Tantibar c) 10) Set.univ := by
    simpa using Submission.Obl.parabolic_boundary_conjugacy_germs.analytic_tantibar_ten_mul c 1
  have hGa : AnalyticOnNhd ℂ (Nat.iterate (Tantibar (starRingEnd ℂ c)) 10) Set.univ := by
    simpa using Submission.Obl.parabolic_boundary_conjugacy_germs.analytic_tantibar_ten_mul
      (starRingEnd ℂ c) 1
  have hFfix : Nat.iterate (Tantibar c) 10 z = z := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hperiod, hperiod]
  have hfilled : ∀ w : ℂ,
      (∀ n : ℕ, Nat.iterate (Nat.iterate (Tantibar c) 10) n w ∈
        connectedComponentIn ((Nat.iterate (Tantibar c) 10) ⁻¹' V) c) → w ∈ closure U := by
    intro w hw
    exact hVfilled w (fun n => by simpa only [Function.iterate_mul] using hw n)
  change C = saturation (Nat.iterate (Tantibar c) 10)
    (Nat.iterate (Tantibar (starRingEnd ℂ c)) 10) (fun w => E w) V at hCdef
  have hsym : Set.MapsTo conjugateSwap C C := by
    rw [hCdef]
    exact conjugateSwap_mapsTo_basin_saturation hFa hGa
      (by rw [hderiv]; exact one_ne_zero) hEana hUo hUc.isPreconnected hcU hUmap
      hVo hVc hVb hclUV hVES hVcompact hfilled hEcomm
      (Submission.Obl.parabolic_boundary_conjugacy_germs.conj_tantibar_iterate c 10)
      hEimage hEinv
  have hhorizontal : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ,
      (x, y) ∈ C → ‖y‖ ≤ r → ‖x‖ ≤ s := horizontal_bound_of_conjugateSwap hsym hbound
  have hfull : ∀ x : ℂ, ∃ y : ℂ, (x, y) ∈ C := by
    rw [hCdef] at hbound ⊢
    exact exists_fiber_of_parabolic_saturation
      (differentiableOn_univ.mp hFa.differentiableOn) hFfix hderiv hderiv2
      (hVo.mem_nhds (hclUV (frontier_subset_closure hzU))) hbound
  have hF : Differentiable ℂ (Nat.iterate (Tantibar c) 10) :=
    differentiableOn_univ.mp hFa.differentiableOn
  have hG : Differentiable ℂ (Nat.iterate (Tantibar (starRingEnd ℂ c)) 10) :=
    differentiableOn_univ.mp hGa.differentiableOn
  -- Reduction (EntireExtension.lean): an entire extension of `E` makes `C` its graph.
  suffices hext : ∃ Ê : ℂ → ℂ, Differentiable ℂ Ê ∧ Set.EqOn (fun w => E w) Ê U by
    obtain ⟨Ê, hÊ, hEÊ⟩ := hext
    have hUES : U ⊆ E.source := subset_closure.trans hclUES
    have hEÊs : Set.EqOn (fun w => E w) Ê E.source :=
      eqOn_of_entire_of_eqOn_open hESconn.isPreconnected hEana hÊ hUo hUES hcU hEÊ
    have hsemi : Function.Semiconj Ê (Nat.iterate (Tantibar c) 10)
        (Nat.iterate (Tantibar (starRingEnd ℂ c)) 10) :=
      semiconj_of_entire hF hG hÊ hUo hcU hUmap hEÊ hEcomm
    have hdense := dense_parabolic_forward_images hF hFfix hderiv hderiv2
      (hVo.mem_nhds (hclUV (frontier_subset_closure hzU)))
    have hgraph : C = {p | p.2 = Ê p.1} := by
      rw [hCdef]
      exact saturation_eq_graph_of_semiconj hÊ.continuous (hEÊs.mono hVES) hsemi hdense
    exact local_equations_of_eq_graph hÊ hgraph
  -- Green functions from o067's Böttcher coordinates, and the comparison forced by the bounds.
  obtain ⟨⟨bF, hbF⟩, -⟩ := exists_isBoettcher_pair hinj hconv
  set bG := conjBoettcher bF with hbGdef
  have hbG : IsBoettcher (starRingEnd ℂ c) bG := hbF.conjugate
  have hTC : Set.MapsTo (Prod.map (Nat.iterate (Tantibar c) 10)
      (Nat.iterate (Tantibar (starRingEnd ℂ c)) 10)) C C := by
    rw [hCdef]; exact mapsTo_saturation hF.continuous hG.continuous
  have hCc : IsClosed C := by rw [hCdef]; exact isClosed_closure
  obtain ⟨MV, hMV⟩ := hVb.isCompact_closure.exists_bound_of_continuousOn
    hbF.continuous_green.continuousOn
  obtain ⟨A, B, hA, hB, hAB⟩ := green_comparison_of_fibre_bounds hbF hbG hCc hTC hbound hhorizontal
    (M := max MV 1) (by positivity)
  have hratio : ∀ w ∈ V, A * green c bF w ≤ green (starRingEnd ℂ c) bG (E w) ∧
      green (starRingEnd ℂ c) bG (E w) ≤ B * green c bF w := by
    intro w hw
    have hmem : (w, E w) ∈ C := by
      rw [hCdef]; exact graph_mem_saturation _ _ (fun w => E w) hw
    refine hAB w (E w) hmem ?_
    have := hMV w (subset_closure hw)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  -- The analytic continuation (EntireConstruction.lean): from a disc around a point of the Julia
  -- set on which `E` is the Böttcher conjugacy `bG⁻¹ (θ bF)`, that conjugacy extends to an entire
  -- function equal to `E`.
  have hU' : U = connectedComponentIn (interior
      (Submission.Obl.parabolic_characteristic_component_properties.basin
        (Submission.Obl.parabolic_characteristic_component_properties.returnMap c) z)) c := by
    simpa only [Submission.Obl.parabolic_characteristic_component_properties.basin_returnMap]
      using hUdef
  have hUK : U = connectedComponentIn
      (interior (Submission.Obl.parabolic_basin_jordan_boundary.filledJulia c)) c :=
    Submission.Obl.parabolic_basin_jordan_boundary.basin_component_eq_filledJulia_component
      hU' hcU
  have hUbas : ∀ w ∈ U, Filter.Tendsto (fun n : ℕ => ((Tantibar c)^[10])^[n] w) Filter.atTop
      (nhds z) := by
    intro w hw
    rw [hUdef] at hw
    have := interior_subset (connectedComponentIn_subset _ _ hw)
    simpa only [← Function.iterate_mul, Set.mem_setOf_eq] using this
  suffices hgood : ∃ q₀ ∈ frontier (Submission.Obl.parabolic_basin_jordan_boundary.filledJulia c),
      ∃ r₀ > (0 : ℝ), ∃ θ : ℂ, θ ^ 1023 = 1 ∧ Metric.ball q₀ r₀ ⊆ E.source ∧
      (∀ N : ℕ, Dense (⋃ n ∈ Set.Ici N, ((Tantibar c)^[10])^[n] '' Metric.ball q₀ (r₀ / 2))) ∧
      ∀ w ∈ Metric.ball q₀ r₀, Submission.Obl.root_parabolic_basin_boettcher.Escapes c w →
        E w = bconj bF bG θ w by
    obtain ⟨q₀, hq₀, r₀, hr₀, θ, hθ, hsub, hdense, hEq⟩ := hgood
    obtain ⟨Ê, hÊ, hEÊ⟩ := exists_entire_extension hinj hperiod hminimal hderiv hderiv2 hconv
      hUK hUbas hbF hbG hθ hF hG hr₀ (hEana.differentiableOn.mono hsub) hEq hdense hq₀
    refine ⟨Ê, hÊ, ?_⟩
    exact (eqOn_of_entire_of_eqOn_open hESconn.isPreconnected hEana hÊ Metric.isOpen_ball hsub
      (Metric.mem_ball_self hr₀) hEÊ).mono (subset_closure.trans hclUES)
  -- The good disc (GoodDiscMain.lean): a Julia point of the repelling cylinder above all access
  -- loops, near which every escaping point lies in the box of one access, where `E` is a Böttcher
  -- rotation (Horodisc.lean); the accesses are fixed (FixedAngles.lean) and cover a neighbourhood
  -- of `z` (BoxCovering.lean).
  have hzJ : z ∈ frontier (Submission.Obl.parabolic_basin_jordan_boundary.filledJulia c) :=
    Submission.Obl.parabolic_basin_jordan_boundary.frontier_basin_component_subset_frontier_filledJulia
      hU' hcU hzU
  have hzV : z ∈ V := hclUV (frontier_subset_closure hzU)
  have hzK : ¬ Submission.Obl.root_parabolic_basin_boettcher.Escapes c z :=
    not_escapes_of_periodic hperiod
  obtain ⟨δb, hδb, hboxf⟩ := box_formula hinj hperiod hminimal hderiv hderiv2 hconv hUdef
    ⟨hcU, hUo, hUc, hUb, hzU, hUmap⟩ hclUES hEana hEsyma hEimage hEz hEinv hEcomm hVo hzV hVES
    hbF hA hratio
  obtain ⟨q₀, hq₀, r₀, hr₀, θ, hθ, hsubV, hEq⟩ := exists_good_disc hinj hperiod hminimal hderiv
    hderiv2 hconv (b' := bG) hbF hF hzJ (E := fun w => E w) hVo hzV
    (fun ξ hξ => hbF.angle_fixed hinj hperiod hminimal hderiv hderiv2 hconv hzK hξ)
    (fun δ hδ => box_covering hinj hperiod hminimal hderiv hderiv2 hconv hbF hδ)
    ⟨δb, hδb, fun ξ hξ => by
      obtain ⟨θ, hθ, hf⟩ := hboxf ξ hξ
      exact ⟨θ, hθ, fun Z hZ hZδ => (hf Z hZ hZδ).2⟩⟩
  exact ⟨q₀, hq₀, r₀, hr₀, θ, hθ, hsubV.trans hVES,
    fun N => dense_forward_images_of_frontier hbF hF hq₀ (half_pos hr₀) N, hEq⟩
