import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.marked_parabolic_fatou_reflection.Dynamics
import Submission.Obl.marked_parabolic_fatou_reflection.Absorption
set_option linter.unusedVariables false

/-!
# Marked parabolic Fatou reflection

The marked critical orbit determines the local reflection by analytic uniqueness.
In the normalized coordinate at infinity, this reflection commutes with the odd
return and differs from conjugation by a quantity tending to zero. Comparing the
Fatou-coordinate limits then gives a symmetric half-plane chart.

The transported chart lies in the chosen basin component because it is connected
and meets the forward critical orbit. Every orbit in that component enters the
chart: invariance and the frontier hypothesis exclude landing at the parabolic
point, so its infinity coordinate escapes and satisfies the absorption lemmas.
Finally, the marked tail is fixed by reflection and consequently has height zero.
-/

open Complex Filter Topology Set
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis
open Submission.Obl.marked_parabolic_fatou_reflection
open Submission.Obl.normalized_fatou_coordinates_five

theorem Submission.marked_parabolic_fatou_reflection : ∀ (c z : ℂ) (h : ℂ → ℂ), Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → AnalyticAt ℂ h z → deriv h z ≠ 0 → h z = starRingEnd ℂ z → Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 w) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (h w)) (nhds z) → (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c)) → ∀ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) → Filter.Eventually (fun w : ℂ => starRingEnd ℂ (h (starRingEnd ℂ (h w))) = w) (nhds z) ∧ ∃ (p : OpenPartialHomeomorph ℂ ℂ) (R : ℝ), (p.source ⊆ U ∧ IsConnected p.source ∧ z ∈ closure p.source ∧ p.target = {t : ℂ | R < Complex.re t} ∧ AnalyticOnNhd ℂ (fun w : ℂ => p w) p.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => p.symm w) p.target ∧ AnalyticOnNhd ℂ h p.source ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) p.source p.source ∧ (∀ w : ℂ, w ∈ p.source → p (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 w) = starRingEnd ℂ (p w) + (1 / 2 : ℂ)) ∧ Set.MapsTo (fun w : ℂ => starRingEnd ℂ (h w)) p.source p.source ∧ (∀ w : ℂ, w ∈ p.source → p (starRingEnd ℂ (h w)) = starRingEnd ℂ (p w)) ∧ (∀ w : ℂ, w ∈ U → ∃ n : ℕ, Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w ∈ p.source) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c ∈ p.source ∧ Complex.im (p (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c)) = 0)) := by
  intro c z h hi hz hperiod hd1 hd2 ht hh hd hhz hc hm U hU hUprops
  obtain ⟨hcU, hUopen, hUconn, hUbounded, hzfrontier, hUmap⟩ := hUprops
  have hinv := marked_reflection_involution hi hz ht hh hhz hm
  have hcomm := marked_reflection_commutes hi hz ht hh hhz hm
  obtain ⟨a, s, e, R1, C, ha, hF⟩ := exists_normalized_infinity hz hd1 hd2
  let G : ℂ → ℂ := fun u => coord a z s ((Tantibar c)^[5] (uncoord a z s u))
  let B : ℂ → ℂ := fun u => coord a z s (conj (h (uncoord a z s u)))
  have hG : ∀ u, G u = coord a z s ((Tantibar c)^[5] (uncoord a z s u)) := fun _ => rfl
  have hBdef : ∀ u, B u = coord a z s (conj (h (uncoord a z s u))) := fun _ => rfl
  obtain ⟨hBlim, hBG, hBB⟩ := normalized_reflection ha hh hhz hd hF hcomm hinv
  let D : ℂ → Prop := fun u => u + s ≠ 0 ∧ AnalyticAt ℂ h (uncoord a z s u)
  have hD : ∀ᶠ u in cocompact ℂ, D u :=
    (eventually_add_ne_zero s).and
      ((uncoord_tendsto (s := s) ha).eventually hh.eventually_analyticAt)
  obtain ⟨p⟩ := exists_symmetric_petal (G := G) (B := B) hF hBlim hBG hD
  have hp : ∀ u ∈ petal p.R, u + s ≠ 0 := fun u hu => (p.property u hu).1
  let q : OpenPartialHomeomorph ℂ ℂ := p.planeChart (z := z) ha hp
  have hqconn : IsConnected q.source := p.connected_planeSource ha hp
  have hqT : MapsTo ((Tantibar c)^[5]) q.source q.source :=
    p.maps_plane ha hp hG p.mapsG
  have hqB : MapsTo (fun w => conj (h w)) q.source q.source :=
    p.maps_plane ha hp hBdef p.mapsB
  have hqTeq : ∀ w ∈ q.source, q ((Tantibar c)^[5] w) = conj (q w) + 1 / 2 :=
    fun _ hw => p.plane_odd_return ha hp hG hw
  have hqBeq : ∀ w ∈ q.source, q (conj (h w)) = conj (q w) :=
    fun _ hw => p.plane_reflection (J := fun w => conj (h w)) ha hp hBdef hw
  have hqanalyticH : AnalyticOnNhd ℂ h q.source := by
    intro w hw
    have he := (p.property (coord a z s w) hw.2.1).2
    rwa [uncoord_coord ha hw.1] at he
  have hqtend : ∀ w ∈ q.source,
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z) := by
    intro w hw
    simpa only [even_return_iterates] using p.plane_orbit_tendsto ha hp hG hw
  have habsorb : ∀ w : ℂ, (∀ n : ℕ, (Tantibar c)^[10 * n] w ≠ z) →
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z) →
      ∀ᶠ n : ℕ in atTop, (Tantibar c)^[10 * n] w ∈ q.source := by
    intro w hne hwt
    have hstep : ∀ n : ℕ, (Tantibar c)^[10 * (n + 1)] w =
        (Tantibar c)^[5] ((Tantibar c)^[5] ((Tantibar c)^[10 * n] w)) := by
      intro n
      rw [show 10 * (n + 1) = 5 + (5 + 10 * n) by omega,
        Function.iterate_add_apply, Function.iterate_add_apply]
    obtain ⟨hesc, hseq⟩ := coordinate_even_sequence ha hz hG hwt hne hstep
    have hev := eventually_mem_good_halfplane p.good (Eventually.of_forall hseq) hesc p.H
    filter_upwards [hev] with n hn
    exact ⟨hne n, hn⟩
  have hct := critical_even_tendsto ht
  have hctail : ∀ᶠ n : ℕ in atTop, (Tantibar c)^[10 * n] c ∈ q.source :=
    habsorb c (fun n => iterate_c_ne hi hz (10 * n)) hct
  have hqU : q.source ⊆ U := by
    apply petal_subset_component hU q.open_source hqconn.isPreconnected hqtend
    obtain ⟨N, hN⟩ := eventually_atTop.mp hctail
    refine ⟨(Tantibar c)^[10 * N] c, hN N le_rfl, ?_⟩
    simpa only [← Function.iterate_mul] using hUmap.iterate N hcU
  have hzclosure : z ∈ closure q.source := mem_closure_of_tendsto hct hctail
  have habsU : ∀ w ∈ U, ∃ n : ℕ, (Tantibar c)^[10 * n] w ∈ q.source := by
    intro w hw
    have hUi : U ⊆ interior {v : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] v) atTop (𝓝 z)} := by
      rw [hU]
      exact connectedComponentIn_subset _ _
    have hwt := interior_subset (hUi hw)
    exact (habsorb w (basin_orbit_ne hUopen hzfrontier hUmap hw) hwt).exists
  have htail : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Tantibar c)^[5 * n] c ∈ q.source ∧ (q ((Tantibar c)^[5 * n] c)).im = 0 := by
    apply eventually_atTop.mp
    have heq : ∀ᶠ n : ℕ in atTop, h ((Tantibar c)^[5 * n] c) = conj ((Tantibar c)^[5 * n] c) :=
      eventually_atTop.mpr hm
    filter_upwards [odd_tail_of_even_tail hqT hctail, heq] with n hn he
    exact ⟨hn, height_zero_of_marking hqBeq hn he⟩
  exact ⟨hinv, q, p.H, hqU, hqconn, hzclosure, rfl,
    p.analytic_planeChart ha hp, p.analytic_planeChart_inverse ha hp,
    hqanalyticH, hqT, hqTeq, hqB, hqBeq, habsU, htail⟩
