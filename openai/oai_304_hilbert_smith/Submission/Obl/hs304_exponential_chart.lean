import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_exponential_trotter_space
import Submission.Obl.hs304_exponential_trotter_defect
import Submission.Obl.hs304_exponential_local_homeomorph
import Submission.Obl.hs304_exponential_chart.Coordinates
import Submission.Obl.hs304_exponential_chart.Product
import Submission.Obl.hs304_exponential_chart.Gauge
import Submission.Obl.hs304_exponential_chart.OneParameter
import Submission.Obl.hs304_exponential_chart.CompactCurves
set_option linter.unusedVariables false

/-!
# `Submission.hs304_exponential_chart`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_exponential_chart`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_exponential_chart/`
belong to this obligation.
-/

theorem Submission.hs304_exponential_chart : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G], (∃ (l : G → ℝ) (r C : ℝ), (∀ x, 0 ≤ l x) ∧ (∀ x, l x = 0 ↔ x = 1) ∧ (∀ x, l x⁻¹ = l x) ∧ (∀ x y, l (x * y) ≤ l x + l y) ∧ Continuous l ∧ (∀ U : Set G, U ∈ nhds (1 : G) → ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U) ∧ 0 < r ∧ 1 ≤ C ∧ (∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → l (x ^ i) < r) → (n : ℝ) * l x ≤ C * l (x ^ n)) ∧ (∀ x y : G, l x < r → l y < r → l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)) → ∃ k : ℕ, (∃ (γ : (EuclideanSpace ℝ (Fin k)) → ℝ → G) (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) G) (r B : ℝ), Continuous (fun p : (EuclideanSpace ℝ (Fin k)) × ℝ => γ p.1 p.2) ∧ (∀ v s t, γ v (s + t) = γ v s * γ v t) ∧ (∀ t, γ 0 t = 1) ∧ (∀ v s t, γ (s • v) t = γ v (s * t)) ∧ (∀ φ : ℝ → G, Continuous φ → (∀ s t, φ (s + t) = φ s * φ t) → ∃! v : (EuclideanSpace ℝ (Fin k)), ∀ t, φ t = γ v t) ∧ (∀ v w t, Filter.Tendsto (fun n : ℕ => (γ v (t / ((n + 1 : ℕ) : ℝ)) * γ w (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) Filter.atTop (nhds (γ (v + w) t))) ∧ 0 ∈ e.source ∧ (∀ v ∈ e.source, e v = γ v 1) ∧ 0 < r ∧ Metric.ball 0 r ⊆ e.source ∧ 0 ≤ B ∧ (∀ v w : (EuclideanSpace ℝ (Fin k)), ‖v‖ < r → ‖w‖ < r → e v * e w ∈ e.target ∧ ‖e.symm (e v * e w) - (v + w)‖ ≤ B * ‖v‖ * ‖w‖)) := by
  intro G _ _ _ _ _ _ h
  rcases h with ⟨l, R, C, _hn, hzero, hinv, hmul, hc, hsmall, hR, hC, hescape, hcomm⟩
  let g : Submission.Obl.hs304_exponential_chart.Gauge G := {
    length := {
      toFun := l
      map_one' := (hzero 1).2 rfl
      mul_le' := hmul
      inv' := hinv
      eq_one_of_map_eq_zero' := fun x hx => (hzero x).1 hx }
    continuous_length := hc
    small_ball := hsmall
    radius := R
    constant := C
    radius_pos := hR
    one_le_constant := hC
    escape := hescape
    commutator := hcomm }
  have hg := And.intro g.continuous_length
    (And.intro g.small_ball (And.intro g.radius_pos
      (And.intro g.one_le_constant (And.intro g.escape g.commutator))))
  obtain ⟨A, M, hA, hM, hz, hs, ht⟩ :=
    Submission.hs304_exponential_trotter_space g.length g.radius g.constant hg
  letI := A
  letI := M
  letI := hA
  letI := hM
  obtain ⟨S, hSc, hSn⟩ :=
    Submission.Obl.hs304_exponential_chart.OneParameter.exists_compact_mem_nhds_one g
  letI : LocallyCompactSpace
      (Submission.Obl.hs304_exponential_chart.OneParameter G) :=
    hSc.locallyCompactSpace_of_mem_nhds_of_addGroup hSn
  letI : FiniteDimensional ℝ
      (Submission.Obl.hs304_exponential_chart.OneParameter G) :=
    FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨k, γ, hγ⟩ :=
    Submission.Obl.hs304_exponential_chart.coordinates_of_vector_structure hz hs ht
  obtain ⟨δ, D, hδ, hD, hdefect⟩ :=
    Submission.hs304_exponential_trotter_defect g.length g.radius g.constant k γ hg hγ
  obtain ⟨e, a, ρ, he0, he, ha, hρ, hsource, hlower⟩ :=
    Submission.hs304_exponential_local_homeomorph g.length g.radius g.constant k γ hg hγ
  obtain ⟨r, B, hr, hball, hB, hprod⟩ :=
    Submission.Obl.hs304_exponential_chart.product_bound_of_gauge_defect g.length γ e
      hγ.1 hγ.2.2.1 he0 he a ρ δ D ha hρ hδ hD hsource hlower hdefect
  exact ⟨k, γ, e, r, B, hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2.1,
    hγ.2.2.2.2.1, hγ.2.2.2.2.2, he0, he, hr, hball, hB, hprod⟩
