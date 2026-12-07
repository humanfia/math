import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five
import Submission.Obl.escaping_critical_height_protection
import Submission.Obl.simple_parabolic_five_component_gate

-- v4.36 port: noncomputable section
noncomputable section


/-!
# A direct route to o005 through a single protected exit point

The frozen o005 statement asks for an open `B` such that every exterior cord at a
frontier point yields a marked germ.  The split of o005 (o013 + o015) obtains this by
classifying *every* exposed Mandelbar point of `frontier B`, which forces the whole
root-arc hull between the two characteristic ray impressions to be analysed (and,
through o064/o085, the parabolic-arc theorem).

This file proves that much less suffices.  If every path in Mandelbar that leaves
`closure B` (immediately and for good) leaves it at one and the same parameter `c`,
and `c` is a simple parabolic frontier point of the marked component whose critical
Ecalle height is attained by an escaping point of the repelling cylinder, then the
cord clause of o005 is vacuous: the accepted gate radius (o065) puts every cord on the
open-gate side, and the accepted protection theorem (o014) then forces it out of
Mandelbar.

`exit_eq_of_nested_wakes` supplies the single-exit hypothesis from a decreasing
sequence of open wakes `W n` whose frontiers meet Mandelbar only at points `m n`
converging to `c` (for instance parameter-ray pairs landing at Misiurewicz parameters
`m n`): the last exit from each `closure (W n)` must happen at `m n`.
-/

namespace Submission.Obl.wake_marked_germ_geometry

open Filter Topology LeanEval.ComplexAnalysis

/-- The connected component of the attracting exact-period-five locus containing the
marked parameter `cW` (the `H` of o064/o065). -/
def markedH : Set ℂ :=
  connectedComponentIn {a : ℂ | ∃ p : ℂ, Nat.iterate (Tantibar a) 5 p = p ∧
    (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (Tantibar a) n p ≠ p) ∧
    ‖deriv (Nat.iterate (Tantibar a) 10) p‖ < 1} (Complex.mk (-5883 / 5000) (447 / 2500))

/-- **Last exit through nested wakes.** If the open sets `W n` decrease, each frontier
meets `M` only in `m n`, `m n → c`, and `closure B ∩ M` is the trace on `M` of
`⋂ n, closure (W n)`, then every path in `M` that leaves `closure B` immediately and
for good leaves it at `c`. -/
theorem exit_eq_of_nested_wakes (M B : Set ℂ) (W : ℕ → Set ℂ) (m : ℕ → ℂ) (c : ℂ)
    (hWo : ∀ n, IsOpen (W n)) (hWanti : Antitone W)
    (hfr : ∀ n, frontier (W n) ∩ M ⊆ {m n})
    (hm : Tendsto m atTop (𝓝 c))
    (hB1 : closure B ⊆ ⋂ n, closure (W n))
    (hB2 : (⋂ n, closure (W n)) ∩ M ⊆ closure B)
    (γ : C(unitInterval, ℂ)) (t₀ : unitInterval) (hγ : ∀ t, γ t ∈ M)
    (ht₀B : γ t₀ ∈ closure B) (ht₀ : t₀ < 1) (hout : ∀ t, t₀ < t → γ t ∉ closure B) :
    γ t₀ = c := by
  by_contra hne
  set ε : ℝ := dist (γ t₀) c / 2 with hε
  have hεpos : 0 < ε := by
    have := dist_pos.2 hne
    linarith
  -- continuity of `γ` at `t₀`
  have hcont : ∀ᶠ t in 𝓝 t₀, dist (γ t) (γ t₀) < ε :=
    (γ.continuous.tendsto t₀).eventually (Metric.ball_mem_nhds _ hεpos)
  -- points slightly after `t₀`
  obtain ⟨t₁, ht₀₁, ht₁ball⟩ : ∃ t₁ : unitInterval, t₀ < t₁ ∧
      ∀ s : unitInterval, t₀ ≤ s → s ≤ t₁ → dist (γ s) (γ t₀) < ε := by
    rw [Metric.eventually_nhds_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont
    -- choose `t₁ = min (t₀ + δ/2) 1`
    have h1 : (t₀ : ℝ) < 1 := ht₀
    set s₁ : ℝ := min ((t₀ : ℝ) + δ / 2) 1 with hs₁
    have hs₁mem : s₁ ∈ unitInterval := by
      constructor
      · have : (0 : ℝ) ≤ t₀ := t₀.2.1
        have : (0 : ℝ) ≤ (t₀ : ℝ) + δ / 2 := by linarith
        exact le_min this zero_le_one
      · exact min_le_right _ _
    refine ⟨⟨s₁, hs₁mem⟩, ?_, ?_⟩
    · show (t₀ : ℝ) < s₁
      exact lt_min (by linarith) h1
    · intro s hs0 hs1
      apply hball
      have hs0' : (t₀ : ℝ) ≤ s := hs0
      have hs1' : (s : ℝ) ≤ s₁ := hs1
      have : (s : ℝ) ≤ (t₀ : ℝ) + δ / 2 := le_trans hs1' (min_le_left _ _)
      show dist s t₀ < δ
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
  -- `γ t₁` is outside `⋂ closure (W n)`, hence outside `closure (W n₀)` for some `n₀`
  have ht₁F : γ t₁ ∉ ⋂ n, closure (W n) := fun h => hout t₁ ht₀₁ (hB2 ⟨h, hγ t₁⟩)
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, γ t₁ ∉ closure (W n₀) := by
    by_contra hall
    push_neg at hall
    exact ht₁F (Set.mem_iInter.2 hall)
  -- `m n` is eventually close to `c`
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, ∀ n, n₁ ≤ n → dist (m n) c < ε :=
    Metric.tendsto_atTop.1 hm ε hεpos
  set n := max n₀ n₁ with hn
  have hγ₁n : γ t₁ ∉ closure (W n) := fun h =>
    hn₀ (closure_mono (hWanti (le_max_left n₀ n₁)) h)
  have hmn : dist (m n) c < ε := hn₁ n (le_max_right _ _)
  have ht₀n : γ t₀ ∈ closure (W n) := Set.mem_iInter.1 (hB1 ht₀B) n
  -- the last time in `[t₀, t₁]` at which `γ` lies in `closure (W n)`
  set S : Set ℝ := {s : ℝ | ∃ h : s ∈ unitInterval, (t₀ : ℝ) ≤ s ∧ s ≤ t₁ ∧
    γ ⟨s, h⟩ ∈ closure (W n)} with hS
  have hSne : (t₀ : ℝ) ∈ S := ⟨t₀.2, le_rfl, le_of_lt ht₀₁, ht₀n⟩
  have hSbdd : BddAbove S := ⟨t₁, fun s hs => hs.2.2.1⟩
  set τ : ℝ := sSup S with hτ
  have hτge : (t₀ : ℝ) ≤ τ := le_csSup hSbdd hSne
  have hτle : τ ≤ t₁ := csSup_le ⟨_, hSne⟩ fun s hs => hs.2.2.1
  have hτmem : τ ∈ unitInterval :=
    ⟨le_trans t₀.2.1 hτge, le_trans hτle t₁.2.2⟩
  -- `S` is closed, so `τ ∈ S`
  have hSclosed : IsClosed S := by
    have hcl : IsClosed {s : unitInterval | (t₀ : ℝ) ≤ s ∧ (s : ℝ) ≤ t₁ ∧
        γ s ∈ closure (W n)} := by
      refine (isClosed_le continuous_const continuous_subtype_val).and
        ((isClosed_le continuous_subtype_val continuous_const).and ?_)
      exact isClosed_closure.preimage γ.continuous
    have hemb : Topology.IsClosedEmbedding (fun s : unitInterval => (s : ℝ)) :=
      isClosed_Icc.isClosedEmbedding_subtypeVal
    have := hemb.isClosedMap _ hcl
    convert this using 1
    ext s
    constructor
    · rintro ⟨h, h1, h2, h3⟩
      exact ⟨⟨s, h⟩, ⟨h1, h2, h3⟩, rfl⟩
    · rintro ⟨s', ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨s'.2, h1, h2, h3⟩
  have hτS : τ ∈ S := hSclosed.csSup_mem ⟨_, hSne⟩ hSbdd
  obtain ⟨hτI, -, -, hτW⟩ := hτS
  set u : unitInterval := ⟨τ, hτI⟩ with hu
  -- `τ < t₁`, since `γ t₁ ∉ closure (W n)`
  have hτlt : τ < t₁ := by
    rcases lt_or_eq_of_le hτle with h | h
    · exact h
    · exfalso
      apply hγ₁n
      have : u = t₁ := Subtype.ext h
      rw [← this]
      exact hτW
  -- after `τ` (up to `t₁`) the path is outside `closure (W n)`
  have hafter : ∀ s : unitInterval, τ < s → (s : ℝ) ≤ t₁ → γ s ∉ closure (W n) := by
    intro s hs hs1 hsW
    have : (s : ℝ) ∈ S := ⟨s.2, le_trans hτge (le_of_lt hs), hs1, hsW⟩
    exact absurd (le_csSup hSbdd this) (not_le.2 hs)
  -- hence `γ u` is not in the open set `W n`
  have huW : γ u ∉ W n := by
    intro hW
    have hev : ∀ᶠ s in 𝓝 u, γ s ∈ W n :=
      (γ.continuous.tendsto u).eventually ((hWo n).mem_nhds hW)
    -- points of `(τ, t₁]` arbitrarily close to `u`
    have hfreq : ∃ᶠ s : unitInterval in 𝓝 u, τ < (s : ℝ) ∧ (s : ℝ) ≤ t₁ := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [Metric.mem_nhds_iff] at hV
      obtain ⟨ρ, hρ, hρV⟩ := hV
      set s' : ℝ := min (τ + ρ / 2) t₁ with hs'
      have hs'mem : s' ∈ unitInterval :=
        ⟨le_trans hτI.1 (le_min (by linarith) (le_of_lt hτlt)), le_trans (min_le_right _ _)
          t₁.2.2⟩
      have h1 : τ < s' := lt_min (by linarith) hτlt
      have h2 : s' ≤ τ + ρ / 2 := min_le_left _ _
      refine ⟨⟨s', hs'mem⟩, hρV ?_, h1, min_le_right _ _⟩
      rw [Metric.mem_ball, Subtype.dist_eq]
      show dist s' τ < ρ
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    obtain ⟨s, ⟨hs1, hs2⟩, hsW⟩ := (hfreq.and_eventually hev).exists
    exact hafter s hs1 hs2 (subset_closure hsW)
  have hufr : γ u ∈ frontier (W n) := by
    rw [frontier, (hWo n).interior_eq]
    exact ⟨hτW, huW⟩
  have hum : γ u = m n := hfr n ⟨hufr, hγ u⟩
  -- but `γ u` is within `ε` of `γ t₀`, while `m n` is within `ε` of `c`
  have hdu : dist (γ u) (γ t₀) < ε := ht₁ball u hτge (le_of_lt hτlt)
  have htri : dist (γ t₀) c ≤ dist (γ t₀) (γ u) + dist (γ u) c := dist_triangle _ _ _
  rw [hum] at hdu htri
  rw [dist_comm] at hdu
  have : dist (γ t₀) c < 2 * ε := by linarith
  rw [hε] at this
  linarith

/-- **o005 from a single protected exit point.**  Suppose `B` is open, contains `cW`
and the marked component `H`, and excludes `0` from its closure; suppose every path in
Mandelbar that leaves `closure B` for good leaves it at the simple parabolic frontier
point `c` of `H`; and suppose that in every normalized coordinate pair at `(c, z)` the
critical Ecalle height is attained by an escaping point of the repelling cylinder.
Then `B, c, z` witness the frozen statement of o005 (the cord clause is vacuous). -/
theorem wake_of_single_protected_exit (B : Set ℂ) (c z : ℂ)
    (hBo : IsOpen B) (hcW : Complex.mk (-5883 / 5000) (447 / 2500) ∈ B)
    (h0 : (0 : ℂ) ∉ closure B) (hHB : markedH ⊆ B)
    (hD1 : Complex.im (c ^ 3) ≠ 0)
    (hD2 : Function.Injective (fun n : ℕ => Nat.iterate (Tantibar c) (n) (0)))
    (hD3 : Nat.iterate (Tantibar c) (5) (z) = z)
    (hD4 : ∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (Tantibar c) (n) (z) ≠ z)
    (hD5 : deriv (Nat.iterate (Tantibar c) 10) z = 1)
    (hD6 : deriv (deriv (Nat.iterate (Tantibar c) 10)) z ≠ 0)
    (hD7 : Filter.Tendsto (fun n : ℕ => Nat.iterate (Tantibar c) (5 * n) (c))
      Filter.atTop (nhds z))
    (hfr : c ∈ frontier markedH)
    (hesc : ∀ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ),
      (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (Tantibar c) 5) U U ∧
        (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (Tantibar c) (10 * n) (w))
          Filter.atTop (nhds z)) ∧
        DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧
        (∀ w ∈ U, Φ (Nat.iterate (Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧
        (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧
        Filter.Eventually (fun n : ℕ => Nat.iterate (Tantibar c) (10 * n) (c) ∈ U)
          Filter.atTop) →
      (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧
        (∀ ξ : ℂ, ξ.re < -R - 1 →
          Nat.iterate (Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧
        Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R})
          (nhds z)) →
      ∃ ζ : ℂ, ζ.re < -R ∧
        Filter.Eventually
          (fun n : ℕ => (Φ (Nat.iterate (Tantibar c) (10 * n) (c))).im = ζ.im)
          Filter.atTop ∧
        ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (Tantibar c) (n) (Ψ ζ)‖ ≤ M))
    (hexit : ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), (∀ t, γ t ∈ Mandelbar) →
      γ t₀ ∈ closure B → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) → γ t₀ = c) :
    ∃ B : Set ℂ, ∃ c z : ℂ, IsOpen B ∧ Complex.mk (-5883 / 5000) (447 / 2500) ∈ B ∧ (0 : ℂ) ∉ closure B ∧ Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) ∧ (∀ c₀ ∈ frontier B ∩ LeanEval.ComplexAnalysis.Mandelbar, ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), (∀ t, γ t ∈ LeanEval.ComplexAnalysis.Mandelbar) → γ t₀ = c₀ → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = starRingEnd ℂ z ∧ Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (w)) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (h w)) (nhds z) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)))) := by
  refine ⟨B, c, z, hBo, hcW, h0, hD1, hD2, hD3, hD4, hD5, hD6, hD7, ?_⟩
  intro c₀ hc₀ γ t₀ hγ hγt₀ ht₀ hout
  exfalso
  have ht₀B : γ t₀ ∈ closure B := hγt₀ ▸ frontier_subset_closure hc₀.1
  have hγc : γ t₀ = c := hexit γ t₀ hγ ht₀B ht₀ hout
  obtain ⟨Φ, Ψ, U, R, hAtt, hRep⟩ :=
    Submission.normalized_fatou_coordinates_five c z hD1 hD2 hD3 hD4 hD5 hD6 hD7
  obtain ⟨ζ, hζre, hζim, hζesc⟩ := hesc Φ Ψ U R hAtt hRep
  obtain ⟨rS, hrS, hgate⟩ := Submission.simple_parabolic_five_component_gate markedH c z rfl hfr
    ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7⟩
  obtain ⟨r, hr, hrle, hprot⟩ := Submission.escaping_critical_height_protection c z Φ Ψ U R ζ
    hD1 hD2 hD3 hD4 hD5 hD6 hD7 hAtt hRep hζre hζim hζesc rS hrS
  obtain ⟨t, -, htM⟩ := hprot γ t₀ hγc ht₀ (fun t ht hdist w hw =>
    hgate (γ t) (lt_of_lt_of_le hdist hrle)
      (fun hcl => hout t ht (closure_mono hHB hcl)) w hw)
  exact htM (hγ t)

end Submission.Obl.wake_marked_germ_geometry
