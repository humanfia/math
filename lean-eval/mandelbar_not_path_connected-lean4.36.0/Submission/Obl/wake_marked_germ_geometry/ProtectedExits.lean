import Submission.Port.RealIrreducible
import Submission.Obl.wake_marked_germ_geometry.SingleExit

-- v4.36 port: noncomputable section
noncomputable section


/-!
# o005 from protected exit points

`wake_of_protected_exits` weakens the interface of the o005 split (o013 + o015) in two
ways.

* Only *exit points* are constrained: points `γ t₀` of `closure B` at which some path in
  Mandelbar leaves `closure B` for good.  The split's child o015 constrains every exposed
  Mandelbar point of `frontier B`.
* At an exit point only the dichotomy of o015 is required (critical height `0`, or an
  escaping point of the repelling cylinder at the critical height), not the access-height
  bound `|t| ≤ u` of o032/o064.  In particular root-arc points whose critical height lies
  beyond the characteristic access but is still attained by an escaping point are allowed.

The marked germ of the height-zero case is supplied by the frozen statement of o013,
taken here as a hypothesis `hgerm` (it is exactly `Submission.equator_in_filled_julia_marked_germ`),
so this file builds before o013 is integrated.  The proof is the case split of the o005
split's glue: either some parabolic pair already carries a marked germ (then every cord
is answered by it), or every cord is impossible by o065 + o014.
-/

namespace Submission.Obl.wake_marked_germ_geometry

open Filter Topology LeanEval.ComplexAnalysis

/-- The simple parabolic data of o005 (the `Data` of the o005 split). -/
def ParabolicData (c z : ℂ) : Prop :=
  Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (Tantibar c) (n) (0)) ∧
    Nat.iterate (Tantibar c) (5) (z) = z ∧
    (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (Tantibar c) (n) (z) ≠ z) ∧
    deriv (Nat.iterate (Tantibar c) 10) z = 1 ∧
    deriv (deriv (Nat.iterate (Tantibar c) 10)) z ≠ 0 ∧
    Filter.Tendsto (fun n : ℕ => Nat.iterate (Tantibar c) (5 * n) (c)) Filter.atTop (nhds z)

/-- The marked germ of o005's conclusion. -/
def MarkedGerm (c z : ℂ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = starRingEnd ℂ z ∧
    Filter.Eventually (fun w : ℂ => h (Nat.iterate (Tantibar c) (10) (w)) =
      Nat.iterate (Tantibar (starRingEnd ℂ c)) (10) (h w)) (nhds z) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (Tantibar c) (5 * n) (c)) =
      starRingEnd ℂ (Nat.iterate (Tantibar c) (5 * n) (c)))

/-- A normalized attracting coordinate (o012's first conjunct). -/
def AttCoord (c z : ℂ) (Φ : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (Tantibar c) 5) U U ∧
    (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (Tantibar c) (10 * n) (w))
      Filter.atTop (nhds z)) ∧
    DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧
    (∀ w ∈ U, Φ (Nat.iterate (Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧
    (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧
    Filter.Eventually (fun n : ℕ => Nat.iterate (Tantibar c) (10 * n) (c) ∈ U) Filter.atTop

/-- A normalized repelling parametrization (o012's second conjunct). -/
def RepCoord (c z : ℂ) (Ψ : ℂ → ℂ) (R : ℝ) : Prop :=
  DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧
    (∀ ξ : ℂ, ξ.re < -R - 1 →
      Nat.iterate (Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧
    Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)

/-- `z` cuts the filled Julia set of `f_c` (the `Root` of the o005 split). -/
def CutsFilledJulia (c z : ℂ) : Prop :=
  ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (Tantibar c) (n) (w)‖ ≤ M} \ {z})

/-- The height dichotomy of o015 for one coordinate pair: critical height `0`, or an
escaping point of the repelling cylinder at the critical height. -/
def HeightDichotomy (c : ℂ) (Φ Ψ : ℂ → ℂ) (R : ℝ) : Prop :=
  Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (Tantibar c) (10 * n) (c))).im = 0)
      Filter.atTop ∨
    ∃ ζ : ℂ, ζ.re < -R ∧
      Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (Tantibar c) (10 * n) (c))).im = ζ.im)
        Filter.atTop ∧
      ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (Tantibar c) (n) (Ψ ζ)‖ ≤ M)

/-- A protected parameter: a simple parabolic frontier point of the marked component,
cutting its filled Julia set, with the height dichotomy in every normalized pair. -/
def ProtectedParameter (c : ℂ) : Prop :=
  ∃ z : ℂ, ParabolicData c z ∧ CutsFilledJulia c z ∧ c ∈ frontier markedH ∧
    ∀ (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), AttCoord c z Φ U → RepCoord c z Ψ R →
      HeightDichotomy c Φ Ψ R

/-- The frozen statement of o013 (`Submission.equator_in_filled_julia_marked_germ`). -/
def EquatorGermStatement : Prop :=
  ∀ (c z : ℂ) (Φ Ψ : ℂ → ℂ) (U : Set ℂ) (R : ℝ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → ¬ IsPreconnected ({w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (w)‖ ≤ M} \ {z}) → (IsOpen U ∧ IsPreconnected U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5) U U ∧ (∀ w ∈ U, Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (w)) Filter.atTop (nhds z)) ∧ DifferentiableOn ℂ Φ U ∧ Set.InjOn Φ U ∧ (∀ w ∈ U, Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (w)) = starRingEnd ℂ (Φ w) + 1 / 2) ∧ (∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ) ∧ Filter.Eventually (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c) ∈ U) Filter.atTop) → (DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ Set.InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧ (∀ ξ : ℂ, ξ.re < -R - 1 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2)) ∧ Filter.Tendsto Ψ (Filter.cocompact ℂ ⊓ Filter.principal {ξ : ℂ | ξ.re < -R}) (nhds z)) → Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) (c))).im = 0) Filter.atTop → (∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (Ψ (x : ℂ))‖ ≤ M) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = starRingEnd ℂ z ∧ Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (w)) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (h w)) (nhds z) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)))

/-- **No exit through a protected parameter**, unless a marked germ already exists.
If `c` is protected and no simple parabolic pair carries a marked germ, then no path in
Mandelbar leaves `closure B ⊇ markedH` for good at `c`. -/
theorem no_exit_at_protected (hgerm : EquatorGermStatement) (B : Set ℂ)
    (hHB : markedH ⊆ B) (hnoMG : ¬ ∃ c z : ℂ, ParabolicData c z ∧ MarkedGerm c z)
    (c : ℂ) (hc : ProtectedParameter c)
    (γ : C(unitInterval, ℂ)) (t₀ : unitInterval) (hγ : ∀ t, γ t ∈ Mandelbar)
    (hγc : γ t₀ = c) (ht₀ : t₀ < 1) (hout : ∀ t, t₀ < t → γ t ∉ closure B) : False := by
  obtain ⟨z, hD, hroot, hfr, hdich⟩ := hc
  obtain ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7⟩ := hD
  obtain ⟨Φ, Ψ, U, R, hAtt, hRep⟩ :=
    Submission.normalized_fatou_coordinates_five c z hD1 hD2 hD3 hD4 hD5 hD6 hD7
  -- an escaping point at the critical height
  obtain ⟨ζ, hζre, hζim, hζesc⟩ : ∃ ζ : ℂ, ζ.re < -R ∧
      Filter.Eventually (fun n : ℕ => (Φ (Nat.iterate (Tantibar c) (10 * n) (c))).im = ζ.im)
        Filter.atTop ∧
      ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (Tantibar c) (n) (Ψ ζ)‖ ≤ M) := by
    rcases hdich Φ Ψ U R hAtt hRep with h0 | hesc
    · -- height zero: the equator is not in the filled Julia set, else o013 gives a germ
      by_contra hno
      apply hnoMG
      refine ⟨c, z, ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7⟩, ?_⟩
      refine hgerm c z Φ Ψ U R hD1 hD2 hD3 hD4 hD5 hD6 hD7 hroot hAtt hRep h0 ?_
      intro x hx
      by_contra hxesc
      apply hno
      refine ⟨(x : ℂ), by simpa using hx, ?_, hxesc⟩
      simpa using h0
    · exact hesc
  obtain ⟨rS, hrS, hgate⟩ := Submission.simple_parabolic_five_component_gate markedH c z rfl hfr
    ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7⟩
  obtain ⟨r, hr, hrle, hprot⟩ := Submission.escaping_critical_height_protection c z Φ Ψ U R ζ
    hD1 hD2 hD3 hD4 hD5 hD6 hD7 hAtt hRep hζre hζim hζesc rS hrS
  obtain ⟨t, -, htM⟩ := hprot γ t₀ hγc ht₀ (fun t ht hdist w hw =>
    hgate (γ t) (lt_of_lt_of_le hdist hrle)
      (fun hcl => hout t ht (closure_mono hHB hcl)) w hw)
  exact htM (hγ t)

/-- **o005 from protected exit points.**  `B` is open, contains `cW` and the marked
component, excludes `0` from its closure, and every point at which a path in Mandelbar
leaves `closure B` for good is a protected parameter; `(c, z)` is any simple parabolic
pair (for instance o011's witness).  Then o005's frozen statement holds. -/
theorem wake_of_protected_exits (hgerm : EquatorGermStatement) (B : Set ℂ) (c z : ℂ)
    (hBo : IsOpen B) (hcW : Complex.mk (-5883 / 5000) (447 / 2500) ∈ B)
    (h0 : (0 : ℂ) ∉ closure B) (hHB : markedH ⊆ B) (hD : ParabolicData c z)
    (hexit : ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), (∀ t, γ t ∈ Mandelbar) →
      γ t₀ ∈ closure B → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) →
      ProtectedParameter (γ t₀)) :
    ∃ B : Set ℂ, ∃ c z : ℂ, IsOpen B ∧ Complex.mk (-5883 / 5000) (447 / 2500) ∈ B ∧ (0 : ℂ) ∉ closure B ∧ Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) ∧ (∀ c₀ ∈ frontier B ∩ LeanEval.ComplexAnalysis.Mandelbar, ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), (∀ t, γ t ∈ LeanEval.ComplexAnalysis.Mandelbar) → γ t₀ = c₀ → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = starRingEnd ℂ z ∧ Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (w)) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (h w)) (nhds z) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)))) := by
  by_cases hMG : ∃ c z : ℂ, ParabolicData c z ∧ MarkedGerm c z
  · -- a marked germ answers every cord
    obtain ⟨c', z', ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7⟩, hg⟩ := hMG
    exact ⟨B, c', z', hBo, hcW, h0, hD1, hD2, hD3, hD4, hD5, hD6, hD7,
      fun _ _ _ _ _ _ _ _ => hg⟩
  · obtain ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7⟩ := hD
    refine ⟨B, c, z, hBo, hcW, h0, hD1, hD2, hD3, hD4, hD5, hD6, hD7, ?_⟩
    intro c₀ hc₀ γ t₀ hγ hγt₀ ht₀ hout
    exfalso
    have ht₀B : γ t₀ ∈ closure B := hγt₀ ▸ frontier_subset_closure hc₀.1
    exact no_exit_at_protected hgerm B hHB hMG (γ t₀)
      (hexit γ t₀ hγ ht₀B ht₀ hout) γ t₀ hγ rfl ht₀ hout

end Submission.Obl.wake_marked_germ_geometry
