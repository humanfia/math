/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/Conclusion.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.FrozenR
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Frozen

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

open Submission.Lib.BR3Incidence (Plane)
open scoped Classical

/-- The geometric and profile hypotheses in the conclusion of the frozen
transfer statement. Both paired caps retain their original pencil roots. -/
def UncappedInput (ρ τ η s d θ : ℝ) (n : ℕ)
    (q : ℕ → Plane → Fin 2 → ℤ) (N : ℕ)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) : Prop :=
  MI.CFrozen ρ η s d P m T ∧
    (P.card : ℝ) ≤ ρ ^ (-d - η) ∧
    (m : ℝ) ≤ ρ ^ (-s - η) ∧
    (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => q k z = q k x)).card =
        (P.filter (fun z => q k z = q k y)).card) ∧
    (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => q k z = q k l)).card =
        ((T y).filter (fun z => q k z = q k l')).card) ∧
    (∃ k : ℕ, k ≤ n ∧
      ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ d < ((P.image (q k)).card : ℝ)) ∧
    (∀ a b : ℕ, a < b → b ≤ n → ∀ x ∈ P,
      ((P.image (q b)).card : ℝ) * (((T x).image (q (b - a))).card : ℝ) ≤
        ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 *
          ((P.image (q a)).card : ℝ) * (((T x).image (q 0)).card : ℝ)) ∧
    (∀ a b : ℕ, a < b → b ≤ n → ∀ x ∈ P,
      ((P.image (q a)).card : ℝ) * (((T x).image (q (b - a))).card : ℝ) ≤
        ρ ^ (-τ) * ((P.image (q b)).card : ℝ) *
          (((T x).image (q 0)).card : ℝ))

/-- The precise output quantifiers of o164 at one parameter pair. The gain,
tolerance and cap allowance all precede the block length. -/
def WindowTransfer (s d θ γ : ℝ) : Prop :=
  ∃ τ e η : ℝ, 0 < τ ∧ τ ≤ min θ γ / 100 ∧ 0 < e ∧ 0 < η ∧
    ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
        ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
      ∀ q : ℕ → Plane → Fin 2 → ℤ,
        (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        UncappedInput ρ τ η s d θ n q N P m T →
          c * ρ ^ (-((d + s) / 2 - γ + e)) * m ≤ ((P.biUnion T).card : ℝ)

/-- An unrestricted positive incidence gain supplies the transfer conclusion
with exactly its required order of constants. -/
theorem windowTransfer_of_R_gain {s d θ γ e₀ : ℝ}
    (hθ : 0 < θ) (hγ : 0 < γ) (he₀ : 0 < e₀)
    (hR : MI.RFrozen s d ((d + s) / 2 - γ + e₀)) :
    WindowTransfer s d θ γ := by
  obtain ⟨η, D, c, hη, hD, hc, hbound⟩ := hR (e₀ / 2) (half_pos he₀)
  refine ⟨min θ γ / 200, e₀ / 2, η, div_pos (lt_min hθ hγ) (by norm_num),
    ?_, half_pos he₀, hη, fun _ _ => ⟨D, c, hD, hc, ?_⟩⟩
  · have hmin : 0 < min θ γ := lt_min hθ hγ
    linarith
  · intro ρ hρ hρD _ n _ _ q _ P m T hinput
    have hexp : -((d + s) / 2 - γ + e₀) + e₀ / 2 =
        -((d + s) / 2 - γ + e₀ / 2) := by ring
    simpa only [hexp] using hbound ρ hρ hρD P m T hinput.1

/-- The accepted exact-cardinality incidence interface and the frozen
configuration predicate express the same hypotheses. -/
theorem frozenR_iff_incidenceBound {s d b : ℝ} :
    MI.RFrozen s d b ↔
      Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.IncidenceBound
        s d b := by
  classical
  rw [← Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.rawIncidenceBound_iff]
  constructor
  · intro h α hα
    obtain ⟨η, D, c, hη, hD, hc, hbound⟩ := h α hα
    refine ⟨η, D, c, hη, hD, hc, ?_⟩
    intro ρ hρ hρD P hP hbox hsep hnc m T hm hT
    exact hbound ρ hρ hρD P m T ⟨hP, hbox, hsep, hnc, hm, hT⟩
  · intro h α hα
    obtain ⟨η, D, c, hη, hD, hc, hbound⟩ := h α hα
    refine ⟨η, D, c, hη, hD, hc, ?_⟩
    intro ρ hρ hρD P m T hcfg
    exact hbound ρ hρ hρD P hcfg.1 hcfg.2.1 hcfg.2.2.1 hcfg.2.2.2.1
      m T hcfg.2.2.2.2.1 hcfg.2.2.2.2.2

/-- An accepted-library incidence gain may be used directly in the frozen
transfer conclusion. -/
theorem windowTransfer_of_incidence_gain {s d θ γ e₀ : ℝ}
    (hθ : 0 < θ) (hγ : 0 < γ) (he₀ : 0 < e₀)
    (hR : Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.IncidenceBound
      s d ((d + s) / 2 - γ + e₀)) : WindowTransfer s d θ γ :=
  windowTransfer_of_R_gain hθ hγ he₀ (frozenR_iff_incidenceBound.mpr hR)

/-- The epsilon estimate settles a fixed strip next to the classical
threshold, including the lower dimension boundary when it lies in that strip. -/
theorem windowTransfer_classical_strip {κ γ e₁ : ℝ}
    (hγ : 0 < γ) (he₁ : 0 < e₁)
    (hgain : ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      MI.RFrozen s d (s + e₁))
    {s d θ : ℝ} (hs : κ ≤ s) (hs1 : s ≤ 1 - κ)
    (hsd : s + κ ≤ d) (hd : d ≤ 2 - s) (hθ : 0 < θ)
    (hgap : (d - s) / 2 ≤ γ + e₁ / 2) : WindowTransfer s d θ γ := by
  apply windowTransfer_of_incidence_gain hθ hγ (show 0 < e₁ / 4 by positivity)
  apply (frozenR_iff_incidenceBound.mp (hgain s d hs hs1 hsd hd)).mono
  linarith

/-- The accepted endpoint strip supplies the full transfer conclusion on
a uniform neighborhood of the upper dimension boundary. -/
theorem windowTransfer_endpoint_strip {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 → MI.RFrozen s (2 - s) 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ s d θ : ℝ,
      κ ≤ s → s ≤ 1 - κ → 2 - s - r ≤ d → d ≤ 2 - s →
      0 < θ → WindowTransfer s d θ γ := by
  obtain ⟨r, hr, hstrip⟩ :=
    Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.endpoint_strip
      hκ hγ (fun s hs hs1 => frozenR_iff_incidenceBound.mp (hendpoint s hs hs1))
  refine ⟨r, hr, ?_⟩
  intro s d θ hs hs1 hd hd1 hθ
  apply windowTransfer_of_incidence_gain hθ hγ (show 0 < γ / 4 by positivity)
  apply (hstrip s d hs hs1 hd).mono
  linarith

/-- The frozen transfer theorem needs a geometric argument only on the
compact core left after the epsilon and endpoint strips. This reduction does
not remove the closed lower boundary `d = s + κ`. -/
theorem windowTransfer_of_compact_core {κ γ e₁ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (he₁ : 0 < e₁)
    (hepsilon : ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      MI.RFrozen s d (s + e₁))
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 → MI.RFrozen s (2 - s) 1)
    (hcore : ∀ r : ℝ, 0 < r → ∀ s d θ : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s - r →
      γ + e₁ / 2 ≤ (d - s) / 2 → γ ≤ s / 2 →
      0 < θ → WindowTransfer s d θ γ) :
    ∀ s d θ : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 → 0 < θ → WindowTransfer s d θ γ := by
  obtain ⟨r, hr, htop⟩ := windowTransfer_endpoint_strip hκ hγ hendpoint
  intro s d θ hs hs1 hsd hd _ hγs hθ
  by_cases hgap : (d - s) / 2 ≤ γ + e₁ / 2
  · exact windowTransfer_classical_strip hγ he₁ hepsilon hs hs1 hsd hd.le hθ hgap
  by_cases hcrit : 2 - s - r ≤ d
  · exact htop s d θ hs hs1 hcrit hd.le hθ
  exact hcore r hr s d θ hs hs1 hsd (le_of_not_ge hcrit)
    (le_of_not_ge hgap) hγs hθ

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
