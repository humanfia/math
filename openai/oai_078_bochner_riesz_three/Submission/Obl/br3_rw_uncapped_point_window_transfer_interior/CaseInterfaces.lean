/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/CaseInterfaces.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.BoundaryReduction
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.FrozenCases

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- The bundled B predicate also supplies the literal frozen B predicate. -/
theorem MI.bfrozen_of_b {s d b : ℝ} (h : B s d b) : MI.BFrozen s d b := by
  obtain ⟨ψ, η, hψ, hη, hbound⟩ := h
  refine ⟨ψ, η, hψ, hη, ?_⟩
  intro N hN
  obtain ⟨D, c, hD, hc, hB⟩ := hbound N hN
  refine ⟨D, c, hD, hc, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hcfg hP hm hregP hregT hprefix
  exact hB ρ hρ hρD hρ1 n hscale hprev q hq P m T
    ⟨MI.cfg_of_cfrozen hcfg, hP, hm, hregP, hregT, hprefix⟩

/-- A named interface with a variable final lower-domain condition. -/
def CaseStatement (admissible : ℝ → ℝ → ℝ → Prop) : Prop :=
  EpsilonFamily → EndpointFamily →
    (∃ K₀ : ℝ, 1 ≤ K₀ ∧ Submission.Lib.BR3HighLow.HighLow K₀) →
    ∀ κ γ : ℝ, 0 < κ → 0 < γ → RateWindow κ γ → ControlledGainWindow κ γ →
    ∀ s d θ : ℝ, κ ≤ s → s ≤ 1 - κ → admissible κ s d → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 → 0 < θ → WindowTransfer s d θ γ

/-- A proof in the named interfaces can be used at the literal frozen
type, and conversely, for every parameter-domain condition. -/
theorem caseStatement_iff_raw (p : ℝ → ℝ → ℝ → Prop) :
    CaseStatement p ↔ RawCaseStatement p := by
  constructor
  · intro h hε hend hHL κ γ hκ hγ hR hB s d θ hs hs1 hsd hd hgap hγs hθ
    apply windowTransfer_iff_raw.mp
    apply h hε hend hHL κ γ hκ hγ hR ?_ s d θ hs hs1 hsd hd hgap hγs hθ
    intro s' d' hs' hs1' hsd' hd' hgap' hγs'
    obtain ⟨e, he, hbound⟩ := hB s' d' hs' hs1' hsd' hd' hgap' hγs'
    exact ⟨e, he, MI.b_of_bfrozen hbound⟩
  · intro h hε hend hHL κ γ hκ hγ hR hB s d θ hs hs1 hsd hd hgap hγs hθ
    apply windowTransfer_iff_raw.mpr
    apply h hε hend hHL κ γ hκ hγ hR ?_ s d θ hs hs1 hsd hd hgap hγs hθ
    intro s' d' hs' hs1' hsd' hd' hgap' hγs'
    obtain ⟨e, he, hbound⟩ := hB s' d' hs' hs1' hsd' hd' hgap' hγs'
    exact ⟨e, he, MI.bfrozen_of_b hbound⟩

/-- The raw weak-inequality case is definitionally the entire original
MainStatement; no extra analytic hypothesis is introduced by the case API. -/
theorem rawCaseStatement_iff_main :
    RawCaseStatement (fun κ s d => s + κ ≤ d) ↔ MainStatement := Iff.rfl

theorem interiorStatement_iff_rawCase :
    InteriorStatement ↔ RawCaseStatement (fun κ s d => s + κ < d) :=
  caseStatement_iff_raw _

theorem boundaryStatement_iff_case :
    BoundaryStatement ↔ CaseStatement (fun κ s d => s + κ = d) := by
  constructor
  · intro h hε hend hHL κ γ hκ hγ hR hB s d θ hs hs1 hsd hd hgap hγs hθ
    subst d
    exact h hε hend hHL κ γ hκ hγ hR hB s θ hs hs1 hd (by linarith) hθ
  · intro h hε hend hHL κ γ hκ hγ hR hB s θ hs hs1 hd hgap hθ
    exact h hε hend hHL κ γ hκ hγ hR hB s (s + κ) θ hs hs1 rfl hd
      (by linarith) (by linarith) hθ

theorem boundaryStatement_iff_rawCase :
    BoundaryStatement ↔ RawCaseStatement (fun κ s d => s + κ = d) :=
  boundaryStatement_iff_case.trans (caseStatement_iff_raw _)

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
