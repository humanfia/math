-- Adapted from this tree, o005, branch x0093, commit6043ef3, Submission/Obl/br3_ren_wang/SharpSoftInduction.lean.
-- Original source attributions are retained below.
-- Adapted from this LOT tree, o078, x0283 commit 3f66e00196157800615ea23622aa08ed3772b389.
-- Source: Submission/Obl/br3_rw_subcritical_step/WindowThreshold.lean.
-- Accepted o162 supplies its unchanged incidence calculus and uniform step.
import Submission.Obl.br3_ren_wang.SharpSoftCore

namespace Submission.Obl.br3_ren_wang.SharpSoft

open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

def WindowBound (κ γ : ℝ) : Prop :=
  ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
    IncidenceBound s d ((d + s) / 2 - γ)

theorem WindowBound.mono_deficiency {κ γ γ' : ℝ} (h : WindowBound κ γ)
    (hγ : γ ≤ γ') : WindowBound κ γ' := by
  intro s d hs hs1 hsd hd
  exact (h s d hs hs1 hsd hd).mono (by linarith)

/-- The classical estimate starts every window induction. -/
theorem windowBound_one {κ : ℝ} (hκ : 0 < κ) : WindowBound κ 1 := by
  intro s d hs hs1 hsd hd
  have hs0 : 0 ≤ s := (hκ.trans_le hs).le
  have hsone : s ≤ 1 := by linarith
  have hslt : s < d := by linarith
  exact (classical_incidence_bound hs0 hsone hslt).mono (by linarith)

/-- The infimum of good deficiencies is good because an incidence bound
permits every positive output loss. No uniform analytic loss is assumed. -/
theorem windowBound_infimum {κ : ℝ}
    (hne : ({γ : ℝ | 0 ≤ γ ∧ WindowBound κ γ} : Set ℝ).Nonempty) :
    WindowBound κ (sInf {γ : ℝ | 0 ≤ γ ∧ WindowBound κ γ}) := by
  intro s d hs hs1 hsd hd
  apply IncidenceBound.closed_exponent
  intro ε hε
  obtain ⟨γ, hγ, hγlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf {γ : ℝ | 0 ≤ γ ∧ WindowBound κ γ} <
      sInf {γ : ℝ | 0 ≤ γ ∧ WindowBound κ γ} + ε by linarith)
  exact (hγ.2 s d hs hs1 hsd hd).mono (by linarith)

/-- The elementary induction works at any nonnegative stopping threshold. -/
theorem windowBound_threshold_of_step {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hstep : ∀ γ : ℝ, β < γ → WindowBound κ γ →
      ∃ e : ℝ, 0 < e ∧ WindowBound κ (γ - e)) : WindowBound κ β := by
  classical
  let A : Set ℝ := {γ | 0 ≤ γ ∧ WindowBound κ γ}
  have hne : A.Nonempty := ⟨1, zero_le_one, windowBound_one hκ⟩
  have hbdd : BddBelow A := ⟨0, fun _ h => h.1⟩
  let a := sInf A
  have ha0 : 0 ≤ a := le_csInf hne (fun _ h => h.1)
  have hgood : WindowBound κ a := windowBound_infimum hne
  have hhalf : a ≤ β := by
    by_contra hnot
    have hka : β < a := lt_of_not_ge hnot
    have ha : 0 < a := by linarith
    obtain ⟨e, he, himproved⟩ := hstep a hka hgood
    let e' := min e (a / 2)
    have he' : 0 < e' := lt_min he (half_pos ha)
    have he'e : e' ≤ e := min_le_left _ _
    have he'a : e' ≤ a / 2 := min_le_right _ _
    have hmem : a - e' ∈ A := by
      refine ⟨by linarith, himproved.mono_deficiency (by linarith)⟩
    have hleast : a ≤ a - e' := csInf_le hbdd hmem
    linarith
  exact hgood.mono_deficiency hhalf

/-- A baseline on the whole strict middle range, with no artificial
dimension-window edge. Constants may depend on the parameter pair. -/
def SoftWindowBound (γ : ℝ) : Prop :=
  ∀ s d : ℝ, 0 < s → s < 1 → s < d → d ≤ 2 - s →
    IncidenceBound s d ((d + s) / 2 - γ)

/-- If the window width is no larger than the deficiency, the classical
and two-lines bounds supply every pair outside that window. -/
theorem softWindowBound_of_windowBound {κ γ : ℝ} (hκ : 0 < κ)
    (hκγ : κ ≤ γ) (hbase : WindowBound κ γ) : SoftWindowBound γ := by
  intro s d hs hs1 hsd hd
  by_cases hlow : κ ≤ s
  · by_cases hhigh : s ≤ 1 - κ
    · by_cases hgap : s + κ ≤ d
      · exact hbase s d hlow hhigh hgap hd
      · exact (classical_incidence_bound hs.le hs1.le hsd).mono (by linarith)
    · exact (classical_incidence_bound hs.le hs1.le hsd).mono (by linarith)
  · exact (wolff_incidence_bound hs (hs.trans hsd)).mono (by linarith)


/-- The analytic improvement with a global soft baseline. -/
def SoftCore : Prop := ∀ γ : ℝ, 0 < γ → SoftWindow γ → PointwiseGain γ

/-- Compose the exact sparse transfer with homogeneous gains on every pair. -/
theorem soft_core_of_homogeneous (hSparse : FrozenSparseInput)
    (hHom : ∀ γ : ℝ, 0 < γ → SoftWindow γ → HomogeneousGain γ) : SoftCore :=
  fun γ hγ hbase => pointwise_gain_of_homogeneous hSparse hγ hbase (hHom γ hγ hbase)

/-- The accepted compact step converts a soft pointwise gain to a window step. -/
theorem soft_window_step (hcore : SoftCore) {κ γ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hκγ : κ ≤ γ) (hbase : WindowBound κ γ) :
    ∃ e : ℝ, 0 < e ∧ WindowBound κ (γ - e) := by
  have hsoft := softWindowBound_of_windowBound hκ hκγ hbase
  have hsoft' : SoftWindow γ := by
    intro s d hs hs1 hsd hd
    exact rate_of_raw (rawIncidenceBound_iff.mpr (hsoft s d hs hs1 hsd hd))
  have hpoint := hcore γ hγ hsoft'
  obtain ⟨e, he, h⟩ := uniform_step_of_small_deficiency_core hκ hγ
    (fun s hs hs1 => Submission.Obl.br3_ren_wang.SharpInputs.critical_incidence hs hs1)
    (by
      intro s d hs hs1 hsd hd hγd hγs
      obtain ⟨e, he, hg⟩ := hpoint s d (by linarith) (by linarith)
        (by linarith) hd hγd hγs
      exact ⟨e, he, rawIncidenceBound_iff.mp hg⟩)
  refine ⟨e, he, ?_⟩
  intro s d hs hs1 hsd hd
  convert h s d hs hs1 hsd hd using 1 <;> ring

/-- Run the already checked threshold induction only until the window width. -/
theorem window_bound_of_soft_core (hcore : SoftCore) {κ : ℝ} (hκ : 0 < κ) :
    WindowBound κ κ := by
  apply windowBound_threshold_of_step hκ hκ.le
  intro γ hκγ hbase
  exact soft_window_step hcore hκ (hκ.trans hκγ) hκγ.le hbase

/-- Smaller windows give the sharp exponent with every positive output loss. -/
theorem sharp_middle_incidence (hcore : SoftCore) {s d : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hsd : s < d) (hd : d ≤ 2 - s) :
    IncidenceBound s d ((d + s) / 2) := by
  apply IncidenceBound.closed_exponent
  intro ε hε
  let κ := min (ε / 2) (min (s / 2) (min ((1 - s) / 2) ((d - s) / 2)))
  have hκ : 0 < κ := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hκε : κ ≤ ε / 2 := min_le_left _ _
  have hκs : κ ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ1 : κ ≤ (1 - s) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκd : κ ≤ (d - s) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ((window_bound_of_soft_core hcore hκ) s d
    (by linarith) (by linarith) (by linarith) hd).mono (by linarith)

theorem sharp_middle_raw_incidence (hcore : SoftCore) {s d : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hsd : s < d) (hd : d ≤ 2 - s) :
    RawIncidenceBound s d ((d + s) / 2) :=
  rawIncidenceBound_iff.mpr (sharp_middle_incidence hcore hs hs1 hsd hd)

end Submission.Obl.br3_ren_wang.SharpSoft
