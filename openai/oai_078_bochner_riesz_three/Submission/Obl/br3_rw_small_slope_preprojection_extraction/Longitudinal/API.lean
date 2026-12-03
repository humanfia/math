/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/API.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Lib.BR3Incidence

/-!
Exact-cardinality configurations and the quantified incidence bounds used in
the uniform subcritical step. All changes of the dimension parameters keep
track of their cost in the input loss.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- The configurations of the frozen step have a common positive integer
fiber cardinality. Positivity of that integer is supplied separately. -/
structure Configuration (ρ η s d : ℝ) (m : ℕ) (P : Finset Plane)
    (T : Plane → Finset Plane) : Prop
    extends Submission.Lib.BR3Incidence.Configuration ρ η s d m P T where
  card_eq : ∀ x ∈ P, (T x).card = m

/-- A bound at a specified output loss. -/
def Estimate (s d b α : ℝ) : Prop := by
  classical
  exact ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        0 < m → Configuration ρ η s d m P T →
          c * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ)

/-- An exponent available with every positive output loss. -/
def IncidenceBound (s d b : ℝ) : Prop := ∀ α : ℝ, 0 < α → Estimate s d b α

/-- The compact parameter windows in the frozen statement. -/
def Window (κ : ℝ) : Set (ℝ × ℝ) :=
  {p | κ ≤ p.1 ∧ p.1 ≤ 1 - κ ∧ p.1 + κ ≤ p.2 ∧ p.2 ≤ 2 - p.1}

/-- The slope/point parameters of the bush projection belong to a larger
window. They need not remain in the original window; for example
`κ=1/5, s=3/10, d=1/2, γ=1/100` gives new slope `11/100`. -/
theorem reflected_parameters_mem_window_half {κ γ s d : ℝ}
    (hκ : 0 < κ) (h : (s, d) ∈ Window κ)
    (hγ : 0 ≤ γ) (hγs : γ ≤ s / 2) :
    (((d - s) / 2 + γ, (d + s) / 2 - γ + s) : ℝ × ℝ) ∈ Window (κ / 2) := by
  change κ ≤ s ∧ s ≤ 1 - κ ∧ s + κ ≤ d ∧ d ≤ 2 - s at h
  rcases h with ⟨hks, hs1, hsd, hd⟩
  change κ / 2 ≤ (d - s) / 2 + γ ∧
    (d - s) / 2 + γ ≤ 1 - κ / 2 ∧
    (d - s) / 2 + γ + κ / 2 ≤ (d + s) / 2 - γ + s ∧
    (d + s) / 2 - γ + s ≤ 2 - ((d - s) / 2 + γ)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- At the finest scale, an atom bounds the Frostman exponent by the
cardinality exponent plus the input loss. Separation is not needed. -/
theorem nonconcentrated_exponent_le_size {E : Type*} [PseudoMetricSpace E]
    {ρ η σ t : ℝ} {P : Finset E}
    (h : Nonconcentrated ρ σ (ρ ^ (-η)) P)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hne : P.Nonempty)
    (hcard : (P.card : ℝ) ≤ ρ ^ (-t)) : σ ≤ t + η := by
  have hp := (h.card_lower hρ hρ1.le hne).trans hcard
  have hexp := (Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1).mp hp
  linarith

/-- Raising a dimension by at most the increase in the input loss preserves
the normalized ball bounds. -/
theorem nonconcentrated_change {E : Type*} [PseudoMetricSpace E]
    {ρ η η' d d' : ℝ} {P : Finset E}
    (h : Nonconcentrated ρ d (ρ ^ (-η)) P)
    (hρ : 0 < ρ) (_hρ1 : ρ ≤ 1) (hη : η ≤ η')
    (hd : d' ≤ d + (η' - η)) :
    Nonconcentrated ρ d' (ρ ^ (-η')) P := by
  intro z r hρr hr1
  have hr : 0 < r := hρ.trans_le hρr
  have hδ : 0 ≤ η' - η := sub_nonneg.mpr hη
  have hp : ρ ^ (η' - η) * r ^ d ≤ r ^ d' := by
    calc
      ρ ^ (η' - η) * r ^ d ≤ r ^ (η' - η) * r ^ d :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hρ.le hρr hδ)
          (Real.rpow_nonneg hr.le _)
      _ = r ^ (d + (η' - η)) := by rw [← Real.rpow_add hr]; congr 1; ring
      _ ≤ r ^ d' := Real.rpow_le_rpow_of_exponent_ge hr hr1 hd
  have heq : ρ ^ (-η) * r ^ d =
      ρ ^ (-η') * (ρ ^ (η' - η) * r ^ d) := by
    rw [← mul_assoc, ← Real.rpow_add hρ]
    congr 2
    ring
  refine (h z r hρr hr1).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [heq]
  exact mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hρ.le _)

theorem Configuration.change {ρ η η' s s' d d' : ℝ} {m : ℕ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (h : Configuration ρ η s d m P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η ≤ η')
    (hs : s' ≤ s + (η' - η)) (hd : d' ≤ d + (η' - η)) :
    Configuration ρ η' s' d' m P T where
  nonempty := h.nonempty
  point_bound := h.point_bound
  point_sep := h.point_sep
  point_nc := nonconcentrated_change h.point_nc hρ hρ1 hη hd
  card_lower := h.card_lower
  card_upper := h.card_upper
  line_bound := h.line_bound
  line_sep := h.line_sep
  line_nc := fun x hx => nonconcentrated_change (h.line_nc x hx) hρ hρ1 hη hs
  incident := h.incident
  card_eq := h.card_eq

theorem Configuration.of_frozen {ρ η s d : ℝ} {m : ℕ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (hne : P.Nonempty)
    (hbound : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hnc : Nonconcentrated ρ d (ρ ^ (-η)) P)
    (hT : ∀ x ∈ P, (T x).card = m ∧
      (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
      Nonconcentrated ρ s (ρ ^ (-η)) (T x) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) :
    Configuration ρ η s d m P T where
  nonempty := hne
  point_bound := hbound
  point_sep := hsep
  point_nc := hnc
  card_lower := by intro x hx; rw [(hT x hx).1]
  card_upper := by
    intro x hx
    rw [(hT x hx).1]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  line_bound := fun x hx => (hT x hx).2.1
  line_sep := fun x hx => (hT x hx).2.2.1
  line_nc := fun x hx => (hT x hx).2.2.2.1
  incident := fun x hx => (hT x hx).2.2.2.2
  card_eq := fun x hx => (hT x hx).1

/-- Decreasing the desired exponent or increasing the output loss weakens
the conclusion. The scale threshold is restricted to one. -/
theorem Estimate.mono_output {s d b α b' α' : ℝ}
    (h : Estimate s d b α) (hb : b' - α' ≤ b - α) :
    Estimate s d b' α' := by
  classical
  obtain ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩ := h
  refine ⟨η, min ρ₀ 1, c, hη, lt_min hρ₀ zero_lt_one, hc, ?_⟩
  intro ρ hρ hρsmall P m T hm hcfg
  have hρ1 : ρ ≤ 1 := (hρsmall.trans_le (min_le_right _ _)).le
  have hp : ρ ^ (-b' + α') ≤ ρ ^ (-b + α) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le)
    (Nat.cast_nonneg m)).trans
      (h ρ hρ (hρsmall.trans_le (min_le_left _ _)) P m T hm hcfg)

theorem Estimate.to_incidenceBound {s d b : ℝ} (h : Estimate s d b 0) :
    IncidenceBound s d b := by
  intro α hα
  exact h.mono_output (by linarith)

theorem IncidenceBound.mono {s d b b' : ℝ}
    (h : IncidenceBound s d b) (hb : b' ≤ b) : IncidenceBound s d b' := by
  intro α hα
  exact (h α hα).mono_output (by linarith)

/-- A fixed bound continues to hold for nearby smaller dimensions, because
the available positive input loss absorbs their change. -/
theorem Estimate.nearby {s d b α : ℝ} (h : Estimate s d b α) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s' d' : ℝ,
      s - ε ≤ s' → d - ε ≤ d' → Estimate s' d' b α := by
  classical
  obtain ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩ := h
  refine ⟨η / 2, half_pos hη, ?_⟩
  intro s' d' hs hd
  refine ⟨η / 2, min ρ₀ 1, c, half_pos hη,
    lt_min hρ₀ zero_lt_one, hc, ?_⟩
  intro ρ hρ hρsmall P m T hm hcfg
  have hρ1 : ρ ≤ 1 := (hρsmall.trans_le (min_le_right _ _)).le
  exact h ρ hρ (hρsmall.trans_le (min_le_left _ _)) P m T hm
    (hcfg.change hρ hρ1 (by linarith) (by linarith) (by linarith))

theorem Configuration.weaken {ρ η η' s s' d d' : ℝ} {m : ℕ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (h : Configuration ρ η s d m P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η ≤ η')
    (hs : s' ≤ s) (hd : d' ≤ d) :
    Configuration ρ η' s' d' m P T :=
  ⟨h.toConfiguration.weaken hρ hρ1 hη hs hd, h.card_eq⟩

theorem Estimate.mono_dimensions {s d s' d' b α : ℝ}
    (h : Estimate s d b α) (hs : s ≤ s') (hd : d ≤ d') :
    Estimate s' d' b α := by
  classical
  obtain ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩ := h
  refine ⟨η, min ρ₀ 1, c, hη, lt_min hρ₀ zero_lt_one, hc, ?_⟩
  intro ρ hρ hρsmall P m T hm hcfg
  have hρ1 : ρ ≤ 1 := (hρsmall.trans_le (min_le_right _ _)).le
  exact h ρ hρ (hρsmall.trans_le (min_le_left _ _)) P m T hm
    (hcfg.weaken hρ hρ1 le_rfl hs hd)

theorem IncidenceBound.mono_dimensions {s d s' d' b : ℝ}
    (h : IncidenceBound s d b) (hs : s ≤ s') (hd : d ≤ d') :
    IncidenceBound s' d' b := by
  intro α hα
  exact (h α hα).mono_dimensions hs hd

/-- Arbitrarily close lower exponents give the limiting exponent, because
the conclusion allows every positive output loss. -/
theorem IncidenceBound.closed_exponent {s d b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → IncidenceBound s d (b - ε)) :
    IncidenceBound s d b := by
  intro α hα
  exact (h (α / 2) (half_pos hα) (α / 2) (half_pos hα)).mono_output (by linarith)

/-- After an arbitrarily small loss in the output exponent, an incidence
bound persists on a neighborhood of its dimension parameters. -/
theorem IncidenceBound.nearby_exponent {s d b ε : ℝ}
    (h : IncidenceBound s d b) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s' d' : ℝ,
      s - δ ≤ s' → d - δ ≤ d' → IncidenceBound s' d' (b - ε) := by
  obtain ⟨δ, hδ, hnear⟩ := (h (ε / 2) (half_pos hε)).nearby
  refine ⟨δ, hδ, ?_⟩
  intro s' d' hs hd
  apply Estimate.to_incidenceBound
  exact (hnear s' d' hs hd).mono_output (by linarith)

/-- Scalar bookkeeping for a two-scale recurrence when its coarse,
projection and fine estimates all use the uncapped subcritical exponent.
The geometric estimates and the availability of their local parameters are
explicit hypotheses. -/
theorem uncapped_profile_gain {s d γ sCoarse dCoarse bCoarse u bFine : ℝ}
    (hcoarse : (dCoarse + sCoarse) / 2 - γ ≤ bCoarse)
    (hprojection : ((2 * d - dCoarse) + sCoarse) / 2 - γ ≤ u)
    (hcolumn : u ≤ bFine)
    (hfine : ((dCoarse - bCoarse + u) + (2 * s - sCoarse)) / 2 - γ ≤ bFine) :
    (d + s) / 2 - γ + ((dCoarse - d) + (sCoarse - s)) / 6 ≤
      (bCoarse + bFine) / 2 := by
  have hpoint : (d + s) / 2 - γ + (dCoarse - d) / 4 ≤
      (bCoarse + bFine) / 2 := by linarith
  have hslope : (d + s) / 2 - γ + (sCoarse - s) / 2 ≤
      (bCoarse + bFine) / 2 := by linarith
  linarith

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
