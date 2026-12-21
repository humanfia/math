import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.HiddenCenterMarks

/-!
# Two-stage FULL-reference floors: (core, sign) marks, then refined marks

Stage one cuts the (core, sign) catalog to floors `θ`. That fixes the dense-jet volume, hence
`A` and the refined mesh `t`. Stage two cuts the refined catalog (core, sign, refined label at
mesh `t`) to a second, smaller floor `θ₂`, for the later full-window band count. Each stage
costs its catalog cardinality times its floor times the pair budget `N^α m`. Stage-one
conclusions (`refined_hidden_core_floors_of_marked`, `refined_hidden_center_floors_of_marked`)
carry to the stage-two measure by `ae_sourceSlice_restrict_mono`.

Budget: `#(CoreSignMark r) ≤ 2 (4/r + 5)^3` and `#(RefinedMark r t) ≤ 2 (4/r + 5)^3 (1/(2t) + 5)^3`.
Reusing `θ` at stage two would cost about `θ^(1 - 3J)`, because `t ~ θ^J`. Hence the separate `θ₂`.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open scoped ENNReal BigOperators

noncomputable section

/-- The refined catalog: a (core, sign) mark and a refined label at mesh `t`. -/
abbrev RefinedMark (r t : ℝ) := CoreSignMark r × {m : Fin 3 → ℤ // m ∈ gridBox t (1 / 4)}

/-- The refined mark sets of the original pairs. -/
def refinedMarks {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {Nk L α : ℝ}
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (B : Fin W → ℝ) (r t : ℝ)
    (b : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α)) (i : RefinedMark r t) :
    Set Incidence :=
  coreSignMarks hframe hκ B r b i.1 ∩
    {z | gridLabel t (quarterNativePoint p b.1 (hframe b.1) hκ (gridCenter r i.1.1.val) r z) =
      i.2.val}

theorem measurableSet_refinedMarks {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L α : ℝ} (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (B : Fin W → ℝ) (r t : ℝ) (b : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α))
    (i : RefinedMark r t) : MeasurableSet (refinedMarks hframe hκ B r t b i) :=
  (measurableSet_coreSignMarks hframe hκ B r b i.1).inter
    (((measurable_gridLabel t).comp
      (measurable_quarterNativePoint p b.1 (hframe b.1) hκ _ r)) (measurableSet_singleton _))

theorem card_coreSignMark_le {r : ℝ} (hr : 0 < r) :
    (Fintype.card (CoreSignMark r) : ℝ) ≤ 2 * (4 / r + 5) ^ 3 := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Nat.cast_mul]
  have h := card_gridBox r 2 (by norm_num) hr
  have h2 : (2 : ℝ) * 2 / r = 4 / r := by ring
  rw [h2] at h
  push_cast
  nlinarith [h]

theorem card_refinedMark_le {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    (Fintype.card (RefinedMark r t) : ℝ) ≤ 2 * (4 / r + 5) ^ 3 * (1 / (2 * t) + 5) ^ 3 := by
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_coe]
  have h1 := card_coreSignMark_le hr
  have h2 := card_gridBox t (1 / 4) (by norm_num) ht
  have h3 : 2 * (1 / 4 : ℝ) / t = 1 / (2 * t) := by field_simp; ring
  rw [h3] at h2
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)

/-- Almost-everywhere statements on pair slices pass to a smaller source. -/
theorem ae_sourceSlice_restrict_mono {n : ℕ} {ρ₁ ρ₂ : Measure (Fin n × Incidence)}
    (h : ρ₂ ≤ ρ₁) (v : Fin n) (T : Set Incidence) {P : Incidence → Prop}
    (hP : ∀ᵐ z ∂(sourceSlice ρ₁ v).restrict T, P z) :
    ∀ᵐ z ∂(sourceSlice ρ₂ v).restrict T, P z :=
  (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono_measure (sourceSlice_mono h v) T)).ae_le hP

section Actual

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {τ : ℝ} {R U : Finset ℝ}

include hd hp ha in
/-- **Two-stage marked floors on the actual prepared source.** Stage one: FULL original floors `θ`
on the (core, sign) catalog. Stage two: FULL original floors `θ₂` on the refined catalog. -/
theorem PreparedDensitySource.exists_two_stage_marked_floors
    (q : PreparedDensitySource d k p a H m α S τ R U) (r t : ℝ) (θ θ₂ : ENNReal) :
    ∃ ρ₁ ρ₂ : Measure (Fin a.n × Incidence), ρ₁ ≤ q.law ∧ ρ₂ ≤ ρ₁ ∧
      q.law univ ≤ ρ₁ univ + (Fintype.card (CoreSignMark r) : ENNReal) * θ *
        (ENNReal.ofReal (d.N k ^ α) * ENNReal.ofReal (m : ℝ)) ∧
      ρ₁ univ ≤ ρ₂ univ + (Fintype.card (RefinedMark r t) : ENNReal) * θ₂ *
        (ENNReal.ofReal (d.N k ^ α) * ENNReal.ofReal (m : ℝ)) ∧
      (∀ z : MarkedOriginalPair a (d.N k) d.L α (CoreSignMark r),
        ρ₁ (originalMarkedPairEvent (coreSignMarks (fun b => (hp.chart b).1)
          (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r) z) = 0 ∨
        θ * originalReference p (d.ω k) (d.ν k) z.1.1 ≤
          ρ₁ (originalMarkedPairEvent (coreSignMarks (fun b => (hp.chart b).1)
            (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r) z)) ∧
      (∀ z : MarkedOriginalPair a (d.N k) d.L α (RefinedMark r t),
        ρ₂ (originalMarkedPairEvent (refinedMarks (fun b => (hp.chart b).1)
          (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r t) z) = 0 ∨
        θ₂ * originalReference p (d.ω k) (d.ν k) z.1.1 ≤
          ρ₂ (originalMarkedPairEvent (refinedMarks (fun b => (hp.chart b).1)
            (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r t) z)) := by
  obtain ⟨M, Dm, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hNk0 : 0 ≤ d.N k := by linarith [hd.1 k]
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0 := fun b => (hp.chart b).1
  obtain ⟨ρ₁, hρ₁, hmass₁, hfloor₁⟩ := exists_complete_marked_original_floors hp ha
    (coreSignMarks (a := a) (Nk := d.N k) (L := d.L) (α := α) hframe hκ (d.B k) r)
    (fun b i => measurableSet_coreSignMarks hframe hκ (d.B k) r b i)
    hNk0 (fun w => ((hdata k).2.2.2.1 w).1) (hdata k).2.1 (hdata k).2.2.1 q.law θ
  obtain ⟨ρ₂, hρ₂, hmass₂, hfloor₂⟩ := exists_complete_marked_original_floors hp ha
    (refinedMarks (a := a) (Nk := d.N k) (L := d.L) (α := α) hframe hκ (d.B k) r t)
    (fun b i => measurableSet_refinedMarks hframe hκ (d.B k) r t b i)
    hNk0 (fun w => ((hdata k).2.2.2.1 w).1) (hdata k).2.1 (hdata k).2.2.1 ρ₁ θ₂
  exact ⟨ρ₁, ρ₂, hρ₁, hρ₂, hmass₁, hmass₂, hfloor₁, hfloor₂⟩

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
