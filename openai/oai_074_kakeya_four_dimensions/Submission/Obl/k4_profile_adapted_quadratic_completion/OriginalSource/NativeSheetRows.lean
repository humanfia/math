/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NativeSheetRows.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NativeSheetRows.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeRowGeometry

/-! Fixed-core, fixed-sheet rows of the actual old residual. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_quadratic_atlas_normalization

noncomputable section

def unitBasePoint {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (z : Incidence) : Base :=
  WithLp.toLp 2 (originalUnitBaseEncoding p b hQ hκ (basePoint z))

theorem measurable_unitBasePoint {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) : Measurable (unitBasePoint p b hQ hκ) :=
  (WithLp.measurable_toLp 2 _).comp ((originalUnitBaseEncoding p b hQ hκ).measurable.comp
    Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase)

theorem measurable_incidencePoint : Measurable (fun z : Incidence => point z.1 z.2) := by
  apply Measurable.of_eval
  intro j
  fin_cases j <;> dsimp [point,Submission.Obl.k4_quadratic_finite_greedy_cover.x] <;> fun_prop

def nativeCoreSignSet {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (B : ℝ) (c : Base) (r σ : ℝ) :
    Set Incidence :=
  {z | ‖unitBasePoint p b hQ hκ z-c‖ ≤ r ∧
    nativeRootSign (p.test b) B (point z.1 z.2) = σ}

theorem measurableSet_nativeCoreSignSet {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (B : ℝ) (c : Base) (r σ : ℝ) :
    MeasurableSet (nativeCoreSignSet p b hQ hκ B c r σ) :=
  (measurableSet_le ((measurable_unitBasePoint p b hQ hκ).sub_const c).norm
    measurable_const).inter
      (measurableSet_eq_fun ((measurable_nativeRootSign _ _).comp measurable_incidencePoint)
        measurable_const)

/-- The residual polynomial evaluated on one fixed analytic native branch. -/
def nativeSheetSignal {W : ℕ} (p : OriginalPath W) (b : Fin p.C) (B σ : ℝ)
    (F : Poly) (u : Base) : ℝ :=
  eval (Fin.snoc (fun j => u j)
    ((simpleSheet (unitNativeTest p b B (p.test b)) σ (emb u)).re))
      (unitNativeTest p b 1 F)

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- Fixing a sheet sign in the genuine source transfers the old own fit
to the corresponding SINGLE signal function. -/
theorem native_sheet_signal_own_fit (hNk : 0 < Nk)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (z : Incidence)
    (hzv : z ∈ a.counted v) (hzb : z ∈ p.counted b) (σ : ℝ)
    (hsign : nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2) = σ)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2/(8*p.κ^3*delta Nk (p.r (p.lev b))))
    (hgap : 2*p.κ^2*delta Nk (p.r (p.lev b)) ≤ delta Nk (p.r a.level)) :
    |nativeSheetSignal p b (B (p.world b)) σ
      (residualTest (p.test (a.original v)) (a.potential v) 0)
      (unitBasePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) z) -
        a.ownIntercept v z.1| ≤
      4*Nk^α*p.κ^2*delta Nk (p.r (p.lev b)) +
        Nk^α*delta Nk (p.r a.level + e*(Real.log ((2 : ℝ)^p.T a.level)/Real.log Nk)) := by
  have hh := actual_low_curvature_sheet_own_fit hp ha hNk v b hw hB z hzv hzb hsmall hgap
  dsimp only at hh
  rw [hsign] at hh
  exact hh

include hp ha in
/-- Long native-clock times in a single genuine core/sign entry give
actual constant-fit rows for ONE analytic sheet signal. -/
theorem NativeLongRowSource.sheet_rows (hNk : 0 < Nk)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (c : Base) (r σ : ℝ)
    {ρ : Measure Incidence} {K : Set Incidence} {θ : ENNReal}
    (q : NativeLongRowSource p ω ν b ρ K θ)
    (hK : K ⊆ (a.counted v ∩ p.counted b) ∩
      nativeCoreSignSet p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
        (B (p.world b)) c r σ)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2/(8*p.κ^3*delta Nk (p.r (p.lev b))))
    (hgap : 2*p.κ^2*delta Nk (p.r (p.lev b)) ≤ delta Nk (p.r a.level)) :
    ∀ l, ∀ t ∈ q.times l,
      ‖unitBasePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
        ((nativeClockEncoding p b).symm (l,t))-c‖ ≤ r ∧
      |nativeSheetSignal p b (B (p.world b)) σ
        (residualTest (p.test (a.original v)) (a.potential v) 0)
        (unitBasePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
          ((nativeClockEncoding p b).symm (l,t))) - a.ownIntercept v l| ≤
        4*Nk^α*p.κ^2*delta Nk (p.r (p.lev b)) +
          Nk^α*delta Nk (p.r a.level + e*(Real.log ((2 : ℝ)^p.T a.level)/Real.log Nk)) := by
  intro l t ht
  have hz := hK (q.rows l t ht)
  exact ⟨hz.2.1,native_sheet_signal_own_fit hp ha hNk v b hw hB _ hz.1.1 hz.1.2
    σ hz.2.2 hsmall hgap⟩

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
