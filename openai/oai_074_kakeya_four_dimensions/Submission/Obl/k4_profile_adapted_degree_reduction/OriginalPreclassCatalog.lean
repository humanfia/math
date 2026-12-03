import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPotentialCores
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassCellMeasures

/-! A total finite catalog for arbitrary-degree original potentials.
The maximal gradient, native graph and old hidden sign precede every class. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassCatalog

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPotentialCores

noncomputable section
set_option autoImplicit false

abbrev Mark (r t : ℝ) := RefinedMark r t × Bool

def gradient {W : ℕ} (p : OriginalPath W) (a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p) (N : ℝ) (B : Fin W → ℝ)
    (b : Fin p.C) (v : Fin a.n) (hQ : (p.test b).totalDegree ≤ 2)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (i : RefinedMark r t) :
    SignalGradientData (coreSheetSignal (preclassCoreTest p N B b r t i)
      (unitNativeTest p b 1 (OriginalPotentialCores.residual (p.test (a.original v)) (a.potential v)))
        (refinedCoreCenter r t i) (r*t) (preclassCoreSign p N B b r t i)) :=
  Classical.choice (exists_core_residual_gradient p b (preclassCoreTest p N B b r t i)
    (p.test (a.original v)) (safeCoreTest_degree _ (originalGraphTest_degree p N B b hQ) _ _)
    (a.potential v) (refinedCoreCenter r t i) (mul_pos hr ht)
    (originalGraphSign_sq p N B b i.1.2) (safeCoreTest_discPosOn _ _ _))

def hidden {W : ℕ} (p : OriginalPath W) (a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p) (N : ℝ) (B : Fin W → ℝ)
    (b : Fin p.C) (v : Fin a.n) {r t : ℝ} (i : RefinedMark r t) : Base → ℝ :=
  coreSheetSignal (preclassCoreTest p N B b r t i)
    (unitNativeTest p b 1 (pderiv (3 : Fin 4) (p.test (a.original v))))
      (refinedCoreCenter r t i) (r*t) (preclassCoreSign p N B b r t i)

def markSet {W : ℕ} (p : OriginalPath W) (a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p)
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (N : ℝ) (B : Fin W → ℝ) (v : Fin a.n) {r t : ℝ} (i : Mark r t) (b : Fin p.C) :
    Set Incidence :=
  preclassMarkSet p hframe hκ B i.1 b ∩
    {z | decide (0 ≤ hidden p a N B b v i.1 0)=i.2}

theorem measurableSet_markSet {W : ℕ} (p : OriginalPath W) (a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p)
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (N : ℝ) (B : Fin W → ℝ) (v : Fin a.n) {r t : ℝ} (i : Mark r t) (b : Fin p.C) :
    MeasurableSet (markSet p a hframe hκ N B v i b) :=
  (measurableSet_preclassMarkSet p hframe hκ B i.1 b).inter
    (MeasurableSet.const _)

theorem exists_mark_mem {d : ProblemData} {k m Mp Dp : ℕ}
    {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    (a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p) (v : Fin a.n) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (b : Fin p.C) (z : Incidence) (hz : z ∈ p.counted b) :
    ∃ i : Mark r t, z ∈ markSet p a (fun b => (hp.chart b).1)
      (zero_lt_one.trans_le hp.one_le_slack) (d.N k) (d.B k) v i b := by
  have hκ := zero_lt_one.trans_le hp.one_le_slack
  have hnorm : ‖unitBasePoint p b (hp.chart b).1 hκ z‖ ≤ 2 :=
    norm_toLp_unit_le_two _ (original_counted_unit_base_mem hp b z hz)
  let j := gridLabel r (unitBasePoint p b (hp.chart b).1 hκ z)
  have hj : j ∈ gridBox r 2 := gridLabel_mem_gridBox hr hnorm
  let bit := decide (nativeRootSign (p.test b) (d.B k (p.world b)) (point z.1 z.2)=1)
  have hbit : nativeRootSign (p.test b) (d.B k (p.world b)) (point z.1 z.2)=boolSign bit := by
    rcases nativeRootSign_mem (p.test b) (d.B k (p.world b)) (point z.1 z.2) with h | h
    · simp [bit,boolSign,h]
    · simp [bit,boolSign,h]
  let co : CoreSignMark r := (⟨j,hj⟩,bit)
  let x := quarterNativePoint p b (hp.chart b).1 hκ (gridCenter r j) r z
  have hx : ‖x‖ ≤ 1/4 := nativeCoreCoordinates_norm _ _ hr
    (norm_sub_gridCenter_le hr (unitBasePoint p b (hp.chart b).1 hκ z))
  let j' := gridLabel t x
  have hj' : j' ∈ gridBox t (1/4) := gridLabel_mem_gridBox ht hx
  let i : RefinedMark r t := (co,⟨j',hj'⟩)
  refine ⟨(i,decide (0 ≤ hidden p a (d.N k) (d.B k) b v i 0)),?_,rfl⟩
  exact ⟨⟨rfl,hbit⟩,rfl⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassCatalog
