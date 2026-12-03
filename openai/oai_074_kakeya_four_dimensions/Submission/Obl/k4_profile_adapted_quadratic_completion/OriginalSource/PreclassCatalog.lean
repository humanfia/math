import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.MarkedCriticalBudget
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.RefinedMarkFloors

/-! A genuine finite root/center gradient catalog chosen before intercept codes. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_quadratic_atlas_normalization

noncomputable section

/-- The center of the literal second grid core, in original unit coordinates. -/
def refinedCoreCenter (r t : ℝ) (i : RefinedMark r t) : Base :=
  gridCenter r i.1.1.val + (4 * r) • gridCenter t i.2.val

def originalLowCurvature {W : ℕ} (p : OriginalPath W) (N : ℝ) (B : Fin W → ℝ)
    (b : Fin p.C) : Prop :=
  |curvature (p.test b) 3| ≤ B (p.world b) ^ 2 /
    (8 * p.κ ^ 3 * delta N (p.r (p.lev b)))

/-- The same two actual graphs are used before and after every class split. -/
def originalGraphTest {W : ℕ} (p : OriginalPath W) (N : ℝ) (B : Fin W → ℝ)
    (b : Fin p.C) : Poly := by
  classical
  exact if originalLowCurvature p N B b then
    unitNativeTest p b (B (p.world b)) (p.test b) else nativeCenterTest p b

def originalGraphSign {W : ℕ} (p : OriginalPath W) (N : ℝ) (B : Fin W → ℝ)
    (b : Fin p.C) (sign : Bool) : ℝ := by
  classical
  exact if originalLowCurvature p N B b then boolSign sign else 1

theorem originalGraphTest_degree {W : ℕ} (p : OriginalPath W) (N : ℝ) (B : Fin W → ℝ)
    (b : Fin p.C) (hQ : (p.test b).totalDegree ≤ 2) :
    (originalGraphTest p N B b).totalDegree ≤ 2 := by
  classical
  unfold originalGraphTest
  split_ifs
  · exact (unitNativeTest_degree _ _ _ _).trans hQ
  · exact (nativeCenterTest_degree p b hQ).trans (by norm_num)

theorem originalGraphSign_sq {W : ℕ} (p : OriginalPath W) (N : ℝ) (B : Fin W → ℝ)
    (b : Fin p.C) (sign : Bool) : originalGraphSign p N B b sign ^ 2 = 1 := by
  classical
  unfold originalGraphSign
  split_ifs <;> cases sign <;> norm_num [boolSign]

/-- Unused unsafe catalog entries receive the fixed graph w=0. Retained safe
entries keep their literal native graph. This makes the simultaneous cut total. -/
def safeCoreTest (Q : Poly) (c : Base) (r : ℝ) : Poly := by
  classical
  exact if DiscPosOn Q c (2 * r) then Q else X (3 : Fin 4)

theorem discPosOn_X_three (c : Base) (r : ℝ) : DiscPosOn (X (3 : Fin 4)) c r := by
  intro z hz
  rw [eval_complex_disc _ (by simp)]
  norm_num [curvature]

theorem safeCoreTest_degree (Q : Poly) (hQ : Q.totalDegree ≤ 2) (c : Base) (r : ℝ) :
    (safeCoreTest Q c r).totalDegree ≤ 2 := by
  classical
  unfold safeCoreTest
  split_ifs
  · exact hQ
  · simp

theorem safeCoreTest_discPosOn (Q : Poly) (c : Base) (r : ℝ) :
    DiscPosOn (safeCoreTest Q c r) c (2 * r) := by
  classical
  unfold safeCoreTest
  split_ifs with h
  · exact h
  · exact discPosOn_X_three c (2 * r)

theorem safeCoreTest_eq (Q : Poly) (c : Base) (r : ℝ) (h : DiscPosOn Q c (2 * r)) :
    safeCoreTest Q c r = Q := by
  classical
  exact if_pos h

/-- Every pair and every refined grid mark has one total, genuine safe graph. -/
def preclassCoreTest {W : ℕ} (p : OriginalPath W) (N : ℝ) (B : Fin W → ℝ)
    (b : Fin p.C) (r t : ℝ) (i : RefinedMark r t) : Poly :=
  safeCoreTest (originalGraphTest p N B b) (refinedCoreCenter r t i) (r * t)

def preclassCoreSign {W : ℕ} (p : OriginalPath W) (N : ℝ) (B : Fin W → ℝ)
    (b : Fin p.C) (r t : ℝ) (i : RefinedMark r t) : ℝ :=
  originalGraphSign p N B b i.1.2

/-- The maximal first partial and its amplitude are manufactured from the genuine
core graph itself, without a class, class anchor or amplitude ceiling. -/
def preclassGradient {W : ℕ} (p : OriginalPath W) (a : AtlasData p)
    (N : ℝ) (B : Fin W → ℝ) (b : Fin p.C) (v : Fin a.n)
    (hQ : (p.test b).totalDegree ≤ 2) (hP : (a.rulingResidual v).totalDegree ≤ 2)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (i : RefinedMark r t) :
    SignalGradientData (coreSheetSignal (preclassCoreTest p N B b r t i)
      (unitNativeTest p b 1 (a.rulingResidual v)) (refinedCoreCenter r t i) (r * t)
      (preclassCoreSign p N B b r t i)) :=
  Classical.choice (exists_core_graph_gradient _ _
    (safeCoreTest_degree _ (originalGraphTest_degree p N B b hQ) _ _)
    ((unitNativeTest_degree _ _ _ _).trans hP) _ (mul_pos hr ht)
    (originalGraphSign_sq p N B b i.1.2) (safeCoreTest_discPosOn _ _ _))

section Actual

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {τ loss : ℝ} {U : Finset ℝ}

include hd hp ha in
/-- The actual finite catalog supplies its simultaneous derivative cut. Every
signal is fixed before the class code, and the loss is charged to full references. -/
theorem PreparedDensitySource.exists_actual_preclass_critical_cut (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (hrL : ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
      p.r (p.lev b.1) ≤ d.L)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {D J : ℕ} (hD : 578 ≤ D) (hjet : JetBound D J) {A : ℝ} (hA : 2 ≤ A) :
    ∃ ρ : Measure (Fin a.n × Incidence), ρ ≤ q.law ∧
      q.law univ ≤ ρ univ + (Fintype.card (RefinedMark r t) : ENNReal) *
        (quarterPacketBaseFactor (d.N k) loss τ p.κ (r * t) * ENNReal.ofReal A⁻¹) *
          (ENNReal.ofReal (d.N k ^ α) * ENNReal.ofReal (m : ℝ)) ∧
      ∀ᵐ z ∂ρ, ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
        ∀ i : RefinedMark r t, z ∈ originalPairEvent b →
        let x := quarterNativePoint p b.1 (hp.chart b.1).1
          (zero_lt_one.trans_le hp.one_le_slack) (refinedCoreCenter r t i) (r * t) z.2
        let g := preclassGradient p a (d.N k) (d.B k) b.1 b.2
          (hp.chart b.1).2.2.2.2.1 (ha.rulingResidual_degree b.2) hr ht i
        x ∈ closedBall (0 : Base) 1 → 0 < g.amplitude →
          g.amplitude / (2 * A ^ J) <
            |signalPartial (coreSheetSignal (preclassCoreTest p (d.N k) (d.B k) b.1 r t i)
              (unitNativeTest p b.1 1 (a.rulingResidual b.2)) (refinedCoreCenter r t i) (r * t)
              (preclassCoreSign p (d.N k) (d.B k) b.1 r t i)) g.coordinate x| := by
  exact q.exists_core_graph_critical_cut hp ha hd hloss hrL
    (fun _ i => refinedCoreCenter r t i)
    (fun b i => preclassCoreTest p (d.N k) (d.B k) b.1 r t i)
    (fun b _ => unitNativeTest p b.1 1 (a.rulingResidual b.2))
    (fun b i => preclassCoreSign p (d.N k) (d.B k) b.1 r t i) (mul_pos hr ht)
    (fun b _ => safeCoreTest_degree _ (originalGraphTest_degree p _ _ b.1
      (hp.chart b.1).2.2.2.2.1) _ _)
    (fun b _ => (unitNativeTest_degree _ _ _ _).trans (ha.rulingResidual_degree b.2))
    (fun b i => originalGraphSign_sq p _ _ b.1 i.1.2)
    (fun _ _ => safeCoreTest_discPosOn _ _ _)
    (fun b i => preclassGradient p a _ _ b.1 b.2 (hp.chart b.1).2.2.2.2.1
      (ha.rulingResidual_degree b.2) hr ht i) hD hjet hA

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
