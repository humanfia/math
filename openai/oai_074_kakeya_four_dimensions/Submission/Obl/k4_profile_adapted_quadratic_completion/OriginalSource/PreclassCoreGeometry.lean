import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassSource
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ActualClassWindow

/-! Intrinsic whole-core hidden geometry on every positive fixed preclass mark. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_quadratic_atlas_normalization

noncomputable section
set_option maxHeartbeats 1200000

/-- The class derivative on the actual root or center, before any class offset. -/
def preclassHidden {W : ℕ} (p : OriginalPath W) (a : AtlasData p) (N : ℝ)
    (B : Fin W → ℝ) (b : Fin p.C) (v : Fin a.n) (r t : ℝ) (i : RefinedMark r t) : Base → ℝ :=
  coreSheetSignal (originalGraphTest p N B b)
    (unitNativeTest p b 1 (pderiv (3 : Fin 4) (a.rulingResidual v)))
    (refinedCoreCenter r t i) (r * t) (preclassCoreSign p N B b r t i)

section Actual

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {τ loss : ℝ} {U : Finset ℝ}

include hd hp ha in
/-- Parent floors manufacture the universal hidden floor and an intrinsic sign on
any positive refined mark. Later class/source restrictions do not change these facts. -/
theorem PreparedDensitySource.whole_preclass_core_of_positive (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (hα : 0 ≤ α) {r t : ℝ} (hr : 0 < r) (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (θ : ENNReal) {A : ℝ} (hA : 2 ≤ A)
    (hAθ : quarterPacketBaseFactor (d.N k) loss τ p.κ r * ENNReal.ofReal A⁻¹ < θ)
    {D J : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    (ht : A ^ J * (2 * d.N k ^ α) * (2 * t) ≤ 1 / (4 * d.N k ^ α))
    (parent : Measure (Fin a.n × Incidence)) (hparent : parent ≤ q.law)
    (hfloor : ∀ z : MarkedOriginalPair a (d.N k) d.L α (CoreSignMark r),
      parent (originalMarkedPairEvent (coreSignMarks (fun b => (hp.chart b).1)
        (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r) z) = 0 ∨
      θ * originalReference p (d.ω k) (d.ν k) z.1.1 ≤
        parent (originalMarkedPairEvent (coreSignMarks (fun b => (hp.chart b).1)
          (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r) z))
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hrL : p.r (p.lev b.1) ≤ d.L) (hB : 0 < d.B k (p.world b.1))
    (hgap : 16 * (d.N k ^ α) ^ 2 * p.κ ^ 4 * delta (d.N k) (p.r (p.lev b.1)) ≤
      delta (d.N k) (p.r a.level))
    (hsafe : originalLowCurvature p (d.N k) (d.B k) b.1 →
      ∀ z ∈ p.counted b.1, gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
        (zero_lt_one.trans_le hp.one_le_slack) z) ∈
          nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) r)
    (i : RefinedMark r t)
    (hpositive : (sourceSlice parent b.2)
      (p.counted b.1 ∩ refinedMarks (fun b => (hp.chart b).1)
        (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r t b i) ≠ 0) :
    DiscPosOn (originalGraphTest p (d.N k) (d.B k) b.1) (refinedCoreCenter r t i) (2 * (r * t)) ∧
      ∀ x ∈ closedBall (0 : Base) 1,
        d.B k (p.world b.1) / (4 * d.N k ^ α) ≤
            |preclassHidden p a (d.N k) (d.B k) b.1 b.2 r t i x| ∧
          decide (0 ≤ preclassHidden p a (d.N k) (d.B k) b.1 b.2 r t i x) =
            decide (0 ≤ preclassHidden p a (d.N k) (d.B k) b.1 b.2 r t i 0) := by
  classical
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hδ : 0 < delta (d.N k) (p.r (p.lev b.1)) := Submission.Lib.K4XInterface.gδ_pos _ _
  let T := p.counted b.1 ∩ refinedMarks (fun b => (hp.chart b).1) hκ (d.B k) r t b i
  have hT : MeasurableSet T := (hp.counted_measurable b.1).inter
    (measurableSet_refinedMarks (fun b => (hp.chart b).1) hκ (d.B k) r t b i)
  have hsub : (sourceSlice parent b.2).restrict T ≤
      (sourceSlice parent b.2).restrict (p.counted b.1) := Measure.restrict_mono inter_subset_left le_rfl
  by_cases hlow : originalLowCurvature p (d.N k) (d.B k) b.1
  · have hκ24 : p.κ ^ 2 ≤ p.κ ^ 4 := pow_le_pow_right₀ hp.one_le_slack (by omega)
    have hgapLow : 4 * (d.N k ^ α) ^ 2 * p.κ ^ 2 * delta (d.N k) (p.r (p.lev b.1)) ≤
        delta (d.N k) (p.r a.level) := by
      apply le_trans (b := 16 * (d.N k ^ α) ^ 2 * p.κ ^ 4 * delta (d.N k) (p.r (p.lev b.1))) ?_ hgap
      gcongr
      norm_num
    have hg := q.refined_hidden_core_floors_of_marked hd hp ha hloss hα hr θ hA hAθ hjet hD
      ht0 ht1 ht parent hparent hfloor b hrL hB hlow hgapLow (hsafe hlow)
    obtain ⟨z,hz,hg⟩ := exists_mem_positive_restriction (sourceSlice parent b.2) T hT hpositive
      (ae_mono hsub hg)
    have hlab := hz.2.1.1
    have hroot := hz.2.1.2
    have hfine : gridLabel t (quarterNativePoint p b.1 (hp.chart b.1).1 hκ
        (gridCenter r i.1.1.val) r z) = i.2.val := hz.2.2
    simp only [hlab,hroot] at hg
    simp only [hfine] at hg
    have hQ : originalGraphTest p (d.N k) (d.B k) b.1 =
        unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1) := if_pos hlow
    have hsign : preclassCoreSign p (d.N k) (d.B k) b.1 r t i = boolSign i.1.2 := if_pos hlow
    refine ⟨by simpa only [hQ,refinedCoreCenter] using hg.1,fun x hx => ⟨?_,?_⟩⟩
    · simpa only [preclassHidden,hQ,hsign,refinedCoreCenter,quarterNativeSignal,nativeSheetSignal,coreSheetSignal,realCoreSheet] using (hg.2 x hx).1
    · apply decide_eq_decide.mpr
      have hequiv := decide_eq_decide.mp ((hg.2 x hx).2.trans (hg.2 0 (by simp)).2.symm)
      simpa only [preclassHidden,hQ,hsign,refinedCoreCenter,quarterNativeSignal,nativeSheetSignal,coreSheetSignal,realCoreSheet] using hequiv
  · let Ac := 8 * p.κ ^ 3
    have hAc : 0 < Ac := by dsimp [Ac]; positivity
    have hcurv : d.B k (p.world b.1)^2 / (Ac * delta (d.N k) (p.r (p.lev b.1))) ≤
        |curvature (p.test b.1) 3| := (lt_of_not_ge hlow).le
    have hgapHigh : 2 * (d.N k ^ α) ^ 2 *
        (p.κ * Ac * delta (d.N k) (p.r (p.lev b.1))) ≤ delta (d.N k) (p.r a.level) := by
      convert hgap using 1 <;> dsimp [Ac] <;> ring
    have hg := q.refined_hidden_center_floors_of_marked hd hp ha hloss hα hr θ hA hAθ hjet hD
      ht0 ht1 ht parent hparent hfloor b hrL hB hAc hcurv hgapHigh
    obtain ⟨z,hz,hg⟩ := exists_mem_positive_restriction (sourceSlice parent b.2) T hT hpositive
      (ae_mono hsub hg)
    have hlab := hz.2.1.1
    have hfine : gridLabel t (quarterNativePoint p b.1 (hp.chart b.1).1 hκ
        (gridCenter r i.1.1.val) r z) = i.2.val := hz.2.2
    simp only [hlab] at hg
    simp only [hfine] at hg
    have hQ : originalGraphTest p (d.N k) (d.B k) b.1 = nativeCenterTest p b.1 := if_neg hlow
    have hsign : preclassCoreSign p (d.N k) (d.B k) b.1 r t i = 1 := if_neg hlow
    refine ⟨by simpa only [hQ,refinedCoreCenter] using hg.1,fun x hx => ⟨?_,?_⟩⟩
    · simpa only [preclassHidden,hQ,hsign,refinedCoreCenter,quarterNativeSignal,nativeSheetSignal,coreSheetSignal,realCoreSheet] using (hg.2 x hx).1
    · apply decide_eq_decide.mpr
      have hequiv := decide_eq_decide.mp ((hg.2 x hx).2.trans (hg.2 0 (by simp)).2.symm)
      simpa only [preclassHidden,hQ,hsign,refinedCoreCenter,quarterNativeSignal,nativeSheetSignal,coreSheetSignal,realCoreSheet] using hequiv

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
