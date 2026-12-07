import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassCellMeasures
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassLevelSource

/-! A fixed source package for all later class and cell restrictions. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open scoped ENNReal
set_option autoImplicit false
noncomputable section

section Actual
variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k m Mp Dp : ℕ}
    {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ α e : ℝ} {Mf Df : ℕ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {τ loss : ℝ} {U : Finset ℝ}

structure FixedPreclassSource
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (θ : ENNReal) (θ₂ Acrit : ℝ) (J j : ℕ) where
  parent : Measure (Fin a.n × Incidence)
  final : Measure (Fin a.n × Incidence)
  parent_le : parent ≤ q.law
  final_le : final ≤ parent
  parentFloor : ∀ z : MarkedOriginalPair a (d.N k) d.L α (CoreSignMark r),
    parent (originalMarkedPairEvent (coreSignMarks (fun b => (hp.chart b).1)
      (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r) z) = 0 ∨
    θ * originalReference p (d.ω k) (d.ν k) z.1.1 ≤
      parent (originalMarkedPairEvent (coreSignMarks (fun b => (hp.chart b).1)
        (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r) z)
  refinedFloor : ∀ z : MarkedOriginalPair a (d.N k) d.L α (RefinedMark r t),
    final (originalMarkedPairEvent (refinedMarks (fun b => (hp.chart b).1)
      (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r t) z) = 0 ∨
    ENNReal.ofReal θ₂ * originalReference p (d.ω k) (d.ν k) z.1.1 ≤
      final (originalMarkedPairEvent (refinedMarks (fun b => (hp.chart b).1)
        (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r t) z)
  critical : ∀ᵐ z ∂final, preclassPartialGoodAt hp ha hr ht Acrit J j z

include hd hp ha in
theorem PreparedDensitySource.exists_fixed_preclass_source (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (j : ℕ) (hrjL : p.r j ≤ d.L)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {D J : ℕ} (hD : 578 ≤ D) (hjet : JetBound D J) {Acrit : ℝ} (hA : 2 ≤ Acrit)
    (θ : ENNReal) (θ₂ : ℝ) :
    ∃ src : FixedPreclassSource hp ha q hr ht θ θ₂ Acrit J j,
      q.law univ ≤ src.final univ + preclassLoss (d.N k) loss τ p.κ α m r t Acrit θ
        (ENNReal.ofReal θ₂) := by
  obtain ⟨parent, final, hparent, hfinal, hmass, hf, hf₂, hc⟩ :=
    q.exists_preclass_floors_at_level hp ha hd hloss j hrjL hr ht hD hjet hA θ (ENNReal.ofReal θ₂)
  exact ⟨⟨parent,final,hparent,hfinal,hf,hf₂,hc⟩,hmass⟩

variable {r t : ℝ} {hr : 0 < r} {ht : 0 < t} {θ : ENNReal} {θ₂ Acrit : ℝ} {J j₀ : ℕ}
    {q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U}
    (src : FixedPreclassSource hp ha q hr ht θ θ₂ Acrit J j₀)

/-- The old marked reference is the full retained preclass slice. -/
def preclassPacketEvent (i : RefinedMark r t) (b : Fin p.C) : Set Incidence :=
  p.counted b ∩ preclassMarkSet p (fun b => (hp.chart b).1)
    (zero_lt_one.trans_le hp.one_le_slack) (d.B k) i b

include hp in
theorem measurableSet_preclassPacketEvent (i : RefinedMark r t) (b : Fin p.C) :
    MeasurableSet (preclassPacketEvent hp i b) :=
  (hp.counted_measurable b).inter (measurableSet_preclassMarkSet p
    (fun b => (hp.chart b).1) (zero_lt_one.trans_le hp.one_le_slack) (d.B k) i b)

/-- This menu depends only on the original pair and preclass source,
not on an intercept code, current measure, or coarse cell. -/
def preclassPacketMenu (v : Fin a.n) (j : ℕ) (i : RefinedMark r t) (positive : Bool) :
    Finset (Fin p.C) := by
  classical
  exact Finset.univ.filter (fun b => p.lev b = j ∧ v ∈ a.originalMenus (d.N k) d.L α b ∧
    (sourceSlice src.parent v) (preclassPacketEvent hp i b) ≠ 0 ∧
    decide (0 ≤ preclassHidden p a (d.N k) (d.B k) b v r t i 0) = positive)

def preclassMarkRegion (v : Fin a.n) (j : ℕ) (i : RefinedMark r t) (positive : Bool) :
    Set Incidence := ⋃ b ∈ preclassPacketMenu hp ha src v j i positive,
      preclassPacketEvent hp i b

theorem measurableSet_preclassMarkRegion (v : Fin a.n) (j : ℕ)
    (i : RefinedMark r t) (positive : Bool) :
    MeasurableSet (preclassMarkRegion hp ha src v j i positive) :=
  Finset.measurableSet_biUnion _ (fun b _ => measurableSet_preclassPacketEvent hp i b)

include hp in
theorem FixedPreclassSource.slice_pure (v : Fin a.n) :
    ∀ r₀ ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
      ∀ᵐ z ∂sourceSlice src.final v,
        d.g k (p.world (a.original v)) r₀
          (observation (d.B k (p.world (a.original v))) (delta (d.N k) r₀) z) ≤
            ENNReal.ofReal (d.N k ^ (-d.f r₀ + τ)) := by
  intro r₀ hr₀
  have hg := sourceSlice_ae_tagged q.law v q.pure
  have hgf := ae_mono (sourceSlice_mono (src.final_le.trans src.parent_le) v) hg
  filter_upwards [hgf] with z hz
  exact (hz r₀ (Finset.mem_insert_of_mem hr₀)).2

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
