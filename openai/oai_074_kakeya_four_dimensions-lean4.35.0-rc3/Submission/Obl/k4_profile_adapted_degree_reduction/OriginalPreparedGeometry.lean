import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCorePreparation
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalRefinedGeometry
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassFacts

/-! A surviving original contact manufactures the whole core's hidden
floor and fixed sign from the preclass world cuts. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreparedGeometry

open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassCatalog
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCorePreparation

noncomputable section
set_option autoImplicit false

theorem whole_core_of_contact {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    (a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p)
    {α loss τ r t : ℝ} (hr : 0 < r) (ht0 : 0 < t) (ht1 : t ≤ 1/4)
    {Good : Fin (d.W k) → Set Incidence} (hGood : ∀ w, MeasurableSet (Good w))
    (hloss : 0 < loss)
    (hpure : ∀ w z, z ∈ Good w →
      ∀ u ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
        d.g k w u (observation (d.B k w) (delta (d.N k) u) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f u+τ)))
    {θ₀ θc θf : ENNReal} {Acrit : ℝ} {J : ℕ}
    (cuts : CoreCuts hp a α Good loss τ r t hr ht0 θ₀ θc θf Acrit J)
    {Anorm : ℝ} (hA : 2 ≤ Anorm)
    (hAθ : quarterPacketBaseFactor (d.N k) loss τ p.κ r*ENNReal.ofReal Anorm⁻¹ < θc)
    {D : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    (ht : Anorm^J*(2*p.κ)*(2*t) ≤ 1/(4*p.κ))
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (hw : p.world (a.original b.2)=p.world b.1)
    (hparent : p.counted b.1 ⊆ p.counted (a.original b.2))
    (hB : 0 < d.B k (p.world b.1)) (hω : 0 < d.ω k (p.world b.1))
    (hrL : p.r (p.lev b.1) ≤ d.L)
    (hgap : 2*p.κ^2*(packetCoreNear p.κ*delta (d.N k) (p.r (p.lev b.1))) ≤
      delta (d.N k) (p.r (p.lev (a.original b.2))))
    (i : Mark r t) (z : Incidence)
    (hz : z ∈ Good (p.world b.1) ∩ p.counted b.1)
    (hzmark : z ∈ markSet p a (fun b => (hp.chart b).1)
      (zero_lt_one.trans_le hp.one_le_slack) (d.N k) (d.B k) b.2 i b.1)
    (hns : z ∉ cuts.safeBad (p.world b.1)) (hnc : z ∉ cuts.coarseBad (p.world b.1)) :
    DiscPosOn (packetCoreGraph p b.1 (d.N k) (d.B k (p.world b.1)))
      (refinedCoreCenter r t i.1) (2*(r*t)) ∧
    preclassCoreTest p (d.N k) (d.B k) b.1 r t i.1=
      packetCoreGraph p b.1 (d.N k) (d.B k (p.world b.1)) ∧
    ∀ x ∈ closedBall (0 : Base) 1,
      d.B k (p.world b.1)/(4*p.κ) ≤ |hidden p a (d.N k) (d.B k) b.1 b.2 i.1 x| ∧
        decide (0 ≤ hidden p a (d.N k) (d.B k) b.1 b.2 i.1 x)=i.2 := by
  classical
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hN : 0 < d.N k := by linarith only [hd.1 k]
  have href := OriginalPreclassFacts.reference_ne_zero hp hN b.1 hω
  have hsafe : DiscPosOn (packetCoreGraph p b.1 (d.N k) (d.B k (p.world b.1)))
      (gridCenter r i.1.1.1.val) (2*r) := by
    by_cases hl : packetLowCurvature p b.1 (d.N k) (d.B k (p.world b.1))
    · have hh := cuts.safe b hrL href ⟨z,hz,hns⟩ hl z hz.2
      have hd := (Finset.mem_filter.mp hh).2
      rw [hzmark.1.1.1] at hd
      simpa only [packetCoreGraph,if_pos hl] using hd
    · have hδ : 0 < delta (d.N k) (p.r (p.lev b.1)) := Submission.Lib.K4XInterface.gδ_pos _ _
      have hc : Submission.Obl.k4_quadratic_atlas_normalization.curvature (p.test b.1) 3 ≠ 0 :=
        abs_pos.mp ((by positivity : 0 < (d.B k (p.world b.1))^2/
          (8*p.κ^3*delta (d.N k) (p.r (p.lev b.1)))).trans (lt_of_not_ge hl))
      rw [packetCoreGraph,if_neg hl]
      exact nativeCenterTest_discPosOn p b.1 (hp.chart b.1).2.2.2.2.1 hc _ _
  let C := coarseEvents p a (d.N k) d.L α (fun b => (hp.chart b).1) hκ (d.B k) Good b i.1.1
  have hC : MeasurableSet C := by
    dsimp only [C,coarseEvents]
    rw [if_pos hrL]
    exact (hGood _).inter ((hp.counted_measurable _).inter (measurableSet_coreSignMarks _ _ _ _ _ _))
  have hzC : z ∈ C := by
    dsimp only [C,coarseEvents]
    rw [if_pos hrL]
    exact ⟨hz.1,hz.2,hzmark.1.1⟩
  let μ := (ENNReal.ofReal (d.ω k (p.world b.1)) • d.incidenceMeasure k (p.world b.1)).restrict C
  have hμ : μ ≤ ENNReal.ofReal (d.ω k (p.world b.1)) • d.incidenceMeasure k (p.world b.1) :=
    Measure.restrict_le_self
  have hsup : ∀ᵐ z' ∂μ, z' ∈ Good (p.world b.1) ∧ z' ∈ p.counted b.1 ∧
      gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1 hκ z')=i.1.1.1.val ∧
        nativeRootSign (p.test b.1) (d.B k (p.world b.1)) (point z'.1 z'.2)=boolSign i.1.1.2 := by
    filter_upwards [ae_restrict_mem hC] with z' hz'
    simpa only [C,coarseEvents,if_pos hrL,mem_inter_iff,coreSignMarks,mem_ofPred_eq] using hz'
  have hpure' : ∀ u ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
      ∀ᵐ z' ∂μ, d.g k (p.world b.1) u
        (observation (d.B k (p.world b.1)) (delta (d.N k) u) z') ≤
          ENNReal.ofReal (d.N k ^ (-d.f u+τ)) := by
    intro u hu
    filter_upwards [hsup] with z' hz'
    exact hpure _ z' hz'.1 u hu
  have hfloor : θc*originalReference p (d.ω k) (d.ν k) b.1 ≤ μ univ := by
    simpa only [μ,Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul] using
      cuts.coarse_floor b i.1.1 z hzC hnc
  obtain ⟨Mν,Dν,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hh := OriginalRefinedGeometry.whole_refined_hidden_core hd hp (a.original b.2) b.1 hw
    hparent hB hrL hloss hr ht0 ht1 i.1 μ hμ (hsup.mono (fun _ hz' => hz'.2)) hpure' θc hfloor
    href (originalReference_ne_top (p := p) (ω := d.ω k) (fun w => ((hdata k).2.2.2.1 w).1) b.1)
    hA hAθ hjet hD ht hgap hsafe z hz.2 hzmark.1
  have heq := preclassCoreTest_eq_packetCoreGraph p (d.N k) (d.B k) b.1 r t i.1 hh.1
  refine ⟨hh.1,heq,fun x hx => ?_⟩
  have hhidden : hidden p a (d.N k) (d.B k) b.1 b.2 i.1=
      coreSheetSignal (packetCoreGraph p b.1 (d.N k) (d.B k (p.world b.1)))
        (unitNativeTest p b.1 1 (pderiv (3 : Fin 4) (p.test (a.original b.2))))
        (refinedCoreCenter r t i.1) (r*t) (preclassCoreSign p (d.N k) (d.B k) b.1 r t i.1) := by
    unfold OriginalPreclassCatalog.hidden
    rw [heq]
  refine ⟨?_,?_⟩
  · rw [hhidden]
    exact (hh.2 x hx).1
  · rw [hhidden]
    exact ((hh.2 x hx).2).trans (by rw [← hhidden]; exact hzmark.2)

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreparedGeometry
