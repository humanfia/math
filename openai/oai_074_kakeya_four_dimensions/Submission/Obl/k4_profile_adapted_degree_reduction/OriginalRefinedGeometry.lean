import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalHiddenCores
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassCellMeasures

/-! Whole refined-core hidden floors from actual original marked laws,
valid at every polynomial potential degree. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalRefinedGeometry

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalHiddenCores
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreDensity

noncomputable section
set_option autoImplicit false

theorem whole_refined_hidden_core {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    (old b : Fin p.C) (hw : p.world old=p.world b)
    (hparent : p.counted b ⊆ p.counted old) (hB : 0 < d.B k (p.world b))
    (hrL : p.r (p.lev b) ≤ d.L) {loss τ r t : ℝ} (hloss : 0 < loss)
    (hr : 0 < r) (ht0 : 0 < t) (ht1 : t ≤ 1/4) (i : RefinedMark r t)
    (μ : Measure Incidence)
    (hμ : μ ≤ ENNReal.ofReal (d.ω k (p.world b)) • d.incidenceMeasure k (p.world b))
    (hsupp : ∀ᵐ z ∂μ, z ∈ p.counted b ∧
      gridLabel r (unitBasePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) z)=
        i.1.1.val ∧
      nativeRootSign (p.test b) (d.B k (p.world b)) (point z.1 z.2)=boolSign i.1.2)
    (hpure : ∀ u ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
      ∀ᵐ z ∂μ, d.g k (p.world b) u
        (observation (d.B k (p.world b)) (delta (d.N k) u) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f u+τ)))
    (θ : ENNReal) (hfloor : θ*originalReference p (d.ω k) (d.ν k) b ≤ μ univ)
    (href : originalReference p (d.ω k) (d.ν k) b ≠ 0)
    (hrefTop : originalReference p (d.ω k) (d.ν k) b ≠ ⊤)
    {A : ℝ} (hA : 2 ≤ A)
    (hAθ : quarterPacketBaseFactor (d.N k) loss τ p.κ r*ENNReal.ofReal A⁻¹ < θ)
    {D J : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    (ht : A^J*(2*p.κ)*(2*t) ≤ 1/(4*p.κ))
    (hgap : 2*p.κ^2*(packetCoreNear p.κ*delta (d.N k) (p.r (p.lev b))) ≤
      delta (d.N k) (p.r (p.lev old)))
    (hsafe : DiscPosOn (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
      (gridCenter r i.1.1.val) (2*r))
    (z : Incidence) (hz : z ∈ p.counted b)
    (hzmark : z ∈ preclassMarkSet p (fun b => (hp.chart b).1)
      (zero_lt_one.trans_le hp.one_le_slack) (d.B k) i b) :
    let Q := packetCoreGraph p b (d.N k) (d.B k (p.world b))
    let sign := preclassCoreSign p (d.N k) (d.B k) b r t i
    let hidden := coreSheetSignal Q (unitNativeTest p b 1 (pderiv (3 : Fin 4) (p.test old)))
      (refinedCoreCenter r t i) (r*t) sign
    DiscPosOn Q (refinedCoreCenter r t i) (2*(r*t)) ∧
      ∀ x ∈ closedBall (0 : Base) 1,
        d.B k (p.world b)/(4*p.κ) ≤ |hidden x| ∧
          decide (0 ≤ hidden x)=decide (0 ≤ hidden 0) := by
  classical
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  let c := gridCenter r i.1.1.val
  let Q := packetCoreGraph p b (d.N k) (d.B k (p.world b))
  let sign := preclassCoreSign p (d.N k) (d.B k) b r t i
  let S0 := unitNativeTest p b 1 (pderiv (3 : Fin 4) (p.test old))
  let base := quarterNativePoint p b (hp.chart b).1 hκ c r
  have hsign : sign^2=1 := originalGraphSign_sq p (d.N k) (d.B k) b i.1.2
  have hS : S0.totalDegree ≤ 2 := (unitNativeTest_degree _ _ _ _).trans
    ((Submission.Lib.K4HiddenQuadratic.totalDegree_pderiv_le_pred _ _).trans
      (by have hh := (hp.chart old).2.2.2.2.1; omega))
  have hpointsign (z' : Incidence)
      (hs : nativeRootSign (p.test b) (d.B k (p.world b)) (point z'.1 z'.2)=boolSign i.1.2) :
      packetCoreSign p b (d.N k) (d.B k (p.world b)) z'=sign :=
    packetCoreSign_eq_originalGraphSign p (d.N k) (d.B k) b i.1.2 z' hs
  have hbasecore (z' : Incidence)
      (hlab : gridLabel r (unitBasePoint p b (hp.chart b).1 hκ z')=i.1.1.val) :
      base z' ∈ closedBall (0 : Base) 1 := by
    have hh := norm_sub_gridCenter_le hr (unitBasePoint p b (hp.chart b).1 hκ z')
    rw [hlab] at hh
    exact mem_closedBall_zero_iff.mpr
      ((nativeCoreCoordinates_norm c _ hr hh).trans (by norm_num))
  have hcap := quarter_reference_cap hd hp b hrL μ hμ (hsupp.mono (fun _ hz => hz.1))
    hloss hpure c hr
  have hbound : ∀ᵐ z' ∂μ, base z' ∈ closedBall (0 : Base) 1 ∧
      |coreSheetSignal Q S0 c r sign (base z')/d.B k (p.world b)| ≤ 2*p.κ := by
    filter_upwards [hsupp] with z' hz'
    have hb := packet_core_old_hidden_bounds hp old b hw hparent hB c hr z' hz'.1
      (hpointsign z' hz'.2.2) hgap
    refine ⟨hbasecore z' hz'.2.1,?_⟩
    rw [abs_div,abs_of_pos hB]
    exact (div_le_iff₀ hB).mpr hb.2
  have hx0 : base z ∈ closedBall (0 : Base) 1 := hbasecore z hzmark.1.1
  have hx0lo : 1/(2*p.κ) ≤ |coreSheetSignal Q S0 c r sign (base z)/d.B k (p.world b)| := by
    have hb := packet_core_old_hidden_bounds hp old b hw hparent hB c hr z hz
      (hpointsign z hzmark.1.2) hgap
    rw [abs_div,abs_of_pos hB]
    apply (le_div_iff₀ hB).mpr
    exact hb.1.trans_eq' (by ring)
  let y := gridCenter t i.2.val
  have hnear : ‖base z-y‖ ≤ t := by
    have hh := norm_sub_gridCenter_le ht0 (base z)
    rw [hzmark.2] at hh
    exact hh
  have hy : y ∈ closedBall (0 : Base) (3/2) := by
    have hh := norm_add_le (y-base z) (base z)
    have hx := mem_closedBall_zero_iff.mp hx0
    have hn : ‖y-base z‖ ≤ t := by rw [norm_sub_rev]; exact hnear
    have hy' : ‖y‖ ≤ t+1 := by
      have heq : y-base z+base z=y := sub_add_cancel _ _
      rw [heq] at hh
      linarith
    exact mem_closedBall_zero_iff.mpr (by linarith)
  have hh := refined_hidden_core_of_reference Q S0 (packetCoreGraph_degree hp b _) hS c hr
    hsign hsafe hB μ base (measurable_quarterNativePoint _ _ _ _ _ _) _ _ θ href hrefTop hcap hfloor
    hA (by positivity : 0 ≤ 2*p.κ) hAθ hbound hjet hD ht0.le ht1
    (by convert ht using 1 <;> ring) hy hx0 hnear hx0lo
  dsimp only
  refine ⟨hh.1,fun x hx => ⟨?_,?_⟩⟩
  · exact (hh.2 x hx).1.trans_eq' (by ring)
  · exact (hh.2 x hx).2.trans (hh.2 0 (by simp)).2.symm

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalRefinedGeometry
