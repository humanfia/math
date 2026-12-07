import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalAllAmplitudeCell
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalNoCandidateLightness
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalDataBridge

/-!
# Without a candidate, a restored source is sparse in every deep cell (x1100)

`cell_cap_of_no_candidate`: if the literal candidate exit fails, every original fine packet is
light for the restored source (x1055's `original_no_candidate_lightness`). The all-amplitude cell
cap (`OriginalAmplitude.all_amplitude_cell_cap`) then bounds the mass of the source in any deep
coarse cell of its chart's original parent. The geometric inputs of the cap (pure density, floors,
windows, safe cores and regular slabs) remain explicit.

Everything is stated for the accepted o290 path and problem structures. The o291 data enter
definitionally through `OriginalPathBridge.path` and `OriginalDataBridge.problem`.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.IncoherentAssembly

open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)
open Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialCoreBand

noncomputable section
set_option autoImplicit false

/-- The accepted original coarse cells are measurable. -/
theorem measurableSet_originalCoarseCellEvent {W : ℕ} (p : OriginalPath W) (parent : Fin p.C)
    (D : ℕ) (code : Fin 3 → ℤ) (K : ℝ) (hA : MeasurableSet (p.assigned parent)) :
    MeasurableSet (originalCoarseCellEvent p parent D code K) := by
  have h1 : MeasurableSet {z : Incidence | z.1 ∈ p.assigned parent} := measurable_fst hA
  have hv : Measurable (fun z : Incidence => ‖planarVelocity z.1‖) := by
    unfold planarVelocity Submission.Obl.k4_quadratic_finite_greedy_cover.v
    have h3 : Measurable (fun z : Incidence => z.1.2 3) :=
      (measurable_pi_apply 3).comp (measurable_snd.comp measurable_fst)
    have h4 : Measurable (fun z : Incidence => z.1.2 4) :=
      (measurable_pi_apply 4).comp (measurable_snd.comp measurable_fst)
    have hpair : Measurable (fun z : Incidence =>
        (WithLp.toLp 2 ![z.1.2 3, z.1.2 4] : EuclideanSpace ℝ (Fin 2))) := by
      apply (WithLp.measurable_toLp 2 _).comp
      refine measurable_pi_iff.mpr (fun i => ?_)
      fin_cases i
      · simpa using h3
      · simpa using h4
    exact hpair.norm
  have h2 : MeasurableSet {z : Incidence | ‖planarVelocity z.1‖ ≤ K} :=
    measurableSet_le hv measurable_const
  have hob : Measurable (fun z : Incidence => (originalPlankFrame p parent).obsBase (basePoint z)) :=
    (Submission.Lib.K4ChartLifting.Frame.measurable_obsBase _).comp
      Submission.Obl.k4_clean_cover_graph_atlas.measurable_obsBase
  have h3 : ∀ i : Fin 3, MeasurableSet {z : Incidence |
      ⌊(D : ℝ) * (originalPlankFrame p parent).obsBase (basePoint z) i⌋ = code i} := by
    intro i
    have hc : Measurable (fun z : Incidence =>
        (originalPlankFrame p parent).obsBase (basePoint z) i) :=
      (EuclideanSpace.proj i).continuous.measurable.comp hob
    exact (Int.measurable_floor.comp (measurable_const.mul hc)) (measurableSet_singleton _)
  have heq : originalCoarseCellEvent p parent D code K =
      {z : Incidence | z.1 ∈ p.assigned parent} ∩ ({z : Incidence | ‖planarVelocity z.1‖ ≤ K} ∩
        ⋂ i : Fin 3, {z : Incidence |
          ⌊(D : ℝ) * (originalPlankFrame p parent).obsBase (basePoint z) i⌋ = code i}) := by
    ext z
    simp [originalCoarseCellEvent]
  rw [heq]
  exact h1.inter (h2.inter (MeasurableSet.iInter h3))

set_option maxHeartbeats 2000000 in
/-- **The cell cap without a candidate.** -/
theorem cell_cap_of_no_candidate {d : ProblemData} {Sd η : ℝ} (hd : d.Valid Sd η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    {H : Fin (d.W k) → Set Ev} {atl : AtlasData (d.W k) p.C} {gain : ℝ} {Mf Df q : ℕ}
    {α e : ℝ}
    (hat : atl.Valid (d.N k) d.L (d.W k) (d.ω k) (d.ν k) (d.E k) (d.B k) m s p.r p.T p.nw gain
      p.κ Mf Df q α e p.C p.lev p.world p.bin p.test p.assigned p.counted H)
    (hB : ∀ w, 0 < d.B k w)
    (a : Fin atl.C₂) (S0 : Set Ev) (hS0 : S0 ⊆ atl.F₂ a ∩ H (p.world (atl.Χ a)))
    (hS0m : MeasurableSet S0)
    (Lines : Set Ln) (hLm : MeasurableSet Lines) (hSL : S0 ⊆ Prod.fst ⁻¹' Lines)
    (test : Po) (htest : test.totalDegree ≤ 2) {Mc cc J D' : ℕ} {Cr width d₁ ρ τ ag : ℝ}
    (hcoef : ∀ e, |test.coeff e| ≤ (d.N k)^Mc) (hCr : 0 < Cr) (hw : 0 < width)
    (hwhole : ∀ l ∈ Lines, ∀ t ∈ Icc ((p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T atl.i)
      (((p.bin (atl.Χ a) : ℝ)+1)/(2 : ℝ)^p.T atl.i),
      |eval (xp l t) test| ≤ Cr*width ∧
      |eval (xp l t) (pderiv (3 : Fin 4) test)| ≤ Cr*d.B k (p.world (atl.Χ a)) ∧
      |eval (xp l t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) test))| ≤
        Cr*(d.B k (p.world (atl.Χ a)))^2/width)
    (hregular : ∀ z ∈ S0, d.B k (p.world (atl.Χ a))/Cr ≤
      |eval (xp z.1 z.2) (pderiv (3 : Fin 4) test)|)
    (iFine : ℕ) (hiFine : atl.i ≤ iFine) (hj : iFine < m) (hrjL : p.r iFine ≤ d.L)
    (hgain : gain ≤ ag) (hag : ag ≤ 1/8) (hroom : p.r iFine+2*ag*d.L ≤ d.L)
    (hwidthLo : δ (d.N k) (p.r iFine+ag*d.L) ≤ width)
    (hwidthHi : width ≤ 2*δ (d.N k) (p.r iFine+ag*d.L))
    {τcd : ℝ} (hττ : τ ≤ τcd)
    (hsmall : 2*Cr ≤ (d.N k)^(ρ*gain*d.L+τcd))
    (hNo : ¬cd cc J D' (d.N k) d.L (d.W k) (d.ν k) (d.B k) Mc d₁ ρ gain τcd p.r p.T p.C p.lev
      p.world p.bin p.assigned H)
    (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ < 1) (hτ : 0 ≤ τ)
    (hlinear : ∀ t, 0 ≤ t → t ≤ d.L → |d.f t-d.f 0-d₁*t| ≤ δ₀*d.L)
    (hq : 0 ≤ p.r iFine+ag*d.L) (hqL : p.r iFine+ag*d.L ≤ d.L)
    {loss pad Uclass : ℝ} (hloss : 0 < loss) (hpad : 0 ≤ pad) (hround : 2 ≤ d.N k ^ pad)
    (Dg : ℕ) (hDg : 1 ≤ Dg)
    (hclock : (Dg : ℝ)*((2 : ℝ)^p.T iFine)⁻¹ = originalClockLength p (atl.Χ a))
    (code : Fin 3 → ℤ) {Kc θ : ℝ} (hK : 0 ≤ Kc) (hθ : 0 < θ)
    (hω : 0 < d.ω k (p.world (atl.Χ a)))
    (old : Measure Incidence)
    (hold : old ≤ ENNReal.ofReal (d.ω k (p.world (atl.Χ a))) •
      d.incidenceMeasure k (p.world (atl.Χ a)))
    (hpure : ∀ t ∈ coarseDepthGrid d.L loss, ∀ᵐ z ∂old,
      d.g k (p.world (atl.Χ a)) t
        (observation (d.B k (p.world (atl.Χ a))) (delta (d.N k) t) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f t+τ)))
    (signal : Poly) (Dsignal : ℕ) (hDsignal : 2 ≤ Dsignal)
    (hsignal : signal.totalDegree ≤ Dsignal) (hUclass : 0 < Uclass)
    (hfit : ∀ᵐ z ∂(old.restrict (S0 ∩ originalCoarseCellEvent p (atl.Χ a) Dg code Kc)),
      |eval (point z.1 z.2) test| ≤ Uclass*delta (d.N k) (p.r iFine+ag*d.L) ∧
      d.B k (p.world (atl.Χ a))/Uclass ≤ |eval (point z.1 z.2) (pderiv (3 : Fin 4) test)|)
    (Qm : Finset (Fin p.C)) (parts events : Fin p.C → Set Incidence)
    (hparts : ∀ b ∈ Qm, MeasurableSet (parts b))
    (hpartsSub : ∀ b ∈ Qm, parts b ⊆ p.counted b)
    (hcover : ∀ᵐ z ∂(old.restrict (S0 ∩ originalCoarseCellEvent p (atl.Χ a) Dg code Kc)),
      ∃ b ∈ Qm, z ∈ parts b)
    (hlevel : ∀ b ∈ Qm, p.lev b = iFine)
    (hworld : ∀ b ∈ Qm, p.world b = p.world (atl.Χ a))
    (hevents : ∀ b ∈ Qm, MeasurableSet (events b))
    (hsub : ∀ b ∈ Qm, events b ⊆ p.counted b)
    (hfloor : ∀ b ∈ Qm,
      (old.restrict (S0 ∩ originalCoarseCellEvent p (atl.Χ a) Dg code Kc)) (parts b) ≠ 0 →
        ENNReal.ofReal θ*originalReference p (d.ω k) (d.ν k) b ≤ old (events b))
    (amplitude : Fin p.C → ℝ) (Cwindow base : ℝ)
    (hCwindow : 0 ≤ Cwindow) (hbase : 0 ≤ base) (hbaseSmall : base ≤ ρ*gain*d.L)
    (hwindowBudget : 2*Cwindow ≤ d.N k ^ base)
    (center : Base → ℝ) (hcenter : Measurable center)
    (hwindow : ∀ b ∈ Qm,
      (old.restrict (S0 ∩ originalCoarseCellEvent p (atl.Χ a) Dg code Kc)) (parts b) ≠ 0 →
      ∀ z ∈ events b,
        |d.B k (p.world (atl.Χ a))*point z.1 z.2 3-center (basePoint z)| ≤
          Cwindow*delta (d.N k) (p.r iFine)*max 1 (amplitude b/delta (d.N k) (p.r iFine)))
    (core : OriginalCoreCatalog p)
    (hgraph : ∀ b ∈ Qm,
      (old.restrict (S0 ∩ originalCoarseCellEvent p (atl.Χ a) Dg code Kc)) (parts b) ≠ 0 →
        (core.graph b).totalDegree ≤ 2)
    (hradius : ∀ b ∈ Qm,
      (old.restrict (S0 ∩ originalCoarseCellEvent p (atl.Χ a) Dg code Kc)) (parts b) ≠ 0 →
        0 < core.radius b ∧ core.radius b ≤ 1)
    (hsign : ∀ b ∈ Qm,
      (old.restrict (S0 ∩ originalCoarseCellEvent p (atl.Χ a) Dg code Kc)) (parts b) ≠ 0 →
        (core.sign b)^2 = 1)
    (hsafe : ∀ b ∈ Qm,
      (old.restrict (S0 ∩ originalCoarseCellEvent p (atl.Χ a) Dg code Kc)) (parts b) ≠ 0 →
        DiscPosOn (core.graph b) (core.center b) (2*core.radius b))
    (E₀ mhidden Uhidden A offset : ℝ) (hE : 0 ≤ E₀) (hm : 0 < mhidden)
    (hU : 0 ≤ Uhidden) (hA : 0 < A)
    (hslab : ∀ b ∈ Qm,
      (old.restrict (S0 ∩ originalCoarseCellEvent p (atl.Χ a) Dg code Kc)) (parts b) ≠ 0 →
      ∀ᵐ z ∂(old.restrict (S0 ∩ originalCoarseCellEvent p (atl.Χ a) Dg code Kc)).restrict
          (parts b),
        quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
          (core.center b) (core.radius b) z ∈
            regularCoreBand (core.graph b) (unitNativeTest p b 1 signal)
              (core.center b) (core.radius b) (core.sign b) (core.coordinate b) offset
              (E₀*delta (d.N k) (p.r (p.lev b))) mhidden Uhidden (amplitude b/A)) :
    old (S0 ∩ originalCoarseCellEvent p (atl.Χ a) Dg code Kc) ≤
      classCubeScale (d.ω k (p.world (atl.Χ a))) (((2 : ℝ)^p.T iFine)⁻¹) (d.N k)
        (d.f (p.r iFine+ag*d.L)) (τ+d₁*loss+4*δ₀*d.L)*
      ENNReal.ofReal
        ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) Kc θ*
          OriginalAmplitude.amplitudeBandConstant Dsignal p.κ Uclass Uhidden E₀
            (A*d.N k ^ base) mhidden*
            d.N k ^ (τ+4*δ₀*d.L+d₁*(pad+loss)-(1-d₁)*(ρ*gain*d.L)/2))/
              (1-(2 : ℝ)^(-((1-d₁)/2)))) := by
  classical
  set cell := S0 ∩ originalCoarseCellEvent p (atl.Χ a) Dg code Kc with hcell_def
  set current := old.restrict cell with hcurrent_def
  have hN : 1 ≤ d.N k := (by norm_num : (1 : ℝ) ≤ 2).trans (hd.1 k)
  have hpath : Ψ (d.N k) d.L (d.W k) (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ
      p.r p.T p.nw p.κ p.C p.lev p.par p.world p.bin p.center p.velocity p.frame p.test
      p.assigned p.counted p.lists := hp
  have hAm : MeasurableSet (p.assigned (atl.Χ a)) :=
    (hpath.2.2.2.2.2.2.2 (atl.Χ a)).2.2.2.2.2.2.2.2.1
  have hcellm : MeasurableSet cell :=
    hS0m.inter (measurableSet_originalCoarseCellEvent p (atl.Χ a) Dg code Kc hAm)
  have hcellEv : ∀ᵐ z ∂current, z ∈ originalCoarseCellEvent p (atl.Χ a) Dg code Kc := by
    filter_upwards [ae_restrict_mem hcellm] with z hz
    exact hz.2
  have hlight : ∀ b ∈ Qm, current (parts b) ≤
      ENNReal.ofReal (d.N k ^ (-d₁*ag*d.L-(ρ*gain*d.L)-τ))*
        originalReference p (d.ω k) (d.ν k) b := by
    intro b hb
    have hlev := hlevel b hb
    have hwor := hworld b hb
    have hlt := hat.original_no_candidate_lightness hpath hN hB a S0 hS0 Lines hLm hSL test htest
      hcoef hCr hw hwhole hregular iFine hiFine hgain hag hroom hwidthLo hwidthHi hsmall hNo b
      hlev hwor
    have hexp : (d.N k)^(-((d₁*ag+ρ*gain)*d.L)-τcd)/(2 : ℝ)^p.T iFine ≤
        d.N k ^ (-d₁*ag*d.L-(ρ*gain*d.L)-τ)*((2 : ℝ)^p.T iFine)⁻¹ := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hN
      linarith
    have hlt' := hlt.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) le_rfl)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hN) _)] at hlt'
    calc current (parts b) = old (parts b ∩ cell) := Measure.restrict_apply (hparts b hb)
      _ ≤ old (S0 ∩ p.counted b) :=
          measure_mono (fun z hz => ⟨hz.2.1, hpartsSub b hb hz.1⟩)
      _ ≤ (ENNReal.ofReal (d.ω k (p.world (atl.Χ a))) •
            d.incidenceMeasure k (p.world (atl.Χ a))) (S0 ∩ p.counted b) := hold _
      _ = ENNReal.ofReal (d.ω k (p.world (atl.Χ a))) *
            d.incidenceMeasure k (p.world (atl.Χ a)) (S0 ∩ p.counted b) := by
          rw [Measure.smul_apply, smul_eq_mul]
      _ ≤ ENNReal.ofReal (d.ω k (p.world (atl.Χ a))) *
            ((d.ν k (p.world (atl.Χ a))).prod volume) (S0 ∩ p.counted b) :=
          mul_le_mul' le_rfl (Measure.restrict_le_self _)
      _ ≤ ENNReal.ofReal (d.ω k (p.world (atl.Χ a))) *
            (ENNReal.ofReal (d.N k ^ (-d₁*ag*d.L-(ρ*gain*d.L)-τ)) *
              ENNReal.ofReal (((2 : ℝ)^p.T iFine)⁻¹) *
                d.ν k (p.world (atl.Χ a)) (p.assigned b)) := mul_le_mul' le_rfl hlt'
      _ = ENNReal.ofReal (d.N k ^ (-d₁*ag*d.L-(ρ*gain*d.L)-τ)) *
            originalReference p (d.ω k) (d.ν k) b := by
          rw [originalReference_eq, hwor, hlev]
          ring
  have hh := OriginalAmplitude.all_amplitude_cell_cap hd hp hd₁ hd₁1 hτ hlinear (atl.Χ a) iFine
    hj hrjL hq hqL hloss hpad hround Dg hDg hclock code hK hθ hω old current hold
    Measure.restrict_le_self hcellEv hpure test signal htest Dsignal hDsignal hsignal hUclass
    hfit Qm parts events hparts hpartsSub hcover hlevel hworld hevents hsub hfloor hlight
    amplitude Cwindow base hCwindow hbase hbaseSmall hwindowBudget center hcenter hwindow core
    hgraph hradius hsign hsafe E₀ mhidden Uhidden A offset hE hm hU hA hslab
  rw [hcurrent_def, Measure.restrict_apply_univ] at hh
  exact hh

end

end Submission.Obl.k4_profile_adapted_degree_reduction.IncoherentAssembly
