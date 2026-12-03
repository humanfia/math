import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreparedGeometry
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreSupport
import Submission.Obl.k4_profile_adapted_degree_reduction.GeometryInterface

/-! The actual finite marked geometry consumed by the original return.
All graph data and world exceptions precede every intercept class. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkGeometry

open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassCatalog
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCorePreparation
open Submission.Obl.k4_profile_adapted_degree_reduction.IncoherentAssembly

noncomputable section
set_option autoImplicit false

def exception {d : ProblemData} {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    {hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp}
    {a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p}
    {α loss τ r t : ℝ} {hr : 0 < r} {ht : 0 < t}
    {Good : Fin (d.W k) → Set Incidence} {θ₀ θc θf : ENNReal} {Acrit : ℝ} {J : ℕ}
    (cuts : CoreCuts hp a α Good loss τ r t hr ht θ₀ θc θf Acrit J)
    (w : Fin (d.W k)) : Set Incidence :=
  (Good w)ᶜ ∪ (univ ×ˢ p.blockEnds ∪
    (cuts.safeBad w ∪ (cuts.coarseBad w ∪ (cuts.fineBad w ∪ cuts.criticalBad w))))

theorem exception_measurable {d : ProblemData} {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    {hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp}
    {a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p}
    {α loss τ r t : ℝ} {hr : 0 < r} {ht : 0 < t}
    {Good : Fin (d.W k) → Set Incidence} {θ₀ θc θf : ENNReal} {Acrit : ℝ} {J : ℕ}
    (cuts : CoreCuts hp a α Good loss τ r t hr ht θ₀ θc θf Acrit J)
    (hGood : ∀ w, MeasurableSet (Good w)) (w : Fin (d.W k)) :
    MeasurableSet (exception cuts w) :=
  (hGood w).compl.union ((MeasurableSet.univ.prod (p.blockEnds_finite).measurableSet).union
    ((cuts.safeBad_meas w).union ((cuts.coarseBad_meas w).union
      ((cuts.fineBad_meas w).union (cuts.criticalBad_meas w)))))

set_option maxHeartbeats 2000000 in
def geometry {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p}
    {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df q α e H)
    {loss τ r t : ℝ} (hloss : 0 < loss) (hr : 0 < r) (ht0 : 0 < t) (ht1 : t ≤ 1/4)
    (hrt : r*t ≤ 1)
    {Good : Fin (d.W k) → Set Incidence} (hGood : ∀ w, MeasurableSet (Good w))
    (hpure : ∀ w z, z ∈ Good w →
      ∀ u ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
        d.g k w u (observation (d.B k w) (delta (d.N k) u) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f u+τ)))
    {θ₀ θc : ENNReal} {θf Acrit : ℝ} {J : ℕ}
    (cuts : CoreCuts hp a α Good loss τ r t hr ht0 θ₀ θc (ENNReal.ofReal θf) Acrit J)
    (hAcrit : 0 < Acrit)
    {Anorm : ℝ} (hAnorm : 2 ≤ Anorm)
    (hAθ : quarterPacketBaseFactor (d.N k) loss τ p.κ r*ENNReal.ofReal Anorm⁻¹ < θc)
    {D : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    (ht : Anorm^J*(2*p.κ)*(2*t) ≤ 1/(4*p.κ))
    (v : Fin a.n) (iFine : ℕ) (hideep : a.level < iFine)
    (hdepth : (2 : ℝ)^p.T a.level*d.N k ^ (a.gain*d.L+|p.nw a.level|+4*α) ≤ (2 : ℝ)^p.T iFine)
    (hrFineL : p.r iFine ≤ d.L)
    (hgap : 2*p.κ^2*(packetCoreNear p.κ*delta (d.N k) (p.r iFine)) ≤ delta (d.N k) (p.r a.level))
    (hB : ∀ w, 0 < d.B k w) (hω : 0 < d.ω k (p.world (a.original v)))
    (Uquery : ℝ) (hUquery : 0 ≤ Uquery) (offset : ℤ → ℝ)
    (base ρgain : ℝ) (hbase : 0 ≤ base) (hbaseSmall : base ≤ ρgain)
    (hwindowBudget : 2*classWindowConstant p.κ 1 (packetCoreNear p.κ) (16*p.κ^5+Uquery) ≤
      d.N k ^ base) :
    MarkGeometry p (fun b => (hp.chart b).1) (zero_lt_one.trans_le hp.one_le_slack)
      (p.world (a.original v)) iFine loss τ ρgain θf := by
  classical
  let w := p.world (a.original v)
  let hκ := zero_lt_one.trans_le hp.one_le_slack
  let G := OriginalPotentialCores.residual (p.test (a.original v)) (a.potential v)
  let E₀ := 16*p.κ^5+Uquery
  let Qm := Finset.univ.filter (fun b => p.lev b=iFine ∧ p.world b=w)
  let parts := fun (i : Mark r t) (b : Fin p.C) =>
    p.counted b ∩ markSet p a (fun b => (hp.chart b).1) hκ (d.N k) (d.B k) v i b
  let events := fun i b => Good w ∩ parts i b
  let old := (ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w).restrict (Good w)
  let grads := fun (i : Mark r t) (b : Fin p.C) =>
    gradient p a (d.N k) (d.B k) b v (hp.chart b).2.2.2.2.1 hr ht0 i.1
  have hQ b (hb : b ∈ Qm) : p.lev b=iFine ∧ p.world b=w := (Finset.mem_filter.mp hb).2
  have hparts i b : MeasurableSet (parts i b) :=
    (hp.counted_measurable b).inter (measurableSet_markSet _ _ _ _ _ _ _ _ _)
  have hevents i b : MeasurableSet (events i b) := (hGood w).inter (hparts i b)
  have hGoodPoint z (hn : z ∉ exception cuts w) : z ∈ Good w ∧ z.2 ∉ p.blockEnds ∧
      z ∉ cuts.safeBad w ∧ z ∉ cuts.coarseBad w ∧ z ∉ cuts.fineBad w ∧ z ∉ cuts.criticalBad w := by
    simpa only [exception,mem_union,mem_compl_iff,mem_prod,mem_univ,true_and,not_or,not_not] using hn
  have hmenu b (hb : b ∈ Qm) z (hzb : z ∈ p.counted b) (hzv : z ∈ a.counted v) :
      v ∈ a.originalMenus (d.N k) d.L α b := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,⟨by unfold AtlasData.deep; rw [(hQ b hb).1]; exact ⟨hideep,hdepth⟩,
      (hQ b hb).2.symm,⟨z,hzv,hzb⟩⟩⟩
  have hparent b (hb : b ∈ Qm) z (hzb : z ∈ p.counted b) (hzv : z ∈ a.counted v)
      (hn : z.2 ∉ p.blockEnds) : p.counted b ⊆ p.counted (a.original v) := by
    have hv := ha.2.2.2.2.2.2.2.2.1 v
    exact (OriginalPreclassFacts.whole_parent_of_point hp (a.original v) b
      (by rw [hv.1,(hQ b hb).1]; exact hideep.le) (hQ b hb).2 z hzb (hv.2.2.2.1 hzv) hn).2
  have hgapShort : packetCoreNear p.κ*delta (d.N k) (p.r iFine) ≤ delta (d.N k) (p.r a.level) := by
    have hpow : 1 ≤ p.κ^2 := one_le_pow₀ hp.one_le_slack
    have hη : 0 ≤ packetCoreNear p.κ*delta (d.N k) (p.r iFine) := by
      unfold packetCoreNear
      exact mul_nonneg (by positivity) (Submission.Lib.K4XInterface.gδ_pos _ _).le
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) hη]
  have hcorepoint b (hb : b ∈ Qm) i z (hpart : z ∈ parts i b) (hzv : z ∈ a.counted v) :
      quarterNativePoint p b (hp.chart b).1 hκ (refinedCoreCenter r t i.1) (r*t) z ∈
        closedBall (0 : Base) 1 := by
    let pair : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) :=
      ⟨b,⟨v,hmenu b hb z hpart.1 hzv⟩⟩
    exact refinedMark_core_mem (fun b => (hp.chart b).1) hκ (d.B k) hr ht0 pair i.1 z hpart.2.1
  have hwhole b (hb : b ∈ Qm) (i : Mark r t) z (hpart : z ∈ parts i b)
      (hzv : z ∈ a.counted v) (hn : z ∉ exception cuts w) :
      DiscPosOn (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
        (refinedCoreCenter r t i.1) (2*(r*t)) ∧
      preclassCoreTest p (d.N k) (d.B k) b r t i.1=packetCoreGraph p b (d.N k) (d.B k (p.world b)) ∧
      ∀ x ∈ closedBall (0 : Base) 1,
        d.B k (p.world b)/(4*p.κ) ≤ |hidden p a (d.N k) (d.B k) b v i.1 x| ∧
          decide (0 ≤ hidden p a (d.N k) (d.B k) b v i.1 x)=i.2 := by
    let pair : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) :=
      ⟨b,⟨v,hmenu b hb z hpart.1 hzv⟩⟩
    have hzGood := hGoodPoint z hn
    have hωb : 0 < d.ω k (p.world b) := by rw [(hQ b hb).2]; exact hω
    have hv := ha.2.2.2.2.2.2.2.2.1 v
    exact OriginalPreparedGeometry.whole_core_of_contact hd hp a hr ht0 ht1 hGood hloss hpure cuts
      hAnorm hAθ hjet hD ht pair (hQ b hb).2.symm (hparent b hb z hpart.1 hzv hzGood.2.1)
      (hB _) hωb (by rw [(hQ b hb).1]; exact hrFineL)
      (by change 2*p.κ^2*(packetCoreNear p.κ*delta (d.N k) (p.r (p.lev b))) ≤
            delta (d.N k) (p.r (p.lev (a.original v)))
          rw [(hQ b hb).1,hv.1]; exact hgap)
      i z ⟨by rw [(hQ b hb).2]; exact hzGood.1,hpart.1⟩ hpart.2
      (by rw [(hQ b hb).2]; exact hzGood.2.2.1)
      (by rw [(hQ b hb).2]; exact hzGood.2.2.2.1)
  have hsignalDegree : G.totalDegree ≤ max 2 q := by
    obtain ⟨_,_,_,_,_,_,hP,_,_⟩ := ha.2.2.2.2.2.2.2.2.1 v
    exact (OriginalPotentialCores.residual_degree _ _).trans
      (max_le_max (hp.chart (a.original v)).2.2.2.2.1 hP)
  refine {
    I := Mark r t
    Q := Qm
    hQ := hQ
    hQall := fun b hlev hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlev,hw⟩
    parts := parts
    events := events
    hparts := fun i b _ => hparts i b
    hpartsSub := fun _ _ _ => inter_subset_left
    hevents := fun i b _ => hevents i b
    hsub := fun _ _ _ z hz => hz.2.1
    extraG := exception cuts w
    hmarks := ?_
    old := old
    hold := Measure.restrict_le_self
    hpure := ?_
    hold_eq := ?_
    classPt := fun code z => z ∈ a.counted v ∧
      |eval (point z.1 z.2) G-offset code| ≤ Uquery*delta (d.N k) (p.r iFine)
    center := fun i code => MovingPotentialWindow.windowCenter (d.B k w) (p.test (a.original v))
      (fun u => eval (fun j => u j) (a.potential v)) (offset code) i.2
    hcenter := ?_
    offset := offset
    core := fun i => {
      graph := fun b => preclassCoreTest p (d.N k) (d.B k) b r t i.1
      center := fun _ => refinedCoreCenter r t i.1
      radius := fun _ => r*t
      sign := fun b => preclassCoreSign p (d.N k) (d.B k) b r t i.1
      coordinate := fun b => (grads i b).coordinate }
    amplitude := fun i b => (grads i b).amplitude
    signal := G
    Dsignal := max 2 q
    hDsignal := le_max_left _ _
    hsignal := hsignalDegree
    Cwindow := classWindowConstant p.κ 1 (packetCoreNear p.κ) E₀
    base := base
    hCwindow := classWindowConstant_nonneg hκ 1 (by unfold packetCoreNear; positivity) (by dsimp [E₀]; positivity)
    hbase := hbase
    hbaseSmall := hbaseSmall
    hwindowBudget := hwindowBudget
    E₀ := E₀
    mhidden := 1/(2*p.κ)
    Uhidden := 2*p.κ
    A := 2*Acrit^J
    hE := by dsimp [E₀]; positivity
    hm := by positivity
    hU := by positivity
    hA := by positivity
    hfloor := ?_
    hwindow := ?_
    hcore := ?_
    hslab := ?_ }
  · intro b hb z hz _
    obtain ⟨i,hi⟩ := exists_mark_mem hp a v hr ht0 b z hz
    exact ⟨i,hz,hi⟩
  · intro u hu
    filter_upwards [ae_restrict_mem (hGood w)] with z hz
    exact hpure w z hz u hu
  · intro Source hSm hdisj
    have hsub : Source ⊆ Good w := by
      intro z hz
      by_contra hn
      have hh : z ∈ Source ∩ exception cuts w := ⟨hz,Or.inl hn⟩
      rw [hdisj] at hh
      exact hh
    change ENNReal.ofReal (d.ω k w)*d.incidenceMeasure k w Source ≤
      ((ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w).restrict (Good w)) Source
    rw [Measure.restrict_apply hSm,inter_eq_left.mpr hsub,Measure.smul_apply,smul_eq_mul]
  · intro i code
    apply MovingPotentialWindow.measurable_windowCenter
    exact ((a.potential v).continuous_eval.comp (by fun_prop)).measurable
  · intro code i b hb hcontact
    obtain ⟨z,hz,hn,hclass⟩ := hcontact
    let pair : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) :=
      ⟨b,⟨v,hmenu b hb z hz.1 hclass.1⟩⟩
    have hgood := hGoodPoint z hn
    have hrl : p.r (p.lev b) ≤ d.L := by rw [(hQ b hb).1]; exact hrFineL
    have hf := cuts.fine_floor pair i z
      (by dsimp only [fineEvents]; rw [if_pos hrl,(hQ b hb).2]; exact ⟨hgood.1,hz⟩)
      (by rw [(hQ b hb).2]; exact hgood.2.2.2.2.1)
    have heq : old (events i b)=ENNReal.ofReal (d.ω k w)*d.incidenceMeasure k w (events i b) := by
      rw [Measure.restrict_apply (hevents i b),inter_eq_left.mpr inter_subset_left,
        Measure.smul_apply,smul_eq_mul]
    rw [heq]
    simpa only [fineEvents,pair,if_pos hrl,(hQ b hb).2,events,parts] using hf
  · intro code i b hb hcontact z' hz'
    obtain ⟨z,hz,hn,hclass⟩ := hcontact
    let pair : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) :=
      ⟨b,⟨v,hmenu b hb z hz.1 hclass.1⟩⟩
    have hg := hwhole b hb i z hz hclass.1 hn
    have hgood := hGoodPoint z hn
    have hpar := hparent b hb z hz.1 hclass.1 hgood.2.1
    have hv := ha.2.2.2.2.2.2.2.2.1 v
    have hsign : packetCoreSign p b (d.N k) (d.B k (p.world b)) z=
        preclassCoreSign p (d.N k) (d.B k) b r t i.1 :=
      packetCoreSign_eq_originalGraphSign p _ _ b i.1.1.2 z hz.2.1.1.2
    have hsign' : packetCoreSign p b (d.N k) (d.B k (p.world b)) z'=
        preclassCoreSign p (d.N k) (d.B k) b r t i.1 :=
      packetCoreSign_eq_originalGraphSign p _ _ b i.1.1.2 z' hz'.2.2.1.1.2
    have hgap' : packetCoreNear p.κ*delta (d.N k) (p.r (p.lev b)) ≤
        delta (d.N k) (p.r (p.lev (a.original v))) := by
      rw [(hQ b hb).1,hv.1]
      exact hgapShort
    have hfit' : |eval (point z.1 z.2) G-offset code| ≤ Uquery*delta (d.N k) (p.r (p.lev b)) := by
      rw [(hQ b hb).1]
      exact hclass.2
    have hband := OriginalCoreSupport.packet_core_residual_band hp (a.original v) b
      (hQ b hb).2.symm hpar (hB _) (a.potential v) (refinedCoreCenter r t i.1)
      (mul_pos hr ht0) z hz.1 hsign hgap' hfit' (grads i b).coordinate
      (hcorepoint b hb i z hz hclass.1) (abs_nonneg _)
    rw [← hg.2.1] at hband
    have hzcore := refinedMark_core_mem (fun b => (hp.chart b).1) hκ (d.B k) hr ht0
      pair i.1 z' hz'.2.2.1
    have hnear := original_reference_near_packet_core hp b (hB _) (refinedCoreCenter r t i.1)
      (mul_pos hr ht0) z' hz'.2.1 hsign'
    rw [← hg.2.1] at hnear
    have hw' := OriginalPotentialCores.original_core_window p b (hp.chart b).1 hκ
      (preclassCoreTest p (d.N k) (d.B k) b r t i.1) (p.test (a.original v))
      (safeCoreTest_degree _ (originalGraphTest_degree p _ _ b (hp.chart b).2.2.2.2.1) _ _)
      (hp.chart (a.original v)).2.2.2.2.1 (a.potential v) (refinedCoreCenter r t i.1)
      (mul_pos hr ht0) (originalGraphSign_sq p _ _ b i.1.1.2)
      (safeCoreTest_discPosOn _ _ _) (grads i b) i.2 (hB _)
      (div_pos (hB _) (mul_pos (by norm_num : (0 : ℝ)<4) hκ))
      (fun x hx => (hg.2.2 x hx).1) (fun x hx => (hg.2.2 x hx).2)
      hband.1 hband.2.1 z' hzcore hnear
    have hs := class_window_amplitude_bound (amplitude := (grads i b).amplitude) hκ (1 : ℝ) (hB (p.world b))
      (Submission.Lib.K4XInterface.gδ_pos (d.N k) (p.r (p.lev b)))
      (by unfold packetCoreNear; positivity : 0 ≤ packetCoreNear p.κ)
      (by dsimp [E₀]; positivity : 0 ≤ E₀)
    simp only [Real.rpow_one] at hs
    have hh := hw'.trans hs
    rw [(hQ b hb).1,(hQ b hb).2] at hh
    exact hh
  · intro code i b hb _
    exact ⟨safeCoreTest_degree _ (originalGraphTest_degree p _ _ b (hp.chart b).2.2.2.2.1) _ _,
      ⟨mul_pos hr ht0,hrt⟩,originalGraphSign_sq p _ _ b i.1.1.2,safeCoreTest_discPosOn _ _ _⟩
  · intro code i b hb z hz hn hclass
    let pair : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) :=
      ⟨b,⟨v,hmenu b hb z hz.1 hclass.1⟩⟩
    have hg := hwhole b hb i z hz hclass.1 hn
    have hgood := hGoodPoint z hn
    have hpar := hparent b hb z hz.1 hclass.1 hgood.2.1
    have hv := ha.2.2.2.2.2.2.2.2.1 v
    have hrl : p.r (p.lev b) ≤ d.L := by rw [(hQ b hb).1]; exact hrFineL
    have hx := hcorepoint b hb i z hz hclass.1
    have hpartial : (grads i b).amplitude/(2*Acrit^J) ≤
        |signalPartial (coreSheetSignal (preclassCoreTest p (d.N k) (d.B k) b r t i.1)
          (unitNativeTest p b 1 G) (refinedCoreCenter r t i.1) (r*t)
          (preclassCoreSign p (d.N k) (d.B k) b r t i.1)) (grads i b).coordinate
          (quarterNativePoint p b (hp.chart b).1 hκ (refinedCoreCenter r t i.1) (r*t) z)| := by
      by_cases hpos : 0 < (grads i b).amplitude
      · exact (cuts.critical pair i.1 hrl z
          ⟨by rw [(hQ b hb).2]; exact hgood.1,hz.1⟩
          (by rw [(hQ b hb).2]; exact hgood.2.2.2.2.2) hx hpos).le
      · have hzero : (grads i b).amplitude=0 :=
          le_antisymm (le_of_not_gt hpos) (grads i b).amplitude_nonneg
        rw [hzero,zero_div]
        exact abs_nonneg _
    have hsign : packetCoreSign p b (d.N k) (d.B k (p.world b)) z=
        preclassCoreSign p (d.N k) (d.B k) b r t i.1 :=
      packetCoreSign_eq_originalGraphSign p _ _ b i.1.1.2 z hz.2.1.1.2
    have hgap' : packetCoreNear p.κ*delta (d.N k) (p.r (p.lev b)) ≤
        delta (d.N k) (p.r (p.lev (a.original v))) := by
      rw [(hQ b hb).1,hv.1]
      exact hgapShort
    have hfit' : |eval (point z.1 z.2) G-offset code| ≤ Uquery*delta (d.N k) (p.r (p.lev b)) := by
      rw [(hQ b hb).1]
      exact hclass.2
    have hband := OriginalCoreSupport.packet_core_residual_band hp (a.original v) b
      (hQ b hb).2.symm hpar (hB _) (a.potential v) (refinedCoreCenter r t i.1)
      (γ := (grads i b).amplitude/(2*Acrit^J))
      (mul_pos hr ht0) z hz.1 hsign hgap' hfit' (grads i b).coordinate hx
      (by rw [← hg.2.1]; exact hpartial)
    rw [← hg.2.1] at hband
    exact hband

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkGeometry
