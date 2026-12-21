import Submission.Obl.k4_profile_adapted_degree_reduction.NoCandidateCellCap

/-!
# The geometric input of the original return, by finite marks (x1100, prototype for x1099)

`MarkGeometry` is what the core geometry (x1099: pre-census cuts, safe cores, windows, regular
slabs, full-prior floors) delivers for one atlas chart `a` at the fine level `iFine`, BEFORE the
census. Its fields are stated pointwise and per fixed mark, so the restored source enters only
afterwards:

* a finite mark type `I`; for each mark, parts `parts i b ⊆ F_b` of the fine original packets
  (`b` at `iFine` in the chart's world), floored `events i b ⊆ F_b`, one safe core and one
  amplitude per `(i, b)`;
* a pointwise class predicate `classPt code`, a moving window `center i code` (per mark: the
  mark fixes the old parent's hidden sign, hence one root branch) and a slab offset `offset code`
  for every intercept class `code`;
* one world exception `extraG` (to be fed to A's `extraBad` before the census) and the
  pure-density law `old`.

`cell_cap_of_mark_geometry` then gives, for every restored source portion `S1` of one class
inside one mark region that avoids `extraG`, the cell cap without a candidate.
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

/-- **The finite-mark core geometry of one chart at one fine level.** -/
structure MarkGeometry {d : ProblemData} {k : ℕ} (p : OriginalPath (d.W k))
    (hp1 : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (w : Fin (d.W k)) (iFine : ℕ) (loss τ ρgain θ : ℝ) where
  /-- the finite mark type, fixed before any intercept class -/
  I : Type
  [fintypeI : Fintype I]
  /-- the fine original packets of the world at `iFine` -/
  Q : Finset (Fin p.C)
  hQ : ∀ b ∈ Q, p.lev b = iFine ∧ p.world b = w
  hQall : ∀ b : Fin p.C, p.lev b = iFine → p.world b = w → b ∈ Q
  parts : I → Fin p.C → Set Incidence
  events : I → Fin p.C → Set Incidence
  hparts : ∀ i, ∀ b ∈ Q, MeasurableSet (parts i b)
  hpartsSub : ∀ i, ∀ b ∈ Q, parts i b ⊆ p.counted b
  hevents : ∀ i, ∀ b ∈ Q, MeasurableSet (events i b)
  hsub : ∀ i, ∀ b ∈ Q, events i b ⊆ p.counted b
  /-- the world exception made before the census -/
  extraG : Set Incidence
  /-- every unexcepted fine incidence of the world carries some mark -/
  hmarks : ∀ b ∈ Q, ∀ z ∈ p.counted b, z ∉ extraG → ∃ i, z ∈ parts i b
  /-- the pure-density law -/
  old : Measure Incidence
  hold : old ≤ ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w
  hpure : ∀ t ∈ coarseDepthGrid d.L loss, ∀ᵐ z ∂old,
    d.g k w t (observation (d.B k w) (delta (d.N k) t) z) ≤ ENNReal.ofReal (d.N k ^ (-d.f t+τ))
  /-- the source avoids `extraG`, hence lives in `old` -/
  hold_eq : ∀ S : Set Incidence, MeasurableSet S → S ∩ extraG = ∅ →
    ENNReal.ofReal (d.ω k w) * d.incidenceMeasure k w S ≤ old S
  /-- intercept classes, windows and slab offsets -/
  classPt : ℤ → Incidence → Prop
  center : I → ℤ → Base → ℝ
  hcenter : ∀ i code, Measurable (center i code)
  offset : ℤ → ℝ
  /-- one safe core and amplitude per mark and packet -/
  core : I → OriginalCoreCatalog p
  amplitude : I → Fin p.C → ℝ
  signal : Poly
  Dsignal : ℕ
  hDsignal : 2 ≤ Dsignal
  hsignal : signal.totalDegree ≤ Dsignal
  Cwindow : ℝ
  base : ℝ
  hCwindow : 0 ≤ Cwindow
  hbase : 0 ≤ base
  hbaseSmall : base ≤ ρgain
  hwindowBudget : 2*Cwindow ≤ d.N k ^ base
  E₀ : ℝ
  mhidden : ℝ
  Uhidden : ℝ
  A : ℝ
  hE : 0 ≤ E₀
  hm : 0 < mhidden
  hU : 0 ≤ Uhidden
  hA : 0 < A
  /-- full-prior floors of the marked events of every packet met by an unexcepted class point -/
  hfloor : ∀ code i, ∀ b ∈ Q, (∃ z ∈ parts i b, z ∉ extraG ∧ classPt code z) →
    ENNReal.ofReal θ*originalReference p (d.ω k) (d.ν k) b ≤ old (events i b)
  /-- one moving window for all marked events of such a packet -/
  hwindow : ∀ code i, ∀ b ∈ Q, (∃ z ∈ parts i b, z ∉ extraG ∧ classPt code z) →
    ∀ z ∈ events i b, |d.B k w*point z.1 z.2 3-center i code (basePoint z)| ≤
      Cwindow*delta (d.N k) (p.r iFine)*max 1 (amplitude i b/delta (d.N k) (p.r iFine))
  /-- safe cores -/
  hcore : ∀ code i, ∀ b ∈ Q, (∃ z ∈ parts i b, z ∉ extraG ∧ classPt code z) →
    ((core i).graph b).totalDegree ≤ 2 ∧ (0 < (core i).radius b ∧ (core i).radius b ≤ 1) ∧
      ((core i).sign b)^2 = 1 ∧
        DiscPosOn ((core i).graph b) ((core i).center b) (2*(core i).radius b)
  /-- regular slabs: every unexcepted class point of a marked part is in the regular band -/
  hslab : ∀ code i, ∀ b ∈ Q, ∀ z ∈ parts i b, z ∉ extraG → classPt code z →
    quarterNativePoint p b (hp1 b) hκ ((core i).center b) ((core i).radius b) z ∈
      regularCoreBand ((core i).graph b) (unitNativeTest p b 1 signal)
        ((core i).center b) ((core i).radius b) ((core i).sign b) ((core i).coordinate b)
        (offset code) (E₀*delta (d.N k) (p.r (p.lev b))) mhidden Uhidden (amplitude i b/A)

set_option maxHeartbeats 2000000 in
/-- **The cell cap of one marked class portion of a restored source, without a candidate.** -/
theorem cell_cap_of_mark_geometry {d : ProblemData} {Sd η : ℝ} (hd : d.Valid Sd η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    {H : Fin (d.W k) → Set Ev} {atl : AtlasData (d.W k) p.C} {gain : ℝ} {Mf Df q : ℕ}
    {α e : ℝ}
    (hat : atl.Valid (d.N k) d.L (d.W k) (d.ω k) (d.ν k) (d.E k) (d.B k) m s p.r p.T p.nw gain
      p.κ Mf Df q α e p.C p.lev p.world p.bin p.test p.assigned p.counted H)
    (hB : ∀ w, 0 < d.B k w) (a : Fin atl.C₂) (iFine : ℕ)
    {loss τ ρ θ : ℝ}
    (G : MarkGeometry p (fun b => (hp.chart b).1) (zero_lt_one.trans_le hp.one_le_slack)
      (p.world (atl.Χ a)) iFine loss τ (ρ*gain*d.L) θ)
    (i : G.I) (code : ℤ)
    (S1 : Set Ev) (hS1m : MeasurableSet S1) (hS1 : S1 ⊆ atl.F₂ a ∩ H (p.world (atl.Χ a)))
    (hS1parts : ∀ z ∈ S1, ∃ b ∈ G.Q, z ∈ G.parts i b)
    (hS1good : ∀ z ∈ S1, z ∉ G.extraG) (hS1class : ∀ z ∈ S1, G.classPt code z)
    (Lines : Set Ln) (hLm : MeasurableSet Lines) (hSL : S1 ⊆ Prod.fst ⁻¹' Lines)
    (test : Po) (htest : test.totalDegree ≤ 2) {Mc cc J D' : ℕ} {Cr width d₁ ag Uclass : ℝ}
    (hcoef : ∀ e, |test.coeff e| ≤ (d.N k)^Mc) (hCr : 0 < Cr) (hw : 0 < width)
    (hwhole : ∀ l ∈ Lines, ∀ t ∈ Icc ((p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T atl.i)
      (((p.bin (atl.Χ a) : ℝ)+1)/(2 : ℝ)^p.T atl.i),
      |eval (xp l t) test| ≤ Cr*width ∧
      |eval (xp l t) (pderiv (3 : Fin 4) test)| ≤ Cr*d.B k (p.world (atl.Χ a)) ∧
      |eval (xp l t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) test))| ≤
        Cr*(d.B k (p.world (atl.Χ a)))^2/width)
    (hregular : ∀ z ∈ S1, d.B k (p.world (atl.Χ a))/Cr ≤
      |eval (xp z.1 z.2) (pderiv (3 : Fin 4) test)|)
    (hfit : ∀ z ∈ S1,
      |eval (point z.1 z.2) test| ≤ Uclass*delta (d.N k) (p.r iFine+ag*d.L) ∧
      d.B k (p.world (atl.Χ a))/Uclass ≤ |eval (point z.1 z.2) (pderiv (3 : Fin 4) test)|)
    (hUclass : 0 < Uclass)
    (hiFine : atl.i ≤ iFine) (hj : iFine < m) (hrjL : p.r iFine ≤ d.L)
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
    {pad : ℝ} (hloss : 0 < loss) (hpad : 0 ≤ pad) (hround : 2 ≤ d.N k ^ pad)
    (Dg : ℕ) (hDg : 1 ≤ Dg)
    (hclock : (Dg : ℝ)*((2 : ℝ)^p.T iFine)⁻¹ = originalClockLength p (atl.Χ a))
    (cellCode : Fin 3 → ℤ) {Kc : ℝ} (hK : 0 ≤ Kc) (hθ : 0 < θ)
    (hω : 0 < d.ω k (p.world (atl.Χ a))) :
    G.old (S1 ∩ originalCoarseCellEvent p (atl.Χ a) Dg cellCode Kc) ≤
      classCubeScale (d.ω k (p.world (atl.Χ a))) (((2 : ℝ)^p.T iFine)⁻¹) (d.N k)
        (d.f (p.r iFine+ag*d.L)) (τ+d₁*loss+4*δ₀*d.L)*
      ENNReal.ofReal
        ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) Kc θ*
          OriginalAmplitude.amplitudeBandConstant G.Dsignal p.κ Uclass G.Uhidden G.E₀
            (G.A*d.N k ^ G.base) G.mhidden*
            d.N k ^ (τ+4*δ₀*d.L+d₁*(pad+loss)-(1-d₁)*(ρ*gain*d.L)/2))/
              (1-(2 : ℝ)^(-((1-d₁)/2)))) := by
  classical
  have hpath : Ψ (d.N k) d.L (d.W k) (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ
      p.r p.T p.nw p.κ p.C p.lev p.par p.world p.bin p.center p.velocity p.frame p.test
      p.assigned p.counted p.lists := hp
  have hAm : MeasurableSet (p.assigned (atl.Χ a)) :=
    (hpath.2.2.2.2.2.2.2 (atl.Χ a)).2.2.2.2.2.2.2.2.1
  set cell := S1 ∩ originalCoarseCellEvent p (atl.Χ a) Dg cellCode Kc with hcell_def
  have hcellm : MeasurableSet cell :=
    hS1m.inter (measurableSet_originalCoarseCellEvent p (atl.Χ a) Dg cellCode Kc hAm)
  -- a part of positive current mass contains an unexcepted class point of the source
  have hpoint : ∀ b ∈ G.Q, (G.old.restrict cell) (G.parts i b) ≠ 0 →
      ∃ z ∈ G.parts i b, z ∉ G.extraG ∧ G.classPt code z := by
    intro b hb hpos
    rw [Measure.restrict_apply (G.hparts i b hb)] at hpos
    obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hpos
    exact ⟨z, hz.1, hS1good z hz.2.1, hS1class z hz.2.1⟩
  have hmem : ∀ᵐ z ∂(G.old.restrict cell), z ∈ cell := ae_restrict_mem hcellm
  exact cell_cap_of_no_candidate hd hp hat hB a S1 hS1 hS1m Lines hLm hSL test htest hcoef hCr hw
    hwhole hregular iFine hiFine hj hrjL hgain hag hroom hwidthLo hwidthHi hττ hsmall hNo hd₁ hd₁1 hτ
    hlinear hq hqL hloss hpad hround Dg hDg hclock cellCode hK hθ hω G.old G.hold G.hpure
    G.signal G.Dsignal G.hDsignal G.hsignal hUclass
    (by filter_upwards [hmem] with z hz; exact hfit z hz.1)
    G.Q (G.parts i) (G.events i) (G.hparts i) (G.hpartsSub i)
    (by filter_upwards [hmem] with z hz; exact hS1parts z hz.1)
    (fun b hb => (G.hQ b hb).1) (fun b hb => (G.hQ b hb).2) (G.hevents i) (G.hsub i)
    (fun b hb hpos => G.hfloor code i b hb (hpoint b hb hpos))
    (G.amplitude i) G.Cwindow G.base G.hCwindow G.hbase G.hbaseSmall G.hwindowBudget
    (G.center i code) (G.hcenter i code)
    (fun b hb hpos => G.hwindow code i b hb (hpoint b hb hpos)) (G.core i)
    (fun b hb hpos => (G.hcore code i b hb (hpoint b hb hpos)).1)
    (fun b hb hpos => (G.hcore code i b hb (hpoint b hb hpos)).2.1)
    (fun b hb hpos => (G.hcore code i b hb (hpoint b hb hpos)).2.2.1)
    (fun b hb hpos => (G.hcore code i b hb (hpoint b hb hpos)).2.2.2)
    G.E₀ G.mhidden G.Uhidden G.A (G.offset code) G.hE G.hm G.hU G.hA
    (fun b hb _ => by
      rw [Measure.restrict_restrict (G.hparts i b hb)]
      filter_upwards [ae_restrict_mem ((G.hparts i b hb).inter hcellm)] with z hz
      exact G.hslab code i b hb z hz.1 (hS1good z hz.2.1) (hS1class z hz.2.1))

end

end Submission.Obl.k4_profile_adapted_degree_reduction.IncoherentAssembly
