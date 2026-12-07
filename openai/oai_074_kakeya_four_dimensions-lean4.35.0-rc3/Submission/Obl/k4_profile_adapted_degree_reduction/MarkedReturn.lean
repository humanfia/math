import Submission.Obl.k4_profile_adapted_degree_reduction.GeometryInterface
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCellLocalization

/-!
# The return of a restored heavy source to a literal candidate (x1100)

`cd_of_marked_restored_source` closes the original-packet return by contradiction. Let a
restored source `S0` of one intercept class (B's quadratic test, regular on `S0`, fitting its
lines over the whole old block) avoid the pre-census exception of a `MarkGeometry`. If the
literal candidate exit failed:

1. one mark carries at least `1/#I` of `S0` (pigeonhole over the finite mark type);
2. that portion fills one deep original coarse cell of the chart's parent at its own density
   (`exists_original_cell_source_mass`, no narrowing loss);
3. the no-candidate cell cap (`cell_cap_of_mark_geometry`) bounds that cell.

The scalar comparison `hgap` of 2. and 3. is the only remaining arithmetic input. It holds once
the restored mass floor beats the decay `N^{-(1-d₁)ρ gain L/2}` of the cap.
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

attribute [local instance] MarkGeometry.fintypeI

/-- The no-candidate cap of one deep cell (the right side of `cell_cap_of_mark_geometry`). -/
def markedCellCap {d : ProblemData} {k : ℕ} (p : OriginalPath (d.W k)) (w : Fin (d.W k))
    (iFine : ℕ) (ag τ d₁ loss δ₀ pad ρgain Kc θ : ℝ) (Dsignal : ℕ)
    (Uclass Uhidden E₀ A base mhidden : ℝ) : ENNReal :=
  classCubeScale (d.ω k w) (((2 : ℝ)^p.T iFine)⁻¹) (d.N k)
    (d.f (p.r iFine+ag*d.L)) (τ+d₁*loss+4*δ₀*d.L)*
  ENNReal.ofReal
    ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) Kc θ*
      OriginalAmplitude.amplitudeBandConstant Dsignal p.κ Uclass Uhidden E₀
        (A*d.N k ^ base) mhidden*
        d.N k ^ (τ+4*δ₀*d.L+d₁*(pad+loss)-(1-d₁)*ρgain/2))/
          (1-(2 : ℝ)^(-((1-d₁)/2))))

set_option maxHeartbeats 2000000 in
/-- **The original return by contradiction.** -/
theorem cd_of_marked_restored_source {d : ProblemData} {Sd η : ℝ} (hd : d.Valid Sd η)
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
    (code : ℤ) (S0 : Set Ev) (hS0m : MeasurableSet S0)
    (hS0 : S0 ⊆ atl.F₂ a ∩ H (p.world (atl.Χ a)))
    (hS0fine : ∀ z ∈ S0, ∃ b, p.lev b = iFine ∧ p.world b = p.world (atl.Χ a) ∧ z ∈ p.counted b)
    (hS0good : ∀ z ∈ S0, z ∉ G.extraG) (hS0class : ∀ z ∈ S0, G.classPt code z)
    (hS0pos : d.incidenceMeasure k (p.world (atl.Χ a)) S0 ≠ 0)
    -- the narrowed chart region in the parent's frame
    {c₂ u₂ : P2} {Q₂ : Matrix (Fin 2) (Fin 2) ℝ} (hQ₂ : Q₂.det ≠ 0) {R ε Kc : ℝ} (hR : 0 ≤ R)
    (hdetP : ((4 * p.κ) • p.frame (atl.Χ a)).det ≠ 0)
    (hS0chart : ∀ z ∈ S0, z.1 ∈ p.assigned (atl.Χ a) ∧
      z.2 ∈ Icc (originalClockStart p (atl.Χ a))
        (originalClockStart p (atl.Χ a) + originalClockLength p (atl.Χ a)) ∧
      ‖Matrix.toEuclideanLin Q₂⁻¹ (y z.1 z.2 - c₂ - z.2 • u₂)‖ ≤ R)
    (hvel : ∀ᵐ z ∂(d.incidenceMeasure k (p.world (atl.Χ a))), ‖planarVelocity z.1‖ ≤ Kc)
    -- B's restored test
    (Lines : Set Ln) (hLm : MeasurableSet Lines) (hSL : S0 ⊆ Prod.fst ⁻¹' Lines)
    (test : Po) (htest : test.totalDegree ≤ 2) {Mc cc J D' : ℕ} {Cr width d₁ ag Uclass : ℝ}
    (hcoef : ∀ e, |test.coeff e| ≤ (d.N k)^Mc) (hCr : 0 < Cr) (hw : 0 < width)
    (hwhole : ∀ l ∈ Lines, ∀ t ∈ Icc ((p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T atl.i)
      (((p.bin (atl.Χ a) : ℝ)+1)/(2 : ℝ)^p.T atl.i),
      |eval (xp l t) test| ≤ Cr*width ∧
      |eval (xp l t) (pderiv (3 : Fin 4) test)| ≤ Cr*d.B k (p.world (atl.Χ a)) ∧
      |eval (xp l t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) test))| ≤
        Cr*(d.B k (p.world (atl.Χ a)))^2/width)
    (hregular : ∀ z ∈ S0, d.B k (p.world (atl.Χ a))/Cr ≤
      |eval (xp z.1 z.2) (pderiv (3 : Fin 4) test)|)
    (hfit : ∀ z ∈ S0,
      |eval (point z.1 z.2) test| ≤ Uclass*delta (d.N k) (p.r iFine+ag*d.L) ∧
      d.B k (p.world (atl.Χ a))/Uclass ≤ |eval (point z.1 z.2) (pderiv (3 : Fin 4) test)|)
    (hUclass : 0 < Uclass)
    (hiFine : atl.i ≤ iFine) (hj : iFine < m) (hrjL : p.r iFine ≤ d.L)
    (hgain : gain ≤ ag) (hag : ag ≤ 1/8) (hroom : p.r iFine+2*ag*d.L ≤ d.L)
    (hwidthLo : δ (d.N k) (p.r iFine+ag*d.L) ≤ width)
    (hwidthHi : width ≤ 2*δ (d.N k) (p.r iFine+ag*d.L))
    {τcd : ℝ} (hττ : τ ≤ τcd)
    (hsmall : 2*Cr ≤ (d.N k)^(ρ*gain*d.L+τcd))
    (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ < 1) (hτ : 0 ≤ τ)
    (hlinear : ∀ t, 0 ≤ t → t ≤ d.L → |d.f t-d.f 0-d₁*t| ≤ δ₀*d.L)
    (hq : 0 ≤ p.r iFine+ag*d.L) (hqL : p.r iFine+ag*d.L ≤ d.L)
    {pad : ℝ} (hloss : 0 < loss) (hpad : 0 ≤ pad) (hround : 2 ≤ d.N k ^ pad)
    (Dg : ℕ) (hDg : 1 ≤ Dg)
    (hclock : (Dg : ℝ)*((2 : ℝ)^p.T iFine)⁻¹ = originalClockLength p (atl.Χ a))
    (hεD : 1 / (Dg : ℝ) ≤ ε)
    (hεM : ∀ k' : Fin 2, (|(chartFrameM Q₂ ((4 * p.κ) • p.frame (atl.Χ a))) k' 0| +
      |(chartFrameM Q₂ ((4 * p.κ) • p.frame (atl.Χ a))) k' 1| +
      |chartFrameW (originalClockLength p (atl.Χ a)) Q₂ (p.velocity (atl.Χ a)) u₂ k'|) / Dg ≤ ε)
    (hK : 0 ≤ Kc) (hθ : 0 < θ) (hω : 0 < d.ω k (p.world (atl.Χ a)))
    -- the scalar comparison
    (hgap : (Fintype.card G.I : ENNReal) * ENNReal.ofReal ((1+2*ε)*(2*R+2*ε)^2) *
        markedCellCap p (p.world (atl.Χ a)) iFine ag τ d₁ loss δ₀ pad (ρ*gain*d.L) Kc θ
          G.Dsignal Uclass G.Uhidden G.E₀ G.A G.base G.mhidden <
      d.incidenceMeasure k (p.world (atl.Χ a)) S0 *
        ENNReal.ofReal (d.ω k (p.world (atl.Χ a)) *
          (|((4 * p.κ) • p.frame (atl.Χ a)).det| / (|Q₂.det| * (Dg : ℝ)^3)))) :
    cd cc J D' (d.N k) d.L (d.W k) (d.ν k) (d.B k) Mc d₁ ρ gain τcd p.r p.T p.C p.lev
      p.world p.bin p.assigned H := by
  classical
  by_contra hNo
  let w := p.world (atl.Χ a)
  let μ := d.incidenceMeasure k w
  -- the mark regions
  let M : G.I → Set Ev := fun i => ⋃ b ∈ G.Q, G.parts i b
  have hMm : ∀ i, MeasurableSet (M i) := fun i =>
    Finset.measurableSet_biUnion _ (fun b hb => G.hparts i b hb)
  have hcov : S0 ⊆ ⋃ i, S0 ∩ M i := by
    intro z hz
    obtain ⟨b, hlev, hwor, hzb⟩ := hS0fine z hz
    have hbQ := G.hQall b hlev hwor
    obtain ⟨i, hi⟩ := G.hmarks b hbQ z hzb (hS0good z hz)
    exact mem_iUnion.mpr ⟨i, hz, mem_biUnion hbQ hi⟩
  -- 1. one mark carries its share
  have hIne : (Finset.univ : Finset G.I).Nonempty := by
    obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero hS0pos
    obtain ⟨i, _⟩ := mem_iUnion.mp (hcov hz)
    exact ⟨i, Finset.mem_univ _⟩
  obtain ⟨i, -, hmax⟩ := (Finset.univ : Finset G.I).exists_max_image (fun i => μ (S0 ∩ M i)) hIne
  set S1 := S0 ∩ M i with hS1_def
  have hS1m : MeasurableSet S1 := hS0m.inter (hMm i)
  have hshare : μ S0 ≤ (Fintype.card G.I : ENNReal) * μ S1 := by
    calc μ S0 ≤ μ (⋃ i, S0 ∩ M i) := measure_mono hcov
      _ ≤ ∑ i, μ (S0 ∩ M i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : G.I, μ S1 := Finset.sum_le_sum (fun i' _ => hmax i' (Finset.mem_univ _))
      _ = (Fintype.card G.I : ENNReal) * μ S1 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hS1pos : μ S1 ≠ 0 := by
    intro hz
    apply hS0pos
    have h := hshare
    rw [hz, mul_zero] at h
    exact le_antisymm h bot_le
  -- 2. the portion fills one deep cell of the parent's frame
  have hvel1 : ∀ᵐ z ∂μ, z ∈ S1 → ‖planarVelocity z.1‖ ≤ Kc := by
    filter_upwards [hvel] with z hz _
    exact hz
  obtain ⟨cellCode, hloc⟩ := exists_original_cell_source_mass p (atl.Χ a) μ S1 hdetP hQ₂ hR
    Dg (by omega) hεD hεM (fun z hz => hS0chart z hz.1) hvel1 hS1pos
  -- 3. the no-candidate cap of that cell
  have hcap := cell_cap_of_mark_geometry hd hp hat hB a iFine G i code S1 hS1m
    (fun z hz => hS0 hz.1) (fun z hz => by
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp hz.2
      exact ⟨b, hb, hzb⟩)
    (fun z hz => hS0good z hz.1) (fun z hz => hS0class z hz.1)
    Lines hLm (fun z hz => hSL hz.1) test htest hcoef hCr hw hwhole
    (fun z hz => hregular z hz.1) (fun z hz => hfit z hz.1) hUclass hiFine hj hrjL hgain hag
    hroom hwidthLo hwidthHi hττ hsmall hNo hd₁ hd₁1 hτ hlinear hq hqL hloss hpad hround Dg hDg
    hclock cellCode hK hθ hω
  -- the weighted law of the portion is dominated by the pure law
  have hcellm : MeasurableSet (S1 ∩ originalCoarseCellEvent p (atl.Χ a) Dg cellCode Kc) := by
    have hAm : MeasurableSet (p.assigned (atl.Χ a)) := by
      have hpath : Ψ (d.N k) d.L (d.W k) (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ
          p.r p.T p.nw p.κ p.C p.lev p.par p.world p.bin p.center p.velocity p.frame p.test
          p.assigned p.counted p.lists := hp
      exact (hpath.2.2.2.2.2.2.2 (atl.Χ a)).2.2.2.2.2.2.2.2.1
    exact hS1m.inter (measurableSet_originalCoarseCellEvent p (atl.Χ a) Dg cellCode Kc hAm)
  have hpure_le : ENNReal.ofReal (d.ω k w) *
      μ (S1 ∩ originalCoarseCellEvent p (atl.Χ a) Dg cellCode Kc) ≤
      G.old (S1 ∩ originalCoarseCellEvent p (atl.Χ a) Dg cellCode Kc) := by
    apply G.hold_eq _ hcellm
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    exact hS0good z hz.1.1.1 hz.2
  -- chain the three estimates
  have hdetQ : 0 < |Q₂.det| := abs_pos.mpr hQ₂
  have hDpos : (0 : ℝ) < (Dg : ℝ)^3 := by positivity
  set V := ENNReal.ofReal (|((4 * p.κ) • p.frame (atl.Χ a)).det| / (|Q₂.det| * (Dg : ℝ)^3))
    with hV_def
  have hωV : ENNReal.ofReal (d.ω k w * (|((4 * p.κ) • p.frame (atl.Χ a)).det| /
      (|Q₂.det| * (Dg : ℝ)^3))) = ENNReal.ofReal (d.ω k w) * V := by
    rw [hV_def, ENNReal.ofReal_mul hω.le]
  have hchain : μ S0 * (ENNReal.ofReal (d.ω k w) * V) ≤
      (Fintype.card G.I : ENNReal) * ENNReal.ofReal ((1+2*ε)*(2*R+2*ε)^2) *
        markedCellCap p w iFine ag τ d₁ loss δ₀ pad (ρ*gain*d.L) Kc θ
          G.Dsignal Uclass G.Uhidden G.E₀ G.A G.base G.mhidden := by
    calc μ S0 * (ENNReal.ofReal (d.ω k w) * V)
        ≤ (Fintype.card G.I : ENNReal) * μ S1 * (ENNReal.ofReal (d.ω k w) * V) :=
          mul_le_mul' hshare le_rfl
      _ = (Fintype.card G.I : ENNReal) * ENNReal.ofReal (d.ω k w) * (μ S1 * V) := by ring
      _ ≤ (Fintype.card G.I : ENNReal) * ENNReal.ofReal (d.ω k w) *
            (ENNReal.ofReal ((1+2*ε)*(2*R+2*ε)^2) *
              μ (S1 ∩ originalCoarseCellEvent p (atl.Χ a) Dg cellCode Kc)) :=
          mul_le_mul' le_rfl hloc
      _ = (Fintype.card G.I : ENNReal) * ENNReal.ofReal ((1+2*ε)*(2*R+2*ε)^2) *
            (ENNReal.ofReal (d.ω k w) *
              μ (S1 ∩ originalCoarseCellEvent p (atl.Χ a) Dg cellCode Kc)) := by ring
      _ ≤ (Fintype.card G.I : ENNReal) * ENNReal.ofReal ((1+2*ε)*(2*R+2*ε)^2) *
            G.old (S1 ∩ originalCoarseCellEvent p (atl.Χ a) Dg cellCode Kc) :=
          mul_le_mul' le_rfl hpure_le
      _ ≤ _ := mul_le_mul' le_rfl hcap
  rw [← hωV] at hchain
  exact (not_lt.mpr hchain) hgap

/-- **The scalar comparison from real bounds.** The restored source mass floor
`thr · dens · q_i |det Q₂| / Cr`, the parent frame determinant floor `X q_i²` and the clock ratio
`D q_j = q_i` reduce `hgap` to one real inequality without measures. -/
theorem hgap_of_real {d : ProblemData} {k : ℕ} (p : OriginalPath (d.W k)) (w : Fin (d.W k))
    (iFine : ℕ) (ag τ d₁ loss δ₀ pad ρgain Kc θ : ℝ) (Dsignal : ℕ)
    (Uclass Uhidden E₀ A base mhidden : ℝ) (nI : ℕ) (Z : ℝ) (hZ : 0 ≤ Z)
    (μS0 : ENNReal) {thr dens dQ Cr X qi detP : ℝ} (Dg : ℕ)
    (hN : 0 < d.N k) (hω : 0 < d.ω k w) (hthr : 0 < thr) (hdens : 0 < dens) (hdQ : 0 < dQ) (hCr : 0 < Cr)
    (hX : 0 < X) (hqi : 0 < qi)
    (hclock : (Dg : ℝ)*((2 : ℝ)^p.T iFine)⁻¹ = qi)
    (hμ : ENNReal.ofReal (thr*dens*(qi*dQ)/Cr) ≤ μS0)
    (hdetP : X*qi^2 ≤ detP)
    (hkey : (nI : ℝ)*Z*(d.N k ^ (-d.f (p.r iFine+ag*d.L)+(τ+d₁*loss+4*δ₀*d.L))*
      ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) Kc θ*
        OriginalAmplitude.amplitudeBandConstant Dsignal p.κ Uclass Uhidden E₀
          (A*d.N k ^ base) mhidden*
          d.N k ^ (τ+4*δ₀*d.L+d₁*(pad+loss)-(1-d₁)*ρgain/2))/
            (1-(2 : ℝ)^(-((1-d₁)/2))))) < thr*dens*X/Cr) :
    (nI : ENNReal) * ENNReal.ofReal Z *
        markedCellCap p w iFine ag τ d₁ loss δ₀ pad ρgain Kc θ Dsignal Uclass Uhidden E₀ A base
          mhidden <
      μS0 * ENNReal.ofReal (d.ω k w * (detP / (dQ * (Dg : ℝ)^3))) := by
  set qj : ℝ := ((2 : ℝ)^p.T iFine)⁻¹ with hqj_def
  have hqj : 0 < qj := by rw [hqj_def]; positivity
  have hDg : (0 : ℝ) < Dg := by
    by_contra h
    have h0 : (Dg : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hclock
    exact hqi.ne' hclock.symm
  set capR : ℝ := d.N k ^ (-d.f (p.r iFine+ag*d.L)+(τ+d₁*loss+4*δ₀*d.L))*
      ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) Kc θ*
        OriginalAmplitude.amplitudeBandConstant Dsignal p.κ Uclass Uhidden E₀
          (A*d.N k ^ base) mhidden*
          d.N k ^ (τ+4*δ₀*d.L+d₁*(pad+loss)-(1-d₁)*ρgain/2))/
            (1-(2 : ℝ)^(-((1-d₁)/2)))) with hcapR
  have hcap_eq : markedCellCap p w iFine ag τ d₁ loss δ₀ pad ρgain Kc θ Dsignal Uclass Uhidden E₀
      A base mhidden = ENNReal.ofReal (d.ω k w * qj^3 * capR) := by
    unfold markedCellCap classCubeScale
    rw [← hqj_def]
    have h1 : 0 ≤ d.ω k w := hω.le
    have h2 : 0 ≤ d.ω k w * qj^3 := (mul_pos hω (by positivity)).le
    have h3 : 0 ≤ d.ω k w * qj^3 * d.N k ^ (-d.f (p.r iFine+ag*d.L)+(τ+d₁*loss+4*δ₀*d.L)) :=
      mul_nonneg h2 (Real.rpow_nonneg hN.le _)
    rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul h3, hcapR]
    congr 1
    ring
  -- the target on the right, as a real lower bound
  have hrhs : ENNReal.ofReal (d.ω k w * qj^3 * (thr*dens*X/Cr)) ≤
      μS0 * ENNReal.ofReal (d.ω k w * (detP / (dQ * (Dg : ℝ)^3))) := by
    have hD3 : (Dg : ℝ)^3 = qi^3/qj^3 := by
      rw [← hclock]; field_simp
    have hreal : d.ω k w * qj^3 * (thr*dens*X/Cr) ≤
        (thr*dens*(qi*dQ)/Cr) * (d.ω k w * (detP / (dQ * (Dg : ℝ)^3))) := by
      rw [hD3]
      have hdetP' : X*qi^2 ≤ detP := hdetP
      have hpos : 0 ≤ d.ω k w * thr * dens / Cr := by positivity
      have key : (thr*dens*(qi*dQ)/Cr) * (d.ω k w * (detP / (dQ * (qi^3/qj^3)))) =
          (d.ω k w * thr * dens / Cr) * (qj^3 * detP / qi^2) := by
        field_simp
      rw [key]
      have key2 : d.ω k w * qj^3 * (thr*dens*X/Cr) = (d.ω k w * thr * dens / Cr) * (qj^3 * X) := by
        ring
      rw [key2]
      apply mul_le_mul_of_nonneg_left _ hpos
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hdetP' (by positivity : (0:ℝ) ≤ qj^3)]
    calc ENNReal.ofReal (d.ω k w * qj^3 * (thr*dens*X/Cr))
        ≤ ENNReal.ofReal ((thr*dens*(qi*dQ)/Cr) * (d.ω k w * (detP / (dQ * (Dg : ℝ)^3)))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (thr*dens*(qi*dQ)/Cr) *
            ENNReal.ofReal (d.ω k w * (detP / (dQ * (Dg : ℝ)^3))) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := mul_le_mul' hμ le_rfl
  calc (nI : ENNReal) * ENNReal.ofReal Z *
        markedCellCap p w iFine ag τ d₁ loss δ₀ pad ρgain Kc θ Dsignal Uclass Uhidden E₀ A base
          mhidden
      = (nI : ENNReal) * ENNReal.ofReal Z * ENNReal.ofReal (d.ω k w * qj^3 * capR) := by
        rw [hcap_eq]
    _ = ENNReal.ofReal ((nI : ℝ) * Z * (d.ω k w * qj^3 * capR)) := by
        have e : ENNReal.ofReal ((nI : ℝ) * Z * (d.ω k w * qj^3 * capR)) =
            (nI : ENNReal) * ENNReal.ofReal Z * ENNReal.ofReal (d.ω k w * qj^3 * capR) := by
          rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (nI:ℝ) * Z),
            ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (nI:ℝ)), ENNReal.ofReal_natCast]
        exact e.symm
    _ < ENNReal.ofReal (d.ω k w * qj^3 * (thr*dens*X/Cr)) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        have hmul := mul_lt_mul_of_pos_left hkey (by positivity : 0 < d.ω k w * qj^3)
        nlinarith [hmul]
    _ ≤ _ := hrhs

end

end Submission.Obl.k4_profile_adapted_degree_reduction.IncoherentAssembly
