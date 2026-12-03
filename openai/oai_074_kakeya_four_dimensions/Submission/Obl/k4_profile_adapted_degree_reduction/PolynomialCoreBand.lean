import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassCoreSlab

/-! The accepted polynomial slab theorem has arbitrary degree. Here it is
applied to an original quadratic root and a polynomial signal of any fixed degree.
The geometry and all original coordinate Jacobians are unchanged. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialCoreBand

open MeasureTheory Set Metric MvPolynomial Filter
open scoped ENNReal Topology
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic (HasRealExtension)
open Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets

noncomputable section
set_option autoImplicit false

/-- Polynomial evaluation on the exact safe quadratic sheet is smooth,
with no restriction on the signal's degree. -/
theorem core_signal_smooth (Q S : Poly) (hQ : Q.totalDegree ≤ 2) (c : Base)
    {r σ : ℝ} (hr : 0 < r) (hσ : σ^2=1) (hpos : DiscPosOn Q c (2*r)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coreSheetSignal Q S c r σ) (ball 0 4) := by
  have hψ : ContDiffOn ℝ (⊤ : ℕ∞) (realCoreSheet Q c r σ) (ball 0 4) :=
    (show HasRealExtension 2 (realCoreSheet Q c r σ) from
      realCoreSheet_extension Q hQ c hr hσ hpos).contDiffOn
  have hcoord (i : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Base => (Fin.snoc (fun j : Fin 3 => (c+(4*r) • x) j) (realCoreSheet Q c r σ x) : Fin 4 → ℝ) i)
        (ball 0 4) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hψ
    · simp only [Fin.snoc_castSucc]
      fun_prop
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (fun x : Base => eval (Fin.snoc (fun j => (c+(4*r) • x) j) (realCoreSheet Q c r σ x)) S)
      (ball 0 4)
  induction S using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using
      (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : Base => a) (ball 0 4))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X] using hp.mul (hcoord i)

/-- The implicit sheet cancellation is independent of the degree of the second polynomial. -/
theorem core_signal_jacobian (Q S : Poly) (hQ : Q.totalDegree ≤ 2) (c : Base)
    {r σ : ℝ} (hr : 0 < r) (hσ : σ^2=1) (hpos : DiscPosOn Q c (2*r))
    (i : Fin 3) (x : Base) (hx : x ∈ ball (0 : Base) 4) :
    let Qc := corePolynomial Q (fun j => c j) (4*r)
    let Sc := corePolynomial S (fun j => c j) (4*r)
    let ψ := realCoreSheet Q c r σ
    directionalRelativeJacobian Qc Sc (Fin.snoc (fun j => x j) (ψ x))
      (Fin.snoc (fun j => basis i j) 0) =
      eval (Fin.snoc (fun j => x j) (ψ x)) (pderiv (3 : Fin 4) Qc)*
        signalPartial (coreSheetSignal Q S c r σ) i x := by
  let Qc := corePolynomial Q (fun j => c j) (4*r)
  let Sc := corePolynomial S (fun j => c j) (4*r)
  let ψ := realCoreSheet Q c r σ
  have heq : sheetSignal Sc ψ = coreSheetSignal Q S c r σ := by
    funext y
    change eval (Fin.snoc (fun j => y j) (ψ y)) Sc = _
    rw [eval_corePolynomial]
    rfl
  have hψ : DifferentiableAt ℝ ψ x :=
    ((show HasRealExtension 2 ψ from realCoreSheet_extension Q hQ c hr hσ hpos).contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hS : DifferentiableAt ℝ (sheetSignal Sc ψ) x := by
    rw [heq]
    exact ((core_signal_smooth Q S hQ c hr hσ hpos).contDiffAt
      (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hz : ∀ᶠ y in 𝓝 x, sheetSignal Qc ψ y=0 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (realCoreSheet_spec Q hQ c hr hσ hpos y hy).1
  have h := sheetSignal_relative_jacobian Qc Sc ψ x (basis i) hψ hS hz
  rw [eval_relativeBaseJacobian_directional,heq] at h
  simpa only [signalPartial,jet,iteratedFDeriv_one_apply] using h

/-- The actual safe regular band is measurable for a polynomial signal of arbitrary degree. -/
theorem measurable_regular_band (Q S : Poly) (hQ : Q.totalDegree ≤ 2) (c : Base)
    {r σ : ℝ} (hr : 0 < r) (hσ : σ^2=1) (hpos : DiscPosOn Q c (2*r))
    (i : Fin 3) (offset ε m U γ : ℝ) :
    MeasurableSet (regularCoreBand Q S c r σ i offset ε m U γ) := by
  have hc := core_signal_smooth Q S hQ c hr hσ hpos
  have hcQ := core_signal_smooth Q (pderiv (3 : Fin 4) Q) hQ c hr hσ hpos
  have hi : ContinuousOn (signalPartial (coreSheetSignal Q S c r σ) i) (closedBall 0 1) :=
    (contDiffOn_jet isOpen_ball hc (M := 0) (by simp) (fun _ : Fin 1 => i)).continuousOn.mono
      (closedBall_subset_ball (by norm_num : (1 : ℝ)<4))
  have hf := hc.continuousOn.mono (closedBall_subset_ball (by norm_num : (1 : ℝ)<4))
  have hQw := hcQ.continuousOn.mono (closedBall_subset_ball (by norm_num : (1 : ℝ)<4))
  have hband := (hf.sub (continuousOn_const (c := offset))).abs.preimage_isClosed_of_isClosed
    isClosed_closedBall (isClosed_Iic : IsClosed (Iic ε))
  have hpart := hi.abs.preimage_isClosed_of_isClosed isClosed_closedBall
    (isClosed_Ici : IsClosed (Ici γ))
  have hlo := hQw.abs.preimage_isClosed_of_isClosed isClosed_closedBall
    (isClosed_Ici : IsClosed (Ici m))
  have hhi := hQw.abs.preimage_isClosed_of_isClosed isClosed_closedBall
    (isClosed_Iic : IsClosed (Iic U))
  convert (((hband.inter hpart).inter hlo).inter hhi).measurableSet using 1
  ext x
  simp only [regularCoreBand,mem_setOf_eq,mem_inter_iff,mem_Iic,mem_Ici]
  tauto

/-- One-dimensional slices of an actual safe sheet satisfy the accepted
coefficient-uniform polynomial band estimate at the signal's degree. -/
theorem core_band_slice_mass (D : ℕ) (hD : 2 ≤ D) (Q S : Poly)
    (hQ : Q.totalDegree ≤ 2) (hS : S.totalDegree ≤ D) (c : Base)
    {r σ : ℝ} (hr : 0 < r) (hσ : σ^2=1) (hpos : DiscPosOn Q c (2*r))
    (i : Fin 3) {X : Type} [MeasurableSpace X] (μ : Measure X) (a : X → Base)
    (T : Set (X × ℝ)) (A : Set X) (hT : MeasurableSet T) (hA : MeasurableSet A)
    (hsub : T ⊆ A ×ˢ univ) (offset ε m U γ : ℝ)
    (hε : 0 ≤ ε) (hm : 0 ≤ m) (hU : 0 ≤ U) (hγ : 0 ≤ γ)
    (hcore : ∀ z ∈ T, a z.1+z.2 • basis i ∈ closedBall (0 : Base) 1)
    (hband : ∀ z ∈ T, |coreSheetSignal Q S c r σ (a z.1+z.2 • basis i)-offset| ≤ ε)
    (hpartial : ∀ z ∈ T,
      γ ≤ |signalPartial (coreSheetSignal Q S c r σ) i (a z.1+z.2 • basis i)|)
    (hfloor : ∀ z ∈ T, let x := a z.1+z.2 • basis i
      m ≤ |coreSheetSignal Q (pderiv (3 : Fin 4) Q) c r σ x|)
    (hceil : ∀ z ∈ T, let x := a z.1+z.2 • basis i
      |coreSheetSignal Q (pderiv (3 : Fin 4) Q) c r σ x| ≤ U) :
    ENNReal.ofReal (m*γ)*(μ.prod volume) T ≤
      ENNReal.ofReal U*((spatialBandMultiplicity D : ENNReal)*ENNReal.ofReal (2*ε))*μ A := by
  let Qc := corePolynomial Q (fun j => c j) (4*r)
  let Sc := corePolynomial S (fun j => c j) (4*r)
  let ψ := realCoreSheet Q c r σ
  have hcont : ContinuousOn (fun x => |coreSheetSignal Q (pderiv (3 : Fin 4) S) c r σ x|)
      (closedBall (0 : Base) 1) :=
    (core_signal_smooth Q _ hQ c hr hσ hpos).continuousOn.abs.mono
      (closedBall_subset_ball (by norm_num : (1 : ℝ)<4))
  obtain ⟨x₀,hx₀,hmax⟩ := (isCompact_closedBall (0 : Base) 1).exists_isMaxOn
    ⟨0,by simp⟩ hcont
  let V := |coreSheetSignal Q (pderiv (3 : Fin 4) S) c r σ x₀|
  have hb := (uniform_spatial_band_mass D).choose_spec.2 μ
    (fun b => Fin.snoc (fun j => a b j) 0) (fun _ => Fin.snoc (fun j => basis i j) 0)
    Qc (Sc-C offset) ((corePolynomial_degree _ _ _).trans (hQ.trans hD))
    ((totalDegree_sub _ _).trans (max_le ((corePolynomial_degree _ _ _).trans hS) (by simp)))
    T A hT hA hsub 0 ε U V (m*γ) (by rfl) hε hU (abs_nonneg _)
    (mul_nonneg hm hγ) ?_
  · simpa only [mul_zero,ENNReal.ofReal_zero,mul_zero,add_zero,spatialBandMultiplicity] using hb
  intro z hz
  let x := a z.1+z.2 • basis i
  have hx := hcore z hz
  have hx4 : x ∈ ball (0 : Base) 4 := closedBall_subset_ball (by norm_num : (1 : ℝ)<4) hx
  have hplane : spatialPlanePoint (Fin.snoc (fun j => a z.1 j) 0)
      (Fin.snoc (fun j => basis i j) 0) z.2 (ψ x) = Fin.snoc (fun j => x j) (ψ x) := by
    ext j
    induction j using Fin.lastCases with
    | last => change 0+z.2*0+ψ x=ψ x; ring
    | cast j =>
      have hj : j.castSucc ≠ (3 : Fin 4) := by fin_cases j <;> decide
      simp only [spatialPlanePoint,Fin.snoc_castSucc,hj,ite_false,add_zero]
      rfl
  refine ⟨ψ x,?_⟩
  rw [hplane]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hz0 := (realCoreSheet_spec Q hQ c hr hσ hpos x hx4).1
    exact le_of_eq (by rw [hz0,abs_zero])
  · simpa only [map_sub,eval_C,Sc,eval_corePolynomial,coreSheetSignal,ψ,x,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using hband z hz
  · simpa only [Qc,pderiv_corePolynomial,eval_corePolynomial,coreSheetSignal,ψ,x,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using hceil z hz
  · rw [map_sub,pderiv_C,sub_zero,pderiv_corePolynomial,eval_corePolynomial]
    exact hmax hx
  · rw [directionalRelativeJacobian_sub_const,core_signal_jacobian Q S hQ c hr hσ hpos i x hx4,
      abs_mul]
    apply mul_le_mul _ (hpartial z hz) hγ (abs_nonneg _)
    simpa only [Qc,pderiv_corePolynomial,eval_corePolynomial,coreSheetSignal,ψ,x,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using hfloor z hz

/-- Ordinary base volume, with a degree-dependent multiplicity and no
coefficient or curvature factor from the polynomial signal. -/
theorem core_band_volume (D : ℕ) (hD : 2 ≤ D) (Q S : Poly)
    (hQ : Q.totalDegree ≤ 2) (hS : S.totalDegree ≤ D) (c : Base)
    {r σ : ℝ} (hr : 0 < r) (hσ : σ^2=1) (hpos : DiscPosOn Q c (2*r))
    (i : Fin 3) (V : Set Base) (hV : MeasurableSet V) (hcore : V ⊆ closedBall (0 : Base) 1)
    (offset ε m U γ : ℝ) (hε : 0 ≤ ε) (hm : 0 ≤ m) (hU : 0 ≤ U) (hγ : 0 ≤ γ)
    (hband : ∀ x ∈ V, |coreSheetSignal Q S c r σ x-offset| ≤ ε)
    (hpartial : ∀ x ∈ V, γ ≤ |signalPartial (coreSheetSignal Q S c r σ) i x|)
    (hfloor : ∀ x ∈ V, m ≤ |coreSheetSignal Q (pderiv (3 : Fin 4) Q) c r σ x|)
    (hceil : ∀ x ∈ V, |coreSheetSignal Q (pderiv (3 : Fin 4) Q) c r σ x| ≤ U) :
    ENNReal.ofReal (m*γ)*volume V ≤
      ENNReal.ofReal U*((spatialBandMultiplicity D : ENNReal)*ENNReal.ofReal (2*ε))*16 := by
  let line := fun z : (Fin 2 → ℝ) × ℝ => coreLine i z.1 z.2
  let T := line ⁻¹' V
  let A : Set (Fin 2 → ℝ) := pi univ (fun _ => Ico (-2 : ℝ) 2)
  have hT : MeasurableSet T := hV.preimage (measurePreserving_coreLine i).measurable
  have hA : MeasurableSet A := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hsub : T ⊆ A ×ˢ univ := by
    intro z hz
    refine ⟨?_,mem_univ _⟩
    intro j hj
    have hn : ‖line z‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hcore hz
    have hjn : |z.1 j| ≤ 1 := by
      have hh := (PiLp.norm_apply_le (line z) (i.succAbove j)).trans hn
      simpa only [line,coreLine,WithLp.ofLp_toLp,Fin.insertNth_apply_succAbove,Real.norm_eq_abs] using hh
    exact ⟨by linarith only [(abs_le.mp hjn).1],by linarith only [(abs_le.mp hjn).2]⟩
  have hrep (z : (Fin 2 → ℝ) × ℝ) : coreLine i z.1 0+z.2 • basis i=line z :=
    (coreLine_eq_affine i z.1 z.2).symm
  have hh := core_band_slice_mass D hD Q S hQ hS c hr hσ hpos i volume
    (fun v => coreLine i v 0) T A hT hA hsub offset ε m U γ hε hm hU hγ
    (fun z hz => (hrep z).symm ▸ hcore hz)
    (fun z hz => (hrep z).symm ▸ hband (line z) hz)
    (fun z hz => (hrep z).symm ▸ hpartial (line z) hz)
    (fun z hz => (hrep z).symm ▸ hfloor (line z) hz)
    (fun z hz => (hrep z).symm ▸ hceil (line z) hz)
  have hpre : ((volume : Measure (Fin 2 → ℝ)).prod volume) T=volume V :=
    (measurePreserving_coreLine i).measure_preimage hV.nullMeasurableSet
  have hvolA : (volume : Measure (Fin 2 → ℝ)) A=16 := by
    rw [Real.volume_pi_Ico]
    norm_num [Fin.prod_univ_two]
  simpa only [hpre,hvolA] using hh

/-- The original measure pays exactly the physical quarter-core Jacobian. -/
theorem original_core_band_mass {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hframe : (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (μ : Measure Incidence) (C : ENNReal) (hcap : μ.map basePoint ≤ C • volume)
    (D : ℕ) (hD : 2 ≤ D) (Q S : Poly) (hQ : Q.totalDegree ≤ 2) (hS : S.totalDegree ≤ D)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ^2=1) (hpos : DiscPosOn Q c (2*r))
    (i : Fin 3) (offset ε m U γ : ℝ) (hε : 0 ≤ ε) (hm : 0 ≤ m) (hU : 0 ≤ U) (hγ : 0 ≤ γ)
    (hsupport : ∀ᵐ z ∂μ, quarterNativePoint p b hframe hκ c r z ∈
      regularCoreBand Q S c r σ i offset ε m U γ) :
    ENNReal.ofReal (m*γ)*μ univ ≤ (C*quarterPhysicalJacobian p b r)*
      (ENNReal.ofReal U*((spatialBandMultiplicity D : ENNReal)*ENNReal.ofReal (2*ε))*16) := by
  let V := regularCoreBand Q S c r σ i offset ε m U γ
  have hV := measurable_regular_band Q S hQ c hr hσ hpos i offset ε m U γ
  have hmass := original_mass_le_quarter_volume p b hframe hκ μ C hcap c hr V hV hsupport
  have hv := core_band_volume D hD Q S hQ hS c hr hσ hpos i V hV (fun _ hx => hx.1)
    offset ε m U γ hε hm hU hγ (fun _ hx => hx.2.1) (fun _ hx => hx.2.2.1)
    (fun _ hx => hx.2.2.2.1) (fun _ hx => hx.2.2.2.2)
  calc
    _ ≤ ENNReal.ofReal (m*γ)*((C*quarterPhysicalJacobian p b r)*volume V) := mul_le_mul' le_rfl hmass
    _ = (C*quarterPhysicalJacobian p b r)*(ENNReal.ofReal (m*γ)*volume V) := by ring
    _ ≤ _ := mul_le_mul' le_rfl hv

def polynomialSlabConstant (D : ℕ) (κ U E A m : ℝ) : ℝ :=
  regularCoreSlabConstant κ U E A m*(spatialBandMultiplicity D : ℝ)/(spatialBandMultiplicity 2 : ℝ)

/-- The signal degree changes only the fixed multiplicity constant in
inverse-amplitude decay. The scale and prior are the original packet's. -/
theorem original_core_band_power_cap {W n Mp Dp : ℕ} {p : OriginalPath W}
    {N L κ₁ δ₀ σp : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ n s δ₀ Mp Dp σp)
    (hN : 1 ≤ N) (b : Fin p.C) (μ : Measure Incidence) (C : ENNReal)
    (hcap : μ.map basePoint ≤ C • volume)
    (D : ℕ) (hD : 2 ≤ D) (Q S : Poly) (hQ : Q.totalDegree ≤ 2) (hS : S.totalDegree ≤ D)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hσ : σ^2=1)
    (hpos : DiscPosOn Q c (2*r)) (i : Fin 3) (offset E₀ mhidden Uhidden A γ : ℝ)
    (hE : 0 ≤ E₀) (hm : 0 < mhidden) (hU : 0 ≤ Uhidden) (hA : 0 < A)
    (hsupport : ∀ᵐ z ∂μ, quarterNativePoint p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) c r z ∈
        regularCoreBand Q S c r σ i offset (E₀*delta N (p.r (p.lev b))) mhidden Uhidden
          (delta N (p.r (p.lev b))*N^γ/A)) :
    μ univ ≤ (C*ENNReal.ofReal ((originalClockLength p b)^3))*
      ENNReal.ofReal (polynomialSlabConstant D p.κ Uhidden E₀ A mhidden*N^(2*δ₀*L-γ)) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hq : 0 < originalClockLength p b := originalClockLength_pos p b
  have hδ : 0 < delta N (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hg : 0 < delta N (p.r (p.lev b))*N^γ/A := by positivity
  have hden : 0 < mhidden*(delta N (p.r (p.lev b))*N^γ/A) := mul_pos hm hg
  have hM2 : (spatialBandMultiplicity 2 : ℝ) ≠ 0 := by
    exact_mod_cast (spatialBandMultiplicity_pos 2).ne'
  have hmass := original_core_band_mass p b (hp.chart b).1
    (zero_lt_one.trans_le hp.one_le_slack) μ C hcap D hD Q S hQ hS c hr hσ hpos i
    offset (E₀*delta N (p.r (p.lev b))) mhidden Uhidden
    (delta N (p.r (p.lev b))*N^γ/A) (by positivity) hm.le hU hg.le hsupport
  have hJ := quarterPhysicalJacobian_le hp hN b hr.le hr1
  have hb : ENNReal.ofReal (mhidden*(delta N (p.r (p.lev b))*N^γ/A))*μ univ ≤
      C*ENNReal.ofReal
        ((512*p.κ^3*N^(2*δ₀*L)*(originalClockLength p b)^3)*
          (Uhidden*((spatialBandMultiplicity D : ℝ)*(2*(E₀*delta N (p.r (p.lev b)))))*16)) := by
    apply hmass.trans
    apply (mul_le_mul' (mul_le_mul' le_rfl hJ) le_rfl).trans_eq
    simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ Uhidden),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (spatialBandMultiplicity D : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 512*p.κ^3*N^(2*δ₀*L)*(originalClockLength p b)^3),
      ENNReal.ofReal_mul (by positivity : 0 ≤ Uhidden*((spatialBandMultiplicity D : ℝ)*
        (2*(E₀*delta N (p.r (p.lev b)))))),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
    ring
  have hh : μ univ ≤ (C*ENNReal.ofReal
      ((512*p.κ^3*N^(2*δ₀*L)*(originalClockLength p b)^3)*
        (Uhidden*((spatialBandMultiplicity D : ℝ)*(2*(E₀*delta N (p.r (p.lev b)))))*16)))/
      ENNReal.ofReal (mhidden*(delta N (p.r (p.lev b))*N^γ/A)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hden)))
      (Or.inl ENNReal.ofReal_ne_top)).2 (by simpa only [mul_comm] using hb)
  apply hh.trans_eq
  rw [mul_div_assoc,← ENNReal.ofReal_div_of_pos hden]
  conv_rhs => rw [mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ (originalClockLength p b)^3)]
  congr 2
  rw [polynomialSlabConstant,regularCoreSlabConstant,Real.rpow_sub hN0]
  field_simp
  <;> ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction.PolynomialCoreBand
