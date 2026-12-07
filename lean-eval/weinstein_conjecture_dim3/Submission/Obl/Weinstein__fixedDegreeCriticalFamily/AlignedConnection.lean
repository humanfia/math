import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ContactPhase
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnitGradient
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ChartEquations
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.SpinConnection

/-! # Uniform connection control in the global contact phase -/

noncomputable section

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnit

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Lib.SpinorFrame (toContact)
open Submission.Obl.Weinstein__interiorSpinorGradients
open Submission.Obl.Weinstein__smallCurvaturePrimitive (pullOne box_ball)
open Set Metric
open scoped Manifold ContDiff Topology

private theorem potential_of_real_component {A : Potential} {f : BoxSpace → ℂ} {p : BoxSpace}
    (hf : DifferentiableAt ℝ f p) (hre : ∀ y, (f y).im = 0) (hl : 1/2 ≤ (f p).re) :
    ‖A p‖ ≤ 2*‖cdMap A f p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : Complex.imCLM ∘ f = fun _ => (0 : ℝ) := funext hre
  have h := (Complex.imCLM.hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  rw [he,(hasFDerivAt_const (0 : ℝ) p).fderiv] at h
  have hz := DFunLike.congr_fun h v
  change 0 = (fderiv ℝ f p v).im at hz
  have hi : (cov A f p v).im = A p v * (f p).re := by
    simp [cov,Complex.mul_im,Complex.mul_re,← hz]
  have hb := Complex.abs_im_le_norm (cov A f p v)
  rw [hi,abs_mul,abs_of_nonneg (by linarith : 0 ≤ (f p).re), ← cdMap_apply] at hb
  rw [Real.norm_eq_abs]
  nlinarith only [hb, (cdMap A f p).le_opNorm v, mul_le_mul_of_nonneg_left hl (abs_nonneg (A p v))]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The images of smaller concentric boxes still cover a compact manifold. -/
theorem shrunken_box_cover [CompactSpace M] [Nonempty M] (c : BoxCover I M) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x : M, ∃ i p, ‖p‖ ≤ ρ ∧ c.chart i p = x := by
  classical
  choose j p hp he using c.covers
  let rad (x : M) := (1+‖p x‖)/2
  have old (x : M) : ‖p x‖ < 1 := mem_ball_zero_iff.mp (box_ball ▸ hp x)
  have less (x : M) : rad x < 1 := by dsimp [rad]; linarith [old x]
  let U (x : M) := c.chart (j x) '' ball 0 (rad x)
  have op (x : M) : IsOpen (U x) := (c.chart (j x)).isOpen_image_of_subset_source isOpen_ball
    (fun y hy => (c.smooth (j x) y (mem_closedBall.mpr (by
      rw [dist_zero_right]; linarith only [mem_ball_zero_iff.mp hy,less x]))).1)
  have mem (x : M) : x ∈ U x :=
    ⟨p x,mem_ball_zero_iff.mpr (by dsimp [rad]; linarith [old x]),he x⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U op (fun x _ => mem_iUnion.mpr ⟨x,mem x⟩)
  have cover (x : M) := mem_iUnion₂.mp (ht (mem_univ x))
  obtain ⟨k,hk,_⟩ := cover (Classical.arbitrary M)
  obtain ⟨w,hw,hmax⟩ := t.exists_max_image rad ⟨k,hk⟩
  refine ⟨rad w,by dsimp [rad]; positivity,less w,?_⟩
  intro x
  obtain ⟨y,hy,z,hz,heq⟩ := cover x
  exact ⟨j y,z,(mem_ball_zero_iff.mp hz).le.trans (hmax y hy),heq⟩

variable [T2Space M] [Fact (Module.finrank ℝ E = 3)] [MeasurableSpace M]
  {a h : OneForm I (M := M)} {da : TwoForm I (M := M)} {R : (x : M) → TangentSpace I x}
  {c : BoxCover I M} {g : Background a c} {σ : M → Spinor}
  {e : OpenPartialHomeomorph BoxSpace M}

/-- On a fixed smaller chart, the aligned first spinor component is real and bounded
away from zero. Its covariant derivative therefore controls all connection components. -/
theorem aligned_chart_connection (g : Background a c) (h : OneForm I (M := M))
    (ha : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    {L τ ρ : ℝ} (hL : 1 ≤ L) (hτ : 0 < τ) (he : ReebChart I R τ e) (hρ : ρ < 1)
    (hlift : ContactLift g σ) :
    ∃ C S : ℝ, 1 ≤ C ∧ 1 ≤ S ∧ ∀ (ε s : ℝ) (u : Configuration I M),
      0 < ε → ε ≤ 1/2 → S ≤ s → 1 ≤ ε*s → Solves g h (s^2) u → Pointwise g L (s^2) u →
      Aligned g σ u → (∀ x, 1-ε^2 ≤ alpha g u x) → ∀ p : BoxSpace, ‖p‖ ≤ ρ →
      ‖g.frame.components u.potential (e p)‖ ≤ C*ε*s := by
  let z := σ ∘ e
  have hz (p : BoxSpace) (hp : p ∈ closedBall 0 2) : ContDiffAt ℝ ∞ z p ∧
      realPair (z p) (z p) = 1 ∧ ∀ j, moment j (z p) = g.frame.components a (e p) j :=
    ⟨((hlift.smooth (e p)).comp p (he.1 p hp).2.1).contDiffAt, hlift.unit _,hlift.moment_eq _⟩
  obtain ⟨q,b,D,change,hD,hb,kind,equations⟩ :=
    framed_chart_estimates_in_frame g h ha hR hL hτ he z hz
  obtain ⟨K,hK,field⟩ := fieldEquations_of_spin_connection τ q
    (b 0) (b 1) (b 2) (b 3) (hb 0) (hb 1) (hb 2) (hb 3) hD
  obtain ⟨J,S,hJ,hS,grad⟩ := near_unit_spinor_gradient τ q K ρ hτ hK hρ
  have hc (j : Fin 3) : ContinuousOn (ChartAxes.reference g.frame e j) (closedBall 0 2) :=
    fun p hp => (ChartAxes.reference_smoothAt g.frame he.1 hp j).continuousAt.continuousWithinAt
  choose N hN using fun j => (isCompact_closedBall (0 : BoxSpace) 2).exists_bound_of_continuousOn (hc j)
  obtain ⟨T,hT⟩ := Finite.bddAbove_range N
  let B := max 1 T
  have hB : 1 ≤ B := le_max_left ..
  have hJ₀ := zero_le_one.trans hJ
  have hB₀ := zero_le_one.trans hB
  refine ⟨max 1 (2*J*B), S, le_max_left ..,hS,?_⟩
  intro ε s u hε hε₁ hs hεs hu hpt align near p hp
  let w := change (ChartCurvature.field e z u)
  have s₁ := hS.trans hs
  have s₀ := zero_le_one.trans s₁
  have sq : 1 ≤ s^2 := one_le_pow₀ s₁
  have eqs := equations (s^2) u sq hu hpt
  have hw : FieldEquations τ q K (s^2) w := field (s^2) w sq eqs.smoothα eqs.smoothβ eqs.smoothA
    eqs.rowTop eqs.rowBot eqs.bounds
  have lower (y : BoxSpace) (hy : y ∈ box) : 1-ε^2 ≤ ‖w.α y‖ := (near (e y)).trans_eq (eqs.modulus y hy).symm
  have est := grad ε s w hε hε₁ hs hεs hw lower p hp
  have wc : (∀ y, w.α y = (alpha g u (e y) : ℂ)) ∧ ‖w.A p‖ = ‖pullOne I e u.potential p‖ := by
    rcases kind with kind | kind
    · subst change
      exact ⟨fun y => align (e y),rfl⟩
    · subst change
      constructor
      · intro y
        change star (toContact (σ (e y)) (u.spinor (e y))).1 = _
        rw [align]
        simp
      · change ‖-(pullOne I e u.potential p)‖ = _
        exact norm_neg _
  have hp₁ : p ∈ wideBox := mem_ball_zero_iff.mpr (by linarith)
  have hp₂ := ball_subset_closedBall hp₁
  have sm := (hw.1.contDiffAt (isOpen_ball.mem_nhds hp₁)).differentiableAt (by simp)
  have hl : 1/2 ≤ (w.α p).re := by
    rw [wc.1, Complex.ofReal_re]
    nlinarith only [near (e p), mul_le_mul_of_nonneg_left hε₁ hε.le, hε₁]
  have conn := potential_of_real_component (A := w.A) sm (fun y => by rw [wc.1]; rfl) hl
  rw [wc.2] at conn
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let V := ChartAxes.reference g.frame e j p
  have frame : g.frame.components u.potential (e p) j = pullOne I e u.potential p V := by
    change u.potential (e p) (g.frame.vec j (e p)) = u.potential (e p) (mfderiv 𝓘(ℝ,BoxSpace) I e p V)
    rw [ChartAxes.reference_push g.frame he.1 hp₂ j]
  have small : ‖pullOne I e u.potential p‖ ≤ 2*(J*ε*s) := conn.trans (by gcongr)
  have hV : ‖V‖ ≤ B := (hN j p hp₂).trans ((hT (mem_range_self j)).trans (le_max_right ..))
  rw [frame]
  calc
    _ ≤ (2*(J*ε*s))*B := ((pullOne I e u.potential p).le_opNorm V).trans
      (mul_le_mul small hV (norm_nonneg _) (by positivity))
    _ = (2*J*B)*ε*s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hε.le) s₀

/-- A near-unit aligned solution has globally bounded framed potential at the
improved scale εs. The constants are independent of the choice of solution. -/
theorem aligned_connection_bound [CompactSpace M] [Nonempty M]
    (g : Background a c) (h : OneForm I (M := M))
    (ha : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (hc : ∀ i : Fin c.size, ∃ τ > (0 : ℝ), ReebChart I R τ (c.chart i))
    {L : ℝ} (hL : 1 ≤ L) (hlift : ContactLift g σ) :
    ∃ B S : ℝ, 1 ≤ B ∧ 1 ≤ S ∧ ∀ (ε s : ℝ) (u : Configuration I M),
      0 < ε → ε ≤ 1/2 → S ≤ s → 1 ≤ ε*s → Solves g h (s^2) u → Pointwise g L (s^2) u →
      Aligned g σ u → (∀ x, 1-ε^2 ≤ alpha g u x) →
      ∀ x, ‖g.frame.components u.potential x‖ ≤ B*ε*s := by
  obtain ⟨ρ,_,hρ,cover⟩ := shrunken_box_cover c
  choose τ hτ he using hc
  choose B S hB hS bound using fun i => aligned_chart_connection g h ha hR hL (hτ i) (he i) hρ hlift
  obtain ⟨P,hP⟩ := Finite.bddAbove_range B
  obtain ⟨T,hT⟩ := Finite.bddAbove_range S
  refine ⟨max 1 P,max 1 T,le_max_left ..,le_max_left ..,?_⟩
  intro ε s u hε hε₁ hs hεs hu hpt align near x
  obtain ⟨i,p,hp,rfl⟩ := cover x
  have si := (hT (mem_range_self i)).trans ((le_max_right ..).trans hs)
  have l := bound i ε s u hε hε₁ si hεs hu hpt align near p hp
  exact l.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((hP (mem_range_self i)).trans (le_max_right ..)) hε.le) (zero_le_one.trans ((hS i).trans si)))

variable [I.Boundaryless]

/-- Simultaneously align the spinor and bound its distance and connection in
one global gauge for each solution whose first projection stays near unit. -/
theorem near_unit_configuration [CompactSpace M] [Nonempty M]
    (g : Background a c) (h : OneForm I (M := M))
    (ha : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (hc : ∀ i : Fin c.size, ∃ τ > (0 : ℝ), ReebChart I R τ (c.chart i))
    {L : ℝ} (hL : 1 ≤ L) (hlift : ContactLift g σ) :
    ∃ B S : ℝ, 1 ≤ B ∧ 1 ≤ S ∧ ∀ (ε s : ℝ) (u : Configuration I M),
      0 < ε → ε ≤ 1/2 → S ≤ s → 1 ≤ ε*s → Solves g h (s^2) u → Pointwise g L (s^2) u →
      (∀ x, 1-ε^2 ≤ alpha g u x) →
      ∃ (q : M → ℂ) (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q), (∀ x, q x * star (q x) = 1) ∧
        Aligned g σ (gaugeChange hq u) ∧ (∀ x, ‖(gaugeChange hq u).spinor x-σ x‖ ≤ 3*L*ε) ∧
        ∀ x, ‖g.frame.components (gaugeChange hq u).potential x‖ ≤ B*ε*s := by
  obtain ⟨B,S,hB,hS,bound⟩ := aligned_connection_bound g h ha hR hc hL hlift
  refine ⟨B,S,hB,hS,?_⟩
  intro ε s u hε hε₁ hs hεs hu hpt near
  have hn (x : M) : alpha g u x ≠ 0 := by
    have pos : 0 < alpha g u x := by
      nlinarith only [near x,mul_le_mul_of_nonneg_left hε₁ hε.le,hε₁]
    exact pos.ne'
  obtain ⟨q,hq,hq₁,align⟩ := exists_aligning_phase hlift u hu.1 hn
  let w := gaugeChange hq u
  have hwp : Pointwise g L (s^2) w := by
    intro x
    obtain ⟨l,r⟩ := lengths_gaugeChange g hq hq₁ u x
    simpa only [w,l,r] using (show _ from hpt x)
  have hn' (x : M) : 1-ε^2 ≤ alpha g w x :=
    (near x).trans_eq (lengths_gaugeChange g hq hq₁ u x).1.symm
  exact ⟨q,hq,hq₁,align,aligned_spinor_close hlift align hL hε (by linarith) (hS.trans hs)
    hεs hwp hn',bound ε s w hε hε₁ hs hεs (solves_gaugeChange g hq hq₁ hu) hwp align hn'⟩

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily.NearUnit
