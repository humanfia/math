import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.MonopoleVortices
import Submission.Obl.Weinstein__interiorSpinorGradients
import Submission.Lib.FloerMinmax
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.FramedEnergy
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.FramedVolume
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.SpinConnection
import Submission.Obl.Weinstein__framedPrimitivePairing
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ChartEquations
import Submission.Lib.FramedWeitzenbock

/-! # Selection and estimates for a fixed-degree contact monopole family -/

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole
open scoped ContDiff Manifold Topology

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a h : OneForm I (M := M)} {c : BoxCover I M} {g : Background a c}

open MeasureTheory in
/-- Adding one constant to the energy makes it nonnegative and bounds the signed
deficit, uniformly over the solutions. The possible overshoot costs at most
the total volume times 2L + L² at scales above one. -/
private theorem energy_normalization [CompactSpace M] [BorelSpace M] (g : Background a c)
    [IsFiniteMeasure g.vol] (h : OneForm I (M := M)) {L : ℝ} (hL : 1 ≤ L) :
    ∃ b : ℝ, ∀ (r : ℝ) (u : Configuration I M), 1 ≤ r → Solves g h r u → Pointwise g L r u →
      0 ≤ energy g b u ∧ r * (∫ x, 1 - alpha g u x ^ 2 ∂g.vol) ≤ energy g b u := by
  let P := ∫ x, ∑ j, g.frame.components a x j * g.frame.curl (g.frame.components h) x j ∂g.vol
  let A := 2 * L + L ^ 2
  let B := g.vol.real Set.univ * A
  have hL0 := zero_le_one.trans hL
  have hB : 0 ≤ B := by dsimp [B, A]; positivity
  refine ⟨P + B, ?_⟩
  intro r u hr hu hp
  have hr0 := zero_le_one.trans hr
  have hrpos := zero_lt_one.trans_le hr
  have hupper := integrated_signed_mass g u h hr0 (P + B) hu
  change _ ≤ energy g (P + B) u - (P + B) + P at hupper
  have hov : r * ((1 + L / r) ^ 2 - 1) ≤ A := calc
    _ = 2 * L + L ^ 2 / r := by field_simp; ring
    _ ≤ _ := add_le_add_right (div_le_self (sq_nonneg L) hr) _
  have hdens (x : M) : -A ≤ r * (1 - alpha g u x ^ 2) := by
    have hs := (sq_le_sq₀ (show 0 ≤ alpha g u x from Real.sqrt_nonneg _)
      (show 0 ≤ 1 + L / r by positivity)).mpr (hp x).1
    linarith only [hov, mul_le_mul_of_nonneg_left hs hr0]
  have hm := (continuous_spinor_lengths g u hu.1.continuous).1
  have hi : Integrable (fun x => r * (1 - alpha g u x ^ 2)) g.vol :=
    ((continuous_const.sub (hm.pow 2)).const_mul r).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlow := integral_mono (integrable_const (-A)) hi hdens
  rw [integral_const, smul_eq_mul, mul_neg, integral_const_mul] at hlow
  change -B ≤ _ at hlow
  exact ⟨by linarith only [hlow, hupper], by linarith only [hupper, hB]⟩

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [BorelSpace M]
  {da : TwoForm I (M := M)} {R : ∀ x : M, TangentSpace I x} {L τ : ℝ}
  {e : OpenPartialHomeomorph BoxSpace M}

omit [CompactSpace M] [ConnectedSpace M] [I.Boundaryless] [BorelSpace M] in
/-- The fields in one fixed spin frame give both the box estimates and the
square-root-scale bound on all three real spinor moments. -/
theorem chart_control (g : Background a c) (h : OneForm I (M := M))
    (ha : IsContactForm3 I a da) (hR : IsReebVectorField I a da R) (hL : 1 ≤ L)
    (hτ : 0 < τ) (he : ReebChart I R τ e) :
    ∃ (q : BoxFrame) (K D : ℝ), 0 < K ∧
      ∀ (r : ℝ) (u : Configuration I M), 1 ≤ r → Solves g h r u → Pointwise g L r u →
        (∀ (j : Fin 3) p, p ∈ box → ∀ v : BoxSpace,
          |fderiv ℝ (fun y => moment j (u.spinor (e y))) p v| ≤ D * Real.sqrt r * ‖v‖) ∧
        ∃ w : Field, FieldEquations τ q K r w ∧ ∀ p ∈ box, ‖w.α p‖ = alpha g u (e p) := by
  obtain ⟨q, row, B, hB, hrow, hfields⟩ :=
    framed_reeb_chart_equations g h ha hR hL hτ he
  obtain ⟨K, hK, hKfields⟩ := fieldEquations_of_spin_connection τ q
    (row 0) (row 1) (row 2) (row 3) (hrow 0) (hrow 1) (hrow 2) (hrow 3) hB
  obtain ⟨D, hD, hgrad⟩ := Weinstein.interiorSpinorGradients τ q K hτ hK
  refine ⟨q, K, B * (1 + 2 * D), hK, ?_⟩
  intro r u hr hus hup
  obtain ⟨w, hα, hβ, hA, htop, hbot, hcurv, hmod, hmom⟩ := hfields r u hr hus hup
  have hw := hKfields r w hr hα hβ hA htop hbot hcurv
  refine ⟨?_, w, hw, hmod⟩
  intro j p hp v
  obtain ⟨h1, h2⟩ := hgrad r w hr hw p hp v
  have hv := le_mul_of_one_le_left (norm_nonneg v) (Real.one_le_sqrt.mpr hr)
  have h2' : ‖cov w.A w.β p v‖ ≤ D * Real.sqrt r * ‖v‖ := by
    rw [mul_assoc]
    exact h2.trans (mul_le_mul_of_nonneg_left hv hD.le)
  calc
    _ ≤ B * (‖v‖ + ‖cov w.A w.α p v‖ + ‖cov w.A w.β p v‖) := hmom j p hp v
    _ ≤ B * (Real.sqrt r * ‖v‖ + D * Real.sqrt r * ‖v‖ + D * Real.sqrt r * ‖v‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hv h1) h2') (by linarith)
    _ = _ := by ring

omit [CompactSpace M] [ConnectedSpace M] [I.Boundaryless] [BorelSpace M] in
/-- Only the finitely many charts used to measure the curvature enter the
uniform derivative constant in the spectral comparison. -/
theorem cover_moment_bound (g : Background a c) (h : OneForm I (M := M))
    (ha : IsContactForm3 I a da) (hR : IsReebVectorField I a da R) (hL : 1 ≤ L)
    (hc : ∀ i : Fin c.size, ∃ τ > (0 : ℝ), ReebChart I R τ (c.chart i)) :
    ∃ D : ℝ, ∀ (r : ℝ) (u : Configuration I M), 1 ≤ r → Solves g h r u → Pointwise g L r u →
      ∀ (i : Fin c.size) (j : Fin 3) p, p ∈ box → ∀ v : BoxSpace,
        |fderiv ℝ (fun y => moment j (u.spinor (c.chart i y))) p v| ≤
          D * Real.sqrt r * ‖v‖ := by
  classical
  choose τ hτ he using hc
  choose q K D hK hcontrol using fun i => chart_control g h ha hR hL (hτ i) (he i)
  refine ⟨∑ i, |D i|, ?_⟩
  intro r u hr hus hup i j p hp v
  have hi : D i ≤ ∑ k, |D k| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (D k)) (Finset.mem_univ i))
  exact ((hcontrol i r u hr hus hup).1 j p hp v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _)) (norm_nonneg v))

/-- Fixed-degree critical configurations and continuation in both parameter directions. -/
def Representatives (g : Background a c) (h : OneForm I (M := M)) : Prop :=
  ∀ (N : ℕ) (b : ℝ), ∃ (d : ℤ) (S : Set ℝ) (T : ℝ) (n : ℝ → ℕ)
    (u : (r : ℝ) → Fin (n r) → Configuration I M)
    (f : (r : ℝ) → Submission.Lib.FloerMinmax.FilteredClass (Fin (n r))),
    (N : ℤ) < |d| ∧ (∀ x y : ℝ, (S ∩ Set.Icc x y).Finite) ∧
    (∀ r : ℝ, T ≤ r → ∀ η : ℝ, 0 < η → ∀ᶠ s in 𝓝 r,
      (f r).ContinuesTo (f s) η ∧ (f s).ContinuesTo (f r) η) ∧
    (∀ r : ℝ, T ≤ r → r ∉ S → Nonempty (Submission.Lib.FloerMinmax.RegularSpectrum f
      (fun s i => energy g b (u s i)) r)) ∧
    ∀ r : ℝ, T ≤ r → r ∉ S → ∀ i : Fin (n r),
      Solves g h r (u r i) ∧ HasGrading g r (u r i) d ∧
      2 * (f r).action i = charge g h (u r i) - r * energy g b (u r i)

/-- A sufficiently high degree forces a fixed deficit on every large-scale solution. -/
def GradingDeficit (g : Background a c) (h : OneForm I (M := M)) : Prop :=
  ∃ (N : ℕ) (δ T : ℝ), 0 < δ ∧ ∀ (r : ℝ) (u : Configuration I M) (d : ℤ), T ≤ r →
    Solves g h r u → HasGrading g r u d → (N : ℤ) < |d| → ∃ x : M, alpha g u x ≤ 1-δ

/-- The Chern–Simons estimate at a fixed spectral flow for a solution with controlled
first derivatives of its three magnetic moments. -/
def SpectralCharge (g : Background a c) (h : OneForm I (M := M)) : Prop :=
  ∀ (L D : ℝ) (d : ℤ), 1 ≤ L → ∃ T K p : ℝ, p < 2 ∧ ∀ (r : ℝ) (u : Configuration I M),
    T ≤ r → 1 ≤ r → Solves g h r u → Pointwise g L r u → HasGrading g r u d →
    (∀ (i : Fin c.size) (j : Fin 3) (p : BoxSpace), p ∈ box → ∀ v : BoxSpace,
      |fderiv ℝ (fun y => moment j (u.spinor (c.chart i y))) p v| ≤ D * Real.sqrt r * ‖v‖) →
    |charge g h u| ≤ K * r ^ p

/-- The three Floer and spectral inputs suffice for the entire critical family.
All pointwise, curvature-pairing, and Reeb-chart estimates apply to the selected solutions. -/
theorem fixedDegreeCriticalFamily_of_grading
    (ha : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (hc : ∀ i : Fin c.size, ∃ τ : ℝ, 0 < τ ∧ ReebChart I R τ (c.chart i))
    (g : Background a c) (h : OneForm I (M := M))
    (hclasses : Representatives g h) (hnear : GradingDeficit g h)
    (hspectral : SpectralCharge g h) :
    ∃ (S : Set ℝ) (action energy : ℝ → ℝ) (μ : MeasureTheory.Measure M) (m : ℝ → M → ℝ)
      (r₀ C δ : ℝ), ActionBranches S action energy ∧ MeasureTheory.IsFiniteMeasure μ ∧ 1 ≤ C ∧ 0 < δ ∧
      (∀ r : ℝ, r₀ ≤ r → r ∉ S → CurvaturePairing I c C r (energy r) (r * energy r - action r) ∧
        Continuous (m r) ∧ (∀ x : M, |m r x| ≤ 1 + C/r) ∧ (∃ x : M, m r x ≤ 1-δ) ∧
        r * (∫ x, 1 - (m r x)^2 ∂μ) ≤ C * (1+energy r)) ∧
      ∀ (τ : ℝ) (e : OpenPartialHomeomorph BoxSpace M), 0 < τ → ReebChart I R τ e →
        ∃ (J : NNReal) (q : BoxFrame) (K : ℝ), 0 < K ∧
          (MeasureTheory.volume.restrict box).map e ≤ (J : ENNReal) • μ ∧
          ∀ r : ℝ, r₀ ≤ r → r ∉ S → ∃ u : Field, FieldEquations τ q K r u ∧
            ∀ p ∈ box, ‖u.α p‖ = m r (e p) := by
  classical
  obtain ⟨N, δ, Tnear, hδ, hdeficit⟩ := hnear
  obtain ⟨Tspin, L, hL, hpoint⟩ := Submission.Lib.FramedWeitzenbock.framed_spinor_bounds g h
  let _ : MeasureTheory.IsFiniteMeasure g.vol := framed_volume_finite g
  obtain ⟨b, hmass⟩ := energy_normalization g h hL
  obtain ⟨C, hLC, hglobal⟩ :=
    Submission.Weinstein.framedPrimitivePairing E H I M a c g h L b hL
  obtain ⟨d, S, Tclass, n, u, f, hd, hS, hcont, hreg, hcritical⟩ := hclasses N b
  obtain ⟨D, hmoment⟩ := cover_moment_bound g h ha hR hL hc
  obtain ⟨Tspec, Kspec, power, hp, hspec⟩ :=
    hspectral L D d hL

  let T := max 1 (max Tspin (max Tnear (max Tclass Tspec)))
  have tail {r : ℝ} (hr : T ≤ r) :
      1 ≤ r ∧ Tspin ≤ r ∧ Tnear ≤ r ∧ Tclass ≤ r ∧ Tspec ≤ r := by
    simpa only [T, max_le_iff] using hr
  let en (r : ℝ) (i : Fin (n r)) := energy g b (u r i)
  have hcharge (r : ℝ) (hr : T ≤ r) (hs : r ∉ S) (i : Fin (n r)) :
      |r * en r i + 2 * (f r).action i - 0| ≤ Kspec * r ^ power := by
    obtain ⟨hr1, hsp, _, hcl, hsc⟩ := tail hr
    obtain ⟨hu, hdeg, hval⟩ := hcritical r hcl hs i
    have hpu := hpoint r (u r i) hsp hu
    have hb := hspec r (u r i) hsc hr1 hu hpu hdeg (hmoment r (u r i) hr1 hu hpu)
    simpa only [en, hval, sub_zero, add_sub_cancel] using hb
  obtain ⟨σ, hmin, hact⟩ := Submission.Lib.FloerMinmax.select_fixed_class_action
    f en S hp hS (fun r hr => hcont r (tail hr).2.2.2.1)
    (fun r hr => hreg r (tail hr).2.2.2.1) hcharge
  let sol (r : ℝ) := u r (σ r)
  refine ⟨S, fun r => -2 * (f r).minmax, fun r => en r (σ r), g.vol,
    fun r => alpha g (sol r), T, C, δ, hact, inferInstance, hL.trans hLC, hδ, ?_, ?_⟩
  · intro r hr hs
    obtain ⟨hr1, hsp, hnr, hcl, _⟩ := tail hr
    obtain ⟨hu, hdeg, hval⟩ := hcritical r hcl hs (σ r)
    have hpu := hpoint r (sol r) hsp hu
    have hpair := hglobal r (sol r) hr1 hu hpu
    obtain ⟨hen, hbound⟩ := hmass r (sol r) hr1 hu hpu
    have hm := (continuous_spinor_lengths g (sol r) hu.1.continuous).1
    have heq : charge g h (sol r) = r * en r (σ r) - -2 * (f r).minmax := by
      rw [← hmin r hr hs]
      dsimp only [sol, en]
      linarith
    refine ⟨heq ▸ hpair, hm, ?_, hdeficit r (sol r) d hnr hu hdeg hd, ?_⟩
    · intro x
      rw [abs_of_nonneg (show 0 ≤ alpha g (sol r) x from Real.sqrt_nonneg _)]
      exact ((hpu x).1).trans
        (add_le_add_right (div_le_div_of_nonneg_right hLC (zero_le_one.trans hr1)) 1)
    · exact hbound.trans ((le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left (by linarith only [hen] : 0 ≤ 1 + energy g b (sol r)) (hL.trans hLC)))
  · intro τ e hτ he
    obtain ⟨J, hJ⟩ := chartVolume_le_framed_volume g he.1
    obtain ⟨q, K, _, hK, hfields⟩ := chart_control g h ha hR hL hτ he
    refine ⟨J, q, K, hK, hJ, ?_⟩
    intro r hr hs
    obtain ⟨hr1, hsp, _, hcl, _⟩ := tail hr
    have hu := (hcritical r hcl hs (σ r)).1
    exact (hfields r (sol r) hr1 hu (hpoint r (sol r) hsp hu)).2

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily
