import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.TrialBounds

/-! The fourth moment controls the nonlinear term by a sublinear power of the graph norm. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombTrialData Submission.Lib.SpinorFrame Submission.Lib.MonopoleCurve
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.LocalSobolev (lpNorm_pow)
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__spatialDefectActionApproximation
open Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleCompact (graph_interpolation)
open SpectralBands CoulombAction MeasureTheory Filter Set
open scoped ContDiff Manifold Topology NNReal ENNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

local instance : IsFiniteMeasure g.vol :=
  Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    change ((4:ℝ≥0):ℝ≥0∞)⁻¹ + ((4:ℝ≥0):ℝ≥0∞)⁻¹ = ((2:ℝ≥0):ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (4:ℝ≥0) ≠ 0), ← ENNReal.coe_inv (by norm_num : (2:ℝ≥0) ≠ 0), ← ENNReal.coe_add]
    norm_num

local notation "h₀" => And.left (reference_solves g h)
local notation "G" => GraphHilbert.testGraph (operator g h₀ 0 1)
local notation "J" => graphValue g h₀ 0 1
local notation "T" => graphAction g h₀ 0 1
local notation "L" => graphL4 g h₀ 0 1
local notation "Q" => graphBilinear g h₀ 0 1 quadraticFiber

private theorem state_mass_fourth (r : ℝ) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) {S A : ℝ}
    (spin : (∫ x, ‖u.spinor x‖^4 ∂g.vol) ≤ S) (bd : formEnergy g (relativeConnection g h u) ≤ A) :
    ‖J (G (state g h r hu))‖ ≤ Real.sqrt (A + (2*(Real.sqrt (2*r))^2)*(g.vol.real univ+S)) := by
  let α := Real.sqrt (2*r)
  let b := relativeConnection g h u
  let m (x : M) := ∑ j, (b x j)^2
  have im : Integrable m g.vol := (continuous_finsetSum _ (fun j _ =>
    (((continuous_apply j).comp (relative_smooth g h u).continuous).pow 2))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have iu : Integrable (fun x => ‖u.spinor x‖^4) g.vol := (hu.continuous.norm.pow 4).integrable_of_hasCompactSupport
    (μ := g.vol) (.of_compactSpace _)
  have iF : Integrable (fun x => 1 + ‖u.spinor x‖^4) g.vol := (integrable_const _).add iu
  apply Real.le_sqrt_of_sq_le
  rw [graphValue_test,LinearIsometryEquiv.norm_map,UniformSpace.Completion.norm_coe,norm_sq_eq]
  have bound := integral_mono_of_nonneg (μ := g.vol)
    (.of_forall fun x => fiberPair_nonneg (field g (state g h r hu) x))
    (im.add (iF.const_mul (2*α^2))) (.of_forall fun x => by
      change fiberPair (field g (state g h r hu) x) (field g (state g h r hu) x) ≤ _
      rw [state_field,fiberPair_self]
      change m x + (‖(α • u.spinor x).1‖^2 + ‖(α • u.spinor x).2‖^2) + (0:ℝ)^2 ≤ _
      rw [← realPair_self_eq_sq_norms,realPair_smul_self]
      have hs : realPair (u.spinor x) (u.spinor x) ≤ 2 * (1+‖u.spinor x‖^4) := by
        rw [realPair_self_eq_sq_norms]
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (u.spinor x)) 2,
          pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (u.spinor x)) 2, sq_nonneg (‖u.spinor x‖^2-1),
          sq_nonneg ‖u.spinor x‖]
      change m x + α^2*_ + 0^2 ≤ m x + (2*α^2)*(1+‖u.spinor x‖^4)
      nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg α)])
  change _ ≤ ∫ x, m x + (2*α^2)*(1+‖u.spinor x‖^4) ∂g.vol at bound
  rw [integral_add im (iF.const_mul (2*α^2)),integral_const_mul,integral_add (integrable_const _) iu,
    integral_const,smul_eq_mul,mul_one] at bound
  exact bound.trans (add_le_add bd (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) spin) (by positivity)))

/-- Only the spinor component of the first argument contributes to the quadratic residual. -/
private theorem nonlinear_fourth (r : ℝ) {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) {S : ℝ}
    (spin : (∫ x, ‖u.spinor x‖^4 ∂g.vol) ≤ S) :
    let y := G (state g h r hu)
    ‖Q y y‖ ≤ (‖quadraticFiber‖ * (1 + (Real.sqrt (2*r))^4*|S|)) * ‖L y‖ := by
  let α := Real.sqrt (2*r)
  let d := state g h r hu
  let v : M → Variation := fun x => (0,α • u.spinor x,0)
  have hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun x => α • u.spinor x) :=
    (α • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu
  let p := ofSmooth g (show ContMDiff I 𝓘(ℝ,Variation) ∞ v from
    contMDiff_const.prodMk_space (hs.prodMk_space contMDiff_const))
  have hQ : Q (G d) (G d) = Q (G p) (G d) := by
    apply Lp.ext
    filter_upwards [graphBilinear_test g h₀ 0 1 quadraticFiber d d,
      graphBilinear_test g h₀ 0 1 quadraticFiber p d] with x hx hy
    rw [hx,hy,state_field,quadraticFiber_apply,quadraticFiber_apply]
    rfl
  have hnorm (x : M) : ‖field g p x‖ = α*‖u.spinor x‖ := by
    change ‖((0,α • u.spinor x,0) : Variation)‖ = _
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _)]
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h4 : ‖L (G p)‖^4 ≤ α^4 * |S| := by
    rw [graphL4_test]
    change lpNorm (fun x => smoothAsL4 g p x) (4:ℝ≥0∞) g.vol ^ 4 ≤ _
    apply (lpNorm_pow (Lp.aestronglyMeasurable (smoothAsL4 g p)) (by decide : 4 ≠ 0)).le.trans
    calc
      _ = ∫ x, α^4*‖u.spinor x‖^4 ∂g.vol := integral_congr_ae ((smoothAsL4_ae g p).mono
        fun x hx => by
          change smoothAsL4 g p x = field g p x at hx
          change ‖smoothAsL4 g p x‖^4 = α^4*‖u.spinor x‖^4
          rw [hx,hnorm,mul_pow])
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (spin.trans (le_abs_self _)) (by positivity)
  have hp : ‖L (G p)‖ ≤ 1 + α^4*|S| := by
    by_cases h1 : ‖L (G p)‖ ≤ 1
    · exact h1.trans (le_add_of_nonneg_right (by positivity))
    have ge : ‖L (G p)‖ ≤ ‖L (G p)‖^4 := by
      simpa using (pow_le_pow_right₀ (le_of_not_ge h1) (by decide : 1 ≤ 4))
    linarith
  change ‖Q (G d) (G d)‖ ≤ _
  rw [hQ]
  change ‖quadraticFiber.holder 2 (L (G p)) (L (G d))‖ ≤ _
  exact (quadraticFiber.norm_holder_apply_apply_le (r := 2) (L (G p)) (L (G d))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (ContinuousLinearMap.opNorm_nonneg quadraticFiber)) (norm_nonneg _))

private theorem absorb_fourth {x y A B C : ℝ} (hx : 0 ≤ x) (hB : 0 ≤ B) (hy : 0 ≤ y)
    (h : x ≤ A+B*y) (q : y^4 ≤ C*x^3) : x ≤ max (2*A) ((2*B)^4*C) := by
  by_cases small : x ≤ 2*A
  · exact small.trans (le_max_left ..)
  by_cases pos : 0 < x
  · have bound : x ≤ (2*B)*y := by linarith
    have up := pow_le_pow_left₀ hx bound 4
    rw [mul_pow] at up
    have hle := up.trans (mul_le_mul_of_nonneg_left q (pow_nonneg (by positivity) _))
    have hmul : x*x^3 ≤ ((2*B)^4*C)*x^3 := by linarith only [hle]
    exact (le_of_mul_le_mul_right hmul (pow_pos pos 3)).trans (le_max_right ..)
  · have eq : x = 0 := le_antisymm (le_of_not_gt pos) hx
    rw [eq] at q h ⊢
    simp only [zero_pow (by decide : 3 ≠ 0),mul_zero] at q
    have yz : y = 0 := by_contra fun ne => (not_lt_of_ge q) (pow_pos (lt_of_le_of_ne hy (Ne.symm ne)) 4)
    rw [yz,mul_zero,add_zero] at h
    exact (by linarith : (0:ℝ) ≤ 2*A).trans (le_max_left ..)

/-- On normalized representatives a single graph ball contains every trial with defect at
most one and bounded spinor fourth moment. -/
theorem graph_bound_fourth {r : ℝ} (hr : 0 ≤ r) (S A : ℝ) :
    ∃ B : ℝ, ∀ {u : Configuration I M} {δ K : ℝ} (hm : Measured g h r K δ u),
      (∫ x, ‖u.spinor x‖^4 ∂g.vol) ≤ S → δ ≤ 1 →
      (∀ x, g.frame.divergence (relativeConnection g h u) x = 0) →
      formEnergy g (relativeConnection g h u) ≤ A → ‖G (state g h r hm.smooth)‖ ≤ B := by
  let V := Real.sqrt (A+(2*(Real.sqrt (2*r))^2)*(g.vol.real univ+S))
  let U := Real.sqrt (1+4*r)
  let D := ‖quadraticFiber‖ * (1 + (Real.sqrt (2*r))^4 * |S|)
  obtain ⟨C,hC,interp⟩ := graph_interpolation g h₀ 0 1
  refine ⟨max (2*(V+U+‖couplingColumn g r‖)) ((2*D)^4*(C*V)), ?_⟩
  intro u δ K hm spin hδ div bd
  let y := G (state g h r hm.smooth)
  have hv : ‖J y‖ ≤ V := state_mass_fourth g h r hm.smooth spin bd
  have q : ‖Q y y‖ ≤ D*‖L y‖ := nonlinear_fourth g h r hm.smooth spin
  let res := monopoleResidual g h₀ 0 (y,r)
  have hres : ‖res‖ ≤ U := Real.le_sqrt_of_sq_le ((residual_sq_le g h hr hm div).trans
    (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 1+4*r) hδ))
  have eq : T y = res - couplingColumn g r - Q y y := by
    change T y = T y + couplingColumn g r + Q y y - couplingColumn g r - Q y y
    abel
  have ht : ‖T y‖ ≤ U + ‖couplingColumn g r‖ + D*‖L y‖ := by
    rw [eq]
    exact (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add_left hres _)) q)
  have graph := physical_graph_inner g h₀ 0 1 y y
  simp only [real_inner_self_eq_norm_sq] at graph
  have hnorm : ‖y‖ ≤ ‖J y‖ + ‖T y‖ := le_of_sq_le_sq (by
    nlinarith only [graph,mul_nonneg (norm_nonneg (J y)) (norm_nonneg (T y))]) (by positivity)
  exact absorb_fourth (norm_nonneg y) (show 0 ≤ D by dsimp [D]; positivity) (norm_nonneg _)
    (by linarith only [hnorm,hv,ht]) ((interp y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv hC) (by positivity)))

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison
