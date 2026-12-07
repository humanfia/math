import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Compactness

/-! Relative compactness of the untransformed coefficients at each fixed raw radius. -/

noncomputable section
set_option linter.unusedSectionVars false
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.CoulombTrialData Submission.Lib.SpinorFrame Submission.Lib.MonopoleCurve
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__spatialDefectActionApproximation
open CoulombAction EndpointGrade SpectralBands HessianGradient MeasureTheory Filter Set Function Metric
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol :=
  Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev Data := (Fin 3 → ℝ) × Spinor

private def scale (r : ℝ) : Data →L[ℝ] Variation :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (((Real.sqrt (2*r)) • ContinuousLinearMap.snd ℝ _ _).prod 0)

private def raw (u : Configuration I M) (x : M) : Data := (g.frame.components u.potential x,u.spinor x)

private theorem smooth_raw {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) :
    ContMDiff I 𝓘(ℝ,Data) ∞ (raw g u) :=
  (contMDiff_pi_module_iff.mpr (fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential
    (g.frame.vec j))).prodMk_space hu

private def rawTest (r : ℝ) {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) : Domain g :=
  ofSmooth g ((scale r).contDiff.contMDiff.comp (smooth_raw g hu))

local notation "h₀" => And.left (reference_solves g (0 : OneForm I (M := M)))
local notation "D₀" => operator g h₀ 0 0
local notation "G" => GraphHilbert.testGraph D₀

private theorem raw_graph (r R : ℝ) : ∃ V, ∀ {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor), sobolevSize g u ≤ R → ‖G (rawTest g r hu)‖ ≤ V := by
  obtain ⟨H,hH,frame⟩ := frameTerm_bound g.frame
  let F := ∑ i : Fin 3, ‖hessianSymbolRow i‖
  let K := ‖scale r‖
  let C := ‖fiberPair‖ * (K^2 + ((F+H)*K)^2)
  refine ⟨Real.sqrt (C*R),?_⟩
  intro u hu hR
  let b := g.frame.components u.potential
  let s := u.spinor
  let d := rawTest g r hu
  let W (x : M) := ‖b x‖^2 + ‖s x‖^2 + ∑ j, (‖g.frame.deriv j b x‖^2 + ‖g.frame.deriv j s x‖^2)
  have sb : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ b := contMDiff_pi_module_iff.mpr fun j =>
    Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec j)
  have cw : Continuous W := ((sb.continuous.norm.pow 2).add (hu.continuous.norm.pow 2)).add
    (continuous_finsetSum _ fun j _ => ((frame_deriv_smooth g.frame sb j).continuous.norm.pow 2).add
      ((frame_deriv_smooth g.frame hu j).continuous.norm.pow 2))
  have wpos (x) : 0 ≤ W x := by dsimp [W]; positivity
  have both (x : M) : ‖raw g u x‖ ≤ Real.sqrt (W x) ∧
      ∀ i, ‖g.frame.deriv i (raw g u) x‖ ≤ Real.sqrt (W x) := by
    have nn : 0 ≤ ∑ j, (‖g.frame.deriv j b x‖^2 + ‖g.frame.deriv j s x‖^2) :=
      Finset.sum_nonneg fun _ _ => by positivity
    constructor
    · change max ‖b x‖ ‖s x‖ ≤ _
      dsimp only [W]
      exact max_le (Real.le_sqrt_of_sq_le (by linarith only [nn,sq_nonneg ‖s x‖]))
        (Real.le_sqrt_of_sq_le (by linarith only [nn,sq_nonneg ‖b x‖]))
    · intro i
      have part := Finset.single_le_sum (f := fun j => ‖g.frame.deriv j b x‖^2 + ‖g.frame.deriv j s x‖^2)
        (fun _ _ => by positivity) (Finset.mem_univ i)
      have eb := frame_deriv_linear g.frame (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) Spinor) (smooth_raw g hu) i x
      have es := frame_deriv_linear g.frame (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) Spinor) (smooth_raw g hu) i x
      change g.frame.deriv i b x = (g.frame.deriv i (raw g u) x).1 at eb
      change g.frame.deriv i s x = (g.frame.deriv i (raw g u) x).2 at es
      rw [Prod.norm_def,← eb,← es]
      dsimp only [W]
      have hb₀ := sq_nonneg ‖b x‖
      have hs₀ := sq_nonneg ‖s x‖
      apply max_le <;> apply Real.le_sqrt_of_sq_le
      · linarith only [part,sq_nonneg ‖g.frame.deriv i s x‖,hb₀,hs₀]
      · linarith only [part,sq_nonneg ‖g.frame.deriv i b x‖,hb₀,hs₀]
  have fieldbd (x) : ‖field g d x‖ ≤ K*Real.sqrt (W x) :=
    ((scale r).le_opNorm _).trans (mul_le_mul_of_nonneg_left (both x).1 (norm_nonneg _))
  have dfield (i x) : ‖g.frame.deriv i (field g d) x‖ ≤ K*Real.sqrt (W x) := by
    rw [show field g d = fun y => scale r (raw g u y) from rfl,frame_deriv_linear g.frame _ (smooth_raw g hu)]
    exact ((scale r).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((both x).2 i) (norm_nonneg _))
  have op (x) : ‖field g (D₀ d) x‖ ≤ ((F+H)*K)*Real.sqrt (W x) := by
    rw [operator_field,hessian_reference_expansion g _ _ (field_smooth g d)]
    calc
      _ ≤ (∑ i, ‖hessianSymbolRow i (g.frame.deriv i (field g d) x)‖) + H*‖field g d x‖ :=
        (norm_add_le ..).trans (add_le_add (norm_sum_le ..) (frame x _))
      _ ≤ (∑ i, ‖hessianSymbolRow i‖ * (K*Real.sqrt (W x))) + H*(K*Real.sqrt (W x)) :=
        add_le_add (Finset.sum_le_sum fun i _ => ((hessianSymbolRow i).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (dfield i x) (norm_nonneg _))) (mul_le_mul_of_nonneg_left
            (fieldbd x) (zero_le_one.trans hH))
      _ = _ := by rw [← Finset.sum_mul]; dsimp only [F]; ring
  let m (v : Domain g) := fun x => fiberPair (field g v x) (field g v x)
  have im (v : Domain g) : Integrable (m v) g.vol :=
    (BandSampling.mass_continuous (field_smooth g v).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have mass {v : Domain g} {Z : ℝ} (hv : ∀ x, ‖field g v x‖ ≤ Z*Real.sqrt (W x)) (x) :
      m v x ≤ ‖fiberPair‖*(Z^2*W x) := by
    apply (metric_le_norm_sq _).trans
    apply mul_le_mul_of_nonneg_left _ fiberPair.opNorm_nonneg
    simpa only [mul_pow,Real.sq_sqrt (wpos x)] using pow_le_pow_left₀ (norm_nonneg _) (hv x) 2
  apply Real.le_sqrt_of_sq_le
  have integ := integral_mono ((im d).add (im (D₀ d)))
    (((cw.integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _))).const_mul C)
    (fun x => by
      change m d x + m (D₀ d) x ≤ C*W x
      dsimp only [C]
      linarith only [mass fieldbd x,mass op x])
  change (∫ x, m d x + m (D₀ d) x ∂g.vol) ≤ ∫ x, C*W x ∂g.vol at integ
  rw [integral_add (im d) (im (D₀ d)),integral_const_mul] at integ
  have graph := GraphHilbert.completed_norm_sq D₀ (G d)
  rw [GraphHilbert.inclusion_testGraph,GraphHilbert.action_testGraph,UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe,norm_sq_eq,norm_sq_eq] at graph
  exact graph.trans_le (integ.trans (mul_le_mul_of_nonneg_left hR (by dsimp [C]; positivity)))

/-- A trial at fixed raw radius approximates arbitrarily late trials in coefficients,
action, and stabilizer type. The late trials retain their original cutoff indices. -/
theorem row_anchor (r R : ℝ) (u : ℕ → Configuration I M)
    (hu : ∀ n, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u n).spinor) (bd : ∀ n, sobolevSize g (u n) ≤ R)
    (a : ℕ → ℝ) {A : ℝ} (bounds : ∀ n, |a n| ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ i : ℕ, ∀ b : ℕ, ∃ t ≥ b,
      coefficientDistance g (hu i) r (hu t) r ≤ ε ∧ |a t-a i| ≤ ε ∧
        ((u t).spinor = 0 → (u i).spinor = 0) := by
  classical
  obtain ⟨V,hV⟩ := raw_graph g r R
  let L := graphL4 g h₀ 0 0
  obtain ⟨B,hB,hmem⟩ := (Submission.Obl.Weinstein__stationaryWindowActionConcentration.VariationHilbert.graphL4_compact
    g h₀ 0 0).image_closedBall_subset_compact V
  let y n := G (rawTest g r (hu n))
  let f (n : ℕ) : ℝ := if (u n).spinor = 0 then 0 else 1
  let F n := (L (y n), a n, f n)
  have compact := hB.prod ((isCompact_Icc (α := ℝ) (a := -A) (b := A)).prod
    (isCompact_Icc (α := ℝ) (a := 0) (b := 1)))
  obtain ⟨x,_,φ,hφ,lim⟩ := compact.tendsto_subseq (x := F) (fun n =>
    ⟨hmem ⟨y n,mem_closedBall_zero_iff.mpr (hV (hu n) (bd n)),rfl⟩,abs_le.mp (bounds n),
      by change f n ∈ Icc 0 1; by_cases z : (u n).spinor = 0 <;> simp [f,z]⟩)
  obtain ⟨m,hm⟩ := Metric.cauchySeq_iff.mp lim.cauchySeq (min ε 1) (lt_min hε zero_lt_one)
  refine ⟨φ m,?_⟩
  intro b
  let l := max b m
  let i := φ m
  let t := φ l
  have close := hm l (le_max_right ..) m le_rfl
  change dist (F t) (F i) < min ε 1 at close
  rw [Prod.dist_eq] at close
  have d₁ : dist (L (y t)) (L (y i)) < ε :=
    (le_max_left ..).trans_lt close |>.trans_le (min_le_left ..)
  have d₂ : dist (a t,f t) (a i,f i) < min ε 1 := (le_max_right ..).trans_lt close
  rw [Prod.dist_eq] at d₂
  have hval : dist (a t) (a i) ≤ ε := (le_max_left ..).trans d₂.le |>.trans (min_le_left ..)
  have hf : dist (f t) (f i) < 1 := (le_max_right ..).trans_lt d₂ |>.trans_le (min_le_right ..)
  have eq : ofSmooth g (displacement_smooth g (hu i) (hu t) (r := r) (s := r)) =
      rawTest g r (hu t) - rawTest g r (hu i) := by
    apply field_injective g
    funext x
    exact Prod.ext rfl (Prod.ext rfl (sub_zero (0:ℝ)).symm)
  refine ⟨t,(le_max_left ..).trans (hφ.id_le _),?_,hval,?_⟩
  · simpa only [L,y,dist_eq_norm,graphL4_test,← map_sub,coefficientDistance,eq] using d₁.le
  · intro z
    by_contra hn
    change ¬(u i).spinor = 0 at hn
    simp [f,z,hn,Real.dist_eq] at hf

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison
