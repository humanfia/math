import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Submission.Lib.TetrahedronLocalization.Chambers
import Submission.Lib.GraphCutoffFlux

/-!
# Smooth cutoffs on the four-vertex configuration space

The geometric scales are the six Euclidean edge lengths and the four inverse
vertex radii. Each fixed cutoff vanishes near every collision and outside a
bounded region. On each configuration the product is eventually one.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes

open Submission.Lib

open Set Filter MeasureTheory
open scoped Topology ContDiff
open Submission.Lib.TetrahedronIntegral

noncomputable section

/-- Extend a logarithmic cutoff by zero at nonpositive input. -/
def radialCut (m : ℕ) (r : ℝ) : ℝ :=
  if 0 < r then Real.smoothTransition ((m : ℝ) + Real.log r) else 0

theorem radialCut_zero {m : ℕ} {r : ℝ} (h : r ≤ Real.exp (-(m : ℝ))) : radialCut m r = 0 := by
  by_cases hr : 0 < r
  · rw [radialCut, ite_eq_left hr]
    have hl := (Real.log_le_iff_le_exp hr).2 h
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · simp [radialCut, hr]

theorem radialCut_nonneg (m : ℕ) (r : ℝ) : 0 ≤ radialCut m r := by
  unfold radialCut
  split_ifs <;> simp [Real.smoothTransition.nonneg]

theorem radialCut_le_one (m : ℕ) (r : ℝ) : radialCut m r ≤ 1 := by
  unfold radialCut
  split_ifs <;> simp [Real.smoothTransition.le_one]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem smoothAt_radialCut_comp (m : ℕ) {d : P → ℝ} {x : P}
    (hc : ContinuousAt d x) (hd : 0 < d x → ContDiffAt ℝ ∞ d x) :
    ContDiffAt ℝ ∞ (fun y ↦ radialCut m (d y)) x := by
  by_cases h : 0 < d x
  · have he : (fun y ↦ radialCut m (d y)) =ᶠ[𝓝 x]
        (fun y ↦ Real.smoothTransition ((m : ℝ) + Real.log (d y))) :=
      (hc.eventually (lt_mem_nhds h)).mono (fun y hy ↦ ite_eq_left hy)
    exact (Real.smoothTransition.contDiffAt.comp x
      (contDiffAt_const.add ((Real.contDiffAt_log.mpr h.ne').comp x (hd h)))).congr_of_eventuallyEq he
  · have he : (fun y ↦ radialCut m (d y)) =ᶠ[𝓝 x] (fun _ ↦ 0) :=
      (hc.eventually (gt_mem_nhds ((le_of_not_gt h).trans_lt (Real.exp_pos _)))).mono
        (fun y hy ↦ radialCut_zero hy.le)
    exact contDiffAt_const.congr_of_eventuallyEq he

def leftVertex : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def rightVertex : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

private theorem endpoints_ne : ∀ i : Fin 6, leftVertex i ≠ rightVertex i := by decide

private theorem all_pairs : ∀ a b : Fin 4, a ≠ b → ∃ i : Fin 6,
    (leftVertex i = a ∧ rightVertex i = b) ∨ (leftVertex i = b ∧ rightVertex i = a) := by decide

def inverseRadius (x : E) : ℝ := (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹

theorem inverseRadius_pos (x : E) : 0 < inverseRadius x := by
  unfold inverseRadius
  positivity

theorem smooth_inverseRadius : ContDiff ℝ ∞ inverseRadius := by
  unfold inverseRadius
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun _ ↦ by positivity)).inv (fun _ ↦ by positivity)

abbrev Scale := Fin 6 ⊕ Fin 4

abbrev Scale.edge (i : Fin 6) : Scale := Sum.inl i
abbrev Scale.vertex (j : Fin 4) : Scale := Sum.inr j

def scale (v : Fin 4 → E) : Scale → ℝ
  | .inl i => ‖v (rightVertex i) - v (leftVertex i)‖
  | .inr j => inverseRadius (v j)

theorem scale_pos {v : Fin 4 → E} (hv : Function.Injective v) (j : Scale) : 0 < scale v j := by
  cases j with
  | inl i => exact norm_pos_iff.mpr (sub_ne_zero.mpr ((hv.ne (endpoints_ne i)).symm))
  | inr j => exact inverseRadius_pos (v j)

def weight (m : ℕ) (v : Fin 4 → E) : ℝ := ∏ j, radialCut m (scale v j)

theorem weight_nonneg (m : ℕ) (v : Fin 4 → E) : 0 ≤ weight m v :=
  Finset.prod_nonneg fun _ _ ↦ radialCut_nonneg _ _

theorem weight_le_one (m : ℕ) (v : Fin 4 → E) : weight m v ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ radialCut_nonneg _ _) (fun _ _ ↦ radialCut_le_one _ _)

theorem smoothAt_weight (m : ℕ) {v : P → Fin 4 → E} {x : P} (hv : ∀ j, ContDiffAt ℝ ∞ (v · j) x) :
    ContDiffAt ℝ ∞ (fun y ↦ weight m (v y)) x := by
  unfold weight
  apply contDiffAt_prod
  intro j _
  cases j with
  | inl i =>
    let d (y : P) := v y (rightVertex i) - v y (leftVertex i)
    have hd : ContDiffAt ℝ ∞ d x := (hv _).sub (hv _)
    apply smoothAt_radialCut_comp m hd.continuousAt.norm
    intro hp
    exact (contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp hp)).comp x hd
  | inr j =>
    have hd := smooth_inverseRadius.contDiffAt.comp x (hv j)
    exact smoothAt_radialCut_comp m hd.continuousAt (fun _ ↦ hd)

omit [NormedSpace ℝ P] in
theorem weight_zero_near_collision (m : ℕ) {v : P → Fin 4 → E} {x : P}
    (hv : ∀ j, ContinuousAt (v · j) x) (hcoll : ¬Function.Injective (v x)) :
    (fun y ↦ weight m (v y)) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  classical
  obtain ⟨j, k, he, hne⟩ : ∃ j k, v x j = v x k ∧ j ≠ k := by
    simpa [Function.Injective] using hcoll
  obtain ⟨i, hi⟩ := all_pairs j k hne
  have hz : scale (v x) (Scale.edge i) = 0 := by
    rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [scale, h₁, h₂, he]
  have hc : ContinuousAt (fun y ↦ scale (v y) (Scale.edge i)) x := ((hv _).sub (hv _)).norm
  have hh : scale (v x) (Scale.edge i) < Real.exp (-(m : ℝ)) := hz ▸ Real.exp_pos _
  filter_upwards [hc.eventually (gt_mem_nhds hh)] with y hy
  exact Finset.prod_eq_zero (Finset.mem_univ (Scale.edge i : Scale)) (radialCut_zero hy.le)

theorem weight_zero_at_infinity (m : ℕ) {v : Fin 4 → E} {j : Fin 4}
    (h : Real.exp (m : ℝ) ≤ ‖v j‖) : weight m v = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ (Scale.vertex j : Scale))
  apply radialCut_zero
  rw [Real.exp_neg]
  change (Real.sqrt (1 + ‖v j‖ ^ 2))⁻¹ ≤ _
  apply inv_anti₀ (Real.exp_pos _)
  apply h.trans
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)

theorem eventually_weight_one {v : Fin 4 → E} (hv : Function.Injective v) :
    ∀ᶠ m : ℕ in atTop, weight m v = 1 := by
  have hh (j : Scale) : ∀ᶠ m : ℕ in atTop, radialCut m (scale v j) = 1 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 - Real.log (scale v j))] with m hm
    rw [radialCut, ite_eq_left (scale_pos hv j)]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  filter_upwards [Finset.univ.eventually_all.mpr (fun j _ ↦ hh j)] with m hm
  unfold weight
  rw [Finset.prod_congr rfl hm]
  simp

open Submission.Lib.ClutchingCylinder Submission.Lib.CubicalGraphStokes

/-- Edge evaluations for the original four vertices with the three parameter
coordinates of the homotopy. -/
def graphEdge (param : P → ℝ × Base) (v : P → Fin 4 → E) (i : Fin 6) (x : P) : ℝ × PairChart :=
  ((param x).1, (param x).2, v x (leftVertex i), v x (rightVertex i))

open Submission.Lib.DiskGraphCalculus

private def weightedProduct {k d : ℕ} (e : Fin k × Fin 3 ≃ Fin d) (c : P → ℝ) (A : ThreeForm (ℝ × PolarChart))
    (f : Fin k → P → ℝ × PairChart) (x : P) : P [⋀^Fin d]→L[ℝ] ℝ :=
  c x • numberedEdgeWedge e (fun i ↦ pull (f i) (pairForm A) x)

/-- The geometric cutoff times the actual six-edge form in a chart. Its
value is zero where there is a collision. -/
def weightedGraph (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (param : P → ℝ × Base)
    (v : P → Fin 4 → E) (x : P) : P [⋀^Fin 18]→L[ℝ] ℝ :=
  weightedProduct (d := 18) finProdFinEquiv (fun y ↦ weight m (v y)) A (graphEdge param v) x

theorem weightedGraph_eq (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (param : P → ℝ × Base)
    (v : P → Fin 4 → E) (x : P) : weightedGraph m A param v x =
      weight m (v x) • cylinderGraphForm A (graphEdge param v) x := rfl

variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {w : Propagator q}

private theorem smoothAt_numberedWedge {d k : ℕ} (e : Fin k × Fin 3 ≃ Fin d)
    (A : Fin k → ThreeForm P) {x : P} (hA : ∀ i, ContDiffAt ℝ ∞ (A i) x) :
    ContDiffAt ℝ ∞ (fun y ↦ numberedEdgeWedge e (A · y)) x :=
  (reindexSlots (P := P) e).contDiff.contDiffAt.comp x
    (contDiff_edgeWedge.contDiffAt.comp x (contDiffAt_pi.mpr hA))

private theorem smoothAt_edgePull {f : P → ℝ × PairChart} {x : P} {A : ThreeForm (ℝ × PolarChart)}
    (hf : ContDiffAt ℝ ∞ f x) (hA : ContDiffAt ℝ ∞ (pairForm A) (f x)) :
    ContDiffAt ℝ ∞ (pull f (pairForm A)) x := by
  have hh := ContinuousAlternatingMap.analyticOnNhd_compContinuousLinearMapCLM
    (𝕜 := ℝ) (ι := Fin 3) (G := ℝ) (Set.univ : Set (P →L[ℝ] ℝ × PairChart))
  exact (hh.contDiff.contDiffAt.comp x (hf.fderiv_right (by simp))).clm_apply (hA.comp x hf)

/-- For fixed cutoff the weighted form is smooth across all the diagonals
as well as on distinct configurations. -/
theorem smoothAt_weightedGraph_of_pair (m : ℕ) {A : ThreeForm (ℝ × PolarChart)}
    {param : P → ℝ × Base} {v : P → Fin 4 → E} {x : P} (hp : ContDiffAt ℝ ∞ param x)
    (hv : ∀ j, ContDiffAt ℝ ∞ (v · j) x)
    (hA : Function.Injective (v x) → ∀ i, ContDiffAt ℝ ∞ (pairForm A) (graphEdge param v i x)) :
    ContDiffAt ℝ ∞ (weightedGraph m A param v) x := by
  by_cases h : Function.Injective (v x)
  · have hF (i : Fin 6) : ContDiffAt ℝ ∞ (graphEdge param v i) x :=
      hp.fst.prodMk (hp.snd.prodMk ((hv _).prodMk (hv _)))
    have hG : ContDiffAt ℝ ∞ (cylinderGraphForm A (graphEdge param v)) x :=
      smoothAt_numberedWedge finProdFinEquiv (fun i ↦ pull (graphEdge param v i) (pairForm A))
        (fun i ↦ smoothAt_edgePull (hF i) (hA h i))
    change ContDiffAt ℝ ∞ ((fun y ↦ weight m (v y)) • cylinderGraphForm A (graphEdge param v)) x
    exact (smoothAt_weight m hv).smul hG
  · have he : weightedGraph m A param v =ᶠ[𝓝 x] (fun _ ↦ 0) := by
      filter_upwards [weight_zero_near_collision m (fun j ↦ (hv j).continuousAt) h] with y hy
      rw [weightedGraph_eq, hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem smoothAt_weightedGraph (m : ℕ) (η : Extension H u w)
    {param : P → ℝ × Base} {v : P → Fin 4 → E} {x : P} (hp : ContDiffAt ℝ ∞ param x)
    (hv : ∀ j, ContDiffAt ℝ ∞ (v · j) x) (hx : (param x).1 ∈ Icc 0 1 ∧ (param x).2 ∈ square) :
    ContDiffAt ℝ ∞ (weightedGraph m η.form param v) x :=
  smoothAt_weightedGraph_of_pair m hp hv fun h i ↦
    smoothAt_cylinderPair η hx.1 hx.2 (h.ne (endpoints_ne i))

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private theorem weightedProduct_comp {k d : ℕ} (e : Fin k × Fin 3 ≃ Fin d)
    (c : P → ℝ) (c' : Q → ℝ) (A : ThreeForm (ℝ × PolarChart)) (f : Fin k → P → ℝ × PairChart)
    (g : Fin k → Q → ℝ × PairChart) (L : Q →L[ℝ] P) (x : P) (y : Q) (hc : c x = c' y)
    (he : ∀ i, pull (g i) (pairForm A) y = (pull (f i) (pairForm A) x).compContinuousLinearMap L) :
    (weightedProduct e c A f x).compContinuousLinearMap L = weightedProduct e c' A g y := by
  simp only [weightedProduct, hc, funext he, numberedEdgeWedge, Submission.Lib.DiskGraphForms.edgeWedge_pullback]
  ext
  rfl

/-- A restriction to a face or a change of coordinates can be made before
forming the weighted graph product. -/
theorem weightedGraph_comp (m : ℕ) (A : ThreeForm (ℝ × PolarChart)) (Φ : Q → P)
    {param : P → ℝ × Base} {v : P → Fin 4 → E} {x : Q} (hΦ : DifferentiableAt ℝ Φ x)
    (hp : DifferentiableAt ℝ param (Φ x)) (hv : ∀ j, DifferentiableAt ℝ (v · j) (Φ x)) :
    (weightedGraph m A param v (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) =
      weightedGraph m A (param ∘ Φ) (v ∘ Φ) x := by
  let f := graphEdge param v
  let g := graphEdge (param ∘ Φ) (v ∘ Φ)
  have he (i : Fin 6) : pull (g i) (pairForm A) x =
      (pull (f i) (pairForm A) (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) := by
    have hd : DifferentiableAt ℝ (f i) (Φ x) := hp.fst.prodMk (hp.snd.prodMk ((hv _).prodMk (hv _)))
    rw [show g i = f i ∘ Φ from rfl]
    unfold pull
    rw [fderiv_comp x hd hΦ]
    rfl
  unfold weightedGraph
  apply weightedProduct_comp
  · rfl
  · exact he

theorem weightedGraph_end {A : ThreeForm (ℝ × PolarChart)} {b : ℝ} {B : ThreeForm PolarChart}
    (ht : EndTrace A b B) (m : ℕ) {z : Total} (hz : z ∈ configurations) :
    weightedGraph m A (fun y ↦ (b, parameter y)) vertex z (EuclideanSpace.basisFun (Fin 18) ℝ) =
      weight m (vertex z) * density B z := by
  have he : graphEdge (fun y ↦ (b, parameter y)) vertex = (fun i y ↦ (b, edgeProjection i y)) := rfl
  rw [weightedGraph_eq, he]
  exact congrArg (fun c : ℝ ↦ weight m (vertex z) * c) (cylinder_end_density ht hz)

private theorem weighted_zero_of_graph_zero (m : ℕ) {A : ThreeForm (ℝ × PolarChart)}
    {param : P → ℝ × Base} {v : P → Fin 4 → E} {x : P} {f : Fin 6 → P → ℝ × PairChart}
    (he : graphEdge param v = f) (hg : cylinderGraphForm A f x = 0) : weightedGraph m A param v x = 0 := by
  rw [weightedGraph_eq, he, hg, smul_zero]

private theorem weighted_zero_of_weight_zero {m : ℕ} (A : ThreeForm (ℝ × PolarChart))
    (param : P → ℝ × Base) {v : P → Fin 4 → E} {x : P}
    (h : weight m (v x) = 0) : weightedGraph m A param v x = 0 := by
  rw [weightedGraph_eq, h, zero_smul]

theorem weightedGraph_side {A : ThreeForm (ℝ × PolarChart)} {side : ℝ → Base} {g : ℝ × ℝ × E → E}
    (ht : Submission.Lib.ClutchingCylinder.SideTrace A side g) (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g)
    (m : ℕ) {r t : P → ℝ} {v : P → Fin 4 → E} {x : P} (hr : DifferentiableAt ℝ r x)
    (ht' : DifferentiableAt ℝ t x) (hv : ∀ j, DifferentiableAt ℝ (v · j) x)
    (hx : r x ∈ Icc 0 1 ∧ t x ∈ Icc 0 1) :
    weightedGraph m A (fun y ↦ (r y, side (t y))) v x = 0 := by
  by_cases h : Function.Injective (v x)
  · have he := cylinder_side_zero ht hs hg leftVertex rightVertex (vtx := fun j y ↦ v y j) hr ht' hv hx (fun i ↦ h.ne (endpoints_ne i))
    have hmap : graphEdge (fun y ↦ (r y, side (t y))) v = (fun i y ↦ (r y, side (t y), v y (leftVertex i), v y (rightVertex i))) := rfl
    exact weighted_zero_of_graph_zero m hmap he
  · have hz := (weight_zero_near_collision m (fun j ↦ (hv j).continuousAt) h).eq_of_nhds
    exact weighted_zero_of_weight_zero A _ hz

theorem continuousAt_extDeriv {k : ℕ} {A : P → P [⋀^Fin k]→L[ℝ] ℝ} {x : P}
    (h : ContDiffAt ℝ ∞ A x) : ContinuousAt (extDeriv A) x :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ P ℝ).continuous.continuousAt.comp (h.continuousAt_fderiv (by simp))

/-- Cubical Stokes for a smooth graph form on a closed box. -/
theorem box_stokes_of_smooth (a b : Coord 19) (hab : a ≤ b)
    (A : Coord 19 → Coord 19 [⋀^Fin 18]→L[ℝ] ℝ) (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ A x) :
    ∑ i : Fin 19, (-1 : ℝ) ^ i.val * (faceIntegral a b A i (b i) - faceIntegral a b A i (a i)) =
      ∫ x in Submission.Lib.GraphCutoffFlux.openBox a b, extDeriv A x coordinateFrame := by
  have hsub : Submission.Lib.GraphCutoffFlux.openBox a b ⊆ Icc a b :=
    fun _ hy ↦ ⟨fun i ↦ (hy i trivial).1.le, fun i ↦ (hy i trivial).2.le⟩
  apply Submission.Lib.GraphCutoffFlux.box_stokes a b hab _ (fun x hx' ↦ (h x hx').continuousAt.continuousWithinAt)
    (fun x hx' ↦ (h x (hsub hx')).differentiableAt (by simp))
  have hc : ContinuousOn (fun x ↦ extDeriv A x coordinateFrame) (Icc a b) :=
    (ContinuousAlternatingMap.apply ℝ _ ℝ coordinateFrame).continuous.comp_continuousOn
      (fun x hx' ↦ (continuousAt_extDeriv (h x hx')).continuousWithinAt)
  exact (hc.integrableOn_compact isCompact_Icc).mono_set hsub

/-- Box Stokes for the actual weighted cylinder form, including diagonals
in the box. Smoothness also ensures integrability of its exterior derivative. -/
theorem weighted_box_stokes (m : ℕ) (η : Extension H u w) (a b : Coord 19) (hab : a ≤ b)
    {param : Coord 19 → ℝ × Base} {v : Coord 19 → Fin 4 → E}
    (hp : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ param x)
    (hv : ∀ x ∈ Icc a b, ∀ j, ContDiffAt ℝ ∞ (v · j) x)
    (hx : ∀ x ∈ Icc a b, (param x).1 ∈ Icc 0 1 ∧ (param x).2 ∈ square) :
    ∑ i : Fin 19, (-1 : ℝ) ^ i.val * (faceIntegral a b (weightedGraph m η.form param v) i (b i) -
      faceIntegral a b (weightedGraph m η.form param v) i (a i)) =
      ∫ x in Submission.Lib.GraphCutoffFlux.openBox a b, extDeriv (weightedGraph m η.form param v) x coordinateFrame := by
  exact box_stokes_of_smooth a b hab _ fun x hx' ↦ smoothAt_weightedGraph m η (hp x hx') (hv x hx') (hx x hx')

/-- End integrals with the geometric cutoff converge to the given propagator
integral. The integration domain contains only pairwise distinct vertices. -/
theorem weighted_density_tendsto (B : ThreeForm PolarChart) (hu : IntegrableOn (density B) configurations) :
    Tendsto (fun m ↦ ∫ z in configurations, weight m (vertex z) * density B z)
      atTop (𝓝 (∫ z in configurations, density B z)) := by
  have hv (j : Fin 4) : ContDiff ℝ ∞ (fun z : Total ↦ vertex z j) := by unfold vertex; fun_prop
  have hc (m : ℕ) : Continuous (fun z : Total ↦ weight m (vertex z)) :=
    continuous_iff_continuousAt.mpr fun _ ↦ (smoothAt_weight m (fun j ↦ (hv j).contDiffAt)).continuousAt
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖density B x‖) ?_ hu.norm ?_ ?_
  · exact fun m ↦ (hc m).aestronglyMeasurable.mul hu.aestronglyMeasurable
  · intro m
    apply Eventually.of_forall
    intro z
    rw [norm_mul, Real.norm_eq_abs (weight _ _), abs_of_nonneg (weight_nonneg ..)]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one ..)
  · filter_upwards [ae_restrict_mem (μ := volume) Submission.Lib.TetrahedronLocalization.measurableSet_configurations] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_weight_one hz.2] with m he
    rw [he, one_mul]

theorem weighted_end_tendsto (u : Propagator p) (hu : IntegrableOn (density u.form) configurations) :
    Tendsto (fun m ↦ ∫ z in configurations, weight m (vertex z) * density u.form z)
      atTop (𝓝 u.integral) :=
  weighted_density_tendsto u.form hu

end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes
