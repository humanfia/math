import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.CoordinateGauge
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LinAlg
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.Jet

/-!
# The Ricci–DeTurck jet formulas for a genuine smooth metric

For a smooth metric `h` with a geometric witness `(c, R)`, a chart at `x₀`, a point `y` of its
source, `z = extChartAt I x₀ y` and a basis `b` of `E`, the coordinate jets

* `metJ0 b h x₀ z i j = G_ij(z)`, `metJ1 b h x₀ z a i j = ∂_a G_ij(z)`,
  `metJ2 b h x₀ z a a' i j = ∂_a ∂_a' G_ij(z)` with `G_ij = coordMetric1 h x₀ · (b i) (b j)`,
* `fldJ0 b x₀ W z r = W^r(z)`, `fldJ1 b x₀ W z j r = ∂_j W^r(z)` (components in `b` of
  `chartVector x₀ W` and of its derivative)

satisfy, for `v : Fin d → ℝ` and `V = frameMap I x₀ y (Σ_j v_j b_j)`:

* `ricJ_quadratic_eq_ricciForm`: `Σ_jk v_j v_k ricJ (inv H0) H1 H2 j k = ricciForm h hh y V`
  (and `ricJ_quadratic_eq_trace` for the trace of any witness curvature, without compactness);
* `lieJ_quadratic_eq_gaugeTerm`: `Σ_jk v_j v_k lieJ H0 H1 Wv dW j k = gaugeTerm h c W y V`;
* `rdf_quadratic_eq`: their combination `-2 Ric + gaugeTerm`, and `rdfJ_quadratic_eq` for `rdfJ`
  when the jets of `W` are the DeTurck jets `deT`, `ddeT` relative to a background 2-jet.

The Ricci part follows o039's `ricInt_frame` (trace in the coordinate frame, `coord_riemLow`),
the gauge part `CoordinateGauge.gaugeTerm_coordinate`. Also: symmetry (`metJ1_symm`,
`metJ2_symm`, `metJ2_comm`), nondegeneracy (`metJ0_det_ne_zero`) and smoothness on the chart
target (`metJ0_contDiffOn`, ..., `fldJ1_contDiffOn`) of the jets.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology BigOperators

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {d : ℕ}

/-! ### Coordinate jets -/

/-- The metric coefficients `G_ij(z) = h(∂ᵢ, ∂ⱼ)` in the chart at `x₀`, in the basis `b`. -/
noncomputable def metJ0 (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (z : E) :
    Fin d → Fin d → ℝ :=
  fun i j => coordMetric1 h x₀ z (b i) (b j)

/-- Their first derivatives, `metJ1 a i j = ∂_a G_ij(z)`. -/
noncomputable def metJ1 (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (z : E) :
    Fin d → Fin d → Fin d → ℝ :=
  fun a i j => fderiv ℝ (fun z' => coordMetric1 h x₀ z' (b i) (b j)) z (b a)

/-- Their second derivatives, `metJ2 a a' i j = ∂_a ∂_a' G_ij(z)`. -/
noncomputable def metJ2 (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (z : E) :
    Fin d → Fin d → Fin d → Fin d → ℝ :=
  fun a a' i j => fderiv ℝ (fun z' => fderiv ℝ (fun z'' => coordMetric1 h x₀ z'' (b i) (b j))
    z' (b a')) z (b a)

/-- The components `W^r(z)` of a vector field in the chart at `x₀`, in the basis `b`. -/
noncomputable def fldJ0 (b : Module.Basis (Fin d) ℝ E) (x₀ : M)
    (W : (x : M) → TangentSpace I x) (z : E) : Fin d → ℝ :=
  fun r => b.repr (chartVector x₀ W z) r

/-- Their first derivatives, `fldJ1 j r = ∂_j W^r(z)`. -/
noncomputable def fldJ1 (b : Module.Basis (Fin d) ℝ E) (x₀ : M)
    (W : (x : M) → TangentSpace I x) (z : E) : Fin d → Fin d → ℝ :=
  fun j r => b.repr (fderiv ℝ (chartVector x₀ W) z (b j)) r

/-! ### Calculus of the coordinate metric -/

lemma coordMetric1_contDiffAt (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (x₀ : M) (u v : E) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    ContDiffAt ℝ ∞ (fun z' => coordMetric1 h x₀ z' u v) z := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨h.inner, hh, fun _ _ _ => rfl⟩
  exact crlG_contDiffAt (I := I) x₀ u v hz

lemma coordMetric1_differentiableAt (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (x₀ : M) (u v : E) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    DifferentiableAt ℝ (fun z' => coordMetric1 h x₀ z' u v) z :=
  (coordMetric1_contDiffAt h hh x₀ u v hz).differentiableAt (by simp)

lemma fderiv_coordMetric1_differentiableAt (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : SmoothMetric h) (x₀ : M) (u v w : E) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    DifferentiableAt ℝ (fun z' => fderiv ℝ (fun z'' => coordMetric1 h x₀ z'' u v) z' w) z :=
  (((coordMetric1_contDiffAt h hh x₀ u v hz).fderiv_right (m := 1) (by simp)).clm_apply
    contDiffAt_const).differentiableAt one_ne_zero

lemma coordMetric1_sum (h : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (z : E)
    (f : Fin d → E) (p q : Fin d → ℝ) :
    coordMetric1 h x₀ z (∑ j, p j • f j) (∑ k, q k • f k) =
      ∑ j, ∑ k, p j * q k * coordMetric1 h x₀ z (f j) (f k) := by
  unfold coordMetric1
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### The curvature formula at a point -/

lemma chrisK_coord_apply (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (z : E) (i j l : Fin d) :
    chrisK (fun k f y => fderiv ℝ f y (b k)) (fun i j y => coordMetric1 h x₀ y (b i) (b j))
      i j l z = chrK (metJ1 b h x₀ z) i j l := by
  simp only [chrisK, chrK, metJ1, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]

lemma chrisK_coord_eq (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (i j l : Fin d) :
    chrisK (fun k f y => fderiv ℝ f y (b k)) (fun i j y => coordMetric1 h x₀ y (b i) (b j))
      i j l = fun z' => (1 / 2 : ℝ) *
        (fderiv ℝ (fun y => coordMetric1 h x₀ y (b j) (b l)) z' (b i) +
          fderiv ℝ (fun y => coordMetric1 h x₀ y (b i) (b l)) z' (b j) -
          fderiv ℝ (fun y => coordMetric1 h x₀ y (b i) (b j)) z' (b l)) := by
  funext z'
  simp only [chrisK, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]

lemma fderiv_chrisK_coord (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) (r i j l : Fin d) :
    fderiv ℝ (chrisK (fun k f y => fderiv ℝ f y (b k))
      (fun i j y => coordMetric1 h x₀ y (b i) (b j)) i j l) z (b r) =
      dchrK (metJ2 b h x₀ z) r i j l := by
  have h1 := fderiv_coordMetric1_differentiableAt h hh x₀ (b j) (b l) (b i) hz
  have h2 := fderiv_coordMetric1_differentiableAt h hh x₀ (b i) (b l) (b j) hz
  have h3 := fderiv_coordMetric1_differentiableAt h hh x₀ (b i) (b j) (b l) hz
  have hF := ((h1.hasFDerivAt.fun_add h2.hasFDerivAt).fun_sub h3.hasFDerivAt).const_mul (1 / 2 : ℝ)
  rw [chrisK_coord_eq, hF.fderiv]
  simp only [dchrK, metJ2, smul_apply, add_apply, sub_apply, smul_eq_mul]

/-- o039's curvature formula `riemLow`, evaluated at a point of the chart, is `riemJ` of the
coordinate 2-jet of the metric. -/
lemma riemLow_coord_eq (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) (i j k l : Fin d) :
    riemLow (fun k f y => fderiv ℝ f y (b k)) (fun i j y => coordMetric1 h x₀ y (b i) (b j))
        (invMat fun i j y => coordMetric1 h x₀ y (b i) (b j)) i j k l z =
      riemJ (inv (metJ0 b h x₀ z)) (metJ1 b h x₀ z) (metJ2 b h x₀ z) i j k l := by
  simp only [riemLow, riemJ, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.mul_apply,
    chrisK_coord_apply, fderiv_chrisK_coord b h hh x₀ hz]
  rfl

/-! ### The Ricci form in coordinates -/

/-- The Ricci form of the witness curvature on two coordinate frame vectors is `ricJ` of the
coordinate 2-jet of the metric. -/
lemma trace_frame_eq_ricJ (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h)
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (hG : GeometryWitness h c R)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt H x₀).source) (j k : Fin d) :
    LinearMap.trace ℝ E (((R y).flip (frameMap I x₀ y (b j))).flip (frameMap I x₀ y (b k))) =
      ricJ (inv (metJ0 b h x₀ (extChartAt I x₀ y))) (metJ1 b h x₀ (extChartAt I x₀ y))
        (metJ2 b h x₀ (extChartAt I x₀ y)) j k := by
  have hy' : y ∈ (extChartAt I x₀).source := by simpa using hy
  have hz : extChartAt I x₀ y ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hy'
  set e := frameBasis (I := I) b x₀ y hy with he_def
  have he : ∀ i, e i = frameMap I x₀ y (b i) := frameBasis_apply b x₀ y hy
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := ContinuousLinearMap.toLinearMap₁₂ (h.inner y)
  have hBs : ∀ v w, B v w = B w v := fun v w => h.symm y v w
  have hBp : ∀ v, v ≠ 0 → 0 < B v v := fun v hv => h.pos y v hv
  have hgram : (Matrix.of fun a c => B (e a) (e c)) =
      Matrix.of (metJ0 b h x₀ (extChartAt I x₀ y)) := by
    ext a c
    rw [Matrix.of_apply, Matrix.of_apply, he a, he c]
    show h.inner y (frameMap I x₀ y (b a)) (frameMap I x₀ y (b c)) =
      coordMetric1 h x₀ (extChartAt I x₀ y) (b a) (b c)
    unfold coordMetric1
    rw [(extChartAt I x₀).left_inv hy']
  have hdet : (Matrix.of fun a c => B (e a) (e c)).det ≠ 0 :=
    (gram_posDef e B hBs hBp).det_pos.ne'
  rw [trace_eq_sum_gram e B hBs hdet, hgram]
  unfold ricJ
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [he i, he l]
  have hc := coord_riemLow h hh c hG.1 hG.2.1 hG.2.2.1 R hG.2.2.2 b x₀ y hy i j k l
  rw [riemLow_coord_eq b h hh x₀ hz i j k l] at hc
  exact hc

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
lemma flip_flip_sum (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (X : Fin d → E) (v : Fin d → ℝ) :
    (T.flip (∑ j, v j • X j)).flip (∑ j, v j • X j) =
      ∑ j, ∑ k, (v j * v k) • (T.flip (X j)).flip (X k) := by
  ext u
  simp only [LinearMap.flip_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm]

/-- **The Ricci quadratic form in coordinates** (trace form, for any geometric witness). -/
theorem ricJ_quadratic_eq_trace (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h)
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (hG : GeometryWitness h c R)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt H x₀).source) (v : Fin d → ℝ) :
    ∑ j, ∑ k, v j * v k *
        ricJ (inv (metJ0 b h x₀ (extChartAt I x₀ y))) (metJ1 b h x₀ (extChartAt I x₀ y))
          (metJ2 b h x₀ (extChartAt I x₀ y)) j k =
      LinearMap.trace ℝ E (((R y).flip (frameMap I x₀ y (∑ j, v j • b j))).flip
        (frameMap I x₀ y (∑ j, v j • b j))) := by
  set X : Fin d → E := fun j => frameMap I x₀ y (b j) with hX
  have hV : @Eq E (frameMap I x₀ y (∑ j, v j • b j)) (∑ j, v j • X j) := by
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [hV, flip_flip_sum]
  simp only [map_sum, map_smul, smul_eq_mul, hX, trace_frame_eq_ricJ b h hh hG x₀ hy]

/-- **The Ricci quadratic form in coordinates.** -/
theorem ricJ_quadratic_eq_ricciForm [CompactSpace M] (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h)
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (hG : GeometryWitness h c R)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt H x₀).source) (v : Fin d → ℝ) :
    ∑ j, ∑ k, v j * v k *
        ricJ (inv (metJ0 b h x₀ (extChartAt I x₀ y))) (metJ1 b h x₀ (extChartAt I x₀ y))
          (metJ2 b h x₀ (extChartAt I x₀ y)) j k =
      ricciForm h hh y (frameMap I x₀ y (∑ j, v j • b j)) := by
  rw [ricciForm_eq h hh hG y]
  exact ricJ_quadratic_eq_trace b h hh hG x₀ hy v

/-! ### The gauge term in coordinates -/

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The quadratic form of `lieJ` for a symmetric `H0`. -/
lemma lieJ_quadratic (H0 : Fin d → Fin d → ℝ) (hH0 : ∀ i j, H0 i j = H0 j i)
    (H1 : Fin d → Fin d → Fin d → ℝ) (W : Fin d → ℝ) (dW : Fin d → Fin d → ℝ) (v : Fin d → ℝ) :
    ∑ j, ∑ k, v j * v k * lieJ H0 H1 W dW j k =
      ∑ j, ∑ k, v j * v k * ∑ r, W r * H1 r j k +
        2 * ∑ r, ∑ k, (∑ j, v j * dW j r) * v k * H0 r k := by
  have hB : ∑ j, ∑ k, v j * v k * ∑ r, H0 r k * dW j r =
      ∑ r, ∑ k, (∑ j, v j * dW j r) * v k * H0 r k := by
    calc ∑ j, ∑ k, v j * v k * ∑ r, H0 r k * dW j r
        = ∑ j, ∑ k, ∑ r, v j * dW j r * v k * H0 r k := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
      _ = ∑ j, ∑ r, ∑ k, v j * dW j r * v k * H0 r k :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ r, ∑ j, ∑ k, v j * dW j r * v k * H0 r k := Finset.sum_comm
      _ = ∑ r, ∑ k, ∑ j, v j * dW j r * v k * H0 r k :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r, ∑ k, (∑ j, v j * dW j r) * v k * H0 r k := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
  have hC : ∑ j, ∑ k, v j * v k * ∑ r, H0 j r * dW k r =
      ∑ j, ∑ k, v j * v k * ∑ r, H0 r k * dW j r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (v k) (v j)]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by rw [hH0 k r]
  simp only [lieJ, mul_add, Finset.sum_add_distrib]
  rw [hC, hB]
  ring

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
lemma metJ0_symm (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (z : E) (i j : Fin d) :
    metJ0 b h x₀ z i j = metJ0 b h x₀ z j i :=
  h.symm _ _ _

/-- **The gauge term in coordinates**: the quadratic form of the coordinate Lie derivative
`lieJ` of the metric along `W` is the intrinsic gauge term. -/
theorem lieJ_quadratic_eq_gaugeTerm (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h)
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (hG : GeometryWitness h c R) (W : Fields I M)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt H x₀).source) (v : Fin d → ℝ) :
    ∑ j, ∑ k, v j * v k *
        lieJ (metJ0 b h x₀ (extChartAt I x₀ y)) (metJ1 b h x₀ (extChartAt I x₀ y))
          (fldJ0 b x₀ W (extChartAt I x₀ y)) (fldJ1 b x₀ W (extChartAt I x₀ y)) j k =
      gaugeTerm h c W y (frameMap I x₀ y (∑ j, v j • b j)) := by
  have hy' : y ∈ (extChartAt I x₀).source := by simpa using hy
  have hz : extChartAt I x₀ y ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hy'
  rw [gaugeTerm_coordinate h hh hG W x₀ hy (∑ j, v j • b j),
    lieJ_quadratic _ (metJ0_symm b h x₀ _)]
  congr 1
  · have hfun : (fun z' => coordMetric1 h x₀ z' (∑ j, v j • b j) (∑ j, v j • b j)) =
        fun z' => ∑ j, ∑ k, v j * v k * coordMetric1 h x₀ z' (b j) (b k) :=
      funext fun z' => coordMetric1_sum h x₀ z' b v v
    have hD : HasFDerivAt (fun z' => ∑ j, ∑ k, v j * v k * coordMetric1 h x₀ z' (b j) (b k))
        (∑ j, ∑ k, (v j * v k) •
          fderiv ℝ (fun z' => coordMetric1 h x₀ z' (b j) (b k)) (extChartAt I x₀ y))
        (extChartAt I x₀ y) :=
      HasFDerivAt.fun_sum fun j _ => HasFDerivAt.fun_sum fun k _ =>
        (coordMetric1_differentiableAt h hh x₀ (b j) (b k) hz).hasFDerivAt.const_mul (v j * v k)
    rw [hfun, hD.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    conv_rhs => rw [← b.sum_repr (chartVector x₀ W (extChartAt I x₀ y))]
    simp only [map_sum, map_smul, smul_eq_mul, fldJ0, metJ1]
  · congr 1
    have hdu : fderiv ℝ (chartVector x₀ W) (extChartAt I x₀ y) (∑ j, v j • b j) =
        ∑ r, (∑ j, v j * fldJ1 b x₀ W (extChartAt I x₀ y) j r) • b r := by
      conv_lhs => rw [← b.sum_repr (fderiv ℝ (chartVector x₀ W) (extChartAt I x₀ y)
        (∑ j, v j • b j))]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul, fldJ1]
    rw [hdu, coordMetric1_sum]
    rfl

/-- **The Ricci–DeTurck bridge**: the quadratic form of `-2 ricJ + lieJ` on the coordinate jets of
a smooth metric and of a smooth vector field `W` is `-2 Ric + gaugeTerm W`. -/
theorem rdf_quadratic_eq [CompactSpace M] (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h)
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (hG : GeometryWitness h c R) (W : Fields I M)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt H x₀).source) (v : Fin d → ℝ) :
    ∑ j, ∑ k, v j * v k *
        (-2 * ricJ (inv (metJ0 b h x₀ (extChartAt I x₀ y))) (metJ1 b h x₀ (extChartAt I x₀ y))
            (metJ2 b h x₀ (extChartAt I x₀ y)) j k +
          lieJ (metJ0 b h x₀ (extChartAt I x₀ y)) (metJ1 b h x₀ (extChartAt I x₀ y))
            (fldJ0 b x₀ W (extChartAt I x₀ y)) (fldJ1 b x₀ W (extChartAt I x₀ y)) j k) =
      -2 * ricciForm h hh y (frameMap I x₀ y (∑ j, v j • b j)) +
        gaugeTerm h c W y (frameMap I x₀ y (∑ j, v j • b j)) := by
  rw [← ricJ_quadratic_eq_ricciForm b h hh hG x₀ hy v,
    ← lieJ_quadratic_eq_gaugeTerm b h hh hG W x₀ hy v, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The bridge for `rdfJ`: if the jets of `W` are the DeTurck jets of the metric relative to the
background 2-jet `(B0, B1, B2)`, the quadratic form of `rdfJ` is `-2 Ric + gaugeTerm W`. -/
theorem rdfJ_quadratic_eq [CompactSpace M] (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h)
    {c : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} (hG : GeometryWitness h c R) (W : Fields I M)
    (x₀ : M) {y : M} (hy : y ∈ (chartAt H x₀).source)
    (B0 : Fin d → Fin d → ℝ) (B1 : Fin d → Fin d → Fin d → ℝ)
    (B2 : Fin d → Fin d → Fin d → Fin d → ℝ)
    (hW0 : fldJ0 b x₀ W (extChartAt I x₀ y) =
      deT (inv (metJ0 b h x₀ (extChartAt I x₀ y))) (metJ1 b h x₀ (extChartAt I x₀ y))
        (inv B0) B1)
    (hW1 : fldJ1 b x₀ W (extChartAt I x₀ y) =
      ddeT (inv (metJ0 b h x₀ (extChartAt I x₀ y))) (metJ1 b h x₀ (extChartAt I x₀ y))
        (metJ2 b h x₀ (extChartAt I x₀ y)) (inv B0) B1 B2)
    (v : Fin d → ℝ) :
    ∑ j, ∑ k, v j * v k *
        rdfJ (metJ0 b h x₀ (extChartAt I x₀ y)) (metJ1 b h x₀ (extChartAt I x₀ y))
          (metJ2 b h x₀ (extChartAt I x₀ y)) B0 B1 B2 j k =
      -2 * ricciForm h hh y (frameMap I x₀ y (∑ j, v j • b j)) +
        gaugeTerm h c W y (frameMap I x₀ y (∑ j, v j • b j)) := by
  unfold rdfJ
  rw [← hW0, ← hW1]
  exact rdf_quadratic_eq b h hh hG W x₀ hy v

/-! ### Symmetries and smoothness of the coordinate jets -/

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
lemma metJ1_symm (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (z : E) (a i j : Fin d) :
    metJ1 b h x₀ z a i j = metJ1 b h x₀ z a j i := by
  have e : (fun z'' => coordMetric1 h x₀ z'' (b i) (b j)) =
      fun z'' => coordMetric1 h x₀ z'' (b j) (b i) := funext fun _ => h.symm _ _ _
  simp only [metJ1, e]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
lemma metJ2_symm (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (z : E) (a a' i j : Fin d) :
    metJ2 b h x₀ z a a' i j = metJ2 b h x₀ z a a' j i := by
  have e : (fun z'' => coordMetric1 h x₀ z'' (b i) (b j)) =
      fun z'' => coordMetric1 h x₀ z'' (b j) (b i) := funext fun _ => h.symm _ _ _
  simp only [metJ2, e]

/-- Symmetry of second derivatives of the metric coefficients. -/
lemma metJ2_comm (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) (a a' i j : Fin d) :
    metJ2 b h x₀ z a a' i j = metJ2 b h x₀ z a' a i j := by
  have hF := coordMetric1_contDiffAt h hh x₀ (b i) (b j) hz
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun z' => coordMetric1 h x₀ z' (b i) (b j))) z :=
    (hF.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  simp only [metJ2]
  rw [fderiv_clm_apply (u := fun _ => b a') hdiff (differentiableAt_const _),
    fderiv_clm_apply (u := fun _ => b a) hdiff (differentiableAt_const _)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hF.isSymmSndFDerivAt (by simp) (b a) (b a')

lemma metJ0_contDiffOn (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h) (x₀ : M)
    (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun z => metJ0 b h x₀ z i j) (extChartAt I x₀).target :=
  fun _ hz => (coordMetric1_contDiffAt h hh x₀ (b i) (b j) hz).contDiffWithinAt

lemma metJ1_contDiffOn (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h) (x₀ : M)
    (a i j : Fin d) :
    ContDiffOn ℝ ∞ (fun z => metJ1 b h x₀ z a i j) (extChartAt I x₀).target :=
  ((metJ0_contDiffOn b h hh x₀ i j).fderiv_of_isOpen (isOpen_extChartAt_target x₀)
    (by simp)).clm_apply contDiffOn_const

lemma metJ2_contDiffOn (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (hh : SmoothMetric h) (x₀ : M)
    (a a' i j : Fin d) :
    ContDiffOn ℝ ∞ (fun z => metJ2 b h x₀ z a a' i j) (extChartAt I x₀).target :=
  ((metJ1_contDiffOn b h hh x₀ a' i j).fderiv_of_isOpen (isOpen_extChartAt_target x₀)
    (by simp)).clm_apply contDiffOn_const

lemma metJ0_det_ne_zero (b : Module.Basis (Fin d) ℝ E)
    (h : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    (Matrix.of (metJ0 b h x₀ z)).det ≠ 0 := by
  have hq : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa using (extChartAt I x₀).map_target hz
  set e := frameBasis (I := I) b x₀ _ hq
  have he : ∀ i, e i = frameMap I x₀ ((extChartAt I x₀).symm z) (b i) :=
    frameBasis_apply b x₀ _ hq
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := ContinuousLinearMap.toLinearMap₁₂
    (h.inner ((extChartAt I x₀).symm z))
  have hgram : (Matrix.of fun a c => B (e a) (e c)) = Matrix.of (metJ0 b h x₀ z) := by
    ext a c
    rw [Matrix.of_apply, Matrix.of_apply, he a, he c]
    rfl
  rw [← hgram]
  exact (gram_posDef e B (fun v w => h.symm _ v w) (fun v hv => h.pos _ v hv)).det_pos.ne'

lemma fldJ0_contDiffOn (b : Module.Basis (Fin d) ℝ E) (x₀ : M) (W : Fields I M) (r : Fin d) :
    ContDiffOn ℝ ∞ (fun z => fldJ0 b x₀ W z r) (extChartAt I x₀).target := by
  have hW : ContDiffOn ℝ ∞ (chartVector x₀ W) (extChartAt I x₀).target :=
    fun _ hz => (chartVector_contDiffAt x₀ W hz).contDiffWithinAt
  exact (LinearMap.toContinuousLinearMap (b.coord r)).contDiff.comp_contDiffOn hW

lemma fldJ1_contDiffOn (b : Module.Basis (Fin d) ℝ E) (x₀ : M) (W : Fields I M) (j r : Fin d) :
    ContDiffOn ℝ ∞ (fun z => fldJ1 b x₀ W z j r) (extChartAt I x₀).target := by
  have hW : ContDiffOn ℝ ∞ (chartVector x₀ W) (extChartAt I x₀).target :=
    fun _ hz => (chartVector_contDiffAt x₀ W hz).contDiffWithinAt
  have hD := (hW.fderiv_of_isOpen (m := ∞) (isOpen_extChartAt_target x₀) (by simp)).clm_apply
    (contDiffOn_const (c := b j))
  exact (LinearMap.toContinuousLinearMap (b.coord r)).contDiff.comp_contDiffOn hD

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF
