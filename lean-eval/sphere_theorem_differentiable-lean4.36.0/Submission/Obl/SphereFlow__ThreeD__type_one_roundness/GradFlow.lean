import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GradLocal
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GradientReduction
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Coord

/-!
# Hamilton's gradient estimate for the flow

The local step `GradLocal.local_gradient_max` is realized in the local ring of a chart
(`ricci_pinching.Coord`), with the chart basis orthonormal at the point.
-/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

namespace GradFlow

/-! ### Metric traces in an orthonormal frame -/

theorem trOf_frame (G B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (b e : Module.Basis (Fin 3) ℝ E)
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0)
    (hG : (Matrix.of fun i j => G (b i) (b j)).det ≠ 0) :
    trOf (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j) (fun i j => B (b i) (b j)) =
      ∑ i, B (e i) (e i) := by
  rw [trOf_basis b e G B hG]
  have h1 : (Matrix.of fun a c => G (e a) (e c)) = 1 := by
    ext a c; simp only [Matrix.of_apply, he, Matrix.one_apply]
  rw [h1, inv_one]
  simp [trOf, Matrix.one_apply]

theorem sqOf_frame (G B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (b e : Module.Basis (Fin 3) ℝ E)
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0)
    (hG : (Matrix.of fun i j => G (b i) (b j)).det ≠ 0) :
    sqOf (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j) (fun i j => B (b i) (b j)) =
      ∑ i, ∑ j, B (e i) (e j) ^ 2 := by
  rw [sqOf_basis b e G B hG]
  have h1 : (Matrix.of fun a c => G (e a) (e c)) = 1 := by
    ext a c; simp only [Matrix.of_apply, he, Matrix.one_apply]
  rw [h1, inv_one]
  simp [sqOf, Matrix.one_apply, Fin.sum_univ_three]
  ring

/-! ### Orthonormal frames indexed by `Fin 3` -/

section Frames

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A frame orthonormal for `g` at `x`, indexed by `Fin 3`, as a basis of the model space. -/
noncomputable def onBasis (hdim : Module.finrank ℝ E = 3)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) : Module.Basis (Fin 3) ℝ E :=
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)).toBasis

theorem onBasis_orthonormal (hdim : Module.finrank ℝ E = 3)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) (i j : Fin 3) :
    g.inner x (onBasis (I := I) hdim g x i) (onBasis (I := I) hdim g x j) =
      if i = j then 1 else 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have h := ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)).inner_eq_ite i j
  simp only [onBasis, OrthonormalBasis.coe_toBasis]
  exact h

/-- Reindexing a `Fin 3` frame to the index type `Fin (finrank ℝ E)`. -/
theorem frame_reindex (hdim : Module.finrank ℝ E = 3)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) (e : Fin 3 → E)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (e (finCongr hdim i)) (e (finCongr hdim j)) = if i = j then 1 else 0 := by
  intro i j
  rw [he]
  simp only [EmbeddingLike.apply_eq_iff_eq]

theorem sum_finCongr (hdim : Module.finrank ℝ E = 3) (f : Fin 3 → ℝ) :
    ∑ i : Fin (Module.finrank ℝ E), f (finCongr hdim i) = ∑ i, f i :=
  Fintype.sum_equiv (finCongr hdim) _ _ fun _ => rfl

theorem scalarTrace_frame (hdim : Module.finrank ℝ E = 3)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) (e : Fin 3 → E)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    scalarTrace g R x = ∑ i, ricInt R x (e i) (e i) := by
  rw [scalarTrace_eq_sum g R x (fun i => e (finCongr hdim i)) (frame_reindex hdim g x e he)]
  exact sum_finCongr hdim (fun i => ricInt R x (e i) (e i))

theorem tensorNormSq_frame (hdim : Module.finrank ℝ E = 3)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (e : Fin 3 → E)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    tensorNormSq (I := I) g x B = ∑ i, ∑ j, B (e i) (e j) ^ 2 := by
  rw [tensorNormSq_eq_sum (I := I) g x B (fun i => e (finCongr hdim i))
    (frame_reindex hdim g x e he)]
  rw [sum_finCongr hdim (fun i => ∑ j : Fin (Module.finrank ℝ E),
    B (e i) (e (finCongr hdim j)) ^ 2)]
  exact Finset.sum_congr rfl fun i _ => sum_finCongr hdim (fun j => B (e i) (e j) ^ 2)

theorem covectorNormSq_frame (hdim : Module.finrank ℝ E = 3)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (l : E →ₗ[ℝ] ℝ) (e : Fin 3 → E)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    covectorNormSq (I := I) g x l = ∑ i, l (e i) ^ 2 := by
  rw [covectorNormSq_eq_sum (I := I) g x l (fun i => e (finCongr hdim i))
    (frame_reindex hdim g x e he)]
  exact sum_finCongr hdim (fun i => l (e i) ^ 2)

end Frames

/-! ### The quantities of `ricci_pinching.Coord` are the intrinsic ones -/

section CoordBridge

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

theorem scalB_eq_scalarTrace (hdim : Module.finrank ℝ E = 3) (b : Module.Basis (Fin 3) ℝ E)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (t : ℝ) (x : M) :
    scalB b g R t x = scalarTrace (g t) (R t) x := by
  set e := onBasis (I := I) hdim (g t) x with he
  have hon : ∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0 :=
    onBasis_orthonormal (I := I) hdim (g t) x
  rw [scalB_eq_basis b g R t x e, scalarTrace_frame hdim (g t) (R t) x e hon]
  have h1 : (Matrix.of fun a c => (g t).inner x (e a) (e c)) = 1 := by
    ext a c; rw [Matrix.of_apply, Matrix.one_apply]; exact hon a c
  rw [h1, inv_one]
  simp [trOf, Matrix.one_apply]

theorem ricSqB_eq_tensorNormSq (hdim : Module.finrank ℝ E = 3) (b : Module.Basis (Fin 3) ℝ E)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (t : ℝ) (x : M) :
    ricSqB b g R t x = tensorNormSq (I := I) (g t) x (ricBil (R t) x) := by
  set e := onBasis (I := I) hdim (g t) x with he
  have hon : ∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0 :=
    onBasis_orthonormal (I := I) hdim (g t) x
  rw [ricSqB_eq_basis b g R t x e, tensorNormSq_frame hdim (g t) x _ e hon]
  have h1 : (Matrix.of fun a c => (g t).inner x (e a) (e c)) = 1 := by
    ext a c; rw [Matrix.of_apply, Matrix.one_apply]; exact hon a c
  rw [h1, inv_one]
  simp only [sqOf, Matrix.one_apply, Fin.sum_univ_three, ricBil_apply]
  simp
  ring

end CoordBridge

/-! ### Values of the local ring elements -/

section RingValues

open LocAlg

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- The spatial derivatives of the ring scalar curvature are the intrinsic derivatives on the
coordinate frame. -/
theorem ring_dScal_value (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = 3) (x₀ : M)
    (b : Module.Basis (Fin 3) ℝ E) (q : domO I T x₀) (k : Fin 3) :
    evAt (domO I T x₀) q (dS b x₀ k
        (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))) =
      mvfderiv I (scalarTrace (g q.1.1) (R q.1.1)) ((extChartAt I x₀).symm q.1.2)
        (frameMap I x₀ ((extChartAt I x₀).symm q.1.2) (b k)) := by
  obtain ⟨⟨t, y⟩, hq⟩ := q
  have ht : t ∈ Ioo 0 T := hq.1
  have hy : y ∈ (extChartAt I x₀).target := hq.2
  set z := (extChartAt I x₀).symm y with hzdef
  have hz : z ∈ (chartAt H x₀).source := mem_source_of_mem_target hy
  have hyz : extChartAt I x₀ z = y := (extChartAt I x₀).right_inv hy
  set Sr := scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) with hSr
  have hW : IsOpen (domO I T x₀) := isOpen_domO x₀
  set f₁ := extU (domO I T x₀) (Sr : domO I T x₀ → ℝ) with hf₁
  have hdiff : DifferentiableAt ℝ f₁ (t, y) := smooth_differentiableAt hW Sr.2 hq
  have hval : ∀ p ∈ domO I T x₀, f₁ p =
      scalarTrace (g p.1) (R p.1) ((extChartAt I x₀).symm p.2) := by
    intro p hp
    rw [hf₁, extU_apply_mem Sr hp, hSr, scalRing_apply b hF x₀ ⟨p, hp⟩,
      scalB_eq_scalarTrace hdim]
  set fS : E → ℝ := fun y' => scalarTrace (g t) (R t) ((extChartAt I x₀).symm y') with hfS
  have hslice : (fun y' => f₁ (t, y')) =ᶠ[𝓝 y] fS := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with y' hy'
    exact hval (t, y') ⟨ht, hy'⟩
  have hι : HasFDerivAt (fun y' : E => ((t, y') : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have hcomp : HasFDerivAt (fun y' => f₁ (t, y'))
      ((fderiv ℝ f₁ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    hdiff.hasFDerivAt.comp y hι
  have hfSd : HasFDerivAt fS ((fderiv ℝ f₁ (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    hcomp.congr_of_eventuallyEq hslice.symm
  have hloc : scalarTrace (g t) (R t) =ᶠ[𝓝 z] fS ∘ extChartAt I x₀ := by
    filter_upwards [(chartAt H x₀).open_source.mem_nhds hz] with z' hz'
    simp only [Function.comp, hfS]
    rw [(extChartAt I x₀).left_inv (by simpa using hz')]
  have hdS : DifferentiableAt ℝ fS (extChartAt I x₀ z) := by
    rw [hyz]; exact hfSd.differentiableAt
  have hcrl := crl_mvfderiv_frame hz hdS hloc (b k)
  show evAt (domO I T x₀) ⟨(t, y), hq⟩ (dDer hW ((0 : ℝ), b k) Sr) = _
  rw [evAt_dDer_eq_fderiv hW _ Sr ⟨(t, y), hq⟩]
  dsimp only
  rw [hcrl, hyz, hfSd.fderiv]
  rfl

/-- The ring `|∇S|²` is the intrinsic squared gradient of the scalar curvature. -/
theorem ring_gradDot_value (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = 3) (x₀ : M)
    (b : Module.Basis (Fin 3) ℝ E) (q : domO I T x₀) :
    evAt (domO I T x₀) q (GradRing.gradDot (fun k => ⇑(dS (T := T) b x₀ k)) (pRing b hF x₀)
        (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))
        (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))) =
      scalarGradientSq (I := I) (g q.1.1) (scalarTrace (g q.1.1) (R q.1.1))
        ((extChartAt I x₀).symm q.1.2) := by
  obtain ⟨⟨t, y⟩, hq⟩ := q
  have hy : y ∈ (extChartAt I x₀).target := hq.2
  set z := (extChartAt I x₀).symm y with hzdef
  have hz : z ∈ (chartAt H x₀).source := mem_source_of_mem_target hy
  have hyz : extChartAt I x₀ z = y := (extChartAt I x₀).right_inv hy
  set l := mvfderiv I (scalarTrace (g t) (R t)) z with hl
  set f := frameBasis (I := I) b x₀ z hz with hfdef
  have hD : ∀ k, evAt (domO I T x₀) ⟨(t, y), hq⟩ (dS b x₀ k
      (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))) = l (f k) := by
    intro k
    rw [ring_dScal_value hF hdim x₀ b ⟨(t, y), hq⟩ k, hfdef, frameBasis_apply]
  have hPv : ∀ i j, evAt (domO I T x₀) ⟨(t, y), hq⟩ (pRing b hF x₀ i j) =
      (Matrix.of fun a c => bil (E := E) ((g t).inner z) (f a) (f c))⁻¹ i j := by
    intro i j
    rw [evAt_apply, pRing_apply]
    have hgram : (Matrix.of fun a c => gco b g x₀ a c (t, y)) =
        Matrix.of fun a c => bil (E := E) ((g t).inner z) (f a) (f c) := by
      ext a c
      rw [Matrix.of_apply, Matrix.of_apply, ← hyz, gco_eq_frame b g x₀ t hz a c]
      rfl
    show (Matrix.of fun a c => gco b g x₀ a c (t, y))⁻¹ i j = _
    rw [hgram]
  have hG : (Matrix.of fun i j => bil (E := E) ((g t).inner z) (f i) (f j)).det ≠ 0 :=
    (gram_posDef f (bil (E := E) ((g t).inner z)) (fun v w => (g t).symm z v w)
      (fun v hv => (g t).pos z v hv)).det_pos.ne'
  set e := onBasis (I := I) hdim (g t) z with he
  have hon : ∀ i j, (g t).inner z (e i) (e j) = if i = j then 1 else 0 :=
    onBasis_orthonormal (I := I) hdim (g t) z
  have htr := trOf_frame (bil (E := E) ((g t).inner z)) (covectorProduct l.toLinearMap l.toLinearMap)
    f e (fun i j => by rw [bil_apply]; exact hon i j) hG
  have hcp : ∀ v w : E, covectorProduct (E := E) l.toLinearMap l.toLinearMap v w = l v * l w :=
    fun v w => rfl
  simp only [trOf, hcp] at htr
  simp only [GradRing.gradDot, map_sum, map_mul, hD, hPv]
  rw [scalarGradientSq, covectorNormSq_frame hdim (g t) z _ e hon]
  calc ∑ x, ∑ y, (Matrix.of fun a c => bil (E := E) ((g t).inner z) (f a) (f c))⁻¹ x y
          * l (f x) * l (f y)
        = ∑ x, ∑ y, (Matrix.of fun a c => bil (E := E) ((g t).inner z) (f a) (f c))⁻¹ x y
          * (l (f x) * l (f y)) := by simp only [mul_assoc]
    _ = ∑ i, l (e i) * l (e i) := htr
    _ = _ := by simp only [sq]; rfl

/-- Hamilton's test function on the flow. -/
noncomputable def testF (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (K η : ℝ) (t : ℝ) (x : M) : ℝ :=
  scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x
    + 1240 * (scalarTrace (g t) (R t) x + K) * tracefreeRicciSq (g t) (R t) x
    - η * scalarTrace (g t) (R t) x ^ 3

theorem ring_scal_value (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = 3) (x₀ : M)
    (b : Module.Basis (Fin 3) ℝ E) (q : domO I T x₀) :
    evAt (domO I T x₀) q (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))
      = scalarTrace (g q.1.1) (R q.1.1) ((extChartAt I x₀).symm q.1.2) := by
  rw [evAt_apply, scalRing_apply, scalB_eq_scalarTrace hdim]

theorem ring_ricSq_value (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = 3) (x₀ : M)
    (b : Module.Basis (Fin 3) ℝ E) (q : domO I T x₀) :
    evAt (domO I T x₀) q
        (ricSq (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))
      = tensorNormSq (I := I) (g q.1.1) ((extChartAt I x₀).symm q.1.2)
          (ricBil (R q.1.1) ((extChartAt I x₀).symm q.1.2)) := by
  rw [evAt_apply, ricSqRing_apply, ricSqB_eq_tensorNormSq hdim]

set_option synthInstance.maxHeartbeats 400000 in
theorem ring_Ur_value (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = 3) (x₀ : M)
    (b : Module.Basis (Fin 3) ℝ E) (q : domO I T x₀) :
    evAt (domO I T x₀) q
        (GradLocal.Ur (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))
      = tracefreeRicciSq (g q.1.1) (R q.1.1) ((extChartAt I x₀).symm q.1.2) := by
  rw [GradLocal.Ur, map_sub, map_smul, map_pow, ring_ricSq_value hF hdim x₀ b q,
    ring_scal_value hF hdim x₀ b q, tracefreeRicciSq_decomposition _ _ hdim, smul_eq_mul]
  ring

set_option synthInstance.maxHeartbeats 400000 in
theorem ring_testF_value (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = 3) (x₀ : M)
    (b : Module.Basis (Fin 3) ℝ E) (K η : ℝ) (q : domO I T x₀) :
    evAt (domO I T x₀) q
        (GradLocal.Fr (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) K η)
      = testF (I := I) g R K η q.1.1 ((extChartAt I x₀).symm q.1.2) := by
  rw [GradLocal.Fr, map_sub, map_add, map_smul, map_smul, map_mul, map_add, map_pow,
    ring_gradDot_value hF hdim x₀ b q, ring_scal_value hF hdim x₀ b q,
    ring_Ur_value hF hdim x₀ b q, AlgHom.commutes, testF, smul_eq_mul, smul_eq_mul]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

set_option maxHeartbeats 1000000 in
/-- The local step on the flow: at a spatial maximum of the test function at a time
`t ∈ (0, T)`, its time derivative is bounded by the reaction. -/
theorem flow_local_step (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = 3)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v))
    {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hη1 : η ≤ 1) {t : ℝ} (ht : t ∈ Ioo 0 T) (x₀ : M)
    (hshift : 1728 * tracefreeRicciSq (g t) (R t) x₀ ≤ (scalarTrace (g t) (R t) x₀ + K) ^ 2)
    (hmax : ∀ y, testF (I := I) g R K η t y ≤ testF (I := I) g R K η t x₀) :
    ∃ d, HasDerivAt (fun s => testF (I := I) g R K η s x₀) d t ∧
      d ≤ 1240 * (6 + 2) * (scalarTrace (g t) (R t) x₀ + K) * scalarTrace (g t) (R t) x₀
        * tracefreeRicciSq (g t) (R t) x₀ - 2 * η * scalarTrace (g t) (R t) x₀ ^ 4 := by
  have hxs : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxb : x₀ ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet :=
    mem_baseSet_of_mem_chart hxs
  set e := onBasis (I := I) hdim (g t) x₀ with he
  have hon : ∀ i j, (g t).inner x₀ (e i) (e j) = if i = j then 1 else 0 :=
    onBasis_orthonormal (I := I) hdim (g t) x₀
  let L := (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearEquivAt ℝ x₀ hxb
  let b : Module.Basis (Fin 3) ℝ E := e.map L.toLinearEquiv
  have hb : ∀ i, frameMap I x₀ x₀ (b i) = e i := by
    intro i
    have h1 : L (e i) =
        (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt ℝ x₀ (e i) :=
      congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ) _ hxb) (e i)
    simp only [b, Module.Basis.map_apply, frameMap]
    change (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ x₀ (L (e i)) = e i
    rw [h1]
    exact (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL_continuousLinearMapAt
      (R := ℝ) hxb (e i)
  have hW : IsOpen (domO I T x₀) := isOpen_domO x₀
  have hy₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hsy₀ : (extChartAt I x₀).symm (extChartAt I x₀ x₀) = x₀ := extChartAt_to_inv x₀
  have hp : (t, extChartAt I x₀ x₀) ∈ domO I T x₀ := ⟨ht, hy₀⟩
  set φ := evAt (domO I T x₀) ⟨(t, extChartAt I x₀ x₀), hp⟩ with hφ
  set Fr := GradLocal.Fr (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) K η
    with hFr
  have hFval : ∀ q : domO I T x₀, evAt (domO I T x₀) q Fr =
      testF (I := I) g R K η q.1.1 ((extChartAt I x₀).symm q.1.2) :=
    fun q => ring_testF_value hF hdim x₀ b K η q
  -- the chart basis is orthonormal at the point
  have hφg : ∀ i j, φ (gRing b hF x₀ i j) = if i = j then 1 else 0 := by
    intro i j
    rw [hφ, evAt_apply, gRing_apply]
    show gco b g x₀ i j (t, extChartAt I x₀ x₀) = _
    rw [gco_eq_frame b g x₀ t hxs i j, frameBasis_apply, frameBasis_apply, hb, hb]
    exact hon i j
  -- nonnegative Ricci at the point
  have hric : ∀ i j, φ (ricci (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀)
      (pRing b hF x₀) i j) = ricInt (R t) x₀ (e i) (e j) := by
    intro i j
    rw [hφ, evAt_apply, ricRing_apply b hF x₀ ⟨(t, extChartAt I x₀ x₀), hp⟩ i j]
    have h := ricInt_frame_T b hF x₀ (Ioo_subset_Ico_self ht) hxs i j
    rw [hb, hb] at h
    exact h.symm
  have hsym : ∀ i j, ricInt (R t) x₀ (e i) (e j) = ricInt (R t) x₀ (e j) (e i) := by
    intro i j
    rw [← hric, ← hric, ricci_symm_abstract (dS b x₀) (dS_comm b x₀) (gRing b hF x₀)
      (pRing b hF x₀) (gRing_symm b hF x₀) (pRing_symm b hF x₀) (gRing_mul_pRing b hF x₀)
      (pRing_mul_gRing b hF x₀) i j]
  have hpsd : GradPoint.PSD (fun i j => φ (ricci (fun k => ⇑(dS (T := T) b x₀ k))
      (gRing b hF x₀) (pRing b hF x₀) i j)) := by
    intro v
    simp only [hric]
    set w : E := ∑ i, v i • e i with hw
    have hsum : ∑ i, ∑ j, ricInt (R t) x₀ (e i) (e j) * v i * v j = ricBil (R t) x₀ w w := by
      simp only [hw, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        ricBil_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym i j]; ring
    rw [hsum, ricBil_apply]
    by_cases hw0 : w = 0
    · simp [hw0, ricInt]
    · exact (hpos t (Ioo_subset_Ico_self ht) x₀ w hw0).le
  -- the values at the point
  have hSφ : φ (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)) =
      scalarTrace (g t) (R t) x₀ := by
    rw [hφ, ring_scal_value hF hdim x₀ b]; dsimp only; rw [hsy₀]
  have hUφ : φ (GradLocal.Ur (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)) =
      tracefreeRicciSq (g t) (R t) x₀ := by
    rw [hφ, ring_Ur_value hF hdim x₀ b]; dsimp only; rw [hsy₀]
  -- the spatial maximum in the chart
  have hlocmax : IsLocalMax (fun y' => LocAlg.extU (domO I T x₀) (Fr : domO I T x₀ → ℝ) (t, y'))
      (extChartAt I x₀ x₀) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy₀] with y hy
    rw [extU_apply_mem Fr (show (t, y) ∈ domO I T x₀ from ⟨ht, hy⟩), extU_apply_mem Fr hp,
      ← evAt_apply, ← evAt_apply, hFval, hFval]
    dsimp only
    rw [hsy₀]
    exact hmax _
  have hPpd : (Matrix.of fun i j => φ (pRing b hF x₀ i j)).PosDef := by
    have h1 : (Matrix.of fun i j => φ (pRing b hF x₀ i j)) = 1 := by
      ext i j
      rw [Matrix.of_apply, GradLocal.phi_P (gRing b hF x₀) (pRing b hF x₀)
        (gRing_mul_pRing b hF x₀) φ hφg i j, Matrix.one_apply]
    rw [h1]; exact Matrix.PosDef.one
  have hlap : φ (lap (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) Fr) ≤ 0 :=
    lap_nonpos_of_isLocalMax_evAt hW (⇑b) (gRing b hF x₀) (pRing b hF x₀) Fr hp hlocmax hPpd
  have hshift' : 1728 * φ (GradLocal.Ur (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀)
      (pRing b hF x₀)) ≤ (φ (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀)
        (pRing b hF x₀)) + K) ^ 2 := by
    rw [hSφ, hUφ]; exact hshift
  have hloc := GradLocal.local_gradient_max (R := smoothAlg (domO I T x₀)) (dS b x₀) (dTm x₀)
    (dS_comm b x₀) (dTm_dS_comm b x₀)
    (gRing b hF x₀) (pRing b hF x₀) (gRing_symm b hF x₀) (pRing_symm b hF x₀)
    (gRing_mul_pRing b hF x₀) (pRing_mul_gRing b hF x₀) (gRing_flow b hF x₀) φ hφg K η hK hη
    hη1 (by convert hpsd using 0) (by convert hshift' using 0) (by convert hlap using 0)
  refine ⟨φ (dTm x₀ Fr), ?_, ?_⟩
  swap
  · rw [← hSφ, ← hUφ]
    convert hloc using 0
  have h1 := hasDerivAt_time_evAt hW Fr hp
  apply h1.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [extU_apply_mem Fr (show (s, extChartAt I x₀ x₀) ∈ domO I T x₀ from ⟨hs, hy₀⟩),
    ← evAt_apply, hFval]
  dsimp only
  rw [hsy₀]

end RingValues

/-! ### Hamilton's gradient estimate -/

section Global

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [Nonempty M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- Hamilton's gradient estimate `|∇S|² ≤ ε S³ + B` on `[0, T)`, for every `ε > 0`. -/
theorem gradient_additive (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = 3)
    {κ δ C : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        κ * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hsub : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
            C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ)) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico 0 T, ∀ x,
      scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x ≤
        η * scalarTrace (g t) (R t) x ^ 3 + B := by
  have hT : 0 < T := hF.pos
  have F : FlowGeometry T g c R :=
    ⟨hF.smooth, fun t ht => ⟨(hF.flow t ht).1, (hF.flow t ht).2.1, (hF.flow t ht).2.2.1,
      (hF.flow t ht).2.2.2.1⟩⟩
  have hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t :=
    fun t ht => (hF.flow t ht).2.2.2.2
  set S : ℝ → M → ℝ := fun t x => scalarTrace (g t) (R t) x with hSdef
  set U : ℝ → M → ℝ := fun t x => tracefreeRicciSq (g t) (R t) x with hUdef
  set G : ℝ → M → ℝ := fun t x => scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x
    with hGdef
  have hcS : ContinuousOn (fun p : ℝ × M => S p.1 p.2) (Ico 0 T ×ˢ univ) :=
    (F.scalar_smooth hT).continuousOn
  have hcU : ContinuousOn (fun p : ℝ × M => U p.1 p.2) (Ico 0 T ×ˢ univ) :=
    (F.tracefreeRicciSq_smooth hT hdim).continuousOn
  have hcG : ContinuousOn (fun p : ℝ × M => G p.1 p.2) (Ico 0 T ×ˢ univ) :=
    (F.scalarGradientSq_smooth hT).continuousOn
  have hS : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ S t x := fun t ht x =>
    (scalarTrace_pos (g t) (R t) (by omega) (hpos t ht) x).le
  have hU : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ U t x := fun t _ x => tracefreeRicciSq_nonneg (g t) (R t) x
  have hsmall := F.tracefreeRicciSq_additive hT hdim hev hκ hδ hpos hpinch hsub
  intro η hη
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεη : ε ≤ η := min_le_left _ _
  let s : Set (ℝ × M) := Ico 0 T ×ˢ univ
  have hsmall' : ∀ δ' : ℝ, 0 < δ' → ∃ B : ℝ, 0 ≤ B ∧
      ∀ p : s, U p.1.1 p.1.2 ≤ δ' * S p.1.1 p.1.2 ^ 2 + B := by
    intro δ' hδ'
    obtain ⟨B, hB, hb⟩ := hsmall δ' hδ'
    exact ⟨B, hB, fun p => hb _ p.2.1 _⟩
  obtain ⟨K, hK, hk⟩ := hamilton_shift
    (fun p : s => S p.1.1 p.1.2) (fun p : s => U p.1.1 p.1.2)
    (fun p => hS _ p.2.1 _) hsmall'
  obtain ⟨D, hD, hd⟩ := hamilton_reaction_bound
    (fun p : s => S p.1.1 p.1.2) (fun p : s => U p.1.1 p.1.2)
    (fun p => hS _ p.2.1 _) (fun p => hU _ p.2.1 _) hsmall'
    (L := 1240 * (6 + 2)) (K := K) (η := ε) (by positivity) hK hε
  set Ft : ℝ → M → ℝ := fun t x => testF (I := I) g R K ε t x with hFt
  have hcF : ContinuousOn (fun p : ℝ × M => Ft p.1 p.2) s :=
    (hcG.add ((continuousOn_const.mul (hcS.add continuousOn_const)).mul hcU)).sub
      (continuousOn_const.mul (hcS.pow 3))
  have hcF0 : Continuous (Ft 0) := by
    have hc := hcF.comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := (univ : Set M)))
      (fun x _ => show ((0 : ℝ), x) ∈ s from ⟨⟨le_rfl, hT⟩, mem_univ _⟩)
    exact continuousOn_univ.mp hc
  obtain ⟨A, hA⟩ := isCompact_univ.bddAbove_image hcF0.continuousOn
  have hA' : ∀ x, Ft 0 x ≤ A := fun x => hA ⟨x, mem_univ _, rfl⟩
  refine ⟨max 0 A + D * T, by positivity, ?_⟩
  intro t ht x
  have hinterval : Icc 0 t ×ˢ (univ : Set M) ⊆ s := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    exact ⟨⟨hr.1, hr.2.trans_lt ht.2⟩, hy⟩
  have hFb : Ft t x ≤ A + D * t := by
    have h := compact_linear_upper Ft ht.1 (hcF.mono hinterval) (c := -D)
      (A := A) ?_ hA' x
    · simpa only [neg_mul, sub_zero, sub_neg_eq_add] using h
    · intro r hr y hmax
      have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_lt ht.2⟩
      have hrT' : r ∈ Ico 0 T := ⟨hr.1.le, hrT.2⟩
      have hshift := hk ⟨(r, y), ⟨hrT', mem_univ _⟩⟩
      have hreact := hd ⟨(r, y), ⟨hrT', mem_univ _⟩⟩
      obtain ⟨d, hder, hdle⟩ := flow_local_step hF hdim hpos hK hε hε1 hrT y hshift hmax
      refine ⟨d, hder.hasDerivWithinAt, ?_⟩
      dsimp only at hreact
      linarith
  have hnonneg : 0 ≤ 1240 * (S t x + K) * U t x := by
    have := hS t ht x
    have := hU t ht x
    positivity
  have hpower : ε * S t x ^ 3 ≤ η * S t x ^ 3 :=
    mul_le_mul_of_nonneg_right hεη (pow_nonneg (hS t ht x) _)
  have htime : D * t ≤ D * T := mul_le_mul_of_nonneg_left ht.2.le hD
  simp only [hFt, testF] at hFb
  have hnn : 0 ≤ 1240 * (scalarTrace (g t) (R t) x + K) * tracefreeRicciSq (g t) (R t) x :=
    hnonneg
  linarith [le_max_right (0 : ℝ) A]

end Global

end GradFlow

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
