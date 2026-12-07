import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientLocal
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.TensorNorm
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Coord

/-!
# Coordinate realization of the scalar gradient

Adapted from the same-tree o083/x0300 GradFlow development.

The local step `GradLocal.local_gradient_max` is realized in the local ring of a chart
(`ricci_pinching.Coord`), with the chart basis orthonormal at the point.
-/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] {n : ℕ}

namespace GradFlow

/-! ### Metric traces in an orthonormal frame -/

theorem trOf_frame (G B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (b e : Module.Basis (Fin n) ℝ E)
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0)
    (hG : (Matrix.of fun i j => G (b i) (b j)).det ≠ 0) :
    trOf (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j) (fun i j => B (b i) (b j)) =
      ∑ i, B (e i) (e i) := by
  rw [trOf_basis b e G B hG]
  have h1 : (Matrix.of fun a c => G (e a) (e c)) = 1 := by
    ext a c; simp only [Matrix.of_apply, he, Matrix.one_apply]
  rw [h1, inv_one]
  simp [trOf, Matrix.one_apply]

theorem sqOf_frame (G B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (b e : Module.Basis (Fin n) ℝ E)
    (he : ∀ i j, G (e i) (e j) = if i = j then 1 else 0)
    (hG : (Matrix.of fun i j => G (b i) (b j)).det ≠ 0) :
    sqOf (fun i j => (Matrix.of fun a c => G (b a) (b c))⁻¹ i j) (fun i j => B (b i) (b j)) =
      ∑ i, ∑ j, B (e i) (e j) ^ 2 := by
  rw [sqOf_basis b e G B hG]
  have h1 : (Matrix.of fun a c => G (e a) (e c)) = 1 := by
    ext a c; simp only [Matrix.of_apply, he, Matrix.one_apply]
  rw [h1, inv_one]
  simp [sqOf, Matrix.one_apply, pow_two]

/-! ### Orthonormal frames indexed by `Fin n` -/

section Frames

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A frame orthonormal for `g` at `x`, indexed by `Fin n`, as a basis of the model space. -/
noncomputable def onBasis (hdim : Module.finrank ℝ E = n)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) : Module.Basis (Fin n) ℝ E :=
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)).toBasis

theorem onBasis_orthonormal (hdim : Module.finrank ℝ E = n)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) (i j : Fin n) :
    g.inner x (onBasis (I := I) hdim g x i) (onBasis (I := I) hdim g x j) =
      if i = j then 1 else 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have h := ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)).inner_eq_ite i j
  simp only [onBasis, OrthonormalBasis.coe_toBasis]
  exact h

/-- Reindexing a `Fin n` frame to the index type `Fin (finrank ℝ E)`. -/
theorem frame_reindex (hdim : Module.finrank ℝ E = n)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) (e : Fin n → E)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (e (finCongr hdim i)) (e (finCongr hdim j)) = if i = j then 1 else 0 := by
  intro i j
  rw [he]
  simp only [EmbeddingLike.apply_eq_iff_eq]

theorem sum_finCongr (hdim : Module.finrank ℝ E = n) (f : Fin n → ℝ) :
    ∑ i : Fin (Module.finrank ℝ E), f (finCongr hdim i) = ∑ i, f i :=
  Fintype.sum_equiv (finCongr hdim) _ _ fun _ => rfl

theorem scalarTrace_frame (hdim : Module.finrank ℝ E = n)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) (e : Fin n → E)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    scalarTrace g R x = ∑ i, ricInt R x (e i) (e i) := by
  rw [scalarTrace_eq_sum g R x (fun i => e (finCongr hdim i)) (frame_reindex hdim g x e he)]
  exact sum_finCongr hdim (fun i => ricInt R x (e i) (e i))

theorem tensorNormSq_frame (hdim : Module.finrank ℝ E = n)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (e : Fin n → E)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    tensorNormSq (I := I) g x B = ∑ i, ∑ j, B (e i) (e j) ^ 2 := by
  rw [tensorNormSq_eq_sum (I := I) g x B (fun i => e (finCongr hdim i))
    (frame_reindex hdim g x e he)]
  rw [sum_finCongr hdim (fun i => ∑ j : Fin (Module.finrank ℝ E),
    B (e i) (e (finCongr hdim j)) ^ 2)]
  exact Finset.sum_congr rfl fun i _ => sum_finCongr hdim (fun j => B (e i) (e j) ^ 2)

theorem covectorNormSq_frame (hdim : Module.finrank ℝ E = n)
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (l : E →ₗ[ℝ] ℝ) (e : Fin n → E)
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

theorem scalB_eq_scalarTrace (hdim : Module.finrank ℝ E = n) (b : Module.Basis (Fin n) ℝ E)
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

theorem ricSqB_eq_tensorNormSq (hdim : Module.finrank ℝ E = n) (b : Module.Basis (Fin n) ℝ E)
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
  simp only [sqOf, Matrix.one_apply, ricBil_apply]
  simp <;> ring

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
theorem ring_dScal_value (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = n) (x₀ : M)
    (b : Module.Basis (Fin n) ℝ E) (q : domO I T x₀) (k : Fin n) :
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
theorem ring_gradDot_value (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = n) (x₀ : M)
    (b : Module.Basis (Fin n) ℝ E) (q : domO I T x₀) :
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
    + (512 * Module.finrank ℝ E : ℝ) * (scalarTrace (g t) (R t) x + K) * tracefreeRicciSq (g t) (R t) x
    - η * scalarTrace (g t) (R t) x ^ 3

theorem ring_scal_value (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = n) (x₀ : M)
    (b : Module.Basis (Fin n) ℝ E) (q : domO I T x₀) :
    evAt (domO I T x₀) q (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))
      = scalarTrace (g q.1.1) (R q.1.1) ((extChartAt I x₀).symm q.1.2) := by
  rw [evAt_apply, scalRing_apply, scalB_eq_scalarTrace hdim]

theorem ring_ricSq_value (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = n) (x₀ : M)
    (b : Module.Basis (Fin n) ℝ E) (q : domO I T x₀) :
    evAt (domO I T x₀) q
        (ricSq (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))
      = tensorNormSq (I := I) (g q.1.1) ((extChartAt I x₀).symm q.1.2)
          (ricBil (R q.1.1) ((extChartAt I x₀).symm q.1.2)) := by
  rw [evAt_apply, ricSqRing_apply, ricSqB_eq_tensorNormSq hdim]

set_option synthInstance.maxHeartbeats 400000 in
theorem ring_Ur_value (hn : 0 < n) (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = n) (x₀ : M)
    (b : Module.Basis (Fin n) ℝ E) (q : domO I T x₀) :
    evAt (domO I T x₀) q
        (GradLocal.Ur (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))
      = tracefreeRicciSq (g q.1.1) (R q.1.1) ((extChartAt I x₀).symm q.1.2) := by
  rw [GradLocal.Ur, map_sub, map_smul, map_pow, ring_ricSq_value hF hdim x₀ b q,
    ring_scal_value hF hdim x₀ b q, tracefreeRicciSq_decomposition _ _ (by omega : 0 < Module.finrank ℝ E), smul_eq_mul]
  rw [hdim]
  ring

set_option synthInstance.maxHeartbeats 400000 in
theorem ring_testF_value (hn : 0 < n) (hF : FlowHyp T g c R) (hdim : Module.finrank ℝ E = n) (x₀ : M)
    (b : Module.Basis (Fin n) ℝ E) (K η : ℝ) (q : domO I T x₀) :
    evAt (domO I T x₀) q
        (GradLocal.Fr (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) K η)
      = testF (I := I) g R K η q.1.1 ((extChartAt I x₀).symm q.1.2) := by
  rw [GradLocal.Fr, map_sub, map_add, map_smul, map_smul, map_mul, map_add, map_pow,
    ring_gradDot_value hF hdim x₀ b q, ring_scal_value hF hdim x₀ b q,
    ring_Ur_value hn hF hdim x₀ b q, AlgHom.commutes, testF, smul_eq_mul, smul_eq_mul]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [hdim]
  ring


end RingValues
end GradFlow
end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
