import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.FiniteEvolution

/-! The scalar evolution inequality at a spatial maximum: `∂ₜ S ≤ 2 |Ric|²`, with `|Ric|²`
computed in a frame orthonormal at the point. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The scalar trace computed in any basis of the model space. -/
theorem scalarTrace_eq_Sint (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (s : ℝ) (z : M) :
    scalarTrace (g s) (R s) z = Sint b g R s z := by
  have hdet := (gram_posDef (Module.finBasis ℝ E) (bil (E := E) ((g s).inner z))
    (fun v w => (g s).symm z v w) (fun v hv => (g s).pos z v hv)).det_pos.ne'
  exact traceForm_eq_basis (Module.finBasis ℝ E) b (bil (E := E) ((g s).inner z))
    (ricBil (R s) z) hdet

variable {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- The spatial partial derivatives vanish at a spatial local maximum. -/
theorem pd_eq_zero_of_isLocalMax {U : Set E} (hU : IsOpen U) {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ici 0 ×ˢ U)) {t : ℝ} (ht : 0 < t) {y : E} (hy : y ∈ U)
    (hmax : IsLocalMax (fun y' => f (t, y')) y) (w : E) :
    pd (Ici 0 ×ˢ U) ((0 : ℝ), w) f (t, y) = 0 := by
  rw [pd_space_eq hU ht.le hy (hf.differentiableOn (by simp) _ ⟨ht.le, hy⟩) w,
    hmax.fderiv_eq_zero]
  rfl

/-- At a spatial local maximum the Hessian, paired with any vector, is nonpositive. -/
theorem hessian_nonpos_of_isLocalMax {n : ℕ} {U : Set E} (hU : IsOpen U) (b : Fin n → E)
    {f : ℝ × E → ℝ} (hf : ContDiffOn ℝ ∞ f (Ici 0 ×ˢ U)) {t : ℝ} (ht : 0 < t) {y : E}
    (hy : y ∈ U) (hmax : IsLocalMax (fun y' => f (t, y')) y) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      -pd (Ici 0 ×ˢ U) ((0 : ℝ), b i) (pd (Ici 0 ×ˢ U) ((0 : ℝ), b j) f) (t, y) := by
  have hs : UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ U) := (uniqueDiffOn_Ici 0).prod hU.uniqueDiffOn
  have hneg : ContDiffOn ℝ ∞ (fun p => -f p) (Ici 0 ×ˢ U) := hf.neg
  have hmin : IsLocalMin (fun y' => (fun p => -f p) (t, y')) y := hmax.neg
  have h := hessian_nonneg_of_isLocalMin hU b hneg ht hy hmin c
  have hpd1 : ∀ j, pd (Ici 0 ×ˢ U) ((0 : ℝ), b j) (fun p => -f p) =ᶠ[𝓝[Ici 0 ×ˢ U] (t, y)]
      -(pd (Ici 0 ×ˢ U) ((0 : ℝ), b j) f) := by
    intro j
    filter_upwards [self_mem_nhdsWithin] with p hp
    change fderivWithin ℝ (-f) (Ici 0 ×ˢ U) p ((0 : ℝ), b j) =
      -(fderivWithin ℝ f (Ici 0 ×ˢ U) p ((0 : ℝ), b j))
    rw [fderivWithin_neg (hs p hp)]
    rfl
  have hpd2 : ∀ i j, pd (Ici 0 ×ˢ U) ((0 : ℝ), b i) (pd (Ici 0 ×ˢ U) ((0 : ℝ), b j)
      (fun p => -f p)) (t, y) =
      -pd (Ici 0 ×ˢ U) ((0 : ℝ), b i) (pd (Ici 0 ×ˢ U) ((0 : ℝ), b j) f) (t, y) := by
    intro i j
    have hmem : (t, y) ∈ Ici (0 : ℝ) ×ˢ U := ⟨ht.le, hy⟩
    have e1 : fderivWithin ℝ (pd (Ici 0 ×ˢ U) ((0 : ℝ), b j) (fun p => -f p)) (Ici 0 ×ˢ U)
        (t, y) = fderivWithin ℝ (-(pd (Ici 0 ×ˢ U) ((0 : ℝ), b j) f)) (Ici 0 ×ˢ U) (t, y) :=
      Filter.EventuallyEq.fderivWithin_eq (hpd1 j) ((hpd1 j).self_of_nhdsWithin hmem)
    change fderivWithin ℝ (pd (Ici 0 ×ˢ U) ((0 : ℝ), b j) (fun p => -f p)) (Ici 0 ×ˢ U)
        (t, y) ((0 : ℝ), b i) =
      -(fderivWithin ℝ (pd (Ici 0 ×ˢ U) ((0 : ℝ), b j) f) (Ici 0 ×ˢ U) (t, y) ((0 : ℝ), b i))
    rw [e1, fderivWithin_neg (hs _ hmem)]
    rfl
  simpa only [hpd2] using h

/-- At a spatial maximum, the scaled time derivative of the scalar trace is at most twice the
squared Ricci form in a frame orthonormal at the point. -/
theorem IciGeometry.scalar_maximum
    (F : IciGeometry g c R) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hev : ∀ t, 0 ≤ t → ∀ x (v : TangentSpace I x), ∃ d,
      HasDerivWithinAt (fun s => (g s).inner x v v) d (Ici 0) t ∧
        a t * d = -2 * LinearMap.trace ℝ E (((R t x).flip v).flip v))
    {t : ℝ} (ht : 0 < t) (x : M)
    (hmax : ∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x)
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (he : ∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0) :
    (∃ d, HasDerivAt (fun s => scalarTrace (g s) (R s) x) d t ∧
      a t * d ≤ 2 * ∑ i, ∑ j, ricInt (R t) x (e i) (e j) ^ 2) ∧
    ∀ i j, ricInt (R t) x (e i) (e j) = ricInt (R t) x (e j) (e i) := by
  have hxs : x ∈ (chartAt H x).source := mem_chart_source H x
  have hxb : x ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet :=
    mem_baseSet_of_mem_chart hxs
  let L := (trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearEquivAt ℝ x hxb
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := e.map L.toLinearEquiv
  have hb : ∀ i, frameMap I x x (b i) = e i := by
    intro i
    have h1 : L (e i) =
        (trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearMapAt ℝ x (e i) :=
      congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ) _ hxb) (e i)
    simp only [b, Module.Basis.map_apply, frameMap]
    change (trivializationAt E (TangentSpace I : M → Type _) x).symmL ℝ x (L (e i)) = e i
    rw [h1]
    exact (trivializationAt E (TangentSpace I : M → Type _) x).symmL_continuousLinearMapAt
      (R := ℝ) hxb (e i)
  let G := gco b g x
  let D := Dco I b x
  let f := scal D G (invMat G)
  let y₀ := extChartAt I x x
  have hy₀ : y₀ ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hfs : ContDiffOn ℝ ∞ f (dom I x) := Sco_contDiffOn b g F.smooth x
  have hS (s : ℝ) (hs : 0 ≤ s) {z : M} (hz : z ∈ (chartAt H x).source) :
      scalarTrace (g s) (R s) z = f (s, extChartAt I x z) := by
    rw [scalarTrace_eq_Sint b g R s z]
    exact Sint_eq b g F.smooth c R F.regular F.torsion F.compatible F.curvature x hs hz
  have hSx : scalarTrace (g t) (R t) x = f (t, y₀) := hS t ht.le hxs
  have hlocal : IsLocalMax (fun y => f (t, y)) y₀ := by
    filter_upwards [(isOpen_target x).mem_nhds hy₀] with y hy
    have hyx := (extChartAt I x).right_inv hy
    have hz := hS t ht.le (mem_source_of_mem_target hy)
    rw [hyx] at hz
    rw [← hSx, ← hz]
    exact hmax _
  have hp : dom I x ∈ 𝓝 (t, y₀) :=
    prod_mem_nhds (Ici_mem_nhds ht) ((isOpen_target x).mem_nhds hy₀)
  have hevolution : a t * pd (dom I x) ((1 : ℝ), (0 : E)) f (t, y₀) =
      lap D G (invMat G) f (t, y₀) + 2 * ricSq D G (invMat G) (t, y₀) :=
    scalar_evolution_at_rescaled (dom I x) (t, y₀) hp b G (fun p => a p.1)
      (gco_contDiffOn b g F.smooth x) (ha.comp contDiff_fst).contDiffOn
      (fun i j p _ => gco_symm b g x i j p) (det_ne_zero_dom b g x)
      (fun i p hp => pd_time_only a ha x (b i) hp.1 hp.2)
      (F.coordinate_flow a hev b x)
  have hric : ∀ i j, ricci D G (invMat G) i j (t, y₀) = ricInt (R t) x (e i) (e j) := by
    intro i j
    have h := ricInt_frame b g F.smooth c R F.regular F.torsion F.compatible F.curvature
      x ht.le hxs i j
    rw [hb, hb] at h
    exact h.symm
  refine ⟨⟨pd (dom I x) ((1 : ℝ), (0 : E)) f (t, y₀), ?_, ?_⟩, ?_⟩
  · apply (hasDerivAt_time (isOpen_target x) hfs ht hy₀).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds ht] with s hs
    exact hS s hs hxs
  · rw [hevolution]
    -- the Gram matrix at the point is the identity
    have hG1 : (Matrix.of fun i j => G i j (t, y₀)) = 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.one_apply]
      have h1 := gco_eq_frame b g x t hxs i j
      rw [frameBasis_apply, frameBasis_apply, hb, hb] at h1
      exact h1.trans (he i j)
    have hP1 : ∀ i j, invMat G i j (t, y₀) = if i = j then 1 else 0 := by
      intro i j
      change (Matrix.of fun a c => G a c (t, y₀))⁻¹ i j = _
      rw [hG1, inv_one, Matrix.one_apply]
    have hP : (Matrix.of fun i j => invMat G i j (t, y₀)).PosDef := by
      have : (Matrix.of fun i j => invMat G i j (t, y₀)) = 1 := by
        ext i j; rw [Matrix.of_apply, hP1, Matrix.one_apply]
      rw [this]
      exact Matrix.PosDef.one
    have hzero : ∀ k, D k f (t, y₀) = 0 := fun k =>
      pd_eq_zero_of_isLocalMax (isOpen_target x) hfs ht hy₀ hlocal (b k)
    have hlap : lap D G (invMat G) f (t, y₀) ≤ 0 := by
      rw [lap_apply_point]
      simp only [hzero, mul_zero, Finset.sum_const_zero, sub_zero]
      have h := sum_mul_nonneg_of_posDef _
        (Matrix.of fun i j => -(D i (D j f) (t, y₀))) hP
        (fun z => by
          simp only [Matrix.of_apply]
          exact hessian_nonpos_of_isLocalMax (isOpen_target x) b hfs ht hy₀ hlocal z)
      simp only [Matrix.of_apply, mul_neg, Finset.sum_neg_distrib, neg_nonneg] at h
      exact h
    have hsq : ricSq D G (invMat G) (t, y₀) = ∑ i, ∑ j, ricInt (R t) x (e i) (e j) ^ 2 := by
      rw [ricSq_apply_point]
      simp only [hP1, hric, ite_mul, one_mul, zero_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
      rw [Finset.sum_eq_single j (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
      simp [sq]
    rw [hsq]
    linarith
  · intro i j
    rw [← hric, ← hric]
    exact ricci_symm_at (dom I x) (t, y₀) hp b G (gco_contDiffOn b g F.smooth x)
      (fun i j p _ => gco_symm b g x i j p) (det_ne_zero_dom b g x) i j

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
