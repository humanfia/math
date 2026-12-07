-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/FiniteDimension.lean, DifferentialGeometry/Bundle/PartialMfderiv/Interior.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/Variation/MetricDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Submission.DG.Geometry.Coordinates.Calculus.FixedBaseDerivative
import Submission.DG.Geometry.Connection.LeviCivita.Christoffel.DifferenceKoszulDerivative
import Submission.DG.Geometry.Metric.Family.Regularity.Pair
import Submission.DG.Geometry.Connection.TensorNabla.Iterated.TimeDerivative
import Submission.DG.Geometry.Operator.Gradient.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/FiniteDimension.lean ======
section


open Function Module Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : D → E →L[𝕜] F} {s : Set D} {x : D}

theorem differentiableWithinAt_clm_apply :
    DifferentiableWithinAt 𝕜 f s x ↔
      ∀ y, DifferentiableWithinAt 𝕜 (fun z => f z y) s x := by
  refine ⟨fun h y => h.clm_apply (differentiableWithinAt_const y), fun h => ?_⟩
  let d := finrank 𝕜 E
  have hd : d = finrank 𝕜 (Fin d → 𝕜) := (finrank_fin_fun 𝕜).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[𝕜] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.differentiableAt.comp_differentiableWithinAt x
    (differentiableWithinAt_pi.mpr fun i => h _)

theorem differentiableAt_clm_apply :
    DifferentiableAt 𝕜 f x ↔ ∀ y, DifferentiableAt 𝕜 (fun z => f z y) x := by
  simp only [← differentiableWithinAt_univ, differentiableWithinAt_clm_apply]

theorem differentiableOn_clm_apply :
    DifferentiableOn 𝕜 f s ↔ ∀ y, DifferentiableOn 𝕜 (fun z => f z y) s := by
  simp only [DifferentiableOn, differentiableWithinAt_clm_apply]
  exact ⟨fun h y x hx => h x hx y, fun h x hx y => h y x hx⟩

theorem differentiable_clm_apply :
    Differentiable 𝕜 f ↔ ∀ y, Differentiable 𝕜 (fun z => f z y) := by
  simp only [Differentiable, differentiableAt_clm_apply]
  exact forall_comm

theorem hasDerivWithinAt_clm_apply
    {f : 𝕜 → E →L[𝕜] F} {f' : E →L[𝕜] F} {s : Set 𝕜} {x : 𝕜} :
    HasDerivWithinAt f f' s x ↔
      ∀ y, HasDerivWithinAt (fun t => f t y) (f' y) s x := by
  refine ⟨?_, ?_⟩
  · intro h y
    simpa only [map_zero, add_zero] using h.clm_apply (hasDerivWithinAt_const x s y)
  · intro h
    let e : (E →L[𝕜] F) ≃L[𝕜] Fin (finrank 𝕜 E) → F :=
      ((ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun 𝕜).symm).arrowCongr
        (1 : F ≃L[𝕜] F)).trans (ContinuousLinearEquiv.piRing _)
    have he : HasDerivWithinAt (fun t => e (f t)) (e f') s x :=
      hasDerivWithinAt_pi.mpr fun _ => h _
    have hback := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x he
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hback

theorem hasDerivAt_clm_apply
    {f : 𝕜 → E →L[𝕜] F} {f' : E →L[𝕜] F} {x : 𝕜} :
    HasDerivAt f f' x ↔ ∀ y, HasDerivAt (fun t => f t y) (f' y) x := by
  simp only [← hasDerivWithinAt_univ, hasDerivWithinAt_clm_apply]
end
-- ====== end DifferentialGeometry/Analysis/Calculus/FiniteDimension.lean ======

-- ====== begin DifferentialGeometry/Bundle/PartialMfderiv/Interior.lean ======
section


set_option autoImplicit false

open scoped Topology Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem contDiffAt_prodChart_of_isInteriorPoint
    {n : WithTop ℕ∞} {F : ℝ × M → ℝ} {t : ℝ} {x : M}
    (hx : I.IsInteriorPoint x)
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n F (t, x)) :
    ContDiffAt ℝ n
      (fun p : ℝ × E => F (p.1, (extChartAt I x).symm p.2))
      (t, extChartAt I x x) := by
  have hsrc := (contMDiffAt_iff_source
    (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ)) (f := F) (x := (t, x))).mp hF
  rw [contMDiffWithinAt_iff_contDiffWithinAt] at hsrc
  have hn : Set.range (𝓘(ℝ, ℝ).prod I) ∈
      𝓝 (extChartAt (𝓘(ℝ, ℝ).prod I) (t, x) (t, x)) := by
    rw [ModelWithCorners.range_prod, extChartAt_prod, extChartAt_model_space_eq_id]
    exact prod_mem_nhds (by simp) (range_mem_nhds_isInteriorPoint hx)
  have hd := hsrc.contDiffAt hn
  simpa only [Function.comp_def, extChartAt_prod, PartialEquiv.prod_coe_symm,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    extChartAt_coe_symm, Function.id_def, PartialEquiv.prod_coe, Prod.map_apply] using hd

theorem mvfderiv_eq_fderiv_of_isInteriorPoint
    {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (v : TangentSpace I x) :
    mvfderiv (I := I) f x v =
      fderiv ℝ (fun y => f ((extChartAt I x).symm y)) (extChartAt I x x) v := by
  have hm := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x))
    (congrArg (fun L => L v) hf.mfderiv)
  rw [fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx)] at hm
  change mvfderiv (I := I) f x v =
    fderiv ℝ (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f) (extChartAt I x x) v at hm
  simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp, Function.comp_def, id_eq] using hm

theorem hasDerivAt_mvfderiv_of_contMDiffAt
    {F : ℝ → M → ℝ} {Ft : M → ℝ} {t : ℝ} {x : M}
    (hx : I.IsInteriorPoint x)
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => F p.1 p.2) (t, x))
    (hFdiff : ∀ s, MDifferentiableAt I 𝓘(ℝ, ℝ) (F s) x)
    (hFtdiff : MDifferentiableAt I 𝓘(ℝ, ℝ) Ft x)
    (htime : ∀ y, HasDerivAt (fun s => F s y) (Ft y) t)
    (v : TangentSpace I x) :
    HasDerivAt (fun s => mvfderiv (I := I) (F s) x v)
      (mvfderiv (I := I) Ft x v) t := by
  let Φ : ℝ → E → ℝ := fun s y => F s ((extChartAt I x).symm y)
  have hΦ : ContDiffAt ℝ 2 (fun p : ℝ × E => Φ p.1 p.2)
      (t, extChartAt I x x) := contDiffAt_prodChart_of_isInteriorPoint hx hF
  have hraw : (fun y : E => Ft ((extChartAt I x).symm y)) =ᶠ[𝓝 (extChartAt I x x)]
      fun y => (fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (t, y)) (1, 0) := by
    apply eventuallyEq_timeFDeriv (Φ := Φ)
      (Ψ := fun _ y => Ft ((extChartAt I x).symm y))
      (timeSet := Set.univ) (t := t)
    · exact Filter.univ_mem
    · have hev := (hΦ.eventually (by norm_num)).mono fun p hp =>
        (hp.of_le (by norm_num)).differentiableAt_one
      have hev' : ∀ᶠ p in 𝓝 t ×ˢ 𝓝 (extChartAt I x x),
          DifferentiableAt ℝ (fun p : ℝ × E => Φ p.1 p.2) p := by
        simpa only [nhds_prod_eq] using hev
      exact (tendsto_const_nhds.prodMk (Filter.tendsto_id)).eventually hev'
    · exact Filter.Eventually.of_forall fun y => (htime _).hasDerivWithinAt
  have hd := fixedBaseFDerivTimeDerivativeAt_of_contDiffAt Φ (V := v) hΦ
  have hleft (s : ℝ) := mvfderiv_eq_fderiv_of_isInteriorPoint hx (hFdiff s) v
  have hright := mvfderiv_eq_fderiv_of_isInteriorPoint hx hFtdiff v
  rw [hraw.fderiv_eq] at hright
  simp_rw [hleft]
  exact hd.congr_deriv hright.symm

end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Bundle/PartialMfderiv/Interior.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/Variation/MetricDerivative.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

omit [T2Space M] in
private theorem metric_inner_hasDerivAt_mvfderiv
    (g : ℝ → SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) (t : ℝ)
    (hderiv : ∀ x v w, HasDerivAt (fun s => (g s).inner x v w) (h x (vec2 v w)) t)
    (hsmooth : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (Y Z : ContMDiffSection I E ∞ (TangentSpace I)) (x : M) (v : TangentSpace I x) :
    HasDerivAt
      (fun s => mvfderiv (I := I) (fun y => (g s).inner y (Y y) (Z y)) x v)
      (mvfderiv (I := I) (fun y => h y (vec2 (Y y) (Z y))) x v) t := by
  have hYZ (y : M) : (fun a : Fin 2 => (![Y, Z] a) y) = vec2 (Y y) (Z y) := by
    funext a
    fin_cases a <;> rfl
  apply hasDerivAt_mvfderiv_of_contMDiffAt
    (F := fun s y => (g s).inner y (Y y) (Z y))
    (Ft := fun y => h y (vec2 (Y y) (Z y)))
    BoundarylessManifold.isInteriorPoint (hsmooth Y Z x) ?_ ?_ ?_ v
  · intro s
    simpa [hYZ, metricTensorField_apply, vec2] using
      (tensor0SField_eval_smooth_slots_contMDiffAt
        (metricTensorField (I := I) (g s)) ![Y, Z] x).mdifferentiableAt (by simp)
  · simpa only [hYZ] using
      (tensor0SField_eval_smooth_slots_contMDiffAt h ![Y, Z] x).mdifferentiableAt (by simp)
  · exact fun y => hderiv y (Y y) (Z y)

omit [T2Space M] in
private theorem metric_nabla_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) (t : ℝ)
    (hderiv : ∀ x v w, HasDerivAt (fun s => (g s).inner x v w) (h x (vec2 v w)) t)
    (hsmooth : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (X Y Z : ContMDiffSection I E ∞ (TangentSpace I)) (x : M) :
    HasDerivAt
      (fun s => nabla0SFun 2 (LeviCivita (g t)) X (metricTensorField (I := I) (g s)) x
        (vec2 (Y x) (Z x)))
      (nabla0SFun 2 (LeviCivita (g t)) X h x (vec2 (Y x) (Z x))) t := by
  have hYZ (y : M) : (fun a : Fin 2 => (![Y, Z] a) y) = vec2 (Y y) (Z y) := by
    funext a
    fin_cases a <;> rfl
  have hv (v : Fin 2 → TangentSpace I x) : vec2 (v 0) (v 1) = v := by
    funext a
    fin_cases a <;> rfl
  have hswap := metric_inner_hasDerivAt_mvfderiv g h t hderiv hsmooth Y Z x (X x)
  have hd := nabla0SFun_hasDerivWithinAt_pt (I := I) (LeviCivita (g t)) X ![Y, Z]
    (fun s => metricTensorField (I := I) (g s)) (fun _ => h) Set.univ x t
    (by simpa [hYZ, metricTensorField_apply, vec2] using hswap) ?_
  · simpa only [hYZ, hasDerivWithinAt_univ] using hd
  · intro a
    simpa only [metricTensorField_apply, hv] using
      (hderiv x
        ((Function.update (fun b : Fin 2 => (![Y, Z] b) x) a
          ((LeviCivita (g t)) (fun y => (![Y, Z] a) y) x (X x))) 0)
        ((Function.update (fun b : Fin 2 => (![Y, Z] b) x) a
          ((LeviCivita (g t)) (fun y => (![Y, Z] a) y) x (X x))) 1)).hasDerivWithinAt

private theorem metric_difference_pair_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) (t : ℝ)
    (hderiv : ∀ x v w, HasDerivAt (fun s => (g s).inner x v w) (h x (vec2 v w)) t)
    (hsmooth : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (X Y Z : ContMDiffSection I E ∞ (TangentSpace I)) (x : M) :
    HasDerivAt
      (fun s => (g s).inner x
        ((LeviCivita (g s)) Y x (X x) - (LeviCivita (g t)) Y x (X x)) (Z x))
      ((1 / 2) * nabla0SFun 2 (LeviCivita (g t)) X h x (vec2 (Y x) (Z x)) +
        (1 / 2) * nabla0SFun 2 (LeviCivita (g t)) Y h x (vec2 (X x) (Z x)) -
        (1 / 2) * nabla0SFun 2 (LeviCivita (g t)) Z h x (vec2 (X x) (Y x))) t := by
  have heq (s : ℝ) := connectionDifference_koszul_nabla (g s) (g t) X Y Z (x := x)
  have hdiff (s : ℝ) :
      CovariantDerivative.difference (LeviCivita (g s)) (LeviCivita (g t)) x (Y x) (X x) =
        (LeviCivita (g s)) Y x (X x) - (LeviCivita (g t)) Y x (X x) := by
    change (IsCovariantDerivativeOn.difference _ _ x) (Y x) (X x) = _
    rw [IsCovariantDerivativeOn.difference_apply _ _ (Set.mem_univ x) Y.mdifferentiableAt]
    rfl
  simp_rw [hdiff] at heq
  simp_rw [heq]
  exact
    (((metric_nabla_hasDerivAt g h t hderiv hsmooth X Y Z x).const_mul (1 / 2)).add
      ((metric_nabla_hasDerivAt g h t hderiv hsmooth Y X Z x).const_mul (1 / 2))).sub
      ((metric_nabla_hasDerivAt g h t hderiv hsmooth Z X Y x).const_mul (1 / 2))

private theorem leviCivita_differentiableAt_of_metric_deriv
    (g : ℝ → SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) (t : ℝ)
    (hderiv : ∀ x v w, HasDerivAt (fun s => (g s).inner x v w) (h x (vec2 v w)) t)
    (hsmooth : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (X Y : ContMDiffSection I E ∞ (TangentSpace I)) (x : M) :
    DifferentiableAt ℝ (fun s => (LeviCivita (g s)) Y x (X x)) t := by
  let A (s : ℝ) := (LeviCivita (g s)) Y x (X x) - (LeviCivita (g t)) Y x (X x)
  let L (s : ℝ) := (g s).inner x (A s)
  have hL : DifferentiableAt ℝ L t := by
    apply differentiableAt_clm_apply.mpr
    intro z
    obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := TangentSpace I) x z
    simpa only [L, A, hZ] using
      (metric_difference_pair_hasDerivAt g h t hderiv hsmooth X Y Z x).differentiableAt
  have hg : DifferentiableAt ℝ (fun s => (g s).inner x) t := by
    apply differentiableAt_clm_apply.mpr
    intro v
    apply differentiableAt_clm_apply.mpr
    exact fun w => (hderiv x v w).differentiableAt
  have hinv (s : ℝ) : ((g s).inner x).IsInvertible := by
    let e := ((Geometry.Operator.metricFlatMap (I := I) (g s) x).trans
      LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
    exact ⟨e, by ext v w; rfl⟩
  let _ : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ _
  have hmap : DifferentiableAt ℝ
      (ContinuousLinearMap.inverse :
        (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →
          (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x) ((g t).inner x) :=
    ((hinv t).contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)
  have hgi := DifferentiableAt.comp t hmap hg
  change DifferentiableAt ℝ (fun s => ((g s).inner x).inverse) t at hgi
  have hA : DifferentiableAt ℝ A t := by
    simpa only [L, ContinuousLinearMap.IsInvertible.inverse_apply_self (hinv _)] using
      hgi.clm_apply hL
  have hres := hA.add (differentiableAt_const ((LeviCivita (g t)) Y x (X x)))
  change DifferentiableAt ℝ (fun s => A s + (LeviCivita (g t)) Y x (X x)) t at hres
  simpa only [A, sub_add_cancel] using hres

def leviCivitaVariation (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  deriv (fun s => CovariantDerivative.difference (LeviCivita (g s)) (LeviCivita (g t)) x) t

theorem leviCivita_difference_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) (t : ℝ)
    (hderiv : ∀ x v w, HasDerivAt (fun s => (g s).inner x v w) (h x (vec2 v w)) t)
    (hsmooth : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (x : M) :
    HasDerivAt
      (fun s => CovariantDerivative.difference (LeviCivita (g s)) (LeviCivita (g t)) x)
      (leviCivitaVariation g t x) t := by
  apply DifferentiableAt.hasDerivAt
  apply differentiableAt_clm_apply.mpr
  intro y
  apply differentiableAt_clm_apply.mpr
  intro v
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x y
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x v
  have heq (s : ℝ) :
      CovariantDerivative.difference (LeviCivita (g s)) (LeviCivita (g t)) x y v =
        (LeviCivita (g s)) Y x (X x) - (LeviCivita (g t)) Y x (X x) := by
    rw [← hY, ← hX]
    change (IsCovariantDerivativeOn.difference _ _ x) (Y x) (X x) = _
    rw [IsCovariantDerivativeOn.difference_apply _ _ (Set.mem_univ x) Y.mdifferentiableAt]
    rfl
  simp_rw [heq]
  exact (leviCivita_differentiableAt_of_metric_deriv g h t hderiv hsmooth X Y x).sub_const _

theorem leviCivita_variation_koszul
    (g : ℝ → SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) (t : ℝ)
    (hderiv : ∀ x v w, HasDerivAt (fun s => (g s).inner x v w) (h x (vec2 v w)) t)
    (hsmooth : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (x : M) (v w z : TangentSpace I x) :
    2 * (g t).inner x (leviCivitaVariation g t x w v) z =
      totalNabla0SFun 2 (LeviCivita (g t)) h x (Fin.cons v (vec2 w z)) +
      totalNabla0SFun 2 (LeviCivita (g t)) h x (Fin.cons w (vec2 v z)) -
      totalNabla0SFun 2 (LeviCivita (g t)) h x (Fin.cons z (vec2 v w)) := by
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x v
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x w
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x z
  have heq (s : ℝ) :
      CovariantDerivative.difference (LeviCivita (g s)) (LeviCivita (g t)) x w v =
        (LeviCivita (g s)) Y x (X x) - (LeviCivita (g t)) Y x (X x) := by
    rw [← hY, ← hX]
    change (IsCovariantDerivativeOn.difference _ _ x) (Y x) (X x) = _
    rw [IsCovariantDerivativeOn.difference_apply _ _ (Set.mem_univ x) Y.mdifferentiableAt]
    rfl
  have hd := ((leviCivita_difference_hasDerivAt g h t hderiv hsmooth x).clm_apply
    (hasDerivAt_const t w)).clm_apply (hasDerivAt_const t v)
  simp only [ContinuousLinearMap.map_zero, add_zero, heq] at hd
  have hg : DifferentiableAt ℝ (fun s => (g s).inner x) t := by
    apply differentiableAt_clm_apply.mpr
    intro a
    apply differentiableAt_clm_apply.mpr
    exact fun b => (hderiv x a b).differentiableAt
  have hp := (hg.hasDerivAt.clm_apply hd).clm_apply (hasDerivAt_const t z)
  simp only [sub_self, ContinuousLinearMap.map_zero, zero_add,
    zero_apply, add_zero] at hp
  have hc := metric_difference_pair_hasDerivAt g h t hderiv hsmooth X Y Z x
  rw [hZ] at hc
  have hv := hp.unique hc
  rw [← hX, ← hY, ← hZ, totalNabla0SFun_apply_section,
    totalNabla0SFun_apply_section, totalNabla0SFun_apply_section]
  rw [← hX, ← hY, ← hZ] at hv
  linarith

theorem leviCivita_hasDerivAt_of_metric_deriv
    (g : ℝ → SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) (t : ℝ)
    (hderiv : ∀ x v w, HasDerivAt (fun s => (g s).inner x v w) (h x (vec2 v w)) t)
    (hsmooth : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    {Y : (x : M) → TangentSpace I x} {x : M}
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Y) x)
    (v : TangentSpace I x) :
    HasDerivAt (fun s => (LeviCivita (g s)) Y x v)
      (leviCivitaVariation g t x (Y x) v) t := by
  have heq (s : ℝ) :
      CovariantDerivative.difference (LeviCivita (g s)) (LeviCivita (g t)) x (Y x) v =
        (LeviCivita (g s)) Y x v - (LeviCivita (g t)) Y x v := by
    change (IsCovariantDerivativeOn.difference _ _ x) (Y x) v = _
    rw [IsCovariantDerivativeOn.difference_apply _ _ (Set.mem_univ x) hY]
    rfl
  have hd := ((leviCivita_difference_hasDerivAt g h t hderiv hsmooth x).clm_apply
    (hasDerivAt_const t (Y x))).clm_apply (hasDerivAt_const t v)
  simp only [ContinuousLinearMap.map_zero, add_zero, heq] at hd
  have ha := hd.add_const ((LeviCivita (g t)) Y x v)
  change HasDerivAt
    (fun s => ((LeviCivita (g s)) Y x v - (LeviCivita (g t)) Y x v) +
      (LeviCivita (g t)) Y x v) _ t at ha
  simpa only [sub_add_cancel] using ha

theorem leviCivita_difference_hasDerivAt_of_metricFamilySmoothOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn (I := I) D g) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    (h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2)
    (hderiv : ∀ x v w, HasDerivAt (fun s => (g s).inner x v w) (h x (vec2 v w)) t)
    (x : M) :
    HasDerivAt
      (fun s => CovariantDerivative.difference (LeviCivita (g s)) (LeviCivita (g t)) x)
      (leviCivitaVariation g t x) t := by
  apply leviCivita_difference_hasDerivAt g h t hderiv
  intro Y Z y
  simpa using (hg.pairSmoothAt (x := y) ht ![Y, Z]).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ from by
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)

theorem leviCivita_variation_koszul_of_metricFamilySmoothOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn (I := I) D g) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    (h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2)
    (hderiv : ∀ x v w, HasDerivAt (fun s => (g s).inner x v w) (h x (vec2 v w)) t)
    (x : M) (v w z : TangentSpace I x) :
    2 * (g t).inner x (leviCivitaVariation g t x w v) z =
      totalNabla0SFun 2 (LeviCivita (g t)) h x (Fin.cons v (vec2 w z)) +
      totalNabla0SFun 2 (LeviCivita (g t)) h x (Fin.cons w (vec2 v z)) -
      totalNabla0SFun 2 (LeviCivita (g t)) h x (Fin.cons z (vec2 v w)) := by
  apply leviCivita_variation_koszul g h t hderiv
  intro Y Z y
  simpa using (hg.pairSmoothAt (x := y) ht ![Y, Z]).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ from by
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/Variation/MetricDerivative.lean ======
