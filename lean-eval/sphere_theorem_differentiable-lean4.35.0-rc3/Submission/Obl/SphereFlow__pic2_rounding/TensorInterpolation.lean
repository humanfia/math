import Submission.Obl.SphereFlow__pic2_rounding.TensorCompactness
import Submission.Obl.SphereFlow__pic2_rounding.FirstJets
import Submission.Obl.SphereFlow__pic2_rounding.CompactInterpolation
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Chart

/-! An explicit tensor interpolation estimate using compactness and local tests. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

set_option linter.unusedSectionVars false

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

theorem hasDerivAt_tensor_chartLine (f : Scalars I M) (x : M) (v : TangentSpace I x) :
    HasDerivAt (fun t => f (chartLine I x v t)) (mvfderiv I f x v) 0 := by
  change E at v
  have hg := ((contDiffOn_comp_extChartAt_symm x f.contMDiff).contDiffAt
    (extChartAt_target_mem_nhds x)).differentiableAt (by simp)
  have he : mvfderiv I f x v =
      fderiv ℝ ((f : M → ℝ) ∘ (extChartAt I x).symm) (extChartAt I x x) v := by
    rw [mvfderiv_eq_fderiv_chart x (mem_extChartAt_source x) hg v,
      mfderiv_extChartAt_self]
    rfl
  have hl := hasDerivAt_comp_line (z := extChartAt I x x) (v := v) (r := (0 : ℝ))
    (g := (f : M → ℝ) ∘ (extChartAt I x).symm) (by simpa using hg)
  simpa only [chartLine, Function.comp_apply, zero_smul, add_zero, ← he] using hl

theorem tendsto_tensor_chartLine (x : M) (v : TangentSpace I x) :
    Tendsto (chartLine I x v) (𝓝 (0 : ℝ)) (𝓝 x) := by
  change E at v
  have hs := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
    (extChartAt_target_mem_nhds x)).continuousAt.tendsto
  have hl : Tendsto (fun t : ℝ => extChartAt I x x + t • v)
      (𝓝 (0 : ℝ)) (𝓝 (extChartAt I x x)) := by
    simpa using (show Continuous (fun t : ℝ => extChartAt I x x + t • v) by
      fun_prop).continuousAt (x := (0 : ℝ)) |>.tendsto
  rw [extChartAt_to_inv] at hs
  exact hs.comp hl

namespace SmoothTensor

variable {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)

theorem eval_update_zero_at (X : Fin k → Fields I M) (i : Fin k)
    (V : Fields I M) (x : M) (hV : V x = 0) :
    T.eval (Function.update X i V) x = 0 := by
  classical
  have he : T.eval (Function.update X i V) x = T.eval (Function.update X i 0) x := by
    apply T.tensorial
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self, ContMDiffSection.coe_zero, Pi.zero_apply] using hV
    · simp only [Function.update_of_ne hj]
  rw [he, T.eval.map_update_zero]
  rfl

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The usual covariant derivative identity, evaluated on smooth test fields. -/
def IsDerivative (D : SmoothTensor (I := I) (M := M) (k + 1)) : Prop :=
  ∀ (A : Fields I M) (X : Fin k → Fields I M) (x : M),
    mvfderiv I (T.eval X) x (A x) = D.eval (Fin.cons A X) x +
      ∑ i, T.eval (Function.update X i (nabla cov A (X i))) x

theorem deriv_eq_of_parallel {D : SmoothTensor (I := I) (M := M) (k + 1)}
    (hD : T.IsDerivative cov D) (A : Fields I M) (X : Fin k → Fields I M)
    (x : M) (hX : ∀ i, cov (X i) x = 0) :
    mvfderiv I (T.eval X) x (A x) = D.eval (Fin.cons A X) x := by
  have h := hD A X x
  have hz : (∑ i, T.eval (Function.update X i (nabla cov A (X i))) x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply T.eval_update_zero_at
    simp only [nabla_apply, hX i, zero_apply]
  rwa [hz, add_zero] at h

end SmoothTensor

variable [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
  {k : ℕ} (T : SmoothTensor (I := I) (M := M) k)
  (D : SmoothTensor (I := I) (M := M) (k + 1))
  (DD : SmoothTensor (I := I) (M := M) (k + 1 + 1))

include hmet in
/-- On a compact boundaryless manifold, uniform bounds `|T| ≤ A` and
`|∇²T| ≤ B` imply `|∇T|² ≤ 4 A B` on unit vectors.  The proof uses local
parallel first jets and a compact maximum, with no geodesic existence theorem. -/
theorem tensor_interpolation_sq
    (hD : T.IsDerivative cov D) (hDD : D.IsDerivative cov DD)
    {A B : ℝ} (hB : 0 ≤ B)
    (hTbound : ∀ X : Fin k → Fields I M, ∀ x, UnitFields X x → |T.eval X x| ≤ A)
    (hDDbound : ∀ X : Fin (k + 1 + 1) → Fields I M, ∀ x,
      UnitFields X x → |DD.eval X x| ≤ B) :
    ∀ X : Fin (k + 1) → Fields I M, ∀ x, UnitFields X x →
      (D.eval X x) ^ 2 ≤ 4 * A * B := by
  classical
  let K := unitJetValues T D
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_unitJetValues T D)
  let f : K → ℝ := fun p => p.1.1
  let d : K → ℝ := fun p => p.1.2
  have hf : Continuous f := continuous_fst.comp continuous_subtype_val
  have hd : Continuous d := continuous_snd.comp continuous_subtype_val
  have hv : ∀ p, |f p| ≤ A := by
    intro p
    obtain ⟨x, X, hX, he⟩ := p.property
    change |p.1.1| ≤ A
    rw [← he]
    exact hTbound (Fin.tail X) x (fun i => hX i.succ)
  have htests : ∀ p : K, ∃ F G : ℝ → ℝ, ∃ q : ℝ,
      F 0 = f p ∧ G 0 = d p ∧
      HasDerivAt F (d p) 0 ∧ HasDerivAt G q 0 ∧ -B ≤ q ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∃ y : K, F t = f y ∧ G t = d y := by
    intro p
    obtain ⟨x, X, hX, he⟩ := p.property
    choose V hV hVx hVc hVu using fun i =>
      exists_smooth_unit_vectorField_eq_cov_zero cov hmet x (X i x) (hX i)
    let Z : Fin (k + 1) → Fields I M := fun i => ⟨V i, hV i⟩
    have hZX (i : Fin (k + 1)) : Z i x = X i x := hVx i
    have hZc (i : Fin (k + 1)) : cov (Z i) x = 0 := hVc i
    have hZn : UnitFields Z x := fun i => by rw [hZX i]; exact hX i
    let c : ℝ → M := chartLine I x (Z 0 x)
    let F : ℝ → ℝ := fun t => T.eval (Fin.tail Z) (c t)
    let G : ℝ → ℝ := fun t => D.eval Z (c t)
    have hc0 : c 0 = x := chartLine_zero x _
    have hD0 : D.eval Z x = d p :=
      (D.tensorial x Z X hZX).trans (congrArg Prod.snd he)
    have hFT : mvfderiv I (T.eval (Fin.tail Z)) x (Z 0 x) = D.eval Z x := by
      rw [T.deriv_eq_of_parallel cov hD (Z 0) (Fin.tail Z) x (fun i => hZc i.succ),
        Fin.cons_self_tail]
    have hGD : mvfderiv I (D.eval Z) x (Z 0 x) = DD.eval (Fin.cons (Z 0) Z) x :=
      D.deriv_eq_of_parallel cov hDD (Z 0) Z x hZc
    refine ⟨F, G, DD.eval (Fin.cons (Z 0) Z) x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change T.eval (Fin.tail Z) (c 0) = f p
      rw [hc0]
      exact (T.tensorial x _ _ (fun i => hZX i.succ)).trans (congrArg Prod.fst he)
    · change D.eval Z (c 0) = d p
      rw [hc0, hD0]
    · simpa only [hFT, hD0] using
        hasDerivAt_tensor_chartLine (T.eval (Fin.tail Z)) x (Z 0 x)
    · simpa only [hGD] using hasDerivAt_tensor_chartLine (D.eval Z) x (Z 0 x)
    · apply (abs_le.mp (hDDbound _ x ?_)).1
      intro i
      exact Fin.cases (hZn 0) (fun j => hZn j) i
    · have hunit : ∀ᶠ y in 𝓝 x, UnitFields Z y := eventually_all.mpr hVu
      have hc : Tendsto c (𝓝 (0 : ℝ)) (𝓝 x) := tendsto_tensor_chartLine x (Z 0 x)
      filter_upwards [hc.eventually hunit] with t ht
      refine ⟨⟨(F t, G t), c t, Z, ht, rfl⟩, rfl, rfl⟩
  intro X x hX
  exact compact_interpolation_sq_of_local_tests f d hf hd hB hv htests
    ⟨(T.eval (Fin.tail X) x, D.eval X x), x, X, hX, rfl⟩

include hmet in
/-- The square-root rate for the first covariant derivative of a tensor. -/
theorem tensor_interpolation_abs
    (hD : T.IsDerivative cov D) (hDD : D.IsDerivative cov DD)
    {A B : ℝ} (hB : 0 ≤ B)
    (hTbound : ∀ X : Fin k → Fields I M, ∀ x, UnitFields X x → |T.eval X x| ≤ A)
    (hDDbound : ∀ X : Fin (k + 1 + 1) → Fields I M, ∀ x,
      UnitFields X x → |DD.eval X x| ≤ B) :
    ∀ X : Fin (k + 1) → Fields I M, ∀ x, UnitFields X x →
      |D.eval X x| ≤ 2 * Real.sqrt (A * B) := by
  intro X x hX
  have hA0 : 0 ≤ A := (abs_nonneg _).trans
    (hTbound (Fin.tail X) x (fun i => hX i.succ))
  have h := tensor_interpolation_sq cov hmet T D DD hD hDD hB hTbound hDDbound X x hX
  have hs : (2 * Real.sqrt (A * B)) ^ 2 = 4 * A * B := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA0 hB)]
    ring
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    (by simpa only [sq_abs, hs] using h)

end Submission.Obl.SphereFlow__pic2_rounding
