import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.GeometryAlgebra
import Submission.Obl.constant_curvature_sphere.ChartCalculus

open Bundle Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

lemma mvfderiv_germ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : M → V} {x : M} (he : f =ᶠ[𝓝 x] g) : mvfderiv I f x = mvfderiv I g x := by
  unfold mvfderiv
  rw [he.mfderiv_eq]
  rfl

/-- Any tangent vector extends to a smooth field with zero covariant derivative at the point. -/
lemma exists_normal_field
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) :
    ∃ X : Fields I M, X x = v ∧ cov X x = 0 := by
  let t := triv (I := I) x
  let z : E := extChartAt I x x
  let a : E := t.continuousLinearMapAt ℝ x v
  let B : E →L[ℝ] E := (gamma cov x x).flip a
  let f : M → E := fun y => a - B (extChartAt I x y - z)
  let X : (y : M) → TangentSpace I y := lift x f
  have hf : ContMDiffOn I 𝓘(ℝ, E) ∞ f (domain (I := I) x) := by
    intro y hy
    exact (contMDiffAt_const.sub (B.contDiff.contMDiff.contMDiffAt.comp y
      ((contMDiffAt_extChartAt' (by simpa [domain_eq] using hy)).sub contMDiffAt_const))).contMDiffWithinAt
  have hX : ContMDiffOn I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y))
      (domain (I := I) x) := by
    intro y hy
    exact (contMDiffAt_lift x hy (hf.contMDiffAt ((open_domain x).mem_nhds hy))).contMDiffWithinAt
  have hXx : X x = v := by
    simp only [X, lift, f, z, sub_self, map_zero, sub_zero, a, t,
      (triv (I := I) x).symmL_continuousLinearMapAt (mem_domain x)]
  have hdx : cov X x = 0 := by
    ext w
    apply (t.symmL_continuousLinearMapAt (R := ℝ) (mem_domain x) (cov X x w)).symm.trans
    apply Eq.trans ?_ (map_zero (t.symmL ℝ x))
    congr 1
    rw [coord_cov cov x (mem_domain x) ((hX.contMDiffAt ((open_domain x).mem_nhds (mem_domain x))).mdifferentiableAt (by simp))]
    have he : coord x X =ᶠ[𝓝 x] f := by
      filter_upwards [(open_domain (I := I) x).mem_nhds (mem_domain x)] with y hy
      exact coord_lift x f hy
    rw [mvfderiv_germ he, he.self_of_nhds]
    have hw : lift x (fun _ => t.continuousLinearMapAt ℝ x w) x = w :=
      t.symmL_continuousLinearMapAt (mem_domain x) w
    conv_lhs => arg 1; rw [← hw, mvfderiv_lift_const x (mem_domain x)
      ((hf.contMDiffAt ((open_domain x).mem_nhds (mem_domain x))).mdifferentiableAt (by simp))]
    have he' : f ∘ (extChartAt I x).symm =ᶠ[𝓝 z] (fun y => a - B (y - z)) := by
      filter_upwards [(isOpen_extChartAt_target x).mem_nhds
        ((extChartAt I x).map_source (mem_extChartAt_source x))] with y hy
      change a - B (extChartAt I x ((extChartAt I x).symm y) - z) = a - B (y - z)
      rw [(extChartAt I x).right_inv hy]
    have hd : HasFDerivAt (f ∘ (extChartAt I x).symm) (-B) z := by
      apply HasFDerivAt.congr_of_eventuallyEq _ he'
      simpa only [Function.comp_def, Pi.sub_def, id_eq, ContinuousLinearMap.comp_id, zero_sub] using (hasFDerivAt_const a z).sub (B.hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const z))
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.neg_apply, B, ContinuousLinearMap.flip_apply, f, z,
      sub_self, map_zero, ContinuousLinearMap.zero_apply, sub_zero, t, neg_add_cancel]
  obtain ⟨Y, hY, he⟩ := exists_contMDiff_section_eventuallyEq (open_domain x) (mem_domain x) hX
  refine ⟨⟨Y, hY⟩, he.self_of_nhds.trans hXx, ?_⟩
  change cov Y x = 0
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hY x).mdifferentiableAt (by simp))
    ((hX.contMDiffAt ((open_domain x).mem_nhds (mem_domain x))).mdifferentiableAt (by simp))
    univ_mem he, hdx]


/-- A smooth scalar function has zero differential at a local maximum. -/
lemma mvfderiv_localMax {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hmax : IsLocalMax f x) :
    mvfderiv I f x = 0 := by
  change ∀ᶠ y in 𝓝 x, f y ≤ f x at hmax
  let c := extChartAt I x
  have hx : x ∈ c.source := mem_extChartAt_source x
  have hz := c.map_source hx
  have hc : ContinuousAt c.symm (c x) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hz)).continuousAt
  have hm : IsLocalMax (f ∘ c.symm) (c x) := by
    change ∀ᶠ y in 𝓝 (c x), f (c.symm y) ≤ f (c.symm (c x))
    have he : ∀ᶠ y in 𝓝 (c.symm (c x)), f y ≤ f (c.symm (c x)) := by
      simpa only [c.left_inv hx] using hmax
    exact hc.tendsto.eventually he
  ext v
  have hv : lift x (fun _ => (triv (I := I) x).continuousLinearMapAt ℝ x v) x = v :=
    (triv (I := I) x).symmL_continuousLinearMapAt (mem_domain x) v
  rw [← hv, mvfderiv_lift_const x (mem_domain x) (hf.mdifferentiableAt (by simp))]
  change fderiv ℝ (f ∘ c.symm) (c x) _ = 0
  rw [hm.fderiv_eq_zero]
  rfl

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Normalizing a field preserves a zero first covariant jet. -/
lemma normalize_normal_field
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (X : Fields I M) (x : M)
    (hunit : inner ℝ (X x) (X x) = 1) (hzero : cov X x = 0) :
    ∃ Y : Fields I M, Y x = X x ∧ cov Y x = 0 ∧
      (∀ᶠ y in 𝓝 x, inner ℝ (Y y) (Y y) = 1) ∧
      (∀ᶠ y in 𝓝 x, ∃ a : ℝ, Y y = a • X y) := by
  let q : M → ℝ := fun y => inner ℝ (X y) (X y)
  have hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q := (pairing X X).contMDiff
  have hqx : q x = 1 := hunit
  let u : Set M := {y | 0 < q y}
  have hu : IsOpen u := isOpen_lt continuous_const hq.continuous
  have hxu : x ∈ u := by change 0 < q x; rw [hqx]; exact zero_lt_one
  let g : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹
  let a : M → ℝ := g ∘ q
  have hg {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ g t :=
    (Real.contDiffAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne'
  have ha : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ a u := by
    intro y hy
    exact ((hg hy).contMDiffAt.comp y (hq y)).contMDiffWithinAt
  have hax : a x = 1 := by simp [a, g, hqx]
  have hdq : mvfderiv I q x = 0 := by
    ext v
    have h := hmet X X X.contMDiff X.contMDiff x v
    simpa only [hzero, ContinuousLinearMap.zero_apply, inner_zero_left, inner_zero_right,
      add_zero] using h
  have hda : mvfderiv I a x = 0 := by
    rw [mvfderiv_comp x ((hg hxu).contMDiffAt.mdifferentiableAt (by simp))
      ((hq x).mdifferentiableAt (by simp))]
    change (mvfderiv 𝓘(ℝ, ℝ) g (q x)).comp (mvfderiv I q x) = 0
    rw [hdq, ContinuousLinearMap.comp_zero]
  have hloc : ContMDiffOn I I.tangent ∞ (fun y => TotalSpace.mk' E y (a y • X y)) u :=
    ha.smul_section X.contMDiff.contMDiffOn
  obtain ⟨Y, hY, he⟩ := exists_contMDiff_section_eventuallyEq hu hxu hloc
  refine ⟨⟨Y, hY⟩, ?_, ?_, ?_, ?_⟩
  · change Y x = X x
    rw [he.self_of_nhds, hax, one_smul]
  · change cov Y x = 0
    have hl := cov.isCovariantDerivativeOnUniv.leibniz X.mdifferentiableAt
      ((ha.contMDiffAt (hu.mem_nhds hxu)).mdifferentiableAt (by simp))
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hY x).mdifferentiableAt (by simp))
      ((hloc.contMDiffAt (hu.mem_nhds hxu)).mdifferentiableAt (by simp)) univ_mem he]
    change cov (a • (X : (y : M) → TangentSpace I y)) x = 0
    rw [hl, hzero, hda]
    simp
  · filter_upwards [he, hu.mem_nhds hxu] with y hy hyu
    change inner ℝ (Y y) (Y y) = 1
    rw [hy, real_inner_smul_left, real_inner_smul_right]
    change a y * (a y * q y) = 1
    have hqy : 0 < q y := hyu
    have hs : √(q y) ^ 2 = q y := Real.sq_sqrt hqy.le
    change (√(q y))⁻¹ * ((√(q y))⁻¹ * q y) = 1
    rw [← mul_assoc, ← sq, inv_pow, hs, inv_mul_cancel₀ hqy.ne']
  · filter_upwards [he] with y hy
    exact ⟨a y, hy⟩

/-- A unit tangent vector has a locally unit smooth extension with zero covariant jet. -/
lemma exists_normal_unit_field
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (v : TangentSpace I x) (hv : inner ℝ v v = 1) :
    ∃ X : Fields I M, X x = v ∧ cov X x = 0 ∧
      ∀ᶠ y in 𝓝 x, inner ℝ (X y) (X y) = 1 := by
  obtain ⟨X, hX, hdX⟩ := exists_normal_field cov x v
  obtain ⟨Y, hY, hdY, hunit, -⟩ := normalize_normal_field cov hmet X x (by rwa [hX]) hdX
  exact ⟨Y, hY.trans hX, hdY, hunit⟩

end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
