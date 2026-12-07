import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Intrinsic
import Submission.Obl.SphereFlow__quarter_pinched_pic2.Geometry

set_option backward.isDefEq.respectTransparency false

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Shi Shi.Intr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- Smoothness of all pairings of globally smooth vector fields. -/
def SmoothPairings (g : RiemannianMetric (TangentSpace I : M → Type _)) : Prop :=
  ∀ X Y : Fields I M, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => g.inner x (X x) (Y x))

theorem scalar_sum_apply {α : Type*} [Fintype α] (F : α → Scalars I M) (x : M) :
    (∑ i, F i) x = ∑ i, F i x :=
  map_sum (ContMDiffMap.evalRingHom x) F Finset.univ

/-- The covariant curvature derivatives evaluated on bundled smooth fields are smooth scalars. -/
noncomputable def fieldTensor
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    [D.ContMDiffCovariantDerivative ∞] (hg : SmoothPairings g) :
    (m : ℕ) → (Fin (m + 4) → Fields I M) → Scalars I M
  | 0, W => ⟨fun x => g.inner x (curvature D (W 0) (W 1) (W 2) x) (W 3 x),
      hg (curvature D (W 0) (W 1) (W 2)) (W 3)⟩
  | m + 1, W => direction (W 0) (fieldTensor g D hg m (fun l => W l.succ)) -
      ∑ l, fieldTensor g D hg m
        (Function.update (fun l => W l.succ) l (nabla D (W 0) (W l.succ)))

/-- Directional differentiation commutes with multiplication by a real constant. -/
theorem direction_const_smul (X : Fields I M) (f : Scalars I M) (a : ℝ) :
    direction X (a • f) = a • direction X f := by
  ext x
  change mvfderiv I (fun y => a * f y) x (X x) = a * mvfderiv I f x (X x)
  rw [mvfderiv_fun_mul mdifferentiableAt_const
    (f.contMDiff.mdifferentiable (by simp) x), mvfderiv_const]
  simp

/-- A constant metric rescaling multiplies every lowered covariant curvature derivative by that constant. -/
theorem fieldTensor_scale
    (g h : RiemannianMetric (TangentSpace I : M → Type _))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    [D.ContMDiffCovariantDerivative ∞] (hg : SmoothPairings g) (hh : SmoothPairings h)
    (a : ℝ) (hscale : ∀ x v w, h.inner x v w = a * g.inner x v w)
    (m : ℕ) (W : Fin (m + 4) → Fields I M) :
    fieldTensor h D hh m W = a • fieldTensor g D hg m W := by
  induction m with
  | zero => ext x; exact hscale x _ _
  | succ m ih =>
    simp only [fieldTensor, ih, direction_const_smul, smul_sub, Finset.smul_sum]

variable [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : Shi.Flow T g c R)

/-- On smooth fields the intrinsic coordinate tensor is the iterated covariant derivative. -/
theorem intrinsic_eq_fieldTensor {t : ℝ} (ht : t ∈ Ioo 0 T)
    [hc : (c t).ContMDiffCovariantDerivative ∞] (hg : SmoothPairings (g t))
    (m : ℕ) (W : Fin (m + 4) → Fields I M) (x₀ y : M)
    (hy : y ∈ (chartAt H x₀).source) :
    Tc b hF x₀ m t y (fun l => W l y) = fieldTensor (g t) (c t) hg m W y := by
  induction m generalizing y with
  | zero =>
    rw [Tc_zero b hF x₀ ht hy]
    change (g t).inner y (R t y (W 0 y) (W 1 y) (W 2 y)) (W 3 y) =
      (g t).inner y (curvature (c t) (W 0) (W 1) (W 2) y) (W 3 y)
    rw [hF.curv t ⟨ht.1.le, ht.2⟩ _ _ _ (W 0).contMDiff (W 1).contMDiff (W 2).contMDiff,
      curvature_eq (c t) (hF.tor t ⟨ht.1.le, ht.2⟩)]
  | succ m ih =>
    have hcons : (fun l => W l y) = Fin.cons (W 0 y) (fun l => W l.succ y) := by
      exact (Fin.cons_self_tail (fun l => W l y)).symm
    rw [hcons, step b hF x₀ ht hy m (fun l => W l.succ) (fun l => (W l.succ).contMDiff)]
    change mvfderiv I (fun z => Tc b hF x₀ m t z (fun l => W l.succ z)) y (W 0 y) -
      ∑ l, Tc b hF x₀ m t y (Function.update (fun l => W l.succ y) l ((c t) (W l.succ) y (W 0 y))) =
      direction (W 0) (fieldTensor (g t) (c t) hg m (fun l => W l.succ)) y -
        (∑ l, fieldTensor (g t) (c t) hg m
          (Function.update (fun l => W l.succ) l (nabla (c t) (W 0) (W l.succ)))) y
    congr 1
    · have heq : (fun z => Tc b hF x₀ m t z (fun l => W l.succ z)) =ᶠ[𝓝 y]
          (fieldTensor (g t) (c t) hg m (fun l => W l.succ)) := by
        filter_upwards [(chartAt H x₀).open_source.mem_nhds hy] with z hz
        exact ih _ _ hz
      simp only [direction_apply, mvfderiv]
      rw [heq.mfderiv_eq]
      rfl
    · rw [scalar_sum_apply]
      apply Finset.sum_congr rfl
      intro l _
      have heq : (Function.update (fun l => W l.succ y) l ((c t) (W l.succ) y (W 0 y))) =
          (fun j => (Function.update (fun l => W l.succ) l (nabla (c t) (W 0) (W l.succ))) j y) := by
        funext j
        by_cases h : j = l
        · subst j; simp only [Function.update_self, nabla_apply]
        · simp only [Function.update_of_ne h]
      rw [heq]
      exact ih _ _ hy

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
