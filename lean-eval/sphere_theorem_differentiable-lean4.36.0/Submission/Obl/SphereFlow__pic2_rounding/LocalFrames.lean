import Submission.Obl.SphereFlow__pic2_rounding.Tensor
import Submission.Obl.SphereFlow__metric_regularity

/-!
Global smooth fields representing a local frame, with bounded coordinates for unit
vectors on a compact neighbourhood. These provide finite-dimensional compact
parameter spaces for the curvature tensors of orthonormal frames.
-/

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

/-- A family of finite-dimensional multilinear forms is jointly continuous if each
fixed-vector evaluation is continuous. -/
theorem continuous_multilinear_family
    {ι B V : Type*} [Fintype ι] [TopologicalSpace B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (R : B → MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ V) ℝ)
    (hR : ∀ U, Continuous (fun x ↦ R x U)) :
    Continuous (fun p : B × (ι → V) ↦ R p.1 p.2) := by
  classical
  let e := Module.finBasis ℝ V
  have heq : (fun p : B × (ι → V) ↦ R p.1 p.2) = fun p ↦
      ∑ r : ι → Fin (Module.finrank ℝ V),
        (∏ j, e.repr (p.2 j) (r j)) * R p.1 (fun j ↦ e (r j)) := by
    funext p
    calc
      R p.1 p.2 = R p.1 (fun j ↦ ∑ i, e.repr (p.2 j) i • e i) :=
        congrArg (R p.1) (funext fun j ↦ (e.sum_repr (p.2 j)).symm)
      _ = _ := by simp only [MultilinearMap.map_sum, MultilinearMap.map_smul_univ, smul_eq_mul, RingHom.id_apply]
  rw [heq]
  apply continuous_finsetSum
  intro r _
  refine Continuous.mul ?_ ((hR _).comp continuous_fst)
  apply continuous_finsetProd
  intro j _
  exact (e.coord (r j)).continuous_of_finiteDimensional.comp
    ((continuous_apply j).comp continuous_snd)

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] in
/-- A linear family of global smooth fields agrees with the inverse trivialization
on a whole neighbourhood, simultaneously for every model vector. -/
theorem exists_local_linear_smooth_frame (x : M) :
    ∃ S : E →ₗ[ℝ] Fields I M, ∀ᶠ y in 𝓝 x, ∀ v : E,
      S v y = (trivializationAt E (TangentSpace I : M → Type _) x).symm y v := by
  classical
  let b := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hb (i : Fin (Module.finrank ℝ E)) : ∃ X : Fields I M,
      ∀ᶠ y in 𝓝 x, X y = e.symm y (b i) := by
    obtain ⟨X, hX, hXe⟩ :=
      Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) x (b i)
    exact ⟨⟨X, hX⟩, hXe⟩
  choose X hX using hb
  let S := b.constr ℝ X
  refine ⟨S, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hX,
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy hey
  have hmap : (fieldEvaluation (I := I) y).comp S = (e.symmL ℝ y).toLinearMap := by
    apply b.ext
    intro i
    simpa only [LinearMap.comp_apply, S, Module.Basis.constr_basis,
      fieldEvaluation, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe,
      Trivialization.symmL_apply _ hey] using hy i
  intro v
  have h := congrArg (fun L : E →ₗ[ℝ] TangentSpace I y ↦ L v) hmap
  simpa only [LinearMap.comp_apply, fieldEvaluation, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.coe_coe, Trivialization.symmL_apply _ hey] using h

variable [hBundle : RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- A compact neighbourhood admits a global smooth frame with uniformly bounded
model coordinates for all vectors of Riemannian norm at most one. -/
theorem exists_compact_local_frame [CompactSpace M] (x : M) :
    ∃ (S : E →ₗ[ℝ] Fields I M) (K : Set M) (C : ℝ),
      K ∈ 𝓝 x ∧ IsCompact K ∧ 0 < C ∧
      ∀ y ∈ K, ∀ v : TangentSpace I y, ‖v‖ ≤ 1 →
        ∃ u : E, ‖u‖ ≤ C ∧ S u y = v := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  obtain ⟨S, hS⟩ := exists_local_linear_smooth_frame (I := I) x
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) := by
    obtain ⟨g, hg, heq⟩ :=
      IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞)
        (F := E) (E := TangentSpace I : M → Type _)
    exact ⟨g, hg.continuous, heq⟩
  obtain ⟨C, hC, hbound⟩ :=
    eventually_norm_trivializationAt_lt E (TangentSpace I : M → Type _) x
  have hev : ∀ᶠ y in 𝓝 x, y ∈ e.baseSet ∧
      (∀ v : E, S v y = e.symm y v) ∧ ‖e.continuousLinearMapAt ℝ y‖ < C := by
    filter_upwards [e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x), hS, hbound] with y hy hSy hby
    exact ⟨hy, hSy, hby⟩
  obtain ⟨K, hKx, hKU, hK⟩ := local_compact_nhds hev
  refine ⟨S, K, C, hKx, hK, hC, ?_⟩
  intro y hy v hv
  obtain ⟨hey, hSy, hby⟩ := hKU hy
  refine ⟨e.continuousLinearMapAt ℝ y v, ?_, ?_⟩
  · exact (le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by simpa using hby.le))
  · rw [hSy]
    simpa only [Trivialization.continuousLinearMapAt_apply _ hey] using
      e.symm_apply_apply_mk hey v

/-- Pairing fields from a fixed linear family is jointly continuous in the point
and in the two model vectors. -/
theorem continuous_local_frame_pairing (S : E →ₗ[ℝ] Fields I M) :
    Continuous (fun p : M × (Fin 2 → E) ↦
      inner ℝ (S (p.2 0) p.1) (S (p.2 1) p.1)) := by
  let R (x : M) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ E) ℝ :=
    { toFun := fun U ↦ inner ℝ (S (U 0) x) (S (U 1) x)
      map_update_add' := by
        intro d U i u v
        cases Subsingleton.elim d (instDecidableEqFin 2)
        fin_cases i <;> simp [Function.update, map_add, inner_add_left, inner_add_right]
      map_update_smul' := by
        intro d U i c u
        cases Subsingleton.elim d (instDecidableEqFin 2)
        fin_cases i <;> simp [Function.update, map_smul, inner_smul_left, inner_smul_right] }
  apply continuous_multilinear_family R
  intro U
  exact (pairing (S (U 0)) (S (U 1))).contMDiff.continuous

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- Curvature of fields from a fixed linear family is jointly continuous in the
point and the four model vectors. -/
theorem continuous_local_frame_curvature (S : E →ₗ[ℝ] Fields I M) :
    Continuous (fun p : M × (Fin 4 → E) ↦
      curvatureForm cov p.1 (S (p.2 0)) (S (p.2 1)) (S (p.2 2)) (S (p.2 3))) := by
  let R (x : M) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ E) ℝ :=
    (pulledCurvatureForm cov x S).toMultilinearMap
  apply continuous_multilinear_family R
  intro U
  exact (pairing (curvature cov (S (U 0)) (S (U 1)) (S (U 2))) (S (U 3))).contMDiff.continuous

end Submission.Obl.SphereFlow__pic2_rounding
