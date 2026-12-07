import Submission.Obl.SphereFlow__pic2_rounding.TensorInterpolation
import Submission.Obl.SphereFlow__pic2_rounding.ManifoldSchur

/-! Quantitative Schur estimates from genuine covariant tensor bounds. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)

/-- The scalar evaluation of the metric wedge in the curvature convention
`R(i,j,k,l) = g(R(e_i,e_j)e_l,e_k)`. -/
noncomputable def roundEvaluation (X : Fin 4 → Fields I M) : Scalars I M :=
  pairing (X 0) (X 2) * pairing (X 1) (X 3) -
    pairing (X 0) (X 3) * pairing (X 1) (X 2)

include hmet in
theorem tensor_defect_derivative
    (T : SmoothTensor (I := I) (M := M) 4)
    (D : SmoothTensor (I := I) (M := M) 5) (hD : T.IsDerivative cov D)
    (κ : Scalars I M)
    (hT : ∀ X : Fin 4 → Fields I M,
      T.eval X = rm cov (X 0) (X 1) (X 3) (X 2) - κ * roundEvaluation X)
    (A : Fields I M) (X : Fin 4 → Fields I M) (x : M) :
    D.eval (Fin.cons A X) x = drm cov A (X 0) (X 1) (X 3) (X 2) x -
      dir A κ x *
        (inner ℝ (X 0 x) (X 2 x) * inner ℝ (X 1 x) (X 3 x) -
          inner ℝ (X 0 x) (X 3 x) * inner ℝ (X 1 x) (X 2 x)) := by
  have hd := hD A X x
  change dir A (T.eval X) x = D.eval (Fin.cons A X) x +
    ∑ i, T.eval (Function.update X i (nabla cov A (X i))) x at hd
  rw [hT, map_sub, schur_dir_mul] at hd
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hT, roundEvaluation,
    Function.update_apply] at hd
  norm_num only [Fin.succ, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_ofNat,
    Fin.coe_ofNat_eq_mod, ite_true, ite_false] at hd
  simp only [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 4) = 2 from rfl,
    show (⟨3, by omega⟩ : Fin 4) = 3 from rfl] at hd
  have hp (U V : Fields I M) :
      dir A (pairing U V) = pairing (nabla cov A U) V + pairing U (nabla cov A V) :=
    direction_pairing cov hmet A U V
  simp only [map_sub, schur_dir_mul, hp, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
    ContMDiffMap.coe_add, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, pairing_apply] at hd
  rw [drm_eq cov hmet]
  linear_combination -hd

/-- A specified unit tangent vector can be made the first vector of an
orthonormal basis. -/
theorem orthonormalBasis_with_vector (x : M) (v : TangentSpace I x) (hv : ‖v‖ = 1)
    (hn : 0 < Module.finrank ℝ E) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      b ⟨0, hn⟩ = v := by
  classical
  let i : Fin (Module.finrank ℝ E) := ⟨0, hn⟩
  have hv' : Orthonormal ℝ (({i} : Set (Fin (Module.finrank ℝ E))).domRestrict
      (fun _ => v)) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.1 = i := Set.mem_singleton_iff.mp a.2
    have hb : b.1 = i := Set.mem_singleton_iff.mp b.2
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst b
    change inner ℝ v v = if a = a then 1 else 0
    simp [hv]
  obtain ⟨b, hb⟩ := hv'.exists_orthonormalBasis_extension_of_card_eq (by
    rw [Fintype.card_fin]
    rfl)
  exact ⟨b, hb i (Set.mem_singleton i)⟩

variable [CompactSpace M]

include hmet in
/-- The quantitative Schur estimate with an explicit rate. If the curvature
defect has size at most `A` and its second covariant derivative has size at
most `B`, then every unit directional derivative of its round factor is at
most `6 sqrt(A B)`. -/
theorem schur_bound_of_tensor_bounds
    (hn : 3 ≤ Module.finrank ℝ E) (htor : cov.torsion = 0)
    (T : SmoothTensor (I := I) (M := M) 4)
    (D : SmoothTensor (I := I) (M := M) 5)
    (DD : SmoothTensor (I := I) (M := M) 6)
    (hD : T.IsDerivative cov D) (hDD : D.IsDerivative cov DD)
    (κ : Scalars I M)
    (hT : ∀ X : Fin 4 → Fields I M,
      T.eval X = rm cov (X 0) (X 1) (X 3) (X 2) - κ * roundEvaluation X)
    {A B : ℝ} (hB : 0 ≤ B)
    (hTbound : ∀ X : Fin 4 → Fields I M, ∀ x, UnitFields X x → |T.eval X x| ≤ A)
    (hDDbound : ∀ X : Fin 6 → Fields I M, ∀ x, UnitFields X x → |DD.eval X x| ≤ B)
    (x : M) (v : TangentSpace I x) (hv : ‖v‖ = 1) :
    |mvfderiv I κ x v| ≤ 6 * Real.sqrt (A * B) := by
  classical
  have hn0 : 0 < Module.finrank ℝ E := by omega
  obtain ⟨b, hb⟩ := orthonormalBasis_with_vector x v hv hn0
  choose V hV hVx using fun i : Fin (Module.finrank ℝ E) =>
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (b i)
  let e : Fin (Module.finrank ℝ E) → Fields I M := fun i => ⟨V i, hV i⟩
  have he (i : Fin (Module.finrank ℝ E)) : e i x = b i := hVx i
  have horth (i j : Fin (Module.finrank ℝ E)) :
      inner ℝ (e i x) (e j x) = if i = j then 1 else 0 := by
    rw [he, he]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hunit (i : Fin (Module.finrank ℝ E)) : ‖e i x‖ = 1 := by
    rw [he]
    exact b.orthonormal.norm_eq_one i
  have hdefect (a i j k l : Fin (Module.finrank ℝ E)) :
      |drm cov (e a) (e i) (e j) (e l) (e k) x - dir (e a) κ x *
        (inner ℝ (e i x) (e k x) * inner ℝ (e j x) (e l x) -
          inner ℝ (e i x) (e l x) * inner ℝ (e j x) (e k x))| ≤
        2 * Real.sqrt (A * B) := by
    have hu : UnitFields (Fin.cons (e a) ![e i, e j, e k, e l]) x := by
      intro p
      fin_cases p <;> simp [hunit]
    have h := tensor_interpolation_abs cov hmet T D DD hD hDD hB hTbound hDDbound
      (Fin.cons (e a) ![e i, e j, e k, e l]) x hu
    rw [tensor_defect_derivative cov hmet T D hD κ hT] at h
    exact h
  have hs := schur_component_bound cov hn htor κ e x horth hdefect ⟨0, hn0⟩
  simp only [dir_apply, he, hb] at hs
  linarith

end Submission.Obl.SphereFlow__pic2_rounding
