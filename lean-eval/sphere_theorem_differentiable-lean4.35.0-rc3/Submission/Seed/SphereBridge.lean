/-
Seed for the lean-gap problem `sphere_theorem_differentiable` (our own code).

`exists_contMDiff_section_eq` below is adapted from Tau Ceti 522706e,
`TauCeti/Geometry/Manifold/VectorBundle/Section/Extension.lean`:
  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Released under Apache 2.0 license (http://www.apache.org/licenses/LICENSE-2.0).
Changes: moved into the namespace `Submission.Seed.SphereBridge`.
-/
import Mathlib
import ChallengeDeps

/-!
# Bridge from the challenge's predicates to Mathlib's Levi-Civita API

The challenge states metric compatibility with its own predicate
`LeanEval.Geometry.SphereTheorem.IsMetricCompatible`, which only quantifies over globally
`C^∞` vector fields. Mathlib's `CovariantDerivative.IsMetricCompatible` is the vanishing of a
pointwise tensor (equivalently: the identity for sections differentiable at the point). This
file proves that the two agree for a covariant derivative on the tangent bundle of a Hausdorff
finite-dimensional manifold, so that the hypotheses `_htor`, `_hmet` of the challenge give
`cov.IsLeviCivitaConnection`, and `cov` agrees with Mathlib's `leviCivitaConnection` on every
vector field differentiable at the point.

Main results (namespace `Submission.Seed.SphereBridge`):
* `exists_contMDiff_section_eq`: every fibre vector of a smooth vector bundle is the value of a
  globally smooth section;
* `exists_smooth_vectorField_eq`: the same for tangent vectors;
* `isMetricCompatible_mathlib`: challenge compatibility ⇒ Mathlib compatibility;
* `isMetricCompatible_of_mathlib`: Mathlib compatibility ⇒ challenge compatibility;
* `isMetricCompatible_iff`: the two predicates are equivalent;
* `isLeviCivitaConnection`: the challenge hypotheses give `cov.IsLeviCivitaConnection`;
* `apply_eq_leviCivitaConnection`: then `cov Y x v = leviCivitaConnection I M Y x v`
  whenever `Y` is differentiable at `x`;
* `isMetricCompatible_leviCivitaConnection`: Mathlib's Levi-Civita connection satisfies the
  challenge's compatibility predicate.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Submission.Seed.SphereBridge

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Every fibre vector is the value of a globally smooth section (Tau Ceti). -/
theorem exists_contMDiff_section_eq {x : M} (v : V x) :
    ∃ s : Π y : M, V y, CMDiff ∞ (T% s) ∧ s x = v := by
  obtain ⟨u, hu, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I F v
  obtain ⟨w, hwu, hw, hxw⟩ := mem_nhds_iff.mp hu
  obtain ⟨ρ, hρ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hw.mem_nhds hxw)).mem_iff.mp
      (hw.mem_nhds hxw)
  refine ⟨(ρ : M → ℝ) • FiberBundle.extend F v,
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hw hρ (hs.mono hwu), ?_⟩
  simp

end Extension

section Bridge

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)]

omit [CompleteSpace E] [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)] in
/-- Every tangent vector is the value of a globally smooth vector field. -/
theorem exists_smooth_vectorField_eq {x : M} (v : TangentSpace I x) :
    ∃ X : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) ∧ X x = v :=
  exists_contMDiff_section_eq I E v

omit [CompleteSpace E] in
/-- The challenge's metric compatibility (for globally smooth fields) implies Mathlib's
(the vanishing of the pointwise compatibility tensor). -/
theorem isMetricCompatible_mathlib
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (h : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov) :
    cov.IsMetricCompatible (M := M) (V := TangentSpace I) := by
  unfold CovariantDerivative.IsMetricCompatible
  funext x
  ext σ₀ τ₀ X₀
  obtain ⟨Y, hY, rfl⟩ := exists_smooth_vectorField_eq (I := I) σ₀
  obtain ⟨Z, hZ, rfl⟩ := exists_smooth_vectorField_eq (I := I) τ₀
  obtain ⟨X, -, rfl⟩ := exists_smooth_vectorField_eq (I := I) X₀
  have hY' : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hZ' : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  have key := h Y Z hY hZ x (X x)
  -- `simp` instantiates the lemma from the goal, which avoids the `TangentSpace`/`E`
  -- instance confusion (lean4#14949) that `rw [derivMetricTensor_apply ..]` runs into.
  simp (disch := assumption) [CovariantDerivative.derivMetricTensor_apply]
  rw [key]
  ring

omit [CompleteSpace E] in
/-- Mathlib's metric compatibility implies the challenge's. -/
theorem isMetricCompatible_of_mathlib
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (h : cov.IsMetricCompatible (M := M) (V := TangentSpace I)) :
    LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov := by
  intro Y Z hY hZ x v
  obtain ⟨X, -, rfl⟩ := exists_smooth_vectorField_eq (I := I) v
  exact h.mvfderiv_inner_eq X ((hY x).mdifferentiableAt (by simp))
    ((hZ x).mdifferentiableAt (by simp))

omit [CompleteSpace E] in
/-- The challenge's metric compatibility is Mathlib's. -/
theorem isMetricCompatible_iff
    (cov : CovariantDerivative I E (TangentSpace I (M := M))) :
    LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov ↔
      cov.IsMetricCompatible (M := M) (V := TangentSpace I) :=
  ⟨isMetricCompatible_mathlib cov, isMetricCompatible_of_mathlib cov⟩

/-- The challenge's hypotheses `_htor`, `_hmet` say that `cov` is a Levi-Civita connection in
Mathlib's sense. -/
theorem isLeviCivitaConnection
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov) :
    cov.IsLeviCivitaConnection :=
  ⟨isMetricCompatible_mathlib cov hmet, htor⟩

/-- Under the challenge's hypotheses, `cov` is Mathlib's `leviCivitaConnection` on every vector
field differentiable at the point. -/
theorem apply_eq_leviCivitaConnection
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    (htor : cov.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cov Y x v = CovariantDerivative.leviCivitaConnection I M Y x v :=
  (isLeviCivitaConnection cov htor hmet).uniqueness I
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I) hY v

omit [CompleteSpace E] in
/-- Mathlib's Levi-Civita connection satisfies the challenge's compatibility predicate. -/
theorem isMetricCompatible_leviCivitaConnection :
    LeanEval.Geometry.SphereTheorem.IsMetricCompatible
      (CovariantDerivative.leviCivitaConnection I M) :=
  isMetricCompatible_of_mathlib _ (CovariantDerivative.isMetricCompatible_leviCivitaConnection I)

omit [T2Space M] in
/-- Mathlib's Levi-Civita connection is torsion-free (restated for convenience). -/
theorem torsion_leviCivitaConnection :
    (CovariantDerivative.leviCivitaConnection I M).torsion = 0 :=
  CovariantDerivative.torsion_leviCivitaConnection_eq_zero I

end Bridge


end Submission.Seed.SphereBridge
