import Mathlib
import Submission.Obl.SphereFlow__PoissonSurface__green_identity.LinAlg

/-!
# The frame pairing `⟨∇u, ∇w⟩`

`PairPred g₀ u w P` is the predicate `Pair` of the frozen statement: `P x` is
`du(e₁) dw(e₁) + du(e₂) dw(e₂)` for every orthonormal pair `e₁, e₂` at `x`.

* `pairFn`: a function satisfying it (`pairPred_pairFn`);
* `PairPred.unique`: it determines `P`;
* `PairPred.finset_sum`: it is additive in `u`;
* `PairPred.eq_zero_of_eventuallyEq_zero`: `P x = 0` where `u` vanishes near `x`.
-/

open Module Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__green_identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- The pairing predicate of the frozen statement. -/
def PairPred (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (u w P : M → ℝ) : Prop :=
  ∀ (x : M) (e₁ e₂ : TangentSpace I x), g₀.inner x e₁ e₁ = (1 : ℝ) →
    g₀.inner x e₂ e₂ = (1 : ℝ) → g₀.inner x e₁ e₂ = (0 : ℝ) →
    P x = mvfderiv I u x e₁ * mvfderiv I w x e₁ + mvfderiv I u x e₂ * mvfderiv I w x e₂

variable [FiniteDimensional ℝ E] (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
  (hE : finrank ℝ E = 2)

include hE in
theorem exists_isON_tangent (x : M) : ∃ v w : TangentSpace I x, IsON (E := E) (g₀.inner x) v w :=
  exists_isON (E := E) hE (g₀.symm x) (g₀.pos x)

/-- A chosen orthonormal pair at `x`. -/
noncomputable def onFst (x : M) : TangentSpace I x := (exists_isON_tangent g₀ hE x).choose

/-- A chosen orthonormal pair at `x`. -/
noncomputable def onSnd (x : M) : TangentSpace I x := (exists_isON_tangent g₀ hE x).choose_spec.choose

theorem isON_on (x : M) : IsON (E := E) (g₀.inner x) (onFst g₀ hE x) (onSnd g₀ hE x) :=
  (exists_isON_tangent g₀ hE x).choose_spec.choose_spec

variable (I) in
/-- The pairing `⟨∇u, ∇w⟩` computed in the chosen orthonormal pair. -/
noncomputable def pairFn (u w : M → ℝ) (x : M) : ℝ :=
  mvfderiv I u x (onFst g₀ hE x) * mvfderiv I w x (onFst g₀ hE x) +
    mvfderiv I u x (onSnd g₀ hE x) * mvfderiv I w x (onSnd g₀ hE x)

theorem pairPred_pairFn (u w : M → ℝ) : PairPred I g₀ u w (pairFn I g₀ hE u w) := by
  intro x e₁ e₂ h1 h2 h3
  have hON : IsON (E := E) (g₀.inner x) e₁ e₂ := ⟨h1, h2, h3⟩
  exact (hON.sum_eq hE (g₀.symm x) (isON_on g₀ hE x) (mvfderiv I u x) (mvfderiv I w x))

omit [FiniteDimensional ℝ E] in
theorem PairPred.apply_isON {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}
    {u w P : M → ℝ} (h : PairPred I g₀ u w P) {x : M} {e₁ e₂ : E}
    (he : IsON (E := E) (g₀.inner x) e₁ e₂) :
    P x = mvfderiv I u x e₁ * mvfderiv I w x e₁ + mvfderiv I u x e₂ * mvfderiv I w x e₂ :=
  h x e₁ e₂ he.1 he.2.1 he.2.2

include hE in
theorem PairPred.unique {u w P P' : M → ℝ} (h : PairPred I g₀ u w P) (h' : PairPred I g₀ u w P') :
    P = P' := by
  funext x
  rw [h.apply_isON (isON_on g₀ hE x), h'.apply_isON (isON_on g₀ hE x)]

omit [FiniteDimensional ℝ E] in
/-- The derivative of a finite sum of functions. -/
theorem mvfderiv_finset_sum {ι : Type*} (s : Finset ι) (a : ι → M → ℝ) (x : M)
    (ha : ∀ i ∈ s, MDifferentiableAt I 𝓘(ℝ) (a i) x) :
    mvfderiv I (fun y => ∑ i ∈ s, a i y) x = ∑ i ∈ s, mvfderiv I (a i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvfderiv_const (I := I) (0 : ℝ)
  | insert j s hj ih =>
    have hd : MDifferentiableAt I 𝓘(ℝ) (fun y => ∑ i ∈ s, a i y) x := by
      have := MDifferentiableAt.sum (t := s) (f := a) (z := x)
        (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      convert this using 1
      funext y
      simp
    simp only [Finset.sum_insert hj]
    rw [mvfderiv_fun_add (ha j (Finset.mem_insert_self j s)) hd,
      ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))]

theorem PairPred.finset_sum {ι : Type*} (s : Finset ι) (a : ι → M → ℝ) (w : M → ℝ)
    (P : ι → M → ℝ) (ha : ∀ i ∈ s, MDifferentiable I 𝓘(ℝ) (a i))
    (hP : ∀ i ∈ s, PairPred I g₀ (a i) w (P i)) :
    PairPred I g₀ (fun y => ∑ i ∈ s, a i y) w (fun y => ∑ i ∈ s, P i y) := by
  intro x e₁ e₂ h1 h2 h3
  rw [mvfderiv_finset_sum s a x (fun i hi => ha i hi x)]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => hP i hi x e₁ e₂ h1 h2 h3

include hE in
theorem PairPred.eq_zero_of_eventuallyEq_zero {u w P : M → ℝ} (h : PairPred I g₀ u w P) {x : M}
    (hu : u =ᶠ[𝓝 x] fun _ => 0) : P x = 0 := by
  have hd : mvfderiv I u x = 0 := by
    have : mvfderiv I u x = mvfderiv I (fun _ : M => (0 : ℝ)) x := by
      unfold mvfderiv
      rw [hu.mfderiv_eq]
      rfl
    rw [this, mvfderiv_const]
  rw [h.apply_isON (isON_on g₀ hE x), hd, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.zero_apply, zero_mul, zero_mul, add_zero]

end Submission.Obl.SphereFlow__PoissonSurface__green_identity
