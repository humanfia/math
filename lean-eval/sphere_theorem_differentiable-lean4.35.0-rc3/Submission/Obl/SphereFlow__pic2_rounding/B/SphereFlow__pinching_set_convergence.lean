import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__RicciFlow__maximal_existence
import Submission.Obl.SphereFlow__RicciFlow__curvature_stays_in_invariant_set
import Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar
import Submission.Obl.SphereFlow__pic2_rounding.B.SphereFlow__RicciFlow__pinched_singularity_rounding
import Submission.Obl.SphereFlow__connected_rounding_assembly
import Submission.Obl.SphereFlow__sectional_gram_identity
set_option linter.unusedVariables false

/-!
# `Submission.Obl.SphereFlow__pic2_rounding.B.SphereFlow.pinching_set_convergence`

Glue of the split of o023 (see `PROOF.md` of the split). On each connected component of `M`:

* the PIC2 hypothesis with `a = b = 0` gives positive scalar curvature (`scal_pos_of_pic2`);
* `RicciFlow.finite_time_of_positive_scalar` bounds the existence time of every Ricci flow
  from `(g₀, cov)` by some `L₀`;
* `RicciFlow.maximal_existence`, run up to the horizon `max L₀ 0 + 1`, gives a flow that must
  therefore be singular;
* `RicciFlow.curvature_stays_in_invariant_set` keeps its curvature in the pinching set `F`;
* `RicciFlow.pinched_singularity_rounding` gives a metric of constant sectional curvature.

The components are handled with the helpers of the accepted o018
(`connected_rounding_assembly`): restriction of the data to a component, extension of
frames by zero, and gluing of the component metrics and connections. The accepted o003, o004
and o019 turn "sectional curvature `κ` on orthonormal pairs" into the Gram identity.
-/

open Bundle Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding.B.SphereFlow__pinching_set_convergence

open Submission.Obl.SphereFlow__connected_rounding_assembly

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- `R(X, X) Z = 0`: the two second-derivative terms cancel and `[X, X] = 0`. -/
lemma curv_self (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X Z : (x : M) → TangentSpace I x) (x : M) :
    LeanEval.Geometry.SphereTheorem.curv cov X X Z x = 0 := by
  simp [LeanEval.Geometry.SphereTheorem.curv, VectorField.mlieBracket_self]

/-- In dimension `≥ 4`, two distinct indices can be completed to four distinct ones. -/
lemma exists_two_other {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ∃ k l : Fin n, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [hij.symm]
  have hcard : 1 < (((Finset.univ : Finset (Fin n)).erase i).erase j).card := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk, l, hl, hkl⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk hl
  exact ⟨k, l, hkl, hk.2, hk.1, hl.2, hl.1⟩

/-- Four distinct indices give an injective four-frame of indices. -/
lemma vec4_injective {n : ℕ} {i k j l : Fin n} (h1 : k ≠ i) (h2 : j ≠ i) (h3 : l ≠ i)
    (h4 : k ≠ j) (h5 : k ≠ l) (h6 : l ≠ j) : Function.Injective ![i, k, j, l] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

/-- The PIC2 hypothesis of o023 with `a = b = 0` makes every frame sectional curvature
`R_ijij` (`i ≠ j`) positive: `(X i, X k, X j, X l)` is an orthonormal four-frame. -/
lemma frame_sectional_pos (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : 4 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hp : ∀ X : Fin 4 → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) →
      ∀ x : M, (∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) →
      ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 →
      0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 2) (X 2) x) (X 0 x) +
        a ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 3) (X 3) x) (X 0 x) +
        b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 2) (X 2) x) (X 1 x) +
        a ^ 2 * b ^ 2 *
          g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 3) (X 3) x) (X 1 x) -
        2 * a * b * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 1) (X 3) x) (X 2 x))
    (X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x)
    (hX : ∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x)))
    (x : M) (hon : ∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (i j : Fin (Module.finrank ℝ E)) (hij : i ≠ j) :
    0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X j) x) (X i x) := by
  obtain ⟨k, l, hkl, hki, hkj, hli, hlj⟩ := exists_two_other hdim i j hij
  have hσ : Function.Injective ![i, k, j, l] :=
    vec4_injective hki (Ne.symm hij) hli hkj hkl hlj
  have hY : ∀ a b : Fin 4, g₀.inner x (X (![i, k, j, l] a) x) (X (![i, k, j, l] b) x) =
      if a = b then 1 else 0 := fun a b =>
    (hon _ _).trans (by simp only [hσ.eq_iff])
  have h := hp (fun a => X (![i, k, j, l] a)) (fun a => hX _) x hY 0 0
    (by norm_num) (by norm_num)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
    add_zero, sub_zero] at h
  exact h

/-- Positive scalar curvature in every orthonormal frame, from PIC2. -/
lemma scal_pos_of_pic2 (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : 4 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hp : ∀ X : Fin 4 → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) →
      ∀ x : M, (∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) →
      ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 →
      0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 2) (X 2) x) (X 0 x) +
        a ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 3) (X 3) x) (X 0 x) +
        b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 2) (X 2) x) (X 1 x) +
        a ^ 2 * b ^ 2 *
          g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 3) (X 3) x) (X 1 x) -
        2 * a * b * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 1) (X 3) x) (X 2 x)) :
    ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) →
      ∀ x : M, (∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) →
      0 < ∑ i, ∑ j, g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X j) x) (X i x) := by
  intro X hX x hon
  have hnonneg : ∀ i j, 0 ≤ g₀.inner x
      (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X j) x) (X i x) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [curv_self]
    · exact (frame_sectional_pos g₀ hdim cov hp X hX x hon i j hij).le
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let j₀ : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := by simp [i₀, j₀, Fin.ext_iff]
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => hnonneg i j))
    ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hnonneg i₀ j)
      ⟨j₀, Finset.mem_univ _, frame_sectional_pos g₀ hdim cov hp X hX x hon i₀ j₀ hij₀⟩⟩

end Curvature

section Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless]

/-- Curvature of the restriction of `cov` to a closed open set, on fields of the open set,
is the curvature of `cov` on the fields extended by zero. -/
lemma curv_restrict (U : Opens M) (hU : IsClosed (U : Set M))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : cov.ContMDiffCovariantDerivative (⊤ : ℕ∞))
    (X Y Z : (x : U) → TangentSpace I x)
    (hX : ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : U => Bundle.TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : U => Bundle.TotalSpace.mk' E x (Y x)))
    (hZ : ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : U => Bundle.TotalSpace.mk' E x (Z x)))
    (x : U) :
    LeanEval.Geometry.SphereTheorem.curv (restrictCov U cov) X Y Z x =
      LeanEval.Geometry.SphereTheorem.curv cov (extendField U X) (extendField U Y)
        (extendField U Z) x.val := by
  have h := restrictCov_curv U cov hc (extendField U X) (extendField U Y) (extendField U Z)
    (contMDiff_extendField U hU X hX) (contMDiff_extendField U hU Y hY)
    (contMDiff_extendField U hU Z hZ) x
  simp only [extendField_val] at h
  exact h

end Components

/-- o023 on a connected manifold, with positive scalar curvature in place of PIC2: the four
children in sequence. The output is in the form o018's gluing helpers take. -/
theorem connected_case {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : 4 ≤ Module.finrank ℝ E)
    (hg₀ : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative (⊤ : ℕ∞)) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    (hscal : ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) →
      ∀ x : M, (∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) →
      0 < ∑ i, ∑ j, g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X j) x) (X i x))
    (F : Set (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Fin (Module.finrank ℝ E) → ℝ))
    (hFc : IsClosed F) (hFcv : Convex ℝ F)
    (hFO : ∀ A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ,
      (∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0) → ∀ R ∈ F,
      (fun i j k l => ∑ a, ∑ b, ∑ c, ∑ d, A i a * A j b * A k c * A l d * R a b c d) ∈ F)
    (hFode : ∀ (R : ℝ → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
        Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) (T : ℝ),
      R 0 ∈ F → (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (fun i j k l => ∑ p, ∑ q,
        (R t i j p q * R t k l p q + 2 * R t i p k q * R t j p l q -
          2 * R t i p l q * R t j p k q)) (Set.Icc 0 T) t) →
      ∀ t ∈ Set.Icc 0 T, R t ∈ F)
    (hFpinch : ∀ ε : ℝ, 0 < ε → ε < 1 → Bornology.IsBounded {R | R ∈ F ∧
      ¬∀ u v w z : Fin (Module.finrank ℝ E) → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 →
        ∑ i, u i * v i = 0 → ∑ i, w i * w i = 1 → ∑ i, z i * z i = 1 → ∑ i, w i * z i = 0 →
        ε * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * w i * z j * w k * z l) ≤
          (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * u i * v j * u k * v l)})
    (hFT : ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) →
      ∀ x : M, (∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) →
      (fun i j k l => g₀.inner x
        (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X l) x) (X k x)) ∈ F) :
    ∃ (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
      (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (k : ℝ),
      ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
        (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) ∧
      cov'.ContMDiffCovariantDerivative (⊤ : ℕ∞) ∧ cov'.torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (Bundle.RiemannianBundle.mk g) cov' ∧ 0 < k ∧
      ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
        ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 → g.inner x (X x) (Y x) = 0 →
          g.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = k := by
  -- Every Ricci flow from `(g₀, cov)` stops before `L₀`.
  obtain ⟨L₀, hL₀⟩ :=
    Submission.SphereFlow.RicciFlow.finite_time_of_positive_scalar g₀ hg₀ cov hcov htor hmet hscal
  -- The maximal flow, run up to a horizon beyond `L₀`.
  obtain ⟨T, hT0, hTL, g, D, hg0, hD0, hconn, hsm, heq, hCU⟩ :=
    Submission.SphereFlow.RicciFlow.maximal_existence g₀ hg₀ cov hcov htor hmet
      (max L₀ 0 + 1) (by positivity)
  have hTL₀ : T ≤ L₀ := hL₀ g D T hg0 hD0 hconn hsm heq
  -- So it stops before the horizon: its curvature is unbounded.
  have hunb := hCU (by linarith [le_max_left L₀ 0])
  -- Its curvature stays in `F`.
  have hF0 : ∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) →
      ∀ x : M, (∀ i j, (g 0).inner x (X i x) (X j x) = if i = j then 1 else 0) →
      (fun i j k l => (g 0).inner x
        (LeanEval.Geometry.SphereTheorem.curv (D 0) (X i) (X j) (X l) x) (X k x)) ∈ F := by
    rw [hg0, hD0]
    exact hFT
  have hFt := Submission.SphereFlow.RicciFlow.curvature_stays_in_invariant_set g D T hconn hsm
    heq F hFc hFcv hFO hFode hF0
  -- The singular pinched flow gives a metric of constant sectional curvature.
  obtain ⟨g', cov', κ, hκ, hg'w, htor', hmet', hsec⟩ :=
    Submission.Obl.SphereFlow__pic2_rounding.B.SphereFlow.RicciFlow.pinched_singularity_rounding (by omega) g D T hconn hsm heq
      hunb F hFpinch hFt
  have hg's := Submission.SphereFlow.metric_regularity g' hg'w
  exact ⟨g', cov', κ, hg's, Submission.SphereFlow.connection_regularity g' hg's cov' htor' hmet',
    htor', hmet', hκ, hsec⟩

end Submission.Obl.SphereFlow__pic2_rounding.B.SphereFlow__pinching_set_convergence

open Submission.Obl.SphereFlow__connected_rounding_assembly
  Submission.Obl.SphereFlow__pic2_rounding.B.SphereFlow__pinching_set_convergence in
theorem Submission.Obl.SphereFlow__pic2_rounding.B.SphereFlow.pinching_set_convergence : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), 4 ≤ Module.finrank ℝ E → ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ cov : CovariantDerivative I E (TangentSpace I : M → Type _), cov.ContMDiffCovariantDerivative (⊤ : ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → (∀ X : Fin 4 → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) → ∀ a b : ℝ, a ∈ Set.Icc (-1 : ℝ) 1 → b ∈ Set.Icc (-1 : ℝ) 1 → 0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 2) (X 2) x) (X 0 x) + a ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 3) (X 3) x) (X 0 x) + b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 2) (X 2) x) (X 1 x) + a ^ 2 * b ^ 2 * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 1) (X 3) (X 3) x) (X 1 x) - 2 * a * b * g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X 0) (X 1) (X 3) x) (X 2 x)) → ∀ F : Set (Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ), IsClosed F → Convex ℝ F → (∀ A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ, (∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0) → ∀ R ∈ F, (fun i j k l => ∑ a, ∑ b, ∑ c, ∑ d, A i a * A j b * A k c * A l d * R a b c d) ∈ F) → (∀ (R : ℝ → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) (T : ℝ), R 0 ∈ F → (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (fun i j k l => ∑ p, ∑ q, (R t i j p q * R t k l p q + 2 * R t i p k q * R t j p l q - 2 * R t i p l q * R t j p k q)) (Set.Icc 0 T) t) → ∀ t ∈ Set.Icc 0 T, R t ∈ F) → (∀ ε : ℝ, 0 < ε → ε < 1 → Bornology.IsBounded {R | R ∈ F ∧ ¬∀ u v w z : Fin (Module.finrank ℝ E) → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 → ∑ i, u i * v i = 0 → ∑ i, w i * w i = 1 → ∑ i, z i * z i = 1 → ∑ i, w i * z i = 0 → ε * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * w i * z j * w k * z l) ≤ (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * u i * v j * u k * v l)}) → (∀ X : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X i x))) → ∀ x : M, (∀ i j, g₀.inner x (X i x) (X j x) = if i = j then 1 else 0) → (fun i j k l => g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov (X i) (X j) (X l) x) (X k x)) ∈ F) → ∃ (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cov' : CovariantDerivative I E (TangentSpace I : M → Type _)) (κ : M → ℝ), (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => g.inner x (X x) (Y x))) ∧ cov'.torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g) cov' ∧ IsLocallyConstant κ ∧ (∀ x, 0 < κ x) ∧ ∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x, g.inner x (LeanEval.Geometry.SphereTheorem.curv cov' X Y Y x) (X x) = κ x * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) - g.inner x (X x) (Y x) ^ 2) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ g₀ hdim hg₀ cov hcov htor hmet hp F hFc hFcv hFO hFode
    hFpinch hFT
  classical
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let (c : ConnectedComponents M) : CompactSpace (componentOpen c) := componentOpen_compact c
  let (c : ConnectedComponents M) : ConnectedSpace (componentOpen c) :=
    componentOpen_connected c
  have hscal := scal_pos_of_pic2 g₀ hdim cov hp
  -- The connected case on every component, with the data restricted to it.
  have hcomp (c : ConnectedComponents M) :
      ∃ (g : Bundle.RiemannianMetric (TangentSpace I : componentOpen c → Type _))
        (d : CovariantDerivative I E (TangentSpace I : componentOpen c → Type _)) (k : ℝ),
        ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
          (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) ∧
        d.ContMDiffCovariantDerivative ∞ ∧ d.torsion = 0 ∧
        @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I
          (componentOpen c) _ _ _ ⟨g⟩ d ∧ 0 < k ∧
        ∀ (X Y : (x : componentOpen c) → TangentSpace I x),
          ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
          ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
            g.inner x (X x) (Y x) = 0 →
            g.inner x (LeanEval.Geometry.SphereTheorem.curv d X Y Y x) (X x) = k := by
    let U := componentOpen c
    have hU : IsClosed (U : Set M) := componentOpen_closed c
    have hg := restrictMetric_smooth U hU g₀ hg₀
    have hdt := restrictCov_torsion U cov htor
    have hdm := restrictCov_compatible U hU g₀ hg₀ cov hmet
    have hdc := Submission.SphereFlow.connection_regularity _ hg _ hdt hdm
    -- A frame of `U` orthonormal at `x` extends by zero to a frame of `M` orthonormal at `x`,
    -- with the same frame tensor.
    have hext : ∀ X : Fin (Module.finrank ℝ E) → (x : U) → TangentSpace I x,
        (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : U => Bundle.TotalSpace.mk' E x (X i x))) →
        ∀ x : U, (∀ i j, (restrictMetric U g₀).inner x (X i x) (X j x) =
          if i = j then 1 else 0) →
        (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞)
          (fun x : M => Bundle.TotalSpace.mk' E x (extendField U (X i) x))) ∧
        (∀ i j, g₀.inner x.val (extendField U (X i) x.val) (extendField U (X j) x.val) =
          if i = j then 1 else 0) ∧
        ∀ i j l k, (restrictMetric U g₀).inner x
            (LeanEval.Geometry.SphereTheorem.curv (restrictCov U cov) (X i) (X j) (X l) x) (X k x) =
          g₀.inner x.val (LeanEval.Geometry.SphereTheorem.curv cov (extendField U (X i))
            (extendField U (X j)) (extendField U (X l)) x.val) (extendField U (X k) x.val) := by
      intro X hX x hon
      refine ⟨fun i => contMDiff_extendField U hU (X i) (hX i), fun i j => ?_, fun i j l k => ?_⟩
      · simp only [extendField_val]
        exact hon i j
      · rw [curv_restrict U hU cov hcov (X i) (X j) (X l) (hX i) (hX j) (hX l) x, extendField_val]
        rfl
    refine connected_case (restrictMetric U g₀) hdim hg (restrictCov U cov) hdc hdt hdm ?_ F
      hFc hFcv hFO hFode hFpinch ?_
    · intro X hX x hon
      obtain ⟨hX', hon', hcurv⟩ := hext X hX x hon
      have h := hscal (fun i => extendField U (X i)) hX' x.val hon'
      simp only [hcurv]
      exact h
    · intro X hX x hon
      obtain ⟨hX', hon', hcurv⟩ := hext X hX x hon
      have h := hFT (fun i => extendField U (X i)) hX' x.val hon'
      have he : (fun i j k l => (restrictMetric U g₀).inner x
          (LeanEval.Geometry.SphereTheorem.curv (restrictCov U cov) (X i) (X j) (X l) x) (X k x)) =
          (fun i j k l => g₀.inner x.val (LeanEval.Geometry.SphereTheorem.curv cov
            (extendField U (X i)) (extendField U (X j)) (extendField U (X l)) x.val)
            (extendField U (X k) x.val)) := by
        funext i j k l
        exact hcurv i j l k
      rw [he]
      exact h
  choose G D k hG hD hT hMet hk hcurv using hcomp
  -- Glue the component metrics and connections (o018's helpers).
  have hgs := glueMetric_smooth G hG
  have hdt := glueCov_torsion D hT
  have hdm := glueCov_compatible G D hG hMet
  have hdc := Submission.SphereFlow.connection_regularity _ hgs _ hdt hdm
  have hsec : ∀ (X Y : (x : M) → TangentSpace I x),
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ x, (glueMetric G).inner x (X x) (X x) = 1 → (glueMetric G).inner x (Y x) (Y x) = 1 →
        (glueMetric G).inner x (X x) (Y x) = 0 →
        (glueMetric G).inner x (LeanEval.Geometry.SphereTheorem.curv (glueCov D) X Y Y x) (X x) =
          k (ConnectedComponents.mk x) := by
    intro X Y hX hY x hXX hYY hXY
    let c := ConnectedComponents.mk x
    have h := hcurv c (fun y ↦ X y.val) (fun y ↦ Y y.val)
      (fun y ↦ (contMDiffAt_restrict_iff (componentOpen c) X y).mpr (hX y.val))
      (fun y ↦ (contMDiffAt_restrict_iff (componentOpen c) Y y).mpr (hY y.val))
      (componentPoint x) hXX hYY hXY
    have he := glueCov_curv D c X Y Y (componentPoint x)
      ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
    exact (congrArg (fun v : E ↦ (G c).inner (componentPoint x) v (X x)) he).trans h
  exact ⟨glueMetric G, glueCov D, fun x ↦ k (ConnectedComponents.mk x),
    fun X Y hX hY => metric_pair_smooth _ hgs X Y hX hY, hdt, hdm,
    component_curvature_locallyConstant k, fun x ↦ hk _,
    Submission.SphereFlow.sectional_gram_identity _ hgs _ _ hdc hdt hdm hsec⟩
