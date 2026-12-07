import Submission.Obl.SphereFlow__connection_regularity.Basic

/-!
The Koszul formula makes the metric pairings of a Levi-Civita derivative locally smooth.
-/

open Bundle Set Function
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__connection_regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {x : M} {X Y Z : Π y : M, TangentSpace I y}

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
lemma contMDiffAt_inner_vectorField
    (hX : ContMDiffAt I I.tangent ∞ (T% X) x)
    (hY : ContMDiffAt I I.tangent ∞ (T% Y) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ inner ℝ (X y) (Y y)) x :=
  ContMDiffAt.inner_bundle hX hY

/-- Koszul expresses this pairing using smooth scalar derivatives and Lie brackets. -/
lemma contMDiffAt_inner_cov (hcov : cov.IsLeviCivitaConnection)
    (hX : ContMDiffAt I I.tangent ∞ (T% X) x)
    (hY : ContMDiffAt I I.tangent ∞ (T% Y) x)
    (hZ : ContMDiffAt I I.tangent ∞ (T% Z) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ inner ℝ (cov Y y (X y)) (Z y)) x := by
  let : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have h₁ := contMDiffAt_mvfderiv_apply (contMDiffAt_inner_vectorField hY hZ) hX
  have h₂ := contMDiffAt_mvfderiv_apply (contMDiffAt_inner_vectorField hZ hX) hY
  have h₃ := contMDiffAt_mvfderiv_apply (contMDiffAt_inner_vectorField hX hY) hZ
  have h₄ := contMDiffAt_inner_vectorField hY
    (hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hZ (by simp))
  have h₅ := contMDiffAt_inner_vectorField hZ
    (hY.mlieBracket_vectorField (m := ⊤) (n := ⊤) hX (by simp))
  have h₆ := contMDiffAt_inner_vectorField hX
    (hZ.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp))
  have hh := (((((h₁.add h₂).sub h₃).sub h₄).sub h₅).add h₆).div_const 2
  apply hh.congr_of_eventuallyEq
  -- Local C¹ regularity suffices to apply the identity throughout a neighborhood.
  have HX := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hX.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have HY := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hY.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have HZ := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hZ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  filter_upwards [HX, HY, HZ] with y hX' hY' hZ'
  exact (hcov.apply_eq I (hX'.mdifferentiableAt one_ne_zero)
    (hY'.mdifferentiableAt one_ne_zero) (hZ'.mdifferentiableAt one_ne_zero))

end Submission.Obl.SphereFlow__connection_regularity
