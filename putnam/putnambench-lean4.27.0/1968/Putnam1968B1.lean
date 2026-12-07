import Mathlib

open MeasureTheory
open scoped ProbabilityTheory

abbrev putnam_1968_b1_solution : ℝ → ℝ → ℝ → ℝ := fun a b c => a + b - c
/--
The random variables $X, Y$ can each take a finite number of integer values. They are not necessarily independent. Express $\mathrm{prob}(\min(X, Y) = k)$ in terms of $p_1 = \mathrm{prob}(X = k)$, $p_2 = \mathrm{prob}(Y = k)$ and $p_3 = \mathrm{prob(max(X, Y) = k)$.
-/
theorem putnam_1968_b1
    {Ω : Type*}
    [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (X Y : Ω → ℤ)
    (hX : Measurable X)
    (hY : Measurable Y)
    (hX' : Set.Finite (X '' Set.univ))
    (hY' : Set.Finite (Y '' Set.univ))
    (k : ℤ) :
    (ℙ {ω : Ω | min (X ω) (Y ω) = k}).toReal =
      putnam_1968_b1_solution (ℙ (X⁻¹' {k})).toReal (ℙ (Y⁻¹' {k})).toReal
      (ℙ {ω : Ω | max (X ω) (Y ω) = k}).toReal :=
  by
  have _ := hX'
  have _ := hY'
  let N : Set Ω := {ω : Ω | min (X ω) (Y ω) = k}
  let M : Set Ω := {ω : Ω | max (X ω) (Y ω) = k}
  let E : Set Ω := X ⁻¹' {k}
  let F : Set Ω := Y ⁻¹' {k}
  have hM : MeasurableSet M := by
    dsimp [M]
    exact (hX.max hY) (measurableSet_singleton k)
  have hF : MeasurableSet F := by
    dsimp [F]
    exact hY (measurableSet_singleton k)
  have hUnion : N ∪ M = E ∪ F := by
    ext ω
    simp [N, M, E, F]
    omega
  have hInter : N ∩ M = E ∩ F := by
    ext ω
    simp [N, M, E, F]
    omega
  have hNM := measureReal_union_add_inter (μ := (ℙ : Measure Ω)) (s := N) (t := M) hM
  rw [hUnion, hInter] at hNM
  have hEF := measureReal_union_add_inter (μ := (ℙ : Measure Ω)) (s := E) (t := F) hF
  change (ℙ : Measure Ω).real N =
    (ℙ : Measure Ω).real E + (ℙ : Measure Ω).real F - (ℙ : Measure Ω).real M
  linarith
