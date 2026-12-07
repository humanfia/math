import Mathlib

open Nat Topology Filter MeasureTheory

private lemma putnam_2004_a6_integral_sq_sub_mean_eq {β : Type*} [MeasurableSpace β]
    (μ : MeasureTheory.Measure β) [MeasureTheory.IsProbabilityMeasure μ] {g : β → ℝ}
    (hg : MeasureTheory.MemLp g 2 μ) :
    (∫ x : β, (g x - ∫ z : β, g z ∂μ) ^ 2 ∂μ) =
      (∫ x : β, g x ^ 2 ∂μ) - (∫ z : β, g z ∂μ) ^ 2 := by
  have h1 := ProbabilityTheory.variance_eq_integral (μ := μ) hg.aemeasurable
  have h2 := ProbabilityTheory.variance_eq_sub (μ := μ) hg
  rw [h1] at h2
  simpa [Pi.pow_apply] using h2

/--
Suppose that $f(x,y)$ is a continuous real-valued function on the unit square $0 \leq x \leq 1,0 \leq y \leq 1$. Show that $\int_0^1 \left(\int_0^1 f(x,y)dx\right)^2dy+\int_0^1 \left(\int_0^1 f(x,y)dy\right)^2dx \leq \left(\int_0^1 \int_0^1 f(x,y)dx\,dy\right)^2+\int_0^1 \int_0^1 [f(x,y)]^2dx\,dy$.
-/
theorem putnam_2004_a6
(f : (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) → ℝ)
(fcont : Continuous f)
: (∫ y : Set.Icc (0 : ℝ) 1, (∫ x : Set.Icc (0 : ℝ) 1, f (x, y)) ^ 2) + (∫ x : Set.Icc (0 : ℝ) 1, (∫ y : Set.Icc (0 : ℝ) 1, f (x, y)) ^ 2) ≤ (∫ y : Set.Icc (0 : ℝ) 1, (∫ x : Set.Icc (0 : ℝ) 1, f (x, y))) ^ 2 + (∫ y : Set.Icc (0 : ℝ) 1, (∫ x : Set.Icc (0 : ℝ) 1, (f (x, y)) ^ 2)) :=
by
  let α := Set.Icc (0 : ℝ) 1
  let A : α → ℝ := fun y => ∫ x : α, f (x, y)
  let B : α → ℝ := fun x => ∫ y : α, f (x, y)
  let M : ℝ := ∫ y : α, A y
  let H : α × α → ℝ := fun p => f p - B p.1 + M
  change (∫ y : α, A y ^ 2) + (∫ x : α, B x ^ 2) ≤
    M ^ 2 + (∫ y : α, ∫ x : α, f (x, y) ^ 2)
  have hAcont : Continuous A := by
    have hunc : Continuous (Function.uncurry (fun y : α => fun x : α => f (x, y))) := by
      fun_prop
    simpa [A, Function.uncurry] using
      (continuous_parametric_integral_of_continuous
        (μ := (volume : MeasureTheory.Measure α))
        (f := fun y : α => fun x : α => f (x, y)) hunc (s := Set.univ) isCompact_univ)
  have hBcont : Continuous B := by
    have hunc : Continuous (Function.uncurry (fun x : α => fun y : α => f (x, y))) := by
      fun_prop
    simpa [B, Function.uncurry] using
      (continuous_parametric_integral_of_continuous
        (μ := (volume : MeasureTheory.Measure α))
        (f := fun x : α => fun y : α => f (x, y)) hunc (s := Set.univ) isCompact_univ)
  have hfint : MeasureTheory.Integrable f :=
    fcont.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace f)
  have hfint_prod : MeasureTheory.Integrable f
      ((volume : MeasureTheory.Measure α).prod (volume : MeasureTheory.Measure α)) := by
    simpa [MeasureTheory.Measure.volume_eq_prod α α] using hfint
  have hBmean : (∫ x : α, B x) = M := by
    simpa [A, B, M] using
      (MeasureTheory.integral_integral_swap
        (μ := (volume : MeasureTheory.Measure α)) (ν := (volume : MeasureTheory.Measure α))
        (f := fun x : α => fun y : α => f (x, y)) hfint_prod)
  have hBint : MeasureTheory.Integrable B :=
    hBcont.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace B)
  have hmean_y : ∀ y : α, (∫ x : α, H (x, y)) = A y := by
    intro y
    have hfy_cont : Continuous (fun x : α => f (x, y)) := by fun_prop
    have hfy_int : MeasureTheory.Integrable (fun x : α => f (x, y)) :=
      hfy_cont.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
    calc
      (∫ x : α, H (x, y)) = ∫ x : α, ((f (x, y) - B x) + M) := rfl
      _ = (∫ x : α, f (x, y) - B x) + M := by
        have hadd := MeasureTheory.integral_add (μ := (volume : MeasureTheory.Measure α))
          (f := fun x : α => f (x, y) - B x) (g := fun _ : α => M)
          (hfy_int.sub hBint) (MeasureTheory.integrable_const M)
        simpa using hadd
      _ = ((∫ x : α, f (x, y)) - (∫ x : α, B x)) + M := by
        have hsub := MeasureTheory.integral_sub (μ := (volume : MeasureTheory.Measure α))
          (f := fun x : α => f (x, y)) (g := B) hfy_int hBint
        rw [hsub]
      _ = A y := by simp [A, hBmean]
  have hy : ∀ y : α,
      (∫ x : α, (H (x, y) - A y) ^ 2) =
        (∫ x : α, H (x, y) ^ 2) - A y ^ 2 := by
    intro y
    have hHslice_cont : Continuous (fun x : α => H (x, y)) := by
      dsimp [H]
      fun_prop
    have hHmem : MeasureTheory.MemLp (fun x : α => H (x, y)) 2
        (volume : MeasureTheory.Measure α) :=
      hHslice_cont.memLp_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
    have hv := putnam_2004_a6_integral_sq_sub_mean_eq
      (μ := (volume : MeasureTheory.Measure α)) hHmem
    simpa [hmean_y y] using hv
  have hnonneg : 0 ≤ ∫ y : α, ∫ x : α, (H (x, y) - A y) ^ 2 := by
    apply MeasureTheory.integral_nonneg
    intro y
    apply MeasureTheory.integral_nonneg
    intro x
    exact sq_nonneg _
  have hnonneg' : 0 ≤ ∫ y : α, ((∫ x : α, H (x, y) ^ 2) - A y ^ 2) := by
    simpa [hy] using hnonneg
  have hH2_y_cont : Continuous (fun y : α => ∫ x : α, H (x, y) ^ 2) := by
    have hunc : Continuous (Function.uncurry (fun y : α => fun x : α => H (x, y) ^ 2)) := by
      fun_prop
    simpa [Function.uncurry] using
      (continuous_parametric_integral_of_continuous
        (μ := (volume : MeasureTheory.Measure α))
        (f := fun y : α => fun x : α => H (x, y) ^ 2) hunc (s := Set.univ) isCompact_univ)
  have hH2_y_int : MeasureTheory.Integrable (fun y : α => ∫ x : α, H (x, y) ^ 2) :=
    hH2_y_cont.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hA2_int : MeasureTheory.Integrable (fun y : α => A y ^ 2) :=
    (hAcont.pow 2).integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.of_compactSpace _)
  have hsplit_y : (∫ y : α, ((∫ x : α, H (x, y) ^ 2) - A y ^ 2)) =
      (∫ y : α, ∫ x : α, H (x, y) ^ 2) - (∫ y : α, A y ^ 2) := by
    exact MeasureTheory.integral_sub hH2_y_int hA2_int
  have hnonneg_split : 0 ≤
      (∫ y : α, ∫ x : α, H (x, y) ^ 2) - (∫ y : α, A y ^ 2) := by
    rwa [hsplit_y] at hnonneg'
  have hxH : ∀ x : α,
      (∫ y : α, H (x, y) ^ 2) =
        (∫ y : α, f (x, y) ^ 2) - B x ^ 2 + M ^ 2 := by
    intro x
    have hHslice_cont : Continuous (fun y : α => H (x, y)) := by
      dsimp [H]
      fun_prop
    have hHmem : MeasureTheory.MemLp (fun y : α => H (x, y)) 2
        (volume : MeasureTheory.Measure α) :=
      hHslice_cont.memLp_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
    have hfslice_cont : Continuous (fun y : α => f (x, y)) := by fun_prop
    have hfmem : MeasureTheory.MemLp (fun y : α => f (x, y)) 2
        (volume : MeasureTheory.Measure α) :=
      hfslice_cont.memLp_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
    have hfx_int : MeasureTheory.Integrable (fun y : α => f (x, y)) :=
      hfslice_cont.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
    have hmeanH : (∫ y : α, H (x, y)) = M := by
      calc
        (∫ y : α, H (x, y)) = ∫ y : α, ((f (x, y) - B x) + M) := rfl
        _ = (∫ y : α, f (x, y) - B x) + M := by
          have hadd := MeasureTheory.integral_add (μ := (volume : MeasureTheory.Measure α))
            (f := fun y : α => f (x, y) - B x) (g := fun _ : α => M)
            (hfx_int.sub (MeasureTheory.integrable_const (B x))) (MeasureTheory.integrable_const M)
          simpa using hadd
        _ = ((∫ y : α, f (x, y)) - B x) + M := by
          have hsub := MeasureTheory.integral_sub (μ := (volume : MeasureTheory.Measure α))
            (f := fun y : α => f (x, y)) (g := fun _ : α => B x) hfx_int
            (MeasureTheory.integrable_const (B x))
          simpa using congrArg (fun t => t + M) hsub
        _ = M := by simp [B]
    have hvH := putnam_2004_a6_integral_sq_sub_mean_eq
      (μ := (volume : MeasureTheory.Measure α)) hHmem
    have hvHmean : (∫ y : α, (H (x, y) - M) ^ 2) =
        (∫ y : α, H (x, y) ^ 2) - M ^ 2 := by
      simpa [hmeanH] using hvH
    have hvf := putnam_2004_a6_integral_sq_sub_mean_eq
      (μ := (volume : MeasureTheory.Measure α)) hfmem
    have hleft : (∫ y : α, (H (x, y) - M) ^ 2) =
        (∫ y : α, (f (x, y) - B x) ^ 2) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with y
      dsimp [H]
      ring
    have hvH' : (∫ y : α, (f (x, y) - B x) ^ 2) =
        (∫ y : α, H (x, y) ^ 2) - M ^ 2 := by
      exact hleft.symm.trans hvHmean
    have hvf' : (∫ y : α, (f (x, y) - B x) ^ 2) =
        (∫ y : α, f (x, y) ^ 2) - B x ^ 2 := by
      simpa [B] using hvf
    nlinarith
  have hH2_swap_int : MeasureTheory.Integrable
      (Function.uncurry (fun y : α => fun x : α => H (x, y) ^ 2))
      ((volume : MeasureTheory.Measure α).prod (volume : MeasureTheory.Measure α)) := by
    have hcont : Continuous (Function.uncurry (fun y : α => fun x : α => H (x, y) ^ 2)) := by
      fun_prop
    have hvol : MeasureTheory.Integrable
        (Function.uncurry (fun y : α => fun x : α => H (x, y) ^ 2)) :=
      hcont.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
    simpa [MeasureTheory.Measure.volume_eq_prod α α] using hvol
  have hH2_swap : (∫ y : α, ∫ x : α, H (x, y) ^ 2) =
      (∫ x : α, ∫ y : α, H (x, y) ^ 2) := by
    simpa using
      (MeasureTheory.integral_integral_swap
        (μ := (volume : MeasureTheory.Measure α)) (ν := (volume : MeasureTheory.Measure α))
        (f := fun y : α => fun x : α => H (x, y) ^ 2) hH2_swap_int)
  have hH2_point : (∫ x : α, ∫ y : α, H (x, y) ^ 2) =
      (∫ x : α, ((∫ y : α, f (x, y) ^ 2) - B x ^ 2 + M ^ 2)) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    exact hxH x
  have hf2_x_cont : Continuous (fun x : α => ∫ y : α, f (x, y) ^ 2) := by
    have hunc : Continuous (Function.uncurry (fun x : α => fun y : α => f (x, y) ^ 2)) := by
      fun_prop
    simpa [Function.uncurry] using
      (continuous_parametric_integral_of_continuous
        (μ := (volume : MeasureTheory.Measure α))
        (f := fun x : α => fun y : α => f (x, y) ^ 2) hunc (s := Set.univ) isCompact_univ)
  have hf2_x_int : MeasureTheory.Integrable (fun x : α => ∫ y : α, f (x, y) ^ 2) :=
    hf2_x_cont.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hB2_int : MeasureTheory.Integrable (fun x : α => B x ^ 2) :=
    (hBcont.pow 2).integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.of_compactSpace _)
  have hsplit_x : (∫ x : α, ((∫ y : α, f (x, y) ^ 2) - B x ^ 2 + M ^ 2)) =
      (∫ x : α, ∫ y : α, f (x, y) ^ 2) - (∫ x : α, B x ^ 2) + M ^ 2 := by
    calc
      (∫ x : α, ((∫ y : α, f (x, y) ^ 2) - B x ^ 2 + M ^ 2)) =
          (∫ x : α, ((∫ y : α, f (x, y) ^ 2) - B x ^ 2)) + M ^ 2 := by
        have hadd := MeasureTheory.integral_add (μ := (volume : MeasureTheory.Measure α))
          (f := fun x : α => (∫ y : α, f (x, y) ^ 2) - B x ^ 2)
          (g := fun _ : α => M ^ 2) (hf2_x_int.sub hB2_int)
          (MeasureTheory.integrable_const (M ^ 2))
        simpa using hadd
      _ = ((∫ x : α, ∫ y : α, f (x, y) ^ 2) - (∫ x : α, B x ^ 2)) + M ^ 2 := by
        have hsub := MeasureTheory.integral_sub (μ := (volume : MeasureTheory.Measure α))
          (f := fun x : α => ∫ y : α, f (x, y) ^ 2)
          (g := fun x : α => B x ^ 2) hf2_x_int hB2_int
        rw [hsub]
      _ = (∫ x : α, ∫ y : α, f (x, y) ^ 2) - (∫ x : α, B x ^ 2) + M ^ 2 := by ring
  have hf2_swap_int : MeasureTheory.Integrable
      (Function.uncurry (fun x : α => fun y : α => f (x, y) ^ 2))
      ((volume : MeasureTheory.Measure α).prod (volume : MeasureTheory.Measure α)) := by
    have hcont : Continuous (Function.uncurry (fun x : α => fun y : α => f (x, y) ^ 2)) := by
      fun_prop
    have hvol : MeasureTheory.Integrable
        (Function.uncurry (fun x : α => fun y : α => f (x, y) ^ 2)) :=
      hcont.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
    simpa [MeasureTheory.Measure.volume_eq_prod α α] using hvol
  have hf2_swap : (∫ x : α, ∫ y : α, f (x, y) ^ 2) =
      (∫ y : α, ∫ x : α, f (x, y) ^ 2) := by
    simpa using
      (MeasureTheory.integral_integral_swap
        (μ := (volume : MeasureTheory.Measure α)) (ν := (volume : MeasureTheory.Measure α))
        (f := fun x : α => fun y : α => f (x, y) ^ 2) hf2_swap_int)
  have hH2_total : (∫ y : α, ∫ x : α, H (x, y) ^ 2) =
      (∫ y : α, ∫ x : α, f (x, y) ^ 2) - (∫ x : α, B x ^ 2) + M ^ 2 := by
    calc
      (∫ y : α, ∫ x : α, H (x, y) ^ 2) =
          (∫ x : α, ∫ y : α, H (x, y) ^ 2) := hH2_swap
      _ = (∫ x : α, ((∫ y : α, f (x, y) ^ 2) - B x ^ 2 + M ^ 2)) := hH2_point
      _ = (∫ x : α, ∫ y : α, f (x, y) ^ 2) - (∫ x : α, B x ^ 2) + M ^ 2 := hsplit_x
      _ = (∫ y : α, ∫ x : α, f (x, y) ^ 2) - (∫ x : α, B x ^ 2) + M ^ 2 := by
        rw [hf2_swap]
  nlinarith
