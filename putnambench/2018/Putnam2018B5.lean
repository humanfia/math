import Mathlib

open Function

private lemma putnam_2018_b5_quadratic_pos {a b c d u v : ℝ}
    (ha : 0 < a)
    (hdet : 0 < a * d - (1 / 4) * (b + c) ^ 2)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < a * u ^ 2 + (b + c) * u * v + d * v ^ 2 := by
  by_cases hv : v = 0
  · have hu : u ≠ 0 := by
      cases huv with
      | inl hu => exact hu
      | inr hvne => exact (hvne hv).elim
    have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
    subst v
    simpa using mul_pos ha hu2
  · have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
    have hmain : 0 < 4 * a * d - (b + c) ^ 2 := by nlinarith
    have hsquare : 0 ≤ (2 * a * u + (b + c) * v) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg u]

private lemma putnam_2018_b5_line_hasDerivAt (x v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  change HasDerivAt ((fun _ : ℝ => x) + fun s : ℝ => s • v) v t
  simpa [one_smul] using (hasDerivAt_const (x := t) (c := x)).add
    ((hasDerivAt_id t).smul_const v)

private lemma putnam_2018_b5_component_hasDerivAt
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (h : ContDiff ℝ 1 f)
    (x v : Fin 2 → ℝ) (j : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v) j)
      ((fderiv ℝ f (x + t • v) v) j) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v t :=
    putnam_2018_b5_line_hasDerivAt x v t
  have hf : HasFDerivAt f (fderiv ℝ f (x + t • v)) (x + t • v) :=
    ((h.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt).hasFDerivAt
  have hvec : HasDerivAt (fun s : ℝ => f (x + s • v))
      ((fderiv ℝ f (x + t • v)) v) t := by
    simpa [Function.comp_def] using hf.comp_hasDerivAt t hline
  simpa [Function.comp_def] using
    ((ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hvec)

private lemma putnam_2018_b5_phi_hasDerivAt
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (h : ContDiff ℝ 1 f)
    (x v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => v 0 * f (x + s • v) 0 + v 1 * f (x + s • v) 1)
      (v 0 * (fderiv ℝ f (x + t • v) v) 0 +
        v 1 * (fderiv ℝ f (x + t • v) v) 1) t := by
  exact ((putnam_2018_b5_component_hasDerivAt f h x v 0 t).const_mul (v 0)).add
    ((putnam_2018_b5_component_hasDerivAt f h x v 1 t).const_mul (v 1))

private lemma putnam_2018_b5_directional_pos
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (h₂ : ∀ x i j, 0 < fderiv ℝ f x (Pi.single i 1) j)
    (h₃ : ∀ x, 0 < fderiv ℝ f x ![1, 0] 0 * fderiv ℝ f x ![0, 1] 1 -
      (1 / 4) * (fderiv ℝ f x ![1, 0] 1 + fderiv ℝ f x ![0, 1] 0) ^ 2)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) (z : Fin 2 → ℝ) :
    0 < v 0 * (fderiv ℝ f z v) 0 + v 1 * (fderiv ℝ f z v) 1 := by
  have hsingle0 : (Pi.single (0 : Fin 2) (1 : ℝ)) = ![1, 0] := by
    ext i
    fin_cases i <;> simp
  have hvcoord : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_cases h0 : v 0 = 0
    · right
      intro h1
      apply hv
      ext i
      fin_cases i <;> simp [h0, h1]
    · exact Or.inl h0
  have hv_decomp : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  have hfv : ∀ j : Fin 2, (fderiv ℝ f z v) j =
      v 0 * fderiv ℝ f z ![1, 0] j + v 1 * fderiv ℝ f z ![0, 1] j := by
    intro j
    calc
      (fderiv ℝ f z v) j = (fderiv ℝ f z (v 0 • ![1, 0] + v 1 • ![0, 1])) j := by
        conv_lhs => rw [hv_decomp]
      _ = (v 0 • fderiv ℝ f z ![1, 0] + v 1 • fderiv ℝ f z ![0, 1]) j := by
        rw [map_add, map_smul, map_smul]
      _ = v 0 * fderiv ℝ f z ![1, 0] j + v 1 * fderiv ℝ f z ![0, 1] j := by
        simp
  have ha : 0 < fderiv ℝ f z ![1, 0] 0 := by
    simpa [← hsingle0] using h₂ z (0 : Fin 2) (0 : Fin 2)
  have hq := putnam_2018_b5_quadratic_pos
    (a := fderiv ℝ f z ![1, 0] 0)
    (b := fderiv ℝ f z ![0, 1] 0)
    (c := fderiv ℝ f z ![1, 0] 1)
    (d := fderiv ℝ f z ![0, 1] 1)
    (u := v 0) (v := v 1) ha (by simpa [add_comm] using h₃ z) hvcoord
  convert hq using 1
  rw [hfv 0, hfv 1]
  ring

/--
Let $f=(f_1,f_2)$ be a function from $\mathbb{R}^2$ to $\mathbb{R}^2$ with continuous partial derivatives $\frac{\partial f_i}{\partial x_j}$ that are positive everywhere. Suppose that $\frac{\partial f_1}{\partial x_1} \frac{\partial f_2}{\partial x_2}-\frac{1}{4}\left(\frac{\partial f_1}{\partial x_2}+\frac{\partial f_2}{\partial x_1}\right)^2>0$ everywhere. Prove that $f$ is one-to-one.
-/
theorem putnam_2018_b5
    (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (h₁ : ContDiff ℝ 1 f)
    (h₂ : ∀ x i j, 0 < fderiv ℝ f x (Pi.single i 1) j)
    (h₃ : ∀ x, 0 < fderiv ℝ f x ![1, 0] 0 * fderiv ℝ f x ![0, 1] 1 -
      (1 / 4) * (fderiv ℝ f x ![1, 0] 1 + fderiv ℝ f x ![0, 1] 0) ^ 2) :
    Injective f :=
  by
  intro x y hxy
  by_contra hne
  let v : Fin 2 → ℝ := y - x
  have hv : v ≠ 0 := by
    intro hv0
    apply hne
    ext i
    have hi := congr_fun hv0 i
    simp [v] at hi
    linarith
  let g : ℝ → ℝ := fun t => v 0 * f (x + t • v) 0 + v 1 * f (x + t • v) 1
  have hmono : StrictMono g := by
    apply strictMono_of_hasDerivAt_pos
    · intro t
      exact putnam_2018_b5_phi_hasDerivAt f h₁ x v t
    · intro t
      exact putnam_2018_b5_directional_pos f h₂ h₃ hv (x + t • v)
  have hg01 : g 0 = g 1 := by
    have hx1 : x + v = y := by
      ext i
      simp [v]
    simp [g, hx1, hxy]
  have hlt : g 0 < g 1 := hmono zero_lt_one
  rw [hg01] at hlt
  exact (lt_irrefl (g 1)) hlt
