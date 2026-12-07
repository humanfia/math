import Mathlib

open Topology Filter Polynomial

abbrev putnam_1963_b3_solution : Set (ℝ → ℝ) :=
  {(fun u : ℝ => A * Real.sinh (k * u)) | (A : ℝ) (k : ℝ)}
    ∪ {(fun u : ℝ => A * u) | A : ℝ}
    ∪ {(fun u : ℝ => A * Real.sin (k * u)) | (A : ℝ) (k : ℝ)}

private lemma putnam_1963_b3_sinh_fe (A k x y : ℝ) :
    (A * Real.sinh (k * x)) ^ 2 - (A * Real.sinh (k * y)) ^ 2 =
      (A * Real.sinh (k * (x + y))) * (A * Real.sinh (k * (x - y))) := by
  rw [mul_add, mul_sub, Real.sinh_add, Real.sinh_sub]
  have hx : Real.cosh (k * x) ^ 2 = Real.sinh (k * x) ^ 2 + 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (k * x)]
  have hy : Real.cosh (k * y) ^ 2 = Real.sinh (k * y) ^ 2 + 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (k * y)]
  ring_nf
  rw [hx, hy]
  ring

private lemma putnam_1963_b3_linear_fe (A x y : ℝ) :
    (A * x) ^ 2 - (A * y) ^ 2 = (A * (x + y)) * (A * (x - y)) := by
  ring

private lemma putnam_1963_b3_sin_fe (A k x y : ℝ) :
    (A * Real.sin (k * x)) ^ 2 - (A * Real.sin (k * y)) ^ 2 =
      (A * Real.sin (k * (x + y))) * (A * Real.sin (k * (x - y))) := by
  rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]
  have hx : Real.cos (k * x) ^ 2 = 1 - Real.sin (k * x) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (k * x)]
  have hy : Real.cos (k * y) ^ 2 = 1 - Real.sin (k * y) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (k * y)]
  ring_nf
  rw [hx, hy]
  ring

private lemma putnam_1963_b3_deriv_shifted_product
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    deriv (fun t : ℝ => f (t + y) * f (t - y)) x =
      deriv f (x + y) * f (x - y) + f (x + y) * deriv f (x - y) := by
  have h₁ : DifferentiableAt ℝ (fun t : ℝ => f (t + y)) x := by fun_prop
  have h₂ : DifferentiableAt ℝ (fun t : ℝ => f (t - y)) x := by fun_prop
  change deriv ((fun t : ℝ => f (t + y)) * (fun t : ℝ => f (t - y))) x = _
  rw [deriv_mul h₁ h₂, deriv_comp_add_const, deriv_comp_sub_const]

private lemma putnam_1963_b3_deriv_square_sub_const
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    deriv (fun t : ℝ => f t ^ 2 - f y ^ 2) x = 2 * f x * deriv f x := by
  have hfx : DifferentiableAt ℝ f x := hf x
  change deriv ((fun t : ℝ => f t ^ 2) - fun _ : ℝ => f y ^ 2) x = _
  rw [deriv_sub]
  · change deriv (f ^ 2) x - deriv (fun _ : ℝ => f y ^ 2) x = _
    rw [deriv_pow hfx]
    simp
  · exact hfx.pow 2
  · exact differentiableAt_const _

private lemma putnam_1963_b3_zero
    {f : ℝ → ℝ}
    (hfe : ∀ x y : ℝ, (f x) ^ 2 - (f y) ^ 2 = f (x + y) * f (x - y)) :
    f 0 = 0 := by
  have h := hfe 0 0
  ring_nf at h
  exact sq_eq_zero_iff.mp h.symm

private lemma putnam_1963_b3_deriv_identity
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hfe : ∀ x y : ℝ, (f x) ^ 2 - (f y) ^ 2 = f (x + y) * f (x - y)) :
    ∀ x y : ℝ,
      deriv f (x + y) * f (x - y) + f (x + y) * deriv f (x - y) =
        2 * f x * deriv f x := by
  intro x y
  have hfun :
      (fun t : ℝ => f (t + y) * f (t - y)) =
        fun t : ℝ => f t ^ 2 - f y ^ 2 := by
    funext t
    exact (hfe t y).symm
  have hderiv := congrArg (fun g : ℝ → ℝ => deriv g x) hfun
  change deriv (fun t : ℝ => f (t + y) * f (t - y)) x =
    deriv (fun t : ℝ => f t ^ 2 - f y ^ 2) x at hderiv
  rw [putnam_1963_b3_deriv_shifted_product hf x y,
    putnam_1963_b3_deriv_square_sub_const hf x y] at hderiv
  exact hderiv

private lemma putnam_1963_b3_deriv_y_of_deriv_identity
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf_deriv : Differentiable ℝ (deriv f))
    (x y : ℝ) :
    deriv
        (fun t : ℝ =>
          deriv f (x + t) * f (x - t) + f (x + t) * deriv f (x - t)) y =
      deriv (deriv f) (x + y) * f (x - y) -
        f (x + y) * deriv (deriv f) (x - y) := by
  have h₁ : DifferentiableAt ℝ (fun t : ℝ => deriv f (x + t)) y := by fun_prop
  have h₂ : DifferentiableAt ℝ (fun t : ℝ => f (x - t)) y := by fun_prop
  have h₃ : DifferentiableAt ℝ (fun t : ℝ => f (x + t)) y := by fun_prop
  have h₄ : DifferentiableAt ℝ (fun t : ℝ => deriv f (x - t)) y := by fun_prop
  calc
    deriv
          (fun t : ℝ =>
            deriv f (x + t) * f (x - t) + f (x + t) * deriv f (x - t)) y
        = deriv (fun t : ℝ => deriv f (x + t) * f (x - t)) y +
            deriv (fun t : ℝ => f (x + t) * deriv f (x - t)) y := by
          simpa only using deriv_fun_add (h₁.fun_mul h₂) (h₃.fun_mul h₄)
    _ = (deriv (fun t : ℝ => deriv f (x + t)) y * f (x - y) +
            deriv f (x + y) * deriv (fun t : ℝ => f (x - t)) y) +
          (deriv (fun t : ℝ => f (x + t)) y * deriv f (x - y) +
            f (x + y) * deriv (fun t : ℝ => deriv f (x - t)) y) := by
          rw [deriv_fun_mul h₁ h₂, deriv_fun_mul h₃ h₄]
    _ = deriv (deriv f) (x + y) * f (x - y) -
          f (x + y) * deriv (deriv f) (x - y) := by
          rw [deriv_comp_const_add, deriv_comp_const_sub]
          rw [deriv_comp_const_add, deriv_comp_const_sub]
          ring

private lemma putnam_1963_b3_second_deriv_identity
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf_deriv : Differentiable ℝ (deriv f))
    (hid :
      ∀ x y : ℝ,
        deriv f (x + y) * f (x - y) + f (x + y) * deriv f (x - y) =
          2 * f x * deriv f x) :
    ∀ u v : ℝ, deriv (deriv f) u * f v = f u * deriv (deriv f) v := by
  have hxy :
      ∀ x y : ℝ,
        deriv (deriv f) (x + y) * f (x - y) =
          f (x + y) * deriv (deriv f) (x - y) := by
    intro x y
    have hfun :
        (fun t : ℝ =>
            deriv f (x + t) * f (x - t) + f (x + t) * deriv f (x - t)) =
          fun _ : ℝ => 2 * f x * deriv f x := by
      ext t
      exact hid x t
    have hderiv := congrArg (fun g : ℝ → ℝ => deriv g y) hfun
    change deriv
        (fun t : ℝ =>
          deriv f (x + t) * f (x - t) + f (x + t) * deriv f (x - t)) y =
        deriv (fun _ : ℝ => 2 * f x * deriv f x) y at hderiv
    rw [putnam_1963_b3_deriv_y_of_deriv_identity hf hf_deriv x y] at hderiv
    simp at hderiv
    linarith
  intro u v
  have h := hxy ((u + v) / 2) ((u - v) / 2)
  convert h using 1 <;> ring_nf

private lemma putnam_1963_b3_ode_of_nonzero
    {f : ℝ → ℝ} (hsec :
      ∀ u v : ℝ, deriv (deriv f) u * f v = f u * deriv (deriv f) v)
    {a : ℝ} (ha : f a ≠ 0) :
    ∀ x : ℝ, deriv (deriv f) x =
      (deriv (deriv f) a / f a) * f x := by
  intro x
  have h := hsec x a
  field_simp [ha] at h ⊢
  nlinarith

private lemma putnam_1963_b3_first_order_zero
    {g : ℝ → ℝ} (a : ℝ) (hg : Differentiable ℝ g)
    (hderiv : ∀ x : ℝ, deriv g x = a * g x) (h0 : g 0 = 0) :
    ∀ x : ℝ, g x = 0 := by
  intro x
  let H : ℝ → ℝ := fun t => g t * Real.exp (-a * t)
  have hHdiff : Differentiable ℝ H := by
    dsimp [H]
    fun_prop
  have hHderiv : ∀ t : ℝ, deriv H t = 0 := by
    intro t
    have hg_at : DifferentiableAt ℝ g t := hg t
    have hexp_at : DifferentiableAt ℝ (fun z : ℝ => Real.exp (-a * z)) t := by fun_prop
    dsimp [H]
    rw [deriv_fun_mul hg_at hexp_at]
    rw [deriv_exp]
    · rw [deriv_const_mul_field]
      rw [hderiv t]
      simp
      ring
    · fun_prop
  have hconst := is_const_of_deriv_eq_zero hHdiff hHderiv x 0
  dsimp [H] at hconst
  rw [h0] at hconst
  have hmul : g x * Real.exp (-a * x) = 0 := by simpa using hconst
  exact (mul_eq_zero.mp hmul).resolve_right (Real.exp_pos _).ne'

private lemma putnam_1963_b3_deriv_sinh_model (A k t : ℝ) :
    deriv (fun z : ℝ => A * Real.sinh (k * z)) t =
      A * k * Real.cosh (k * t) := by
  rw [deriv_const_mul_field]
  rw [deriv_sinh]
  · rw [deriv_const_mul_field]
    simp
    ring
  · fun_prop

private lemma putnam_1963_b3_deriv_sinh_model' (A k t : ℝ) :
    deriv (fun z : ℝ => A * k * Real.cosh (k * z)) t =
      A * k * k * Real.sinh (k * t) := by
  rw [deriv_const_mul_field]
  rw [deriv_cosh]
  · rw [deriv_const_mul_field]
    simp
    ring
  · fun_prop

private lemma putnam_1963_b3_deriv_sin_model (A k t : ℝ) :
    deriv (fun z : ℝ => A * Real.sin (k * z)) t =
      A * k * Real.cos (k * t) := by
  rw [deriv_const_mul_field]
  rw [deriv_sin]
  · rw [deriv_const_mul_field]
    simp
    ring
  · fun_prop

private lemma putnam_1963_b3_deriv_sin_model' (A k t : ℝ) :
    deriv (fun z : ℝ => A * k * Real.cos (k * z)) t =
      -(A * k * k * Real.sin (k * t)) := by
  rw [deriv_const_mul_field]
  rw [deriv_cos]
  · rw [deriv_const_mul_field]
    simp
    ring
  · fun_prop

private lemma putnam_1963_b3_linear_of_ode_zero
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf_deriv : Differentiable ℝ (deriv f))
    (h0 : f 0 = 0) (hode0 : ∀ x : ℝ, deriv (deriv f) x = 0) :
    ∀ x : ℝ, f x = deriv f 0 * x := by
  have hderiv_const : ∀ x : ℝ, deriv f x = deriv f 0 := by
    intro x
    exact is_const_of_deriv_eq_zero hf_deriv hode0 x 0
  intro x
  let H : ℝ → ℝ := fun t => f t - deriv f 0 * t
  have hHdiff : Differentiable ℝ H := by
    dsimp [H]
    fun_prop
  have hHderiv : ∀ t : ℝ, deriv H t = 0 := by
    intro t
    have hf_at : DifferentiableAt ℝ f t := hf t
    have hlin_at : DifferentiableAt ℝ (fun z : ℝ => deriv f 0 * z) t := by fun_prop
    dsimp [H]
    rw [deriv_fun_sub hf_at hlin_at, deriv_const_mul_field]
    simp [hderiv_const t]
  have hconst := is_const_of_deriv_eq_zero hHdiff hHderiv x 0
  dsimp [H] at hconst
  rw [h0] at hconst
  linarith

private lemma putnam_1963_b3_sinh_of_ode_pos
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf_deriv : Differentiable ℝ (deriv f))
    (h0 : f 0 = 0) {c : ℝ} (hcpos : 0 < c)
    (hode : ∀ x : ℝ, deriv (deriv f) x = c * f x) :
    ∀ x : ℝ, f x =
      (deriv f 0 / Real.sqrt c) * Real.sinh (Real.sqrt c * x) := by
  let k : ℝ := Real.sqrt c
  let A : ℝ := deriv f 0 / k
  have hkpos : 0 < k := by
    dsimp [k]
    exact Real.sqrt_pos.2 hcpos
  have hkne : k ≠ 0 := hkpos.ne'
  have hksq : k ^ 2 = c := by
    dsimp [k]
    exact Real.sq_sqrt hcpos.le
  let g : ℝ → ℝ := fun t => f t - A * Real.sinh (k * t)
  have hg : Differentiable ℝ g := by
    dsimp [g]
    fun_prop
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [h0]
    simp
  have hgd : ∀ t : ℝ, deriv g t =
      deriv f t - A * k * Real.cosh (k * t) := by
    intro t
    have hf_at : DifferentiableAt ℝ f t := hf t
    have hm_at : DifferentiableAt ℝ (fun z : ℝ => A * Real.sinh (k * z)) t := by
      fun_prop
    dsimp [g]
    rw [deriv_fun_sub hf_at hm_at, putnam_1963_b3_deriv_sinh_model]
  let H : ℝ → ℝ := fun t => deriv f t - A * k * Real.cosh (k * t) - k * g t
  have hHdiff : Differentiable ℝ H := by
    dsimp [H, g]
    fun_prop
  have hHderiv : ∀ t : ℝ, deriv H t = -k * H t := by
    intro t
    have hdf_at : DifferentiableAt ℝ (deriv f) t := hf_deriv t
    have hm1_at : DifferentiableAt ℝ (fun z : ℝ => A * k * Real.cosh (k * z)) t := by
      fun_prop
    have hg_at : DifferentiableAt ℝ g t := hg t
    calc
      deriv H t
          = deriv (fun z : ℝ => deriv f z - A * k * Real.cosh (k * z)) t -
              deriv (fun z : ℝ => k * g z) t := by
            dsimp [H]
            simpa only using deriv_fun_sub (hdf_at.fun_sub hm1_at) (hg_at.const_mul k)
      _ = (deriv (deriv f) t -
              deriv (fun z : ℝ => A * k * Real.cosh (k * z)) t) -
            deriv (fun z : ℝ => k * g z) t := by
            rw [deriv_fun_sub hdf_at hm1_at]
      _ = -k * H t := by
            rw [putnam_1963_b3_deriv_sinh_model']
            rw [deriv_const_mul_field]
            rw [hode t, hgd t]
            dsimp [H, g]
            rw [← hksq]
            ring
  have hH0 : H 0 = 0 := by
    dsimp [H]
    rw [hg0]
    dsimp [A]
    simp [hkne]
  have hHzero : ∀ x : ℝ, H x = 0 :=
    putnam_1963_b3_first_order_zero (-k) hHdiff hHderiv hH0
  have hgderiv : ∀ x : ℝ, deriv g x = k * g x := by
    intro x
    have hx := hHzero x
    dsimp [H] at hx
    rw [hgd x]
    linarith
  have hgzero : ∀ x : ℝ, g x = 0 :=
    putnam_1963_b3_first_order_zero k hg hgderiv hg0
  intro x
  have hx := hgzero x
  dsimp [g, A, k] at hx ⊢
  linarith

private lemma putnam_1963_b3_sin_of_ode_neg
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf_deriv : Differentiable ℝ (deriv f))
    (h0 : f 0 = 0) {c : ℝ} (hcneg : c < 0)
    (hode : ∀ x : ℝ, deriv (deriv f) x = c * f x) :
    ∀ x : ℝ, f x =
      (deriv f 0 / Real.sqrt (-c)) * Real.sin (Real.sqrt (-c) * x) := by
  let k : ℝ := Real.sqrt (-c)
  let A : ℝ := deriv f 0 / k
  have hkpos : 0 < k := by
    dsimp [k]
    exact Real.sqrt_pos.2 (neg_pos.2 hcneg)
  have hkne : k ≠ 0 := hkpos.ne'
  have hksq : k ^ 2 = -c := by
    dsimp [k]
    exact Real.sq_sqrt (neg_nonneg.2 hcneg.le)
  have hc_eq : c = -(k ^ 2) := by linarith
  let g : ℝ → ℝ := fun t => f t - A * Real.sin (k * t)
  let D : ℝ → ℝ := fun t => deriv f t - A * k * Real.cos (k * t)
  have hg : Differentiable ℝ g := by
    dsimp [g]
    fun_prop
  have hDdiff : Differentiable ℝ D := by
    dsimp [D]
    fun_prop
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [h0]
    simp
  have hD0 : D 0 = 0 := by
    dsimp [D, A]
    simp [hkne]
  have hgd : ∀ t : ℝ, deriv g t = D t := by
    intro t
    have hf_at : DifferentiableAt ℝ f t := hf t
    have hm_at : DifferentiableAt ℝ (fun z : ℝ => A * Real.sin (k * z)) t := by
      fun_prop
    dsimp [g, D]
    rw [deriv_fun_sub hf_at hm_at, putnam_1963_b3_deriv_sin_model]
  have hDd : ∀ t : ℝ, deriv D t = -(k ^ 2) * g t := by
    intro t
    have hdf_at : DifferentiableAt ℝ (deriv f) t := hf_deriv t
    have hm1_at : DifferentiableAt ℝ (fun z : ℝ => A * k * Real.cos (k * z)) t := by
      fun_prop
    dsimp [D]
    rw [deriv_fun_sub hdf_at hm1_at]
    rw [putnam_1963_b3_deriv_sin_model']
    rw [hode t, hc_eq]
    dsimp [g]
    ring
  let E : ℝ → ℝ := fun t => D t ^ 2 + k ^ 2 * g t ^ 2
  have hEdiff : Differentiable ℝ E := by
    dsimp [E]
    fun_prop
  have hEderiv : ∀ t : ℝ, deriv E t = 0 := by
    intro t
    have hD_at : DifferentiableAt ℝ D t := hDdiff t
    have hg_at : DifferentiableAt ℝ g t := hg t
    calc
      deriv E t = deriv (fun z : ℝ => D z ^ 2) t +
          deriv (fun z : ℝ => k ^ 2 * g z ^ 2) t := by
        dsimp [E]
        simpa only using deriv_fun_add (hD_at.fun_pow 2) ((hg_at.fun_pow 2).const_mul (k ^ 2))
      _ = 0 := by
        rw [deriv_fun_pow hD_at 2, deriv_const_mul_field, deriv_fun_pow hg_at 2]
        rw [hDd t, hgd t]
        ring
  have hconst : ∀ x : ℝ, E x = E 0 :=
    fun x => is_const_of_deriv_eq_zero hEdiff hEderiv x 0
  intro x
  have hx := hconst x
  have hE0 : E 0 = 0 := by
    dsimp [E]
    rw [hD0, hg0]
    ring
  rw [hE0] at hx
  have hk2pos : 0 < k ^ 2 := sq_pos_of_ne_zero hkne
  have hgx_sq : g x ^ 2 = 0 := by
    dsimp [E] at hx
    nlinarith [sq_nonneg (D x), sq_nonneg (g x), hk2pos]
  have hgx : g x = 0 := sq_eq_zero_iff.mp hgx_sq
  dsimp [g, A, k] at hgx ⊢
  linarith
/--
Find every twice-differentiable real-valued function $f$ with domain the set of all real numbers and satisfying the functional equation $(f(x))^2-(f(y))^2=f(x+y)f(x-y)$ for all real numbers $x$ and $y$.
-/
theorem putnam_1963_b3
    (f : ℝ → ℝ) :
    f ∈ putnam_1963_b3_solution ↔
      (ContDiff ℝ 1 f ∧ Differentiable ℝ (deriv f) ∧
      ∀ x y : ℝ, (f x) ^ 2 - (f y) ^ 2 = f (x + y) * f (x - y)) :=
by
  constructor
  · rintro ((⟨A, k, rfl⟩ | ⟨A, rfl⟩) | ⟨A, k, rfl⟩)
    · refine ⟨by fun_prop, ?_, ?_⟩
      · have h : ContDiff ℝ 2 (fun u : ℝ => A * Real.sinh (k * u)) := by fun_prop
        exact h.differentiable_deriv_two
      · intro x y
        exact putnam_1963_b3_sinh_fe A k x y
    · refine ⟨by fun_prop, ?_, ?_⟩
      · have h : ContDiff ℝ 2 (fun u : ℝ => A * u) := by fun_prop
        exact h.differentiable_deriv_two
      · intro x y
        exact putnam_1963_b3_linear_fe A x y
    · refine ⟨by fun_prop, ?_, ?_⟩
      · have h : ContDiff ℝ 2 (fun u : ℝ => A * Real.sin (k * u)) := by fun_prop
        exact h.differentiable_deriv_two
      · intro x y
        exact putnam_1963_b3_sin_fe A k x y
  · rintro ⟨hf_cont, hf_deriv, hfe⟩
    have hf : Differentiable ℝ f := hf_cont.differentiable one_ne_zero
    have h0 : f 0 = 0 := putnam_1963_b3_zero hfe
    by_cases hzero : ∀ x : ℝ, f x = 0
    · left
      left
      refine ⟨0, 0, ?_⟩
      ext u
      simp [hzero u]
    · rcases not_forall.mp hzero with ⟨a, ha⟩
      let c : ℝ := deriv (deriv f) a / f a
      have hid := putnam_1963_b3_deriv_identity hf hfe
      have hsec := putnam_1963_b3_second_deriv_identity hf hf_deriv hid
      have hode : ∀ x : ℝ, deriv (deriv f) x = c * f x :=
        putnam_1963_b3_ode_of_nonzero hsec ha
      by_cases hc0 : c = 0
      · left
        right
        have hlin : ∀ x : ℝ, f x = deriv f 0 * x :=
          putnam_1963_b3_linear_of_ode_zero hf hf_deriv h0 (by
            intro x
            rw [hode x, hc0]
            simp)
        refine ⟨deriv f 0, ?_⟩
        ext u
        exact (hlin u).symm
      · rcases lt_or_gt_of_ne hc0 with hcneg | hcpos
        · right
          have hsin : ∀ x : ℝ, f x =
              (deriv f 0 / Real.sqrt (-c)) * Real.sin (Real.sqrt (-c) * x) :=
            putnam_1963_b3_sin_of_ode_neg hf hf_deriv h0 hcneg hode
          refine ⟨deriv f 0 / Real.sqrt (-c), Real.sqrt (-c), ?_⟩
          ext u
          exact (hsin u).symm
        · left
          left
          have hsinh : ∀ x : ℝ, f x =
              (deriv f 0 / Real.sqrt c) * Real.sinh (Real.sqrt c * x) :=
            putnam_1963_b3_sinh_of_ode_pos hf hf_deriv h0 hcpos hode
          refine ⟨deriv f 0 / Real.sqrt c, Real.sqrt c, ?_⟩
          ext u
          exact (hsinh u).symm
