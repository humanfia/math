import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Defs
import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Maximum

/-!
# A cutoff maximum principle on a ball (Bernstein's method)

Let `A, B ≥ 0` be smooth on `(a, T) × Ω`, `closedBall z₀ R ⊆ Ω`, and let `L = ∂ₜ - F P:D²` with
`P` positive definite and `F₀ ≤ F ≤ F₁`. If

* `L A ≤ C (1 + A) - c N`, with `|DA|² ≤ C A N` (for some `N ≥ 0`),
* `L B ≤ C - c A`, and `0 ≤ B ≤ C` on `[t₀, T) × closedBall z₀ R`,

then `A` is bounded on `[t₀, T) × closedBall z₀ r` for `0 < r < R` (here `a < t₀`, so the slice
at `t₀` is smooth). Proof: the maximum principle for `ζ² A + Λ B` with a cutoff `ζ` equal to `1`
on `closedBall z₀ r` and supported in `ball z₀ R`, and `Λ` large.
-/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The principal part `∑ i j, P i j ∂ᵢ∂ⱼ f` of `lapOp`. -/
noncomputable def principal (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (f : E → ℝ) (z : E) : ℝ :=
  ∑ i, ∑ j, P i j z * dd (dd f (b j)) (b i) z

/-! ### Calculus helpers -/

omit [FiniteDimensional ℝ E] in
private lemma cut_dd_congr {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) (v : E) :
    dd f v x = dd g v x := by
  simp only [dd, h.fderiv_eq]

omit [FiniteDimensional ℝ E] in
private lemma cut_dd_add {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    dd (fun y => f y + g y) v x = dd f v x + dd g v x := by
  simp only [dd]
  rw [fderiv_fun_add hf hg]
  rfl

omit [FiniteDimensional ℝ E] in
private lemma cut_dd_mul {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    dd (fun y => f y * g y) v x = f x * dd g v x + g x * dd f v x := by
  simp only [dd]
  rw [fderiv_fun_mul hf hg]
  simp [smul_eq_mul]

omit [FiniteDimensional ℝ E] in
private lemma cut_dd_const_mul {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (c : ℝ)
    (v : E) : dd (fun y => c * f y) v x = c * dd f v x := by
  simp only [dd]
  rw [fderiv_const_mul hf]
  simp

omit [FiniteDimensional ℝ E] in
private lemma cut_contDiffOn_dd {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (v : E) : ContDiffOn ℝ ∞ (dd f v) U := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y) U := hf.fderiv_of_isOpen hU (by simp)
  exact h1.clm_apply contDiffOn_const

omit [FiniteDimensional ℝ E] in
private lemma cut_contDiff_dd {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (dd f v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] in
private lemma cut_diffAt {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x : E} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

omit [FiniteDimensional ℝ E] in
/-- Second-order product rule for `f * g + Λ * h`. -/
private lemma cut_dd_dd_comb {f g h : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U) (Λ : ℝ)
    {x : E} (hx : x ∈ U) (u w : E) :
    dd (dd (fun y => f y * g y + Λ * h y) w) u x =
      f x * dd (dd g w) u x + g x * dd (dd f w) u x
        + (dd f u x * dd g w x + dd g u x * dd f w x) + Λ * dd (dd h w) u x := by
  have hev : dd (fun y => f y * g y + Λ * h y) w =ᶠ[𝓝 x]
      fun y => (f y * dd g w y + g y * dd f w y) + Λ * dd h w y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have df := cut_diffAt hU hf hy
    have dg := cut_diffAt hU hg hy
    have dh := cut_diffAt hU hh hy
    rw [cut_dd_add (df.fun_mul dg) (dh.const_mul Λ), cut_dd_mul df dg, cut_dd_const_mul dh]
  rw [cut_dd_congr hev]
  have df := cut_diffAt hU hf hx
  have dg := cut_diffAt hU hg hx
  have dg' := cut_diffAt hU (cut_contDiffOn_dd hU hg w) hx
  have df' := cut_diffAt hU (cut_contDiffOn_dd hU hf w) hx
  have dh' := cut_diffAt hU (cut_contDiffOn_dd hU hh w) hx
  rw [cut_dd_add ((df.fun_mul dg').fun_add (dg.fun_mul df')) (dh'.const_mul Λ),
    cut_dd_add (df.fun_mul dg') (dg.fun_mul df'), cut_dd_mul df dg', cut_dd_mul dg df',
    cut_dd_const_mul dh']
  ring

omit [FiniteDimensional ℝ E] in
/-- Expansion of the principal part of `f * g + Λ * h`. -/
private lemma cut_principal_comb (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    {f g h : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U) (Λ : ℝ)
    {x : E} (hx : x ∈ U) :
    principal b P (fun y => f y * g y + Λ * h y) x =
      f x * principal b P g x + g x * principal b P f x
        + (∑ i, ∑ j, P i j x * (dd f (b i) x * dd g (b j) x + dd g (b i) x * dd f (b j) x))
        + Λ * principal b P h x := by
  simp only [principal, cut_dd_dd_comb hU hf hg hh Λ hx, Fin.sum_univ_two]
  ring

omit [FiniteDimensional ℝ E] in
private lemma cut_dd_dd_eq {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x)
    (u w : E) : dd (dd f w) u x = fderiv ℝ (fderiv ℝ f) x u w := by
  show fderiv ℝ (fun y => fderiv ℝ f y w) x u = _
  rw [fderiv_clm_apply hf (differentiableAt_const w)]
  simp

private lemma cut_deriv_deriv_nonpos {F : ℝ → ℝ} {x₀ : ℝ} (h : IsLocalMax F x₀)
    (hc : ContinuousAt F x₀) : deriv (deriv F) x₀ ≤ 0 := by
  by_contra hpos
  have hmin : IsLocalMin F x₀ :=
    isLocalMin_of_deriv_deriv_pos (not_le.mp hpos) h.deriv_eq_zero hc
  have hconst : F =ᶠ[𝓝 x₀] fun _ => F x₀ := by
    filter_upwards [h, hmin] with y h1 h2
    exact le_antisymm h1 h2
  have h0 : deriv (deriv F) x₀ = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  linarith

omit [FiniteDimensional ℝ E] in
private lemma cut_hasDerivAt_line {g : E → ℝ} {x v : E} {r : ℝ}
    (hg : DifferentiableAt ℝ g (x + r • v)) :
    HasDerivAt (fun s : ℝ => g (x + s • v)) (fderiv ℝ g (x + r • v) v) r := by
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v r := by
    simpa using ((hasDerivAt_id r).smul_const v).const_add x
  exact hg.hasFDerivAt.comp_hasDerivAt r hl

omit [FiniteDimensional ℝ E] in
/-- At a local maximum of a smooth function, the Hessian is nonpositive along every line. -/
private lemma cut_hessian_nonpos {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) (hmax : IsLocalMax f x) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  have hline : Continuous (fun r : ℝ => x + r • v) := by fun_prop
  have hgmax : IsLocalMax (fun r : ℝ => f (x + r • v)) 0 := by
    have h0 : IsLocalMax f (x + (0 : ℝ) • v) := by simpa using hmax
    exact IsLocalMax.comp_continuous (g := fun r : ℝ => x + r • v) (b := 0) h0
      hline.continuousAt
  have hgc : ContinuousAt (fun r : ℝ => f (x + r • v)) 0 :=
    (cut_diffAt hU hf hx).continuousAt.comp_of_eq hline.continuousAt (by simp)
  have h1 := cut_deriv_deriv_nonpos hgmax hgc
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), x + r • v ∈ U :=
    hline.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
  have hd : deriv (fun r : ℝ => f (x + r • v)) =ᶠ[𝓝 0]
      fun r => fderiv ℝ f (x + r • v) v := by
    filter_upwards [hev] with r hr
    exact (cut_hasDerivAt_line (cut_diffAt hU hf hr)).deriv
  rw [hd.deriv_eq] at h1
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have h3 : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) (x + (0 : ℝ) • v) := by
    simpa using h2.clm_apply (differentiableAt_const v)
  have h4 := cut_hasDerivAt_line h3
  simp only [zero_smul, add_zero] at h4
  rw [h4.deriv, fderiv_clm_apply h2 (differentiableAt_const v)] at h1
  simpa using h1

omit [FiniteDimensional ℝ E] in
/-- At a local maximum of a smooth function, the principal part with a symmetric positive
definite coefficient matrix is nonpositive. -/
private lemma cut_principal_nonpos {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U)
    (hmax : IsLocalMax f x) (hPs : P 1 0 x = P 0 1 x)
    (hPp : ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, P i j x * ξ i * ξ j) :
    principal b P f x ≤ 0 := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have hH : ∀ i j, dd (dd f (b j)) (b i) x = fderiv ℝ (fderiv ℝ f) x (b i) (b j) :=
    fun i j => cut_dd_dd_eq h2 _ _
  have hneg : ∀ v, fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := fun v => cut_hessian_nonpos hU hf hx hmax v
  have hquad : ∀ α β : ℝ, fderiv ℝ (fderiv ℝ f) x (α • b 0 + β • b 1) (α • b 0 + β • b 1) =
      α * α * fderiv ℝ (fderiv ℝ f) x (b 0) (b 0) + α * β * fderiv ℝ (fderiv ℝ f) x (b 0) (b 1)
        + β * α * fderiv ℝ (fderiv ℝ f) x (b 1) (b 0)
        + β * β * fderiv ℝ (fderiv ℝ f) x (b 1) (b 1) := by
    intro α β
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have hp : 0 < P 0 0 x := by
    have h := hPp ![1, 0] (by
      intro h
      have := congrFun h 0
      simp at this)
    simpa [Fin.sum_univ_two] using h
  have hdet : 0 < P 0 0 x * (P 0 0 x * P 1 1 x - P 0 1 x ^ 2) := by
    have h := hPp ![P 0 1 x, -P 0 0 x] (by
      intro h
      have := congrFun h 1
      simp at this
      linarith)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hPs] at h
    nlinarith [h]
  have hdet' : 0 ≤ P 0 0 x * P 1 1 x - P 0 1 x ^ 2 := by nlinarith
  have h11 := hneg (b 1)
  have hpq := hneg (P 0 0 x • b 0 + P 0 1 x • b 1)
  rw [hquad] at hpq
  simp only [principal, hH, Fin.sum_univ_two, hPs]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hdet' h11]

/-! ### Real-arithmetic helpers -/

/-- AM-GM in the form used to absorb the cross term. -/
private lemma cut_amgm {k Y u w c : ℝ} (hc : 0 < c) (hY : 0 ≤ Y) (hu : 0 ≤ u)
    (hw : 0 ≤ w) (hYuw : Y ^ 2 ≤ u * w) : k * Y ≤ c * u + k ^ 2 * w / (4 * c) := by
  have h4c : 0 < 4 * c := by positivity
  have key : 4 * c * (k * Y) ≤ 4 * c ^ 2 * u + k ^ 2 * w := by
    rcases hu.eq_or_lt with hu0 | hupos
    · subst hu0
      have hY0 : Y = 0 := by nlinarith
      subst hY0
      nlinarith [sq_nonneg k]
    · nlinarith [sq_nonneg (2 * c * u - k * Y), mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hYuw)]
  have e2 : k ^ 2 * w / (4 * c) * (4 * c) = k ^ 2 * w := div_mul_cancel₀ _ h4c.ne'
  nlinarith [e2, key, h4c]

/-- Bound for the cross term `∑ pᵢⱼ (aᵢ gⱼ + gᵢ aⱼ)`. -/
private lemma cut_cross_bound {p : Fin 2 → Fin 2 → ℝ} {a g : Fin 2 → ℝ} {CP α γ : ℝ}
    (hp : ∀ i j, |p i j| ≤ CP) (ha : ∀ i, |a i| ≤ α) (hg : ∀ i, |g i| ≤ γ) :
    |∑ i, ∑ j, p i j * (a i * g j + g i * a j)| ≤ 8 * CP * α * γ := by
  have hterm : ∀ i j, |p i j * (a i * g j + g i * a j)| ≤ 2 * CP * α * γ := by
    intro i j
    have hα : 0 ≤ α := (abs_nonneg _).trans (ha i)
    have hγ : 0 ≤ γ := (abs_nonneg _).trans (hg i)
    have h1 : |a i * g j| ≤ α * γ := by
      rw [abs_mul]
      exact mul_le_mul (ha i) (hg j) (abs_nonneg _) hα
    have h2 : |g i * a j| ≤ α * γ := by
      rw [abs_mul, mul_comm α γ]
      exact mul_le_mul (hg i) (ha j) (abs_nonneg _) hγ
    have h3 : |a i * g j + g i * a j| ≤ 2 * (α * γ) := by
      calc |a i * g j + g i * a j| ≤ |a i * g j| + |g i * a j| := abs_add_le _ _
        _ ≤ 2 * (α * γ) := by linarith
    rw [abs_mul]
    calc |p i j| * |a i * g j + g i * a j| ≤ CP * (2 * (α * γ)) :=
          mul_le_mul (hp i j) h3 (abs_nonneg _) ((abs_nonneg _).trans (hp i j))
      _ = 2 * CP * α * γ := by ring
  simp only [Fin.sum_univ_two]
  have h00 := abs_le.mp (hterm 0 0)
  have h01 := abs_le.mp (hterm 0 1)
  have h10 := abs_le.mp (hterm 1 0)
  have h11 := abs_le.mp (hterm 1 1)
  rw [abs_le]
  constructor <;> linarith [h00.1, h00.2, h01.1, h01.2, h10.1, h10.2, h11.1, h11.2]

/-- The pointwise estimate at an interior spatial maximum of `ψ A + Λ B`. -/
private lemma cut_key_ineq {ψx ζx dA dB Fx pA pB pψ X Ax Nx G C c F₁ Mψ K₀ Λ Cp K₂ : ℝ}
    (hc : 0 < c) (hζ0 : 0 ≤ ζx) (hζ1 : ζx ≤ 1) (hψ : ψx = ζx * ζx)
    (hA0 : 0 ≤ Ax) (hN0 : 0 ≤ Nx) (hG0 : 0 ≤ G)
    (hF0 : 0 < Fx) (hF1 : Fx ≤ F₁) (hMψ : |pψ| ≤ Mψ) (hK₀ : 0 ≤ K₀) (hX : |X| ≤ K₀ * ζx * G)
    (hG : G ^ 2 ≤ C * Ax * Nx) (hCp : Cp = max C 0)
    (hK₂ : K₂ = (F₁ * K₀) ^ 2 * Cp / (4 * c))
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ * c = Cp + F₁ * Mψ + K₂)
    (heA : dA - Fx * pA ≤ C * (1 + Ax) - c * Nx)
    (heB : dB - Fx * pB ≤ C - c * Ax)
    (hQ : ψx * pA + Ax * pψ + X + Λ * pB ≤ 0) :
    ψx * dA + Λ * dB ≤ Cp + Λ * Cp := by
  have hψ0 : 0 ≤ ψx := hψ ▸ mul_nonneg hζ0 hζ0
  have hψ1 : ψx ≤ 1 := by rw [hψ]; nlinarith
  have hCp0 : 0 ≤ Cp := hCp ▸ le_max_right _ _
  have hCCp : C ≤ Cp := hCp ▸ le_max_left _ _
  have hF₁0 : 0 ≤ F₁ := hF0.le.trans hF1
  have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans hMψ
  have ha : ψx * dA ≤ ψx * (Fx * pA + C * (1 + Ax) - c * Nx) :=
    mul_le_mul_of_nonneg_left (by linarith) hψ0
  have hb : Λ * dB ≤ Λ * (Fx * pB + C - c * Ax) :=
    mul_le_mul_of_nonneg_left (by linarith) hΛ0
  have hcq : Fx * (ψx * pA + Λ * pB) ≤ Fx * (-(Ax * pψ) - X) :=
    mul_le_mul_of_nonneg_left (by linarith) hF0.le
  have hd : Fx * (-(Ax * pψ)) ≤ F₁ * (Ax * Mψ) := by
    have h1 : -(Ax * pψ) ≤ Ax * Mψ := by
      have h2 : -pψ ≤ Mψ := (neg_le_abs pψ).trans hMψ
      have h3 := mul_le_mul_of_nonneg_left h2 hA0
      linarith
    calc Fx * (-(Ax * pψ)) ≤ Fx * (Ax * Mψ) := mul_le_mul_of_nonneg_left h1 hF0.le
      _ ≤ F₁ * (Ax * Mψ) := mul_le_mul_of_nonneg_right hF1 (mul_nonneg hA0 hMψ0)
  have he : Fx * (-X) ≤ F₁ * (K₀ * ζx * G) := by
    have h1 : -X ≤ K₀ * ζx * G := (neg_le_abs X).trans hX
    calc Fx * (-X) ≤ Fx * (K₀ * ζx * G) := mul_le_mul_of_nonneg_left h1 hF0.le
      _ ≤ F₁ * (K₀ * ζx * G) := mul_le_mul_of_nonneg_right hF1 (by positivity)
  have hf : F₁ * (K₀ * ζx * G) ≤ c * (ψx * Nx) + K₂ * Ax := by
    have hY2 : (ζx * G) ^ 2 ≤ (ψx * Nx) * (Cp * Ax) := by
      have h1 : G ^ 2 ≤ Cp * Ax * Nx :=
        hG.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCCp hA0) hN0)
      have h2 : (ζx * G) ^ 2 = ψx * G ^ 2 := by rw [hψ]; ring
      rw [h2]
      calc ψx * G ^ 2 ≤ ψx * (Cp * Ax * Nx) := mul_le_mul_of_nonneg_left h1 hψ0
        _ = (ψx * Nx) * (Cp * Ax) := by ring
    have h := cut_amgm (k := F₁ * K₀) hc (mul_nonneg hζ0 hG0) (mul_nonneg hψ0 hN0)
      (mul_nonneg hCp0 hA0) hY2
    have e1 : F₁ * (K₀ * ζx * G) = (F₁ * K₀) * (ζx * G) := by ring
    have e2 : K₂ * Ax = (F₁ * K₀) ^ 2 * (Cp * Ax) / (4 * c) := by rw [hK₂]; ring
    rw [e1, e2]
    exact h
  have hg : ψx * C * (1 + Ax) ≤ Cp * (1 + Ax) := by
    have h1 : ψx * C ≤ Cp := by
      calc ψx * C ≤ ψx * Cp := mul_le_mul_of_nonneg_left hCCp hψ0
        _ ≤ 1 * Cp := mul_le_mul_of_nonneg_right hψ1 hCp0
        _ = Cp := one_mul _
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have hh : Λ * C ≤ Λ * Cp := mul_le_mul_of_nonneg_left hCCp hΛ0
  have hΛA : Λ * c * Ax = (Cp + F₁ * Mψ + K₂) * Ax := by rw [hΛ]
  linarith [ha, hb, hcq, hd, he, hf, hg, hh, hΛA]

/-- A smooth cutoff equal to `1` on `closedBall z₀ r` and vanishing off `ball z₀ R`. -/
private lemma cut_exists_cutoff (z₀ : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ ζ : E → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ y, 0 ≤ ζ y) ∧ (∀ y, ζ y ≤ 1) ∧
      (∀ y ∈ Metric.closedBall z₀ r, ζ y = 1) ∧ (∀ y, R ≤ dist y z₀ → ζ y = 0) := by
  let φ : ContDiffBump z₀ := ⟨r, (r + R) / 2, hr, by linarith⟩
  refine ⟨φ, φ.contDiff, fun y => φ.nonneg, fun y => φ.le_one,
    fun y hy => φ.one_of_mem_closedBall hy, fun y hy => φ.zero_of_le_dist ?_⟩
  show (r + R) / 2 ≤ dist y z₀
  linarith

theorem cutoff_max_principle {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω) (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) Ω)
    (hPs : ∀ i j, ∀ z ∈ Ω, P i j z = P j i z)
    (hPp : ∀ z ∈ Ω, ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, P i j z * ξ i * ξ j)
    {a t₀ T : ℝ} (hat₀ : a < t₀) (ht₀T : t₀ < T) {z₀ : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hball : Metric.closedBall z₀ R ⊆ Ω) {A B N F : ℝ → E → ℝ}
    (hA : ContDiffOn ℝ ∞ (fun q : ℝ × E => A q.1 q.2) (Ioo a T ×ˢ Ω))
    (hB : ContDiffOn ℝ ∞ (fun q : ℝ × E => B q.1 q.2) (Ioo a T ×ˢ Ω))
    {F₀ F₁ C c : ℝ} (hF₀ : 0 < F₀) (hc : 0 < c)
    (hF : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R, F₀ ≤ F t z ∧ F t z ≤ F₁)
    (hA0 : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R, 0 ≤ A t z)
    (hN0 : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R, 0 ≤ N t z)
    (hAev : ∀ t ∈ Ioo t₀ T, ∀ z ∈ Metric.ball z₀ R, ∃ d : ℝ, HasDerivAt (fun s => A s z) d t ∧
      d - F t z * principal b P (A t) z ≤ C * (1 + A t z) - c * N t z)
    (hBev : ∀ t ∈ Ioo t₀ T, ∀ z ∈ Metric.ball z₀ R, ∃ d : ℝ, HasDerivAt (fun s => B s z) d t ∧
      d - F t z * principal b P (B t) z ≤ C - c * A t z)
    (hDA : ∀ t ∈ Ioo t₀ T, ∀ z ∈ Metric.ball z₀ R,
      ‖fderiv ℝ (A t) z‖ ^ 2 ≤ C * A t z * N t z)
    (hB0 : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R, 0 ≤ B t z)
    (hBbd : ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ R, B t z ≤ C) :
    ∃ C' : ℝ, ∀ t ∈ Ico t₀ T, ∀ z ∈ Metric.closedBall z₀ r, A t z ≤ C' := by
  -- the cutoff `ζ` and `ψ = ζ²`
  obtain ⟨ζ, hζs, hζ0, hζ1, hζin, hζout⟩ := cut_exists_cutoff z₀ hr hrR
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : E → ℝ, ψ = fun y => ζ y * ζ y := ⟨_, rfl⟩
  have hψs : ContDiff ℝ ∞ ψ := by rw [hψdef]; exact hζs.mul hζs
  have hψv : ∀ y, ψ y = ζ y * ζ y := fun y => by rw [hψdef]
  have hψdd : ∀ v y, dd ψ v y = ζ y * dd ζ v y + ζ y * dd ζ v y := by
    intro v y
    have hd : DifferentiableAt ℝ ζ y := hζs.differentiable (by simp) y
    rw [hψdef]
    exact cut_dd_mul hd hd v
  -- time slices
  have hAt : ∀ t ∈ Ioo a T, ContDiffOn ℝ ∞ (A t) Ω := by
    intro t ht
    have hmap : MapsTo (fun z : E => (t, z)) Ω (Ioo a T ×ˢ Ω) := fun z hz => ⟨ht, hz⟩
    exact hA.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hBt : ∀ t ∈ Ioo a T, ContDiffOn ℝ ∞ (B t) Ω := by
    intro t ht
    have hmap : MapsTo (fun z : E => (t, z)) Ω (Ioo a T ×ˢ Ω) := fun z hz => ⟨ht, hz⟩
    exact hB.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  -- bounds on the compact ball
  have hK : IsCompact (Metric.closedBall z₀ R) := isCompact_closedBall z₀ R
  have hz₀ : z₀ ∈ Metric.closedBall z₀ R := Metric.mem_closedBall_self (by linarith)
  obtain ⟨CP, hCP⟩ := hK.exists_bound_of_continuousOn
    (f := fun z => fun p : Fin 2 × Fin 2 => P p.1 p.2 z)
    (continuousOn_pi.mpr fun p => (hP p.1 p.2).continuousOn.mono hball)
  have hPb : ∀ i j, ∀ z ∈ Metric.closedBall z₀ R, |P i j z| ≤ CP := by
    intro i j z hz
    have h1 := norm_le_pi_norm (fun p : Fin 2 × Fin 2 => P p.1 p.2 z) (i, j)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hCP z hz)
  obtain ⟨Gz, hGz⟩ := hK.exists_bound_of_continuousOn
    (f := fun z => fun i : Fin 2 => dd ζ (b i) z)
    (continuous_pi fun i => (cut_contDiff_dd hζs (b i)).continuous).continuousOn
  have hGb : ∀ i, ∀ z ∈ Metric.closedBall z₀ R, |dd ζ (b i) z| ≤ Gz := by
    intro i z hz
    have h1 := norm_le_pi_norm (fun i : Fin 2 => dd ζ (b i) z) i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hGz z hz)
  have hpψc : ContinuousOn (principal b P ψ) (Metric.closedBall z₀ R) := by
    show ContinuousOn (fun z => ∑ i, ∑ j, P i j z * dd (dd ψ (b j)) (b i) z) _
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact ((hP i j).continuousOn.mono hball).fun_mul
      (cut_contDiff_dd (cut_contDiff_dd hψs (b j)) (b i)).continuous.continuousOn
  obtain ⟨Mψ, hMψ⟩ := hK.exists_bound_of_continuousOn hpψc
  have hMψb : ∀ z ∈ Metric.closedBall z₀ R, |principal b P ψ z| ≤ Mψ := fun z hz => by
    have h1 := hMψ z hz
    rwa [Real.norm_eq_abs] at h1
  have hCP0 : 0 ≤ CP := (abs_nonneg _).trans (hPb 0 0 z₀ hz₀)
  have hGz0 : 0 ≤ Gz := (abs_nonneg _).trans (hGb 0 z₀ hz₀)
  have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψb z₀ hz₀)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ∑ i, ‖b i‖ := ⟨_, rfl⟩
  have hbβ : ∀ i, ‖b i‖ ≤ β := fun i => by
    rw [hβ]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (b j)) (Finset.mem_univ i)
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hbβ 0)
  have hF₁0 : 0 ≤ F₁ := by
    have h := hF t₀ ⟨le_rfl, ht₀T⟩ z₀ hz₀
    linarith [h.1, h.2]
  -- constants
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = max C 0 := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := hCp ▸ le_max_right _ _
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 16 * CP * Gz * β := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = (F₁ * K₀) ^ 2 * Cp / (4 * c) := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = (Cp + F₁ * Mψ + K₂) / c := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛdef]; positivity
  have hΛ : Λ * c = Cp + F₁ * Mψ + K₂ := by rw [hΛdef]; field_simp
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = Cp + Λ * Cp := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  -- the estimate at an interior spatial maximum of `ψ A + Λ B`
  have hkey : ∀ t ∈ Ioo t₀ T, ∀ x ∈ Metric.ball z₀ R,
      IsLocalMax (fun y => ψ y * A t y + Λ * B t y) x →
      ∃ d, HasDerivAt (fun s => ψ x * A s x + Λ * B s x) d t ∧ d ≤ K := by
    intro t ht x hx hmax
    have htT : t ∈ Ioo a T := ⟨hat₀.trans ht.1, ht.2⟩
    have htT' : t ∈ Ico t₀ T := ⟨ht.1.le, ht.2⟩
    have hxc : x ∈ Metric.closedBall z₀ R := Metric.ball_subset_closedBall hx
    have hxΩ : x ∈ Ω := hball hxc
    obtain ⟨dA, hdA, heA⟩ := hAev t ht x hx
    obtain ⟨dB, hdB, heB⟩ := hBev t ht x hx
    refine ⟨ψ x * dA + Λ * dB, (hdA.const_mul (ψ x)).fun_add (hdB.const_mul Λ), ?_⟩
    have hQs : ContDiffOn ℝ ∞ (fun y => ψ y * A t y + Λ * B t y) Ω :=
      (hψs.contDiffOn.mul (hAt t htT)).add (contDiffOn_const.mul (hBt t htT))
    have hpQ := cut_principal_nonpos (b := b) hΩ hQs hxΩ hmax (hPs 1 0 x hxΩ) (hPp x hxΩ)
    rw [cut_principal_comb b P hΩ hψs.contDiffOn (hAt t htT) (hBt t htT) Λ hxΩ] at hpQ
    have hXb : |∑ i, ∑ j, P i j x * (dd ψ (b i) x * dd (A t) (b j) x
        + dd (A t) (b i) x * dd ψ (b j) x)| ≤ K₀ * ζ x * ‖fderiv ℝ (A t) x‖ := by
      have ha : ∀ i, |dd ψ (b i) x| ≤ 2 * ζ x * Gz := by
        intro i
        rw [hψdd]
        have h1 := abs_le.mp (hGb i x hxc)
        have h0 := hζ0 x
        have h2 := mul_le_mul_of_nonneg_left h1.2 h0
        have h3 := mul_le_mul_of_nonneg_left h1.1 h0
        rw [abs_le]
        constructor <;> linarith
      have hg : ∀ i, |dd (A t) (b i) x| ≤ ‖fderiv ℝ (A t) x‖ * β := by
        intro i
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (A t) x) (b i)).trans
          (mul_le_mul_of_nonneg_left (hbβ i) (norm_nonneg _))
      have h := cut_cross_bound (fun i j => hPb i j x hxc) ha hg
      calc _ ≤ 8 * CP * (2 * ζ x * Gz) * (‖fderiv ℝ (A t) x‖ * β) := h
        _ = K₀ * ζ x * ‖fderiv ℝ (A t) x‖ := by rw [hK₀]; ring
    have hFx := hF t htT' x hxc
    have hfin := cut_key_ineq hc (hζ0 x) (hζ1 x) (hψv x) (hA0 t htT' x hxc) (hN0 t htT' x hxc)
      (norm_nonneg _) (hF₀.trans_le hFx.1) hFx.2 (hMψb x hxc) hK₀0 hXb (hDA t ht x hx) hCp hK₂
      hΛ0 hΛ heA heB hpQ
    rw [hKdef]
    exact hfin
  -- continuity of `ψ A + Λ B`
  have hQc : ContinuousOn (fun q : ℝ × E => ψ q.2 * A q.1 q.2 + Λ * B q.1 q.2)
      (Ioo a T ×ˢ Ω) := by
    have h : ContDiffOn ℝ ∞ (fun q : ℝ × E => ψ q.2 * A q.1 q.2 + Λ * B q.1 q.2)
        (Ioo a T ×ˢ Ω) :=
      ((hψs.comp contDiff_snd).contDiffOn.mul hA).add (contDiffOn_const.mul hB)
    exact h.continuousOn
  have ht₀ : t₀ ∈ Ioo a T := ⟨hat₀, ht₀T⟩
  have hQ0c : ContinuousOn (fun z => ψ z * A t₀ z + Λ * B t₀ z) (Metric.closedBall z₀ R) :=
    (((hψs.contDiffOn.mul (hAt t₀ ht₀)).add
      (contDiffOn_const.mul (hBt t₀ ht₀))).continuousOn).mono hball
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hQ0c
  have : CompactSpace (Metric.closedBall z₀ R) := isCompact_iff_compactSpace.mp hK
  -- the maximum principle on `[t₀, T) × closedBall z₀ R`
  have hc' : ContinuousOn (fun p : ℝ × Metric.closedBall z₀ R =>
      ψ p.2 * A (t₀ + p.1) p.2 + Λ * B (t₀ + p.1) p.2 - K * p.1) (Ico 0 (T - t₀) ×ˢ univ) := by
    have hφ : Continuous (fun p : ℝ × Metric.closedBall z₀ R => (t₀ + p.1, (p.2 : E))) := by
      fun_prop
    have hmaps : MapsTo (fun p : ℝ × Metric.closedBall z₀ R => (t₀ + p.1, (p.2 : E)))
        (Ico 0 (T - t₀) ×ˢ univ) (Ioo a T ×ˢ Ω) := by
      rintro ⟨s, x⟩ ⟨hs, -⟩
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hball x.2⟩
    exact (hQc.comp hφ.continuousOn hmaps).fun_sub
      (continuous_const.mul continuous_fst).continuousOn
  have hi' : ∀ x : Metric.closedBall z₀ R,
      ψ x * A (t₀ + 0) x + Λ * B (t₀ + 0) x - K * 0 ≤ max M₁ (Λ * C) := by
    intro x
    have h1 := hM₁ x x.2
    rw [Real.norm_eq_abs] at h1
    simp only [add_zero, mul_zero, sub_zero]
    exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
  have hd' : ∀ s : ℝ, 0 < s → s < T - t₀ → ∀ x : Metric.closedBall z₀ R,
      (∀ y : Metric.closedBall z₀ R, ψ y * A (t₀ + s) y + Λ * B (t₀ + s) y - K * s ≤
        ψ x * A (t₀ + s) x + Λ * B (t₀ + s) x - K * s) →
      max M₁ (Λ * C) < ψ x * A (t₀ + s) x + Λ * B (t₀ + s) x - K * s →
      ∃ d : ℝ, HasDerivAt (fun s' => ψ x * A (t₀ + s') x + Λ * B (t₀ + s') x - K * s') d s ∧
        d ≤ 0 := by
    intro s hs hsT x hxmax hxM
    have ht : t₀ + s ∈ Ioo t₀ T := ⟨by linarith, by linarith⟩
    have ht' : t₀ + s ∈ Ico t₀ T := ⟨by linarith, by linarith⟩
    have hxb : (x : E) ∈ Metric.ball z₀ R := by
      by_contra hnb
      have hdist : R ≤ dist (x : E) z₀ := by
        rw [Metric.mem_ball, not_lt] at hnb
        exact hnb
      have hψx : ψ x = 0 := by rw [hψv, hζout _ hdist, zero_mul]
      have hBx := hBbd (t₀ + s) ht' x x.2
      have h1 : Λ * B (t₀ + s) x ≤ Λ * C := mul_le_mul_of_nonneg_left hBx hΛ0
      have h2 : 0 ≤ K * s := mul_nonneg hK0 hs.le
      rw [hψx, zero_mul, zero_add] at hxM
      have h3 := le_max_right M₁ (Λ * C)
      linarith
    have hlm : IsLocalMax (fun y => ψ y * A (t₀ + s) y + Λ * B (t₀ + s) y) x := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxb] with y hy
      have h : ψ y * A (t₀ + s) y + Λ * B (t₀ + s) y - K * s ≤
          ψ x * A (t₀ + s) x + Λ * B (t₀ + s) x - K * s :=
        hxmax ⟨y, Metric.ball_subset_closedBall hy⟩
      show ψ y * A (t₀ + s) y + Λ * B (t₀ + s) y ≤ ψ x * A (t₀ + s) x + Λ * B (t₀ + s) x
      linarith
    obtain ⟨d, hd, hdK⟩ := hkey (t₀ + s) ht x hxb hlm
    refine ⟨d - K, ?_, by linarith⟩
    have h1 := HasDerivAt.comp_const_add t₀ s hd
    exact (h1.fun_sub ((hasDerivAt_id' s).const_mul K)).congr_deriv (by ring)
  have hmp := upper_bound_of_spatial_max_derivative (M := Metric.closedBall z₀ R)
    (w := fun s (x : Metric.closedBall z₀ R) =>
      ψ x * A (t₀ + s) x + Λ * B (t₀ + s) x - K * s) (T := T - t₀) (C := max M₁ (Λ * C))
    hc' hi' hd'
  -- conclusion on the smaller ball, where `ψ = 1`
  refine ⟨max M₁ (Λ * C) + K * (T - t₀), fun t ht z hz => ?_⟩
  have hzR : z ∈ Metric.closedBall z₀ R := Metric.closedBall_subset_closedBall hrR.le hz
  have h := hmp (t - t₀) (by linarith [ht.1]) (by linarith [ht.2]) ⟨z, hzR⟩
  have e : t₀ + (t - t₀) = t := by ring
  simp only [e] at h
  have hψz : ψ z = 1 := by rw [hψv, hζin z hz, one_mul]
  rw [hψz, one_mul] at h
  have hBz := hB0 t ht z hzR
  have hKt : K * (t - t₀) ≤ K * (T - t₀) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK0
  linarith [mul_nonneg hΛ0 hBz]


end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
