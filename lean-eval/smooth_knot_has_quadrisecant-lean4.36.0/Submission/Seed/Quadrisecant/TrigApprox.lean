import Mathlib
import ChallengeDeps
import Submission.Seed.Quadrisecant.Basic

/-!
# Analytic periodic approximation in `C¹_t` (node A2)

`TrigPoly` is the span of the monomials `cos (n t) * s ^ j`, `sin (n t) * s ^ j` (`n : ℤ`). It is
closed under products (`TrigPoly.mul_mem`), each element is jointly continuous and has, up to a
function `c s` (its mean over a period), an analytic `2π`-periodic `t`-antiderivative
(`TrigPoly.antideriv`).

Stone–Weierstrass on `AddCircle (2π) × [0,1]` gives density (`exists_trigPoly_near`), hence:

* `exists_analytic_periodic_deriv_near`: a continuous function `G (t, s)`, `2π`-periodic in `t`
  with zero mean over a period for `s ∈ [0,1]`, is uniformly within `η` (for `s ∈ [0,1]`) of the
  `t`-derivative of a jointly analytic `F` that is `2π`-periodic in `t`.
-/

open LeanEval.KnotTheory.Quadrisecant
open scoped ContDiff

namespace Submission.Seed.Quadrisecant

/-- `cos (n t) * s ^ j`. -/
noncomputable def cosMono (n : ℤ) (j : ℕ) : ℝ → ℝ → ℝ := fun t s => Real.cos (n * t) * s ^ j

/-- `sin (n t) * s ^ j`. -/
noncomputable def sinMono (n : ℤ) (j : ℕ) : ℝ → ℝ → ℝ := fun t s => Real.sin (n * t) * s ^ j

/-- The trigonometric monomials. -/
def trigMono : Set (ℝ → ℝ → ℝ) :=
  {f | ∃ (n : ℤ) (j : ℕ), f = cosMono n j ∨ f = sinMono n j}

/-- Trigonometric polynomials in `t` with polynomial coefficients in `s`. -/
noncomputable def TrigPoly : Submodule ℝ (ℝ → ℝ → ℝ) := Submodule.span ℝ trigMono

namespace TrigPoly

theorem cosMono_mem (n : ℤ) (j : ℕ) : cosMono n j ∈ TrigPoly :=
  Submodule.subset_span ⟨n, j, Or.inl rfl⟩

theorem sinMono_mem (n : ℤ) (j : ℕ) : sinMono n j ∈ TrigPoly :=
  Submodule.subset_span ⟨n, j, Or.inr rfl⟩

private theorem cast_sub_mul (a b : ℤ) (t : ℝ) : ((a - b : ℤ) : ℝ) * t = a * t - b * t := by
  push_cast; ring

private theorem cast_add_mul (a b : ℤ) (t : ℝ) : ((a + b : ℤ) : ℝ) * t = a * t + b * t := by
  push_cast; ring

theorem mono_mul_mono {f g : ℝ → ℝ → ℝ} (hf : f ∈ trigMono) (hg : g ∈ trigMono) :
    f * g ∈ TrigPoly := by
  obtain ⟨a, j, rfl | rfl⟩ := hf <;> obtain ⟨b, k, rfl | rfl⟩ := hg
  · -- cos * cos
    have : cosMono a j * cosMono b k =
        (1 / 2 : ℝ) • cosMono (a - b) (j + k) + (1 / 2 : ℝ) • cosMono (a + b) (j + k) := by
      funext t s
      simp only [cosMono, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cast_sub_mul, cast_add_mul, Real.cos_sub, Real.cos_add, pow_add]
      ring
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (cosMono_mem _ _))
      (Submodule.smul_mem _ _ (cosMono_mem _ _))
  · -- cos * sin
    have : cosMono a j * sinMono b k =
        (1 / 2 : ℝ) • sinMono (a + b) (j + k) - (1 / 2 : ℝ) • sinMono (a - b) (j + k) := by
      funext t s
      simp only [cosMono, sinMono, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        cast_sub_mul, cast_add_mul, Real.sin_sub, Real.sin_add, pow_add]
      ring
    rw [this]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (sinMono_mem _ _))
      (Submodule.smul_mem _ _ (sinMono_mem _ _))
  · -- sin * cos
    have : sinMono a j * cosMono b k =
        (1 / 2 : ℝ) • sinMono (a + b) (j + k) + (1 / 2 : ℝ) • sinMono (a - b) (j + k) := by
      funext t s
      simp only [cosMono, sinMono, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cast_sub_mul, cast_add_mul, Real.sin_sub, Real.sin_add, pow_add]
      ring
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (sinMono_mem _ _))
      (Submodule.smul_mem _ _ (sinMono_mem _ _))
  · -- sin * sin
    have : sinMono a j * sinMono b k =
        (1 / 2 : ℝ) • cosMono (a - b) (j + k) - (1 / 2 : ℝ) • cosMono (a + b) (j + k) := by
      funext t s
      simp only [cosMono, sinMono, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        cast_sub_mul, cast_add_mul, Real.cos_sub, Real.cos_add, pow_add]
      ring
    rw [this]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (cosMono_mem _ _))
      (Submodule.smul_mem _ _ (cosMono_mem _ _))

theorem mono_mul_mem {f g : ℝ → ℝ → ℝ} (hf : f ∈ trigMono) (hg : g ∈ TrigPoly) :
    f * g ∈ TrigPoly := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact mono_mul_mono hf hx
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem mul_mem {f g : ℝ → ℝ → ℝ} (hf : f ∈ TrigPoly) (hg : g ∈ TrigPoly) :
    f * g ∈ TrigPoly := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact mono_mul_mem hx hg
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem const_mem (a : ℝ) : (fun _ _ => a : ℝ → ℝ → ℝ) ∈ TrigPoly := by
  have : (fun _ _ => a : ℝ → ℝ → ℝ) = a • cosMono 0 0 := by
    funext t s; simp [cosMono]
  rw [this]; exact Submodule.smul_mem _ _ (cosMono_mem _ _)

/-- The antiderivative package of a trigonometric polynomial. -/
def HasAntideriv (f : ℝ → ℝ → ℝ) : Prop :=
  Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
  ∃ (F : ℝ → ℝ → ℝ) (c : ℝ → ℝ), ContDiff ℝ ω (fun p : ℝ × ℝ => F p.1 p.2) ∧
    (∀ s, Function.Periodic (fun t => F t s) period) ∧
    ∀ t s, HasDerivAt (fun t => F t s) (f t s - c s) t

theorem hasAntideriv_zero : HasAntideriv 0 :=
  ⟨continuous_const, fun _ _ => 0, fun _ => 0, contDiff_const, fun _ _ => rfl,
    fun t s => by simpa using hasDerivAt_const t (0 : ℝ)⟩

theorem HasAntideriv.add {f g : ℝ → ℝ → ℝ} (hf : HasAntideriv f) (hg : HasAntideriv g) :
    HasAntideriv (f + g) := by
  obtain ⟨hfc, F, c, hF, hFp, hFd⟩ := hf
  obtain ⟨hgc, G, d, hG, hGp, hGd⟩ := hg
  refine ⟨hfc.add hgc, fun t s => F t s + G t s, fun s => c s + d s, hF.add hG,
    fun s => (hFp s).add (hGp s), fun t s => ?_⟩
  have := (hFd t s).add (hGd t s)
  convert this using 1
  simp only [Pi.add_apply]; ring

theorem HasAntideriv.smul {f : ℝ → ℝ → ℝ} (a : ℝ) (hf : HasAntideriv f) :
    HasAntideriv (a • f) := by
  obtain ⟨hfc, F, c, hF, hFp, hFd⟩ := hf
  refine ⟨continuous_const.mul hfc, fun t s => a * F t s, fun s => a * c s,
    contDiff_const.mul hF, fun s t => ?_, fun t s => ?_⟩
  · have := hFp s t
    simp only at this ⊢
    rw [this]
  have := (hFd t s).const_mul a
  convert this using 1
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem contDiff_cos_mul (n : ℤ) :
    ContDiff ℝ ω (fun p : ℝ × ℝ => Real.cos (n * p.1)) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)

private theorem contDiff_sin_mul (n : ℤ) :
    ContDiff ℝ ω (fun p : ℝ × ℝ => Real.sin (n * p.1)) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)

private theorem contDiff_pow_snd (j : ℕ) : ContDiff ℝ ω (fun p : ℝ × ℝ => p.2 ^ j) :=
  contDiff_snd.pow j

theorem cos_periodic_int (n : ℤ) : Function.Periodic (fun t : ℝ => Real.cos (n * t)) period := by
  intro t
  simp only [period]
  rw [mul_add, ← Real.cos_add_int_mul_two_pi (n * t) n]

theorem sin_periodic_int (n : ℤ) : Function.Periodic (fun t : ℝ => Real.sin (n * t)) period := by
  intro t
  simp only [period]
  rw [mul_add, ← Real.sin_add_int_mul_two_pi (n * t) n]

theorem hasAntideriv_cosMono (n : ℤ) (j : ℕ) : HasAntideriv (cosMono n j) := by
  refine ⟨(contDiff_cos_mul n).continuous.mul (contDiff_pow_snd j).continuous, ?_⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun _ _ => 0, fun s => s ^ j, contDiff_const, fun _ _ => rfl, fun t s => ?_⟩
    simpa [cosMono] using hasDerivAt_const t (0 : ℝ)
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    refine ⟨fun t s => Real.sin (n * t) * s ^ j / n, fun _ => 0,
      ((contDiff_sin_mul n).mul (contDiff_pow_snd j)).div_const _,
      fun s t => ?_, fun t s => ?_⟩
    · have := sin_periodic_int n t
      simp only at this ⊢
      rw [this]
    have h1 : HasDerivAt (fun t : ℝ => Real.sin (n * t)) (Real.cos (n * t) * n) t := by
      simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).sin
    have := (h1.mul_const (s ^ j)).div_const (n : ℝ)
    convert this using 1
    simp only [cosMono, sub_zero]
    field_simp

theorem hasAntideriv_sinMono (n : ℤ) (j : ℕ) : HasAntideriv (sinMono n j) := by
  refine ⟨(contDiff_sin_mul n).continuous.mul (contDiff_pow_snd j).continuous, ?_⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun _ _ => 0, fun _ => 0, contDiff_const, fun _ _ => rfl, fun t s => ?_⟩
    simpa [sinMono] using hasDerivAt_const t (0 : ℝ)
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    refine ⟨fun t s => -(Real.cos (n * t) * s ^ j / n), fun _ => 0,
      (((contDiff_cos_mul n).mul (contDiff_pow_snd j)).div_const _).neg,
      fun s t => ?_, fun t s => ?_⟩
    · have := cos_periodic_int n t
      simp only at this ⊢
      rw [this]
    have h1 : HasDerivAt (fun t : ℝ => Real.cos (n * t)) (-Real.sin (n * t) * n) t := by
      simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).cos
    have := ((h1.mul_const (s ^ j)).div_const (n : ℝ)).neg
    convert this using 1
    simp only [sinMono, sub_zero]
    field_simp

/-- Every trigonometric polynomial is continuous and has an analytic periodic antiderivative up to
its mean. -/
theorem antideriv {f : ℝ → ℝ → ℝ} (hf : f ∈ TrigPoly) : HasAntideriv f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, j, rfl | rfl⟩ := hx
    · exact hasAntideriv_cosMono n j
    · exact hasAntideriv_sinMono n j
  | zero => exact hasAntideriv_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

end TrigPoly

/-! ### Density (Stone–Weierstrass on the cylinder `AddCircle (2π) × [0,1]`) -/

section Density

instance factPeriodPos : Fact (0 < period) := ⟨period_pos⟩

/-- The cylinder `AddCircle (2π) × [0,1]`, a compact Hausdorff space. -/
abbrev Cyl : Type := AddCircle period × unitInterval

/-- A function `2π`-periodic in `t`, descended to the cylinder. -/
noncomputable def descend (G : ℝ → ℝ → ℝ) (hper : ∀ s, Function.Periodic (fun t => G t s) period) :
    Cyl → ℝ :=
  fun x => (hper (x.2 : ℝ)).lift x.1

theorem descend_coe (G : ℝ → ℝ → ℝ) (hper : ∀ s, Function.Periodic (fun t => G t s) period)
    (t : ℝ) (s : unitInterval) : descend G hper ((t : AddCircle period), s) = G t s :=
  (hper (s : ℝ)).lift_coe t

theorem continuous_descend (G : ℝ → ℝ → ℝ) (hper : ∀ s, Function.Periodic (fun t => G t s) period)
    (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2)) : Continuous (descend G hper) := by
  rw [← ((QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples period)).prodMap
    (IsOpenQuotientMap.id (X := unitInterval))).continuous_comp_iff]
  have : descend G hper ∘ Prod.map (QuotientAddGroup.mk (s := AddSubgroup.zmultiples period)) id
      = fun p : ℝ × unitInterval => G p.1 p.2 := by
    funext p
    exact descend_coe G hper p.1 p.2
  rw [this]
  exact hG.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem cos_periodic' : ∀ _s : ℝ, Function.Periodic (fun t : ℝ => Real.cos t) period :=
  fun _ => by rw [period]; exact Real.cos_periodic

theorem sin_periodic' : ∀ _s : ℝ, Function.Periodic (fun t : ℝ => Real.sin t) period :=
  fun _ => by rw [period]; exact Real.sin_periodic

/-- `cos t` on the cylinder. -/
noncomputable def cosCyl : C(Cyl, ℝ) :=
  ⟨descend (fun t _ => Real.cos t) cos_periodic',
    continuous_descend _ _ (Real.continuous_cos.comp continuous_fst)⟩

/-- `sin t` on the cylinder. -/
noncomputable def sinCyl : C(Cyl, ℝ) :=
  ⟨descend (fun t _ => Real.sin t) sin_periodic',
    continuous_descend _ _ (Real.continuous_sin.comp continuous_fst)⟩

/-- `s` on the cylinder. -/
def sCyl : C(Cyl, ℝ) := ⟨fun x => (x.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩

/-- The subalgebra generated by `cos t`, `sin t`, `s`. -/
noncomputable def cylAlg : Subalgebra ℝ C(Cyl, ℝ) := Algebra.adjoin ℝ {cosCyl, sinCyl, sCyl}

theorem coe_eq_of_cos_sin {t₁ t₂ : ℝ} (hc : Real.cos t₁ = Real.cos t₂)
    (hs : Real.sin t₁ = Real.sin t₂) : (t₁ : AddCircle period) = (t₂ : AddCircle period) := by
  have hang := Real.Angle.cos_sin_inj hc hs
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hang
  obtain ⟨k, hk⟩ := hang
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨k, by rw [hk, zsmul_eq_mul, period]; ring⟩

theorem cylAlg_separatesPoints : cylAlg.SeparatesPoints := by
  intro x y hxy
  obtain ⟨θ₁, s₁⟩ := x
  obtain ⟨θ₂, s₂⟩ := y
  obtain ⟨t₁, rfl⟩ := QuotientAddGroup.mk_surjective θ₁
  obtain ⟨t₂, rfl⟩ := QuotientAddGroup.mk_surjective θ₂
  have mem : ∀ f ∈ ({cosCyl, sinCyl, sCyl} : Set C(Cyl, ℝ)),
      (f : Cyl → ℝ) ∈ (fun f : C(Cyl, ℝ) => (f : Cyl → ℝ)) '' (cylAlg : Set C(Cyl, ℝ)) :=
    fun f hf => ⟨f, Algebra.subset_adjoin hf, rfl⟩
  by_cases hs : (s₁ : ℝ) = s₂
  · have hθ : (t₁ : AddCircle period) ≠ (t₂ : AddCircle period) := by
      intro h; apply hxy
      have : s₁ = s₂ := Subtype.ext hs
      rw [this]; exact Prod.ext h rfl
    by_cases hc : Real.cos t₁ = Real.cos t₂
    · refine ⟨sinCyl, mem _ (by simp), ?_⟩
      intro hsin
      apply hθ
      apply coe_eq_of_cos_sin hc
      simpa [sinCyl, descend_coe] using hsin
    · refine ⟨cosCyl, mem _ (by simp), ?_⟩
      simpa [cosCyl, descend_coe] using hc
  · exact ⟨sCyl, mem _ (by simp), by simpa [sCyl] using hs⟩

/-- Every element of the generated subalgebra is a trigonometric polynomial on `ℝ × [0,1]`. -/
theorem exists_trigPoly_of_mem_cylAlg {g : C(Cyl, ℝ)} (hg : g ∈ cylAlg) :
    ∃ φ ∈ TrigPoly, ∀ (t : ℝ) (s : unitInterval), g ((t : AddCircle period), s) = φ t s := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨cosMono 1 0, TrigPoly.cosMono_mem 1 0, fun t s => ?_⟩
      simp [cosCyl, descend_coe, cosMono]
    · refine ⟨sinMono 1 0, TrigPoly.sinMono_mem 1 0, fun t s => ?_⟩
      simp [sinCyl, descend_coe, sinMono]
    · refine ⟨cosMono 0 1, TrigPoly.cosMono_mem 0 1, fun t s => ?_⟩
      simp [sCyl, cosMono]
  | algebraMap r =>
    exact ⟨fun _ _ => r, TrigPoly.const_mem r, fun t s => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨φ, hφ, hφx⟩ := hx
    obtain ⟨ψ, hψ, hψy⟩ := hy
    exact ⟨φ + ψ, Submodule.add_mem _ hφ hψ, fun t s => by simp [hφx, hψy]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨φ, hφ, hφx⟩ := hx
    obtain ⟨ψ, hψ, hψy⟩ := hy
    exact ⟨φ * ψ, TrigPoly.mul_mem hφ hψ, fun t s => by simp [hφx, hψy]⟩

/-- **Density**: a continuous function `2π`-periodic in `t` is uniformly approximated on
`ℝ × [0,1]` by trigonometric polynomials. -/
theorem exists_trigPoly_near (G : ℝ → ℝ → ℝ) (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hper : ∀ s, Function.Periodic (fun t => G t s) period) {η : ℝ} (hη : 0 < η) :
    ∃ φ ∈ TrigPoly, ∀ t, ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ t s - G t s| < η := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    cylAlg cylAlg_separatesPoints (descend G hper) (continuous_descend G hper hG) η hη
  obtain ⟨φ, hφ, hφg⟩ := exists_trigPoly_of_mem_cylAlg g.2
  refine ⟨φ, hφ, fun t s hs => ?_⟩
  have := hg ((t : AddCircle period), ⟨s, hs⟩)
  rw [hφg, descend_coe, Real.norm_eq_abs] at this
  exact this

end Density

/-- **A2 (scalar)**: a continuous `G`, `2π`-periodic in `t`, with zero mean over a period for
`s ∈ [0,1]`, is uniformly `η`-close on `ℝ × [0,1]` to the `t`-derivative of a jointly analytic `F`
that is `2π`-periodic in `t`. -/
theorem exists_analytic_periodic_deriv_near (G : ℝ → ℝ → ℝ)
    (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hper : ∀ s, Function.Periodic (fun t => G t s) period)
    (hmean : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..period, G t s = 0) {η : ℝ} (hη : 0 < η) :
    ∃ F : ℝ → ℝ → ℝ, ContDiff ℝ ω (fun p : ℝ × ℝ => F p.1 p.2) ∧
      (∀ s, Function.Periodic (fun t => F t s) period) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t, |deriv (fun t => F t s) t - G t s| ≤ η := by
  obtain ⟨φ, hφ, hnear⟩ := exists_trigPoly_near G hG hper (half_pos hη)
  obtain ⟨hφc, F, c, hF, hFp, hFd⟩ := TrigPoly.antideriv hφ
  refine ⟨F, hF, hFp, fun s hs t => ?_⟩
  have hT := period_pos
  rw [(hFd t s).deriv]
  -- the mean `c s` is small
  have hφs : Continuous fun t => φ t s := hφc.comp (continuous_id.prodMk continuous_const)
  have hGs : Continuous fun t => G t s := hG.comp (continuous_id.prodMk continuous_const)
  have hint : ∫ t in (0 : ℝ)..period, (φ t s - c s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFd x s)
      ((hφs.sub continuous_const).intervalIntegrable _ _)]
    have := hFp s 0
    simp only [zero_add] at this
    rw [this, sub_self]
  rw [intervalIntegral.integral_sub (hφs.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have hdiff : ∫ t in (0 : ℝ)..period, (φ t s - G t s) = period * c s := by
    rw [intervalIntegral.integral_sub (hφs.intervalIntegrable _ _) (hGs.intervalIntegrable _ _),
      hmean s hs, sub_zero]
    linarith
  have hbound : ‖∫ t in (0 : ℝ)..period, (φ t s - G t s)‖ ≤ η / 2 * |period - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => by
      rw [Real.norm_eq_abs]; exact (hnear x s hs).le
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos hT, sub_zero, abs_of_pos hT] at hbound
  have hc : |c s| ≤ η / 2 := by
    have := (mul_le_mul_iff_of_pos_left hT).1 (by linarith : period * |c s| ≤ period * (η / 2))
    exact this
  have h1 := hnear t s hs
  calc |φ t s - c s - G t s| = |(φ t s - G t s) - c s| := by ring_nf
    _ ≤ |φ t s - G t s| + |c s| := abs_sub _ _
    _ ≤ η := by linarith

end Submission.Seed.Quadrisecant
