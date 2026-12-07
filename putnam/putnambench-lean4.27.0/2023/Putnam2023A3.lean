import Mathlib

open Nat

noncomputable abbrev putnam_2023_a3_solution : ℝ := Real.pi / 2
-- Real.pi / 2

private lemma putnam_2023_a3_first_zero {f : ℝ → ℝ} {r : ℝ}
    (hf : Continuous f) (hrpos : 0 < r) (hfr : f r = 0) :
    ∃ τ : ℝ,
      τ ∈ Set.Icc (0 : ℝ) r ∧ f τ = 0 ∧
      ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) r → f x = 0 → τ ≤ x := by
  let Z : Set ℝ := Set.Icc (0 : ℝ) r ∩ {x : ℝ | f x = 0}
  have hZclosed : IsClosed Z := by
    exact isClosed_Icc.inter (isClosed_eq hf continuous_const)
  have hZcompact : IsCompact Z := by
    exact isCompact_Icc.of_isClosed_subset hZclosed (by intro x hx; exact hx.1)
  have hZne : Z.Nonempty := by
    refine ⟨r, ?_⟩
    exact ⟨⟨le_of_lt hrpos, le_rfl⟩, hfr⟩
  rcases hZcompact.exists_isLeast hZne with ⟨τ, hτleast⟩
  refine ⟨τ, hτleast.1.1, hτleast.1.2, ?_⟩
  intro x hx hfx
  exact hτleast.2 ⟨hx, hfx⟩

private lemma putnam_2023_a3_positive_before_first_zero {f : ℝ → ℝ} {r τ : ℝ}
    (hf : Continuous f) (hf0 : 0 < f 0)
    (hτIcc : τ ∈ Set.Icc (0 : ℝ) r)
    (hτmin : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) r → f x = 0 → τ ≤ x) :
    ∀ x : ℝ, 0 ≤ x → x < τ → 0 < f x := by
  intro x hx0 hxτ
  have hxleτ : x ≤ τ := le_of_lt hxτ
  have hxleR : x ≤ r := hxleτ.trans hτIcc.2
  have hxIccR : x ∈ Set.Icc (0 : ℝ) r := ⟨hx0, hxleR⟩
  have hfx_ne : f x ≠ 0 := by
    intro hfx
    have hτx := hτmin x hxIccR hfx
    linarith
  by_contra hnot
  have hfxle : f x ≤ 0 := le_of_not_gt hnot
  have hfxlt : f x < 0 := lt_of_le_of_ne hfxle hfx_ne
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (f x) (f 0) := ⟨hfxlt.le, hf0.le⟩
  rcases intermediate_value_Icc' hx0 hf.continuousOn hzero_mem with ⟨z, hzIcc, hz0⟩
  have hzIccR : z ∈ Set.Icc (0 : ℝ) r := ⟨hzIcc.1, hzIcc.2.trans hxleR⟩
  have hτz := hτmin z hzIccR hz0
  have hzx : z ≤ x := hzIcc.2
  linarith

private lemma putnam_2023_a3_energy_alg_bound {F G a b : ℝ}
    (ha : |a| ≤ |G|) (hb : |b| ≤ |F|) :
    |2 * F * a + 2 * G * b| ≤ 2 * (F ^ 2 + G ^ 2) := by
  have h₁ : |2 * F * a| ≤ 2 * |F| * |G| := by
    calc
      |2 * F * a| = 2 * |F| * |a| := by simp [abs_mul]
      _ ≤ 2 * |F| * |G| := by
        exact mul_le_mul_of_nonneg_left ha (by positivity)
  have h₂ : |2 * G * b| ≤ 2 * |G| * |F| := by
    calc
      |2 * G * b| = 2 * |G| * |b| := by simp [abs_mul]
      _ ≤ 2 * |G| * |F| := by
        exact mul_le_mul_of_nonneg_left hb (by positivity)
  calc
    |2 * F * a + 2 * G * b| ≤ |2 * F * a| + |2 * G * b| := abs_add_le _ _
    _ ≤ 2 * |F| * |G| + 2 * |G| * |F| := add_le_add h₁ h₂
    _ = 4 * (|F| * |G|) := by ring
    _ ≤ 2 * (F ^ 2 + G ^ 2) := by
      have hs : 0 ≤ (|F| - |G|) ^ 2 := sq_nonneg (|F| - |G|)
      nlinarith [sq_abs F, sq_abs G]

private lemma putnam_2023_a3_energy_deriv {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : ℝ) :
    deriv (fun t : ℝ => f t ^ 2 + g t ^ 2) x =
      2 * f x * deriv f x + 2 * g x * deriv g x := by
  have hf2 : DifferentiableAt ℝ (fun y : ℝ => f y ^ 2) x := (hf x).pow 2
  have hg2 : DifferentiableAt ℝ (fun y : ℝ => g y ^ 2) x := (hg x).pow 2
  rw [deriv_fun_add hf2 hg2]
  rw [deriv_fun_pow (hf x) 2, deriv_fun_pow (hg x) 2]
  ring

private lemma putnam_2023_a3_energy_deriv_bound {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hbd : ∀ x : ℝ, |deriv f x| ≤ |g x| ∧ |deriv g x| ≤ |f x|)
    (x : ℝ) :
    |deriv (fun t : ℝ => f t ^ 2 + g t ^ 2) x| ≤ 2 * (f x ^ 2 + g x ^ 2) := by
  rw [putnam_2023_a3_energy_deriv hf hg x]
  exact putnam_2023_a3_energy_alg_bound (F := f x) (G := g x)
    (a := deriv f x) (b := deriv g x) (hbd x).1 (hbd x).2

private lemma putnam_2023_a3_backward_energy_bound {f g : ℝ → ℝ} {τ : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hbd : ∀ x : ℝ, |deriv f x| ≤ |g x| ∧ |deriv g x| ≤ |f x|) :
    let u : ℝ → ℝ := fun t => f t ^ 2 + g t ^ 2
    let V : ℝ → ℝ := fun s => u (τ - s)
    ∀ s : ℝ, ‖deriv V s‖ ≤ 2 * ‖V s‖ := by
  intro u V s
  have hcomp : deriv V s = - deriv u (τ - s) := by
    dsimp [V]
    exact deriv_comp_const_sub u τ s
  have hu := putnam_2023_a3_energy_deriv_bound hf hg hbd (τ - s)
  rw [hcomp, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs]
  have hnonneg : 0 ≤ u (τ - s) := by
    dsimp [u]
    positivity
  simpa [u, V, abs_of_nonneg hnonneg] using hu

private lemma putnam_2023_a3_g_first_zero_ne_zero {f g : ℝ → ℝ} {τ : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hbd : ∀ x : ℝ, |deriv f x| ≤ |g x| ∧ |deriv g x| ≤ |f x|)
    (hf0 : 0 < f 0) (hg0 : g 0 = 0) (hτ0 : 0 ≤ τ) (hfτ : f τ = 0) :
    g τ ≠ 0 := by
  intro hgτ
  let u : ℝ → ℝ := fun t => f t ^ 2 + g t ^ 2
  let V : ℝ → ℝ := fun s => u (τ - s)
  have hVdiff : Differentiable ℝ V := by
    dsimp [V, u]
    fun_prop
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) τ) := hVdiff.continuous.continuousOn
  have hVderiv : ∀ s ∈ Set.Ico (0 : ℝ) τ, HasDerivWithinAt V (deriv V s) (Set.Ici s) s := by
    intro s hs
    exact (hVdiff s).hasDerivAt.hasDerivWithinAt
  have hV0 : V 0 = 0 := by
    simp [V, u, hfτ, hgτ]
  have hVbound : ∀ s ∈ Set.Ico (0 : ℝ) τ, ‖deriv V s‖ ≤ 2 * ‖V s‖ := by
    intro s hs
    exact putnam_2023_a3_backward_energy_bound (τ := τ) hf hg hbd s
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := V) (f' := deriv V) (K := (2 : ℝ)) (a := (0 : ℝ)) (b := τ)
      hVcont hVderiv hV0 hVbound τ ⟨hτ0, le_rfl⟩
  have hVτ : V τ = f 0 ^ 2 := by
    simp [V, u, hg0]
  rw [hVτ] at hzero
  have hf0sq_pos : 0 < f 0 ^ 2 := sq_pos_of_pos hf0
  nlinarith

private lemma putnam_2023_a3_angle_alg_bound {F G a b : ℝ} (hFpos : 0 < F)
    (ha : |a| ≤ F) (hb : |b| ≤ |G|) :
    |(a * F - G * b) / (F ^ 2 + G ^ 2)| ≤ 1 := by
  have hden_pos : 0 < F ^ 2 + G ^ 2 := by
    have hF_sq_pos : 0 < F ^ 2 := sq_pos_of_pos hFpos
    nlinarith [sq_nonneg G]
  have hnum : |a * F - G * b| ≤ F ^ 2 + G ^ 2 := by
    calc
      |a * F - G * b| = |a * F + -(G * b)| := by ring_nf
      _ ≤ |a * F| + |-(G * b)| := abs_add_le (a * F) (-(G * b))
      _ = |a| * F + |G| * |b| := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos hFpos]
      _ ≤ F * F + |G| * |G| := by
        exact add_le_add (mul_le_mul_of_nonneg_right ha hFpos.le)
          (mul_le_mul_of_nonneg_left hb (abs_nonneg G))
      _ = F ^ 2 + G ^ 2 := by rw [← sq, ← sq, sq_abs]
  rw [abs_div, abs_of_pos hden_pos]
  rw [div_le_one hden_pos]
  exact hnum

private lemma putnam_2023_a3_theta_deriv_bound {f g : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g)
    (hbd : ∀ x : ℝ, |deriv f x| ≤ |g x| ∧ |deriv g x| ≤ |f x|)
    {x : ℝ} (hfxpos : 0 < f x) :
    |deriv (fun t : ℝ => Real.arctan (g t / f t)) x| ≤ 1 := by
  have hfxne : f x ≠ 0 := ne_of_gt hfxpos
  have hquot : DifferentiableAt ℝ (fun t : ℝ => g t / f t) x := (hg x).div (hf x) hfxne
  rw [deriv_arctan hquot, deriv_fun_div (hg x) (hf x) hfxne]
  have hmain := putnam_2023_a3_angle_alg_bound (F := f x) (G := g x)
      (a := deriv g x) (b := deriv f x) hfxpos ?_ ?_
  · convert hmain using 1
    field_simp [hfxne]
  · simpa [abs_of_pos hfxpos] using (hbd x).2
  · exact (hbd x).1

private lemma putnam_2023_a3_theta_abs_le {f g : ℝ → ℝ} {τ x : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hbd : ∀ x : ℝ, |deriv f x| ≤ |g x| ∧ |deriv g x| ≤ |f x|)
    (hpos : ∀ y : ℝ, 0 ≤ y → y < τ → 0 < f y)
    (hg0 : g 0 = 0) (hx0 : 0 ≤ x) (hxτ : x < τ) :
    |Real.arctan (g x / f x)| ≤ x := by
  let θ : ℝ → ℝ := fun t => Real.arctan (g t / f t)
  have hdiff : ∀ z ∈ Set.Icc (0 : ℝ) x, DifferentiableAt ℝ θ z := by
    intro z hz
    have hzτ : z < τ := lt_of_le_of_lt hz.2 hxτ
    have hzpos : 0 < f z := hpos z hz.1 hzτ
    exact ((hg z).div (hf z) (ne_of_gt hzpos)).arctan
  have hbound : ∀ z ∈ Set.Icc (0 : ℝ) x, ‖deriv θ z‖ ≤ (1 : ℝ) := by
    intro z hz
    have hzτ : z < τ := lt_of_le_of_lt hz.2 hxτ
    have hzpos : 0 < f z := hpos z hz.1 hzτ
    rw [Real.norm_eq_abs]
    exact putnam_2023_a3_theta_deriv_bound hf hg hbd hzpos
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) x := ⟨le_rfl, hx0⟩
  have hxmem : x ∈ Set.Icc (0 : ℝ) x := ⟨hx0, le_rfl⟩
  have hLip := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (G := ℝ) (f := θ) (C := (1 : ℝ)) hdiff hbound h0mem hxmem
  have hθ0 : θ 0 = 0 := by
    simp [θ, hg0]
  have hLipAbs : |Real.arctan (g x / f x)| ≤ |x| := by
    simpa [θ, hθ0, Real.norm_eq_abs] using hLip
  simpa [abs_of_nonneg hx0] using hLipAbs

private lemma putnam_2023_a3_arctan_abs (y : ℝ) : Real.arctan |y| = |Real.arctan y| := by
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy, abs_of_nonneg]
    exact (Real.arctan_nonneg.2 hy)
  · have hylt : y < 0 := lt_of_not_ge hy
    have hatan_nonpos : Real.arctan y ≤ 0 := by
      rw [Real.arctan_le_zero]
      exact hylt.le
    rw [abs_of_neg hylt, abs_of_nonpos hatan_nonpos, Real.arctan_neg]

private lemma putnam_2023_a3_abs_ratio_le_tan {y x : ℝ} (hx0 : 0 ≤ x)
    (hxpi : x < Real.pi / 2) (h : |Real.arctan y| ≤ x) :
    |y| ≤ Real.tan x := by
  have hxlo : -(Real.pi / 2) < x := by
    nlinarith [Real.pi_pos, hx0]
  have hatan_abs_le : Real.arctan |y| ≤ x := by
    simpa [putnam_2023_a3_arctan_abs] using h
  rw [← Real.arctan_tan hxlo hxpi] at hatan_abs_le
  rwa [Real.arctan_le_arctan_iff] at hatan_abs_le

private lemma putnam_2023_a3_left_nhds_neBot (τ : ℝ) :
    (nhdsWithin τ (Set.Iio τ)).NeBot := by
  rw [nhdsWithin_neBot]
  intro t ht
  rcases Metric.mem_nhds_iff.mp ht with ⟨ε, hε, htball⟩
  refine ⟨τ - ε / 2, ?_, ?_⟩
  · apply htball
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
    have hε2pos : 0 < ε / 2 := by positivity
    have hε2lt : ε / 2 < ε := by linarith
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε2pos]
    exact hε2lt
  · simp [hε]

private lemma putnam_2023_a3_lower_bound {r : ℝ} {f g : ℝ → ℝ}
    (hrpos : 0 < r) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hbd : ∀ x : ℝ, |deriv f x| ≤ |g x| ∧ |deriv g x| ≤ |f x|)
    (hf0 : f 0 > 0) (hg0 : g 0 = 0) (hfr : f r = 0) :
    Real.pi / 2 ≤ r := by
  rcases putnam_2023_a3_first_zero hf.continuous hrpos hfr with
    ⟨τ, hτIcc, hfτ, hτmin⟩
  have hpos := putnam_2023_a3_positive_before_first_zero hf.continuous hf0 hτIcc hτmin
  have hτpos : 0 < τ := by
    have hτne : τ ≠ 0 := by
      intro hτeq
      have : f 0 = 0 := by simpa [hτeq] using hfτ
      linarith
    exact lt_of_le_of_ne hτIcc.1 (Ne.symm hτne)
  have hgτne : g τ ≠ 0 := putnam_2023_a3_g_first_zero_ne_zero hf hg hbd hf0 hg0 hτIcc.1 hfτ
  have hτge : Real.pi / 2 ≤ τ := by
    by_contra hnot
    have hτltpi : τ < Real.pi / 2 := lt_of_not_ge hnot
    let l := nhdsWithin τ (Set.Iio τ)
    haveI : l.NeBot := putnam_2023_a3_left_nhds_neBot τ
    have h_event : ∀ᶠ x in l, |g x| ≤ f x * Real.tan x := by
      have hpos_event : ∀ᶠ x in l, 0 ≤ x ∧ x < τ := by
        filter_upwards [show Set.Ioi (0 : ℝ) ∈ l from by
            dsimp [l]
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            refine ⟨Set.Ioi (0 : ℝ), Ioi_mem_nhds hτpos, ?_⟩
            intro x hx
            exact hx.1,
          show Set.Iio τ ∈ l from by
            dsimp [l]
            exact self_mem_nhdsWithin] with x hxpos hxlt
        exact ⟨le_of_lt hxpos, hxlt⟩
      filter_upwards [hpos_event] with x hx
      have hx0 : 0 ≤ x := hx.1
      have hxτ : x < τ := hx.2
      have hxpi : x < Real.pi / 2 := lt_trans hxτ hτltpi
      have hθ := putnam_2023_a3_theta_abs_le hf hg hbd hpos hg0 hx0 hxτ
      have hratio := putnam_2023_a3_abs_ratio_le_tan (y := g x / f x) hx0 hxpi hθ
      have hfxpos : 0 < f x := hpos x hx0 hxτ
      have hratio' : |g x| / f x ≤ Real.tan x := by
        simpa [abs_div, abs_of_pos hfxpos] using hratio
      rw [div_le_iff₀ hfxpos] at hratio'
      nlinarith
    have hg_lim : Filter.Tendsto (fun x : ℝ => |g x|) l (nhds |g τ|) := by
      exact ((hg.continuous.continuousAt).abs.tendsto).mono_left nhdsWithin_le_nhds
    have hcosτ : Real.cos τ ≠ 0 := by
      have hmem : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor
        · nlinarith [Real.pi_pos, hτIcc.1]
        · exact hτltpi
      exact (Real.cos_pos_of_mem_Ioo hmem).ne'
    have hright_lim : Filter.Tendsto (fun x : ℝ => f x * Real.tan x) l
        (nhds (f τ * Real.tan τ)) := by
      exact ((hf.continuous.continuousAt).mul (Real.continuousAt_tan.2 hcosτ)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlim_le : |g τ| ≤ f τ * Real.tan τ :=
      le_of_tendsto_of_tendsto hg_lim hright_lim h_event
    rw [hfτ] at hlim_le
    simp at hlim_le
    exact hgτne hlim_le
  exact hτge.trans hτIcc.2
/--
Determine the smallest positive real number $r$ such that there exist differentiable functions $f\colon \mathbb{R} \to \mathbb{R}$ and $g\colon \mathbb{R} \to \mathbb{R}$ satisfying
\begin{enumerate}
 \item[(a)] $f(0) > 0$,
 \item[(b)] $g(0) = 0$,
 \item[(c)] $|f'(x)| \leq |g(x)|$ for all $x$,
 \item[(d)] $|g'(x)| \leq |f(x)|$ for all $x$, and
 \item[(e)] $f(r) = 0$. \end{enumerate}
-/
theorem putnam_2023_a3
: sInf {r > 0 | ∃ f g : ℝ → ℝ,
    Differentiable ℝ f ∧ Differentiable ℝ g ∧
    (∀ x : ℝ, |deriv f x| ≤ |g x| ∧ |deriv g x| ≤ |f x|) ∧
    f 0 > 0 ∧ g 0 = 0 ∧ f r = 0} = putnam_2023_a3_solution :=
by
  rw [putnam_2023_a3_solution]
  let S : Set ℝ := {r > 0 | ∃ f g : ℝ → ℝ,
    Differentiable ℝ f ∧ Differentiable ℝ g ∧
    (∀ x : ℝ, |deriv f x| ≤ |g x| ∧ |deriv g x| ≤ |f x|) ∧
    f 0 > 0 ∧ g 0 = 0 ∧ f r = 0}
  change sInf S = Real.pi / 2
  have hupper : Real.pi / 2 ∈ S := by
    dsimp [S]
    constructor
    · positivity
    · refine ⟨Real.cos, Real.sin, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Real.differentiable_cos
      · exact Real.differentiable_sin
      · intro x
        constructor
        · rw [Real.deriv_cos]
          simp
        · rw [Real.deriv_sin]
      · simp
      · simp
      · simp [Real.cos_pi_div_two]
  have hlower : ∀ r ∈ S, Real.pi / 2 ≤ r := by
    intro r hr
    rcases hr with ⟨hrpos, f, g, hf, hg, hbd, hf0, hg0, hfr⟩
    exact putnam_2023_a3_lower_bound hrpos hf hg hbd hf0 hg0 hfr
  have hbdd : BddBelow S := ⟨0, fun r hr => le_of_lt hr.1⟩
  exact le_antisymm (csInf_le hbdd hupper) (le_csInf ⟨Real.pi / 2, hupper⟩ hlower)
