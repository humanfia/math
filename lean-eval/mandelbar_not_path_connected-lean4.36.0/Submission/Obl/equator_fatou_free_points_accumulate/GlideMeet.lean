import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.ArgWinding
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Orbits of paths under a contracting glide reflection meet

Let `G ζ = B * conj ζ` with `0 < ‖B‖ < 1`. If three paths `σ k` in `ℂ \ {0}` each run from a
point `σ k 0` to its image `σ k 1 = G (σ k 0)`, then the forward `G`-orbits of two of them meet.

Proof sketch. Lift each path to logarithmic coordinates, `exp ∘ L k = σ k`. Then
`L k 1 = conj (L k 0) + log B + 2πi n_k` with `n_k ∈ ℤ`; two of the three `n_k` have the same
parity, and after a common vertical translation (and a translation by a multiple of `2πi`) both
lifts satisfy `L 1 = conj (L 0) - D` with `D = -log ‖B‖ > 0`. Extend them to paths `P` on `[0, ∞)`
with `P (s + 1) = conj (P s) - D`. If they never met, `(s, t) ↦ P₁ s - P₂ t` would have a
continuous logarithm `H` on the quadrant, with `H (s+1, t+1) = conj (H (s, t)) + 2πi k` for a
constant integer `k`. Far below the diagonal (`s - t` large) the difference has negative real
part, far above it positive real part; the value `πk` lies between `Im H (s,t)` and
`Im H (s+1,t+1)`, so it is attained in both regions, forcing `(-1)^k < 0` and `(-1)^k > 0`.
-/

open Set Filter Topology Metric

namespace Submission.Obl.equator_fatou_free_points_accumulate

/-- Equivariant extension of a path `L` on `[0, 1]` with `L 1 = conj (L 0) - D` to the line. -/
private lemma gm_extend {D : ℝ} {L : ℝ → ℂ} (hc : ContinuousOn L (Icc 0 1))
    (h1 : L 1 = starRingEnd ℂ (L 0) - D) :
    ∃ P : ℝ → ℂ, Continuous P ∧ (∀ s, P (s + 1) = starRingEnd ℂ (P s) - D) ∧
      (∀ v ∈ Ico (0:ℝ) 1, P v = L v) ∧ ∃ M, ∀ s, |(P s).re + D * s| ≤ M := by
  have h1re : (L 1).re = (L 0).re - D := by rw [h1]; simp
  have h1im : (L 1).im = -(L 0).im := by rw [h1]; simp
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, a = fun v => (L v).re + D * v := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ → ℝ, α = fun v => Real.cos (Real.pi * v) * (L v).im := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, β = fun v => Real.sin (Real.pi * v) * (L v).im := ⟨_, rfl⟩
  have hac : ContinuousOn a (Icc 0 1) := by
    rw [ha]
    exact (Complex.continuous_re.comp_continuousOn hc).add (continuousOn_const.mul continuousOn_id)
  have hαc : ContinuousOn α (Icc 0 1) := by
    rw [hα]
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (Complex.continuous_im.comp_continuousOn hc)
  have hβc : ContinuousOn β (Icc 0 1) := by
    rw [hβ]
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (Complex.continuous_im.comp_continuousOn hc)
  have ha01 : a 0 = a 1 := by rw [ha]; simp only; rw [h1re]; ring
  have hα01 : α 0 = α 1 := by rw [hα]; simp only; rw [h1im]; simp [Real.cos_pi]
  have hβ01 : β 0 = β 1 := by rw [hβ]; simp [Real.sin_pi]
  have hA : Continuous (a ∘ Int.fract) := ContinuousOn.comp_fract'' hac ha01
  have hAl : Continuous (α ∘ Int.fract) := ContinuousOn.comp_fract'' hαc hα01
  have hB : Continuous (β ∘ Int.fract) := ContinuousOn.comp_fract'' hβc hβ01
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℂ, P = fun s => ((a (Int.fract s) - D * s : ℝ) : ℂ) +
      ((Real.cos (Real.pi * s) * α (Int.fract s) + Real.sin (Real.pi * s) * β (Int.fract s) : ℝ)
        : ℂ) * Complex.I := ⟨_, rfl⟩
  have hPre : ∀ s, (P s).re = a (Int.fract s) - D * s := by
    intro s
    rw [hP]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hPim : ∀ s, (P s).im =
      Real.cos (Real.pi * s) * α (Int.fract s) + Real.sin (Real.pi * s) * β (Int.fract s) := by
    intro s
    rw [hP]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · rw [hP]
    refine (Complex.continuous_ofReal.comp ?_).add
      ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
    · exact hA.sub (continuous_const.mul continuous_id)
    · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hAl).add
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hB)
  · intro s
    have hc : Real.cos (Real.pi * (s + 1)) = -Real.cos (Real.pi * s) := by
      rw [mul_add, mul_one, Real.cos_add_pi]
    have hs : Real.sin (Real.pi * (s + 1)) = -Real.sin (Real.pi * s) := by
      rw [mul_add, mul_one, Real.sin_add_pi]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.conj_re, Complex.ofReal_re, hPre, hPre, Int.fract_add_one]
      ring
    · rw [Complex.sub_im, Complex.conj_im, Complex.ofReal_im, hPim, hPim, Int.fract_add_one, hc,
        hs]
      ring
  · intro v hv
    have hf : Int.fract v = v := Int.fract_eq_self.2 ⟨hv.1, hv.2⟩
    apply Complex.ext
    · rw [hPre, hf, ha]
      ring
    · rw [hPim, hf, hα, hβ]
      have := Real.cos_sq_add_sin_sq (Real.pi * v)
      linear_combination (L v).im * this
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hac
    refine ⟨M, fun s => ?_⟩
    have := hM (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    rw [Real.norm_eq_abs] at this
    rw [hPre]
    simpa using this


/-- Points of the extended path are points of the orbit of the original path. -/
private lemma gm_orbit {D : ℝ} {P L : ℝ → ℂ} (hPe : ∀ s, P (s + 1) = starRingEnd ℂ (P s) - D)
    (hPv : ∀ v ∈ Ico (0:ℝ) 1, P v = L v) {s : ℝ} (hs : 0 ≤ s) :
    ∃ j : ℕ, ∃ v ∈ Icc (0:ℝ) 1, P s = (fun z => starRingEnd ℂ z - D)^[j] (L v) := by
  have key : ∀ j : ℕ, ∀ v ∈ Ico (0:ℝ) 1,
      P (j + v) = (fun z => starRingEnd ℂ z - D)^[j] (L v) := by
    intro j
    induction j with
    | zero => intro v hv; simp [hPv v hv]
    | succ j ih =>
      intro v hv
      rw [Function.iterate_succ_apply', ← ih v hv, ← hPe]
      congr 1
      push_cast
      ring
  have h1 := Nat.floor_le hs
  have h2 := Nat.lt_floor_add_one s
  refine ⟨⌊s⌋₊, s - ⌊s⌋₊, ⟨by linarith, by linarith⟩, ?_⟩
  rw [← key _ _ ⟨by linarith, by linarith⟩]
  congr 1
  ring

private lemma gm_mid_mem_uIcc (a b : ℝ) : (a + b) / 2 ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]; constructor <;> linarith
  · rw [uIcc_of_ge h]; constructor <;> linarith

/-- **Log-plane lemma.** Two paths with `L 1 = conj (L 0) - D`, `D > 0`, have meeting orbits under
the glide reflection `z ↦ conj z - D`. -/
private lemma gm_log_plane {D : ℝ} (hD : 0 < D) {L₁ L₂ : ℝ → ℂ}
    (h₁c : ContinuousOn L₁ (Icc 0 1)) (h₂c : ContinuousOn L₂ (Icc 0 1))
    (h₁ : L₁ 1 = starRingEnd ℂ (L₁ 0) - D) (h₂ : L₂ 1 = starRingEnd ℂ (L₂ 0) - D) :
    ∃ m n : ℕ, ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      (fun z => starRingEnd ℂ z - D)^[m] (L₁ s) = (fun z => starRingEnd ℂ z - D)^[n] (L₂ t) := by
  obtain ⟨P₁, hP₁c, hP₁e, hP₁v, M₁, hM₁⟩ := gm_extend h₁c h₁
  obtain ⟨P₂, hP₂c, hP₂e, hP₂v, M₂, hM₂⟩ := gm_extend h₂c h₂
  by_contra hne
  have hne' : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → P₁ s ≠ P₂ t := by
    intro s hs t ht h
    obtain ⟨j, v, hv, hj⟩ := gm_orbit hP₁e hP₁v hs
    obtain ⟨k, w, hw, hk⟩ := gm_orbit hP₂e hP₂v ht
    exact hne ⟨j, k, v, hv, w, hw, hj ▸ hk ▸ h⟩
  -- a continuous logarithm of `(s, t) ↦ P₁ s - P₂ t` on the closed quadrant
  let F : C(ℝ × ℝ, ℂ) := ⟨fun p => P₁ (max p.1 0) - P₂ (max p.2 0),
    (hP₁c.comp (continuous_fst.max continuous_const)).sub
      (hP₂c.comp (continuous_snd.max continuous_const))⟩
  have hF : ∀ p, F p ≠ 0 := fun p =>
    sub_ne_zero.2 (hne' _ (le_max_right _ _) _ (le_max_right _ _))
  obtain ⟨H, hH, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := (0 : ℝ × ℝ)) (e₀ := Complex.log (F 0)) (Complex.exp_log (hF 0)) (fun t ↦ hF t)
  have hHF : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Complex.exp (H (x, y)) = P₁ x - P₂ y := by
    intro x y hx hy
    have h := congrFun hH.2 (x, y)
    simp only [Function.comp_apply] at h
    rw [h]
    show P₁ (max x 0) - P₂ (max y 0) = _
    rw [max_eq_left hx, max_eq_left hy]
  -- the diagonal shift acts by conjugation, up to `2πiℤ`
  have hθ : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      ∃ n : ℤ, (H (x + 1, y + 1)).im + (H (x, y)).im = n * (2 * Real.pi) := by
    intro x y hx hy
    have e1 : Complex.exp (H (x + 1, y + 1)) = Complex.exp (starRingEnd ℂ (H (x, y))) := by
      rw [Complex.exp_conj, hHF x y hx hy, hHF (x + 1) (y + 1) (by linarith) (by linarith),
        hP₁e, hP₂e, map_sub]
      ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.conj_im, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at this
    linarith
  -- bounds on the real parts
  have hre₁ : ∀ x, (P₁ x).re ≤ M₁ - D * x ∧ -M₁ - D * x ≤ (P₁ x).re := by
    intro x
    have := abs_le.1 (hM₁ x)
    constructor <;> linarith [this.1, this.2]
  have hre₂ : ∀ x, (P₂ x).re ≤ M₂ - D * x ∧ -M₂ - D * x ≤ (P₂ x).re := by
    intro x
    have := abs_le.1 (hM₂ x)
    constructor <;> linarith [this.1, this.2]
  have hM₁0 : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM₁ 0)
  have hM₂0 : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ 0)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (M₁ + M₂) / D + 1 := ⟨_, rfl⟩
  have hDc : M₁ + M₂ < D * c := by
    rw [hc, mul_add, mul_div_cancel₀ _ hD.ne']
    linarith
  have hc0 : 0 < c := by
    rw [hc]
    have : 0 ≤ (M₁ + M₂) / D := div_nonneg (by linarith) hD.le
    linarith
  have h01 : (0:ℝ) ≤ 1 := zero_le_one
  -- below the diagonal: `Re (P₁ s - P₂ t) < 0`, so `θ (c, 0) / 2` is an odd multiple of `π`
  obtain ⟨n₁, hn₁⟩ := hθ c 0 hc0.le le_rfl
  simp only [zero_add] at hn₁
  have hneg : Real.cos ((n₁ : ℝ) * Real.pi) < 0 := by
    have hu : ContinuousOn (fun s : ℝ => (H (c + s, s)).im) (uIcc 0 1) :=
      (Complex.continuous_im.comp (H.continuous.comp
        ((continuous_const.add continuous_id).prodMk continuous_id))).continuousOn
    have hmid : (n₁ : ℝ) * Real.pi ∈ uIcc ((fun s : ℝ => (H (c + s, s)).im) 0)
        ((fun s : ℝ => (H (c + s, s)).im) 1) := by
      have e : (n₁ : ℝ) * Real.pi = ((fun s : ℝ => (H (c + s, s)).im) 0 +
          (fun s : ℝ => (H (c + s, s)).im) 1) / 2 := by
        simp only [add_zero]
        linarith
      rw [e]
      exact gm_mid_mem_uIcc _ _
    obtain ⟨s, hs, hsv⟩ := intermediate_value_uIcc hu hmid
    rw [uIcc_of_le h01] at hs
    simp only at hsv
    have h := congrArg Complex.re (hHF (c + s) s (by linarith [hs.1]) hs.1)
    rw [Complex.exp_re, Complex.sub_re, hsv] at h
    have h1 := (hre₁ (c + s)).1
    have h2 := (hre₂ s).2
    by_contra hcos
    rw [not_lt] at hcos
    have := mul_nonneg (Real.exp_pos (H (c + s, s)).re).le hcos
    nlinarith
  -- above the diagonal: `Re (P₁ s - P₂ t) > 0`, so `θ (0, c) / 2` is an even multiple of `π`
  obtain ⟨n₂, hn₂⟩ := hθ 0 c le_rfl hc0.le
  simp only [zero_add] at hn₂
  have hpos : 0 < Real.cos ((n₂ : ℝ) * Real.pi) := by
    have hu : ContinuousOn (fun s : ℝ => (H (s, c + s)).im) (uIcc 0 1) :=
      (Complex.continuous_im.comp (H.continuous.comp
        (continuous_id.prodMk (continuous_const.add continuous_id)))).continuousOn
    have hmid : (n₂ : ℝ) * Real.pi ∈ uIcc ((fun s : ℝ => (H (s, c + s)).im) 0)
        ((fun s : ℝ => (H (s, c + s)).im) 1) := by
      have e : (n₂ : ℝ) * Real.pi = ((fun s : ℝ => (H (s, c + s)).im) 0 +
          (fun s : ℝ => (H (s, c + s)).im) 1) / 2 := by
        simp only [add_zero]
        linarith
      rw [e]
      exact gm_mid_mem_uIcc _ _
    obtain ⟨s, hs, hsv⟩ := intermediate_value_uIcc hu hmid
    rw [uIcc_of_le h01] at hs
    simp only at hsv
    have h := congrArg Complex.re (hHF s (c + s) hs.1 (by linarith [hs.1]))
    rw [Complex.exp_re, Complex.sub_re, hsv] at h
    have h1 := (hre₁ s).2
    have h2 := (hre₂ (c + s)).1
    by_contra hcos
    rw [not_lt] at hcos
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (H (s, c + s)).re).le hcos
    nlinarith
  -- along the segment from `(c, 0)` to `(0, c)` the integer `θ / 2π` is constant
  have hu : ContinuousOn (fun s : ℝ => (H (c * (1 - s) + 1, c * s + 1)).im +
      (H (c * (1 - s), c * s)).im) (uIcc 0 1) := by
    refine Continuous.continuousOn ?_
    refine (Complex.continuous_im.comp (H.continuous.comp ?_)).add
      (Complex.continuous_im.comp (H.continuous.comp ?_))
    · exact ((continuous_const.mul (continuous_const.sub continuous_id)).add continuous_const).prodMk
        ((continuous_const.mul continuous_id).add continuous_const)
    · exact (continuous_const.mul (continuous_const.sub continuous_id)).prodMk
        (continuous_const.mul continuous_id)
  have hmid : ((n₁ : ℝ) * (2 * Real.pi) + n₂ * (2 * Real.pi)) / 2 ∈
      uIcc ((fun s : ℝ => (H (c * (1 - s) + 1, c * s + 1)).im + (H (c * (1 - s), c * s)).im) 0)
        ((fun s : ℝ => (H (c * (1 - s) + 1, c * s + 1)).im + (H (c * (1 - s), c * s)).im) 1) := by
    simp only [sub_zero, mul_one, mul_zero, zero_add, sub_self]
    rw [← hn₁, ← hn₂]
    exact gm_mid_mem_uIcc _ _
  obtain ⟨s, hs, hsv⟩ := intermediate_value_uIcc hu hmid
  rw [uIcc_of_le h01] at hs
  simp only at hsv
  obtain ⟨n₃, hn₃⟩ := hθ (c * (1 - s)) (c * s) (mul_nonneg hc0.le (by linarith [hs.2]))
    (mul_nonneg hc0.le hs.1)
  have key : (n₂ : ℝ) * Real.pi = n₃ * (2 * Real.pi) - n₁ * Real.pi := by
    linarith
  have := Real.cos_int_mul_two_pi_sub ((n₁ : ℝ) * Real.pi) n₃
  rw [← key] at this
  linarith

/-- **Glide-reflection orbits of three paths meet.** -/
theorem glide_paths_meet {B : ℂ} (hB0 : B ≠ 0) (hB1 : ‖B‖ < 1) (σ : Fin 3 → ℝ → ℂ)
    (hσc : ∀ k, ContinuousOn (σ k) (Icc 0 1))
    (hσ0 : ∀ k, ∀ s ∈ Icc (0:ℝ) 1, σ k s ≠ 0)
    (hσ1 : ∀ k, σ k 1 = B * starRingEnd ℂ (σ k 0)) :
    ∃ k l : Fin 3, k ≠ l ∧ ∃ m n : ℕ, ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1,
      (fun ζ => B * starRingEnd ℂ ζ)^[m] (σ k s) =
        (fun ζ => B * starRingEnd ℂ ζ)^[n] (σ l t) := by
  have hI0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- continuous logarithms of the three paths
  have hL : ∀ k, ∃ L : ℝ → ℂ,
      Submission.Obl.parabolic_basin_jordan_boundary.IsLogOn (σ k) L (Icc 0 1) := fun k =>
    Submission.Obl.parabolic_basin_jordan_boundary.exists_isLogOn_Icc zero_le_one (hσc k) (hσ0 k)
  choose L hL using hL
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = Complex.log B := ⟨_, rfl⟩
  have hexpβ : Complex.exp β = B := by rw [hβ]; exact Complex.exp_log hB0
  have hβre : β.re < 0 := by
    rw [hβ, Complex.log_re]
    exact Real.log_neg (norm_pos_iff.2 hB0) hB1
  -- `L k 1 = conj (L k 0) + β + 2πi N k`
  have hN : ∀ k, ∃ N : ℤ,
      L k 1 = starRingEnd ℂ (L k 0) + β + N * (2 * Real.pi * Complex.I) := by
    intro k
    apply Complex.exp_eq_exp_iff_exists_int.1
    rw [(hL k).2 1 hI1, Complex.exp_add, Complex.exp_conj, (hL k).2 0 hI0, hexpβ, hσ1 k, mul_comm]
  choose N hN using hN
  -- two of the three integers have the same parity
  obtain ⟨k, l, hkl, hpar⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => (N k : ZMod 2))
    (by rw [ZMod.card, Fintype.card_fin]; norm_num)
  obtain ⟨r, hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 hpar
  have hr' : (N l : ℝ) = N k + 2 * r := by
    have : N l = N k + 2 * r := by push_cast at hr; linarith
    exact_mod_cast this
  refine ⟨k, l, hkl, ?_⟩
  -- normalized logarithms
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (β.im + 2 * Real.pi * N k) / 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = -β.re := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; linarith
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℝ → ℂ, L₁ = fun s => L k s - α * Complex.I := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L₂ : ℝ → ℂ,
      L₂ = fun s => L l s - r * (2 * Real.pi * Complex.I) - α * Complex.I := ⟨_, rfl⟩
  have h₁c : ContinuousOn L₁ (Icc 0 1) := by
    rw [hL₁]; exact (hL k).1.sub continuousOn_const
  have h₂c : ContinuousOn L₂ (Icc 0 1) := by
    rw [hL₂]; exact ((hL l).1.sub continuousOn_const).sub continuousOn_const
  have h₁ : L₁ 1 = starRingEnd ℂ (L₁ 0) - D := by
    rw [hL₁]
    simp only
    rw [hN k]
    apply Complex.ext <;> simp <;> linarith
  have h₂ : L₂ 1 = starRingEnd ℂ (L₂ 0) - D := by
    rw [hL₂]
    simp only
    rw [hN l]
    apply Complex.ext
    · simp
      linarith
    · simp
      rw [hr']
      linarith
  -- the exponential conjugates the two glide reflections
  have hsemi : Function.Semiconj (fun z => Complex.exp (z + α * Complex.I))
      (fun z => starRingEnd ℂ z - D) (fun ζ => B * starRingEnd ℂ ζ) := by
    intro z
    show Complex.exp ((starRingEnd ℂ z - D) + α * Complex.I) =
      B * starRingEnd ℂ (Complex.exp (z + α * Complex.I))
    rw [← hexpβ, ← Complex.exp_conj, ← Complex.exp_add]
    apply Complex.exp_eq_exp_iff_exists_int.2
    refine ⟨N k, ?_⟩
    apply Complex.ext <;> simp <;> linarith
  have hE₁ : ∀ s ∈ Icc (0:ℝ) 1, Complex.exp (L₁ s + α * Complex.I) = σ k s := by
    intro s hs
    rw [hL₁]
    simp only [sub_add_cancel]
    exact (hL k).2 s hs
  have hE₂ : ∀ t ∈ Icc (0:ℝ) 1, Complex.exp (L₂ t + α * Complex.I) = σ l t := by
    intro t ht
    rw [hL₂]
    simp only [sub_add_cancel]
    rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    exact (hL l).2 t ht
  obtain ⟨m, n, s, hs, t, ht, hmeet⟩ := gm_log_plane hD0 h₁c h₂c h₁ h₂
  refine ⟨m, n, s, hs, t, ht, ?_⟩
  rw [← hE₁ s hs, ← hE₂ t ht]
  have e₁ := hsemi.iterate_right m (L₁ s)
  have e₂ := hsemi.iterate_right n (L₂ t)
  rw [← e₁, ← e₂, hmeet]

end Submission.Obl.equator_fatou_free_points_accumulate
