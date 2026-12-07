import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Basic

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The normalized antiholomorphic parabolic germ at infinity

We work in a coordinate `u` near `∞` in which the antiholomorphic map is
`G u = conj u + 1/2 + e / conj u + O(|u|⁻²)` and `conj ∘ G` is holomorphic (`FatouHyp`).
Then `F = G ∘ G` is holomorphic with `F u = u + 1 + b / u + O(|u|⁻²)`, where `b = 2 Re e` is
real, and `psi u = u - b log u` is an approximate Fatou coordinate for `F` and for `G`.
`Good G e R1 R K` collects every estimate used later, on the petal `petal R`.
-/

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.normalized_fatou_coordinates_five

/-- Hypotheses on the antiholomorphic map `G` near `∞` (normalized so that the constant term is
`1/2`). -/
structure FatouHyp (G : ℂ → ℂ) (e : ℂ) (R1 C : ℝ) : Prop where
  one_le : 1 ≤ R1
  nonneg : 0 ≤ C
  approx : ∀ u : ℂ, R1 ≤ ‖u‖ → ‖G u - (conj u + 1 / 2 + e / conj u)‖ ≤ C / ‖u‖ ^ 2
  diff : ∀ u : ℂ, R1 < ‖u‖ → DifferentiableAt ℂ (fun v => conj (G v)) u

/-- The (real) coefficient `b = 2 Re e` of `1/u` in `F = G ∘ G`. -/
def bcoef (e : ℂ) : ℝ := 2 * e.re

/-- The approximate Fatou coordinate `u - b log u`. -/
noncomputable def psi (e : ℂ) (u : ℂ) : ℂ := u - (bcoef e : ℂ) * log u

/-- All the estimates on `petal R` used in the construction. -/
structure Good (G : ℂ → ℂ) (e : ℂ) (R1 R K : ℝ) : Prop where
  eight_le : 8 ≤ R
  K_nonneg : 0 ≤ K
  norm_gt : ∀ u ∈ petal R, R1 < ‖u‖
  diffG : ∀ u ∈ petal R, DifferentiableAt ℂ (fun v => conj (G v)) u
  diffF : ∀ u ∈ petal R, DifferentiableAt ℂ (fun v => G (G v)) u
  mapsG : MapsTo G (petal R) (petal R)
  stepF : ∀ u ∈ petal R, rho u + 1 / 2 ≤ rho (G (G u))
  /-- the real part grows along `F`-orbits, as soon as `‖u‖ ≥ R / 2` -/
  stepF_re : ∀ u : ℂ, R / 2 ≤ ‖u‖ → u.re + 3 / 4 ≤ (G (G u)).re
  injF : InjOn (fun v => G (G v)) (petal R)
  delta : ∀ u ∈ petal R, ‖psi e (G (G u)) - psi e u - 1‖ ≤ K / ‖u‖ ^ 2
  eta : ∀ u ∈ petal R, ‖psi e (G u) - conj (psi e u) - 1 / 2‖ ≤ K / ‖u‖

/-- `G u = conj u + 1/2 + O(1/|u|)`. -/
private lemma norm_G_sub_le {G : ℂ → ℂ} {e : ℂ} {R1 C : ℝ} (h : FatouHyp G e R1 C) {u : ℂ}
    (hu : R1 ≤ ‖u‖) : ‖G u - (conj u + 1 / 2)‖ ≤ (‖e‖ + C) / ‖u‖ := by
  have hu1 : 1 ≤ ‖u‖ := le_trans h.one_le hu
  have hupos : 0 < ‖u‖ := by linarith
  have h1 := h.approx u hu
  have h2 : ‖e / conj u‖ = ‖e‖ / ‖u‖ := by rw [norm_div, Complex.norm_conj]
  have h3 : C / ‖u‖ ^ 2 ≤ C / ‖u‖ := by
    apply div_le_div_of_nonneg_left h.nonneg hupos
    nlinarith
  calc ‖G u - (conj u + 1 / 2)‖ = ‖(G u - (conj u + 1 / 2 + e / conj u)) + e / conj u‖ := by
        congr 1; ring
    _ ≤ ‖G u - (conj u + 1 / 2 + e / conj u)‖ + ‖e / conj u‖ := norm_add_le _ _
    _ ≤ C / ‖u‖ + ‖e‖ / ‖u‖ := by rw [h2]; linarith
    _ = (‖e‖ + C) / ‖u‖ := by ring

/-- `G u = conj u + O(1)`. -/
private lemma norm_G_sub_conj_le {G : ℂ → ℂ} {e : ℂ} {R1 C : ℝ} (h : FatouHyp G e R1 C) {u : ℂ}
    (hu : R1 ≤ ‖u‖) : ‖G u - conj u‖ ≤ 1 / 2 + ‖e‖ + C := by
  have hu1 : 1 ≤ ‖u‖ := le_trans h.one_le hu
  have h1 := norm_G_sub_le h hu
  have h2 : (‖e‖ + C) / ‖u‖ ≤ ‖e‖ + C := div_le_self (by linarith [norm_nonneg e, h.nonneg]) hu1
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  calc ‖G u - conj u‖ = ‖(G u - (conj u + 1 / 2)) + 1 / 2‖ := by congr 1; ring
    _ ≤ ‖G u - (conj u + 1 / 2)‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 / 2 + ‖e‖ + C := by rw [h3]; linarith

/-- Far out, `‖G u‖` is comparable to `‖u‖`. -/
private lemma norm_G_ge {G : ℂ → ℂ} {e : ℂ} {R1 C : ℝ} (h : FatouHyp G e R1 C) {u : ℂ}
    (hu : R1 + 2 * (1 / 2 + ‖e‖ + C) ≤ ‖u‖) :
    R1 < ‖G u‖ ∧ ‖u‖ / 2 ≤ ‖G u‖ ∧ R1 ≤ ‖u‖ := by
  have hC := h.nonneg
  have he := norm_nonneg e
  have hu1 : R1 ≤ ‖u‖ := by linarith
  have h1 := norm_G_sub_conj_le h hu1
  have h2 : ‖u‖ - ‖G u‖ ≤ ‖G u - conj u‖ := by
    have := norm_sub_norm_le (conj u) (G u)
    rw [Complex.norm_conj, norm_sub_rev] at this
    exact this
  refine ⟨by linarith, by linarith [h.one_le], hu1⟩

private lemma F_approx_aux {G : ℂ → ℂ} {e : ℂ} {R1 C : ℝ} (h : FatouHyp G e R1 C) {u : ℂ}
    (hu : R1 + 2 * (1 / 2 + ‖e‖ + C) ≤ ‖u‖) :
    ‖G (G u) - (u + 1 + (bcoef e : ℂ) / u)‖ ≤
      (2 * ‖e‖ * (1 / 2 + ‖e‖ + C) + 5 * C) / ‖u‖ ^ 2 := by
  obtain ⟨hGu, hGu2, hu1⟩ := norm_G_ge h hu
  set K0 := 1 / 2 + ‖e‖ + C with hK0
  have hC := h.nonneg
  have he := norm_nonneg e
  have hupos : 0 < ‖u‖ := by linarith [h.one_le]
  set v := G u with hv
  have hvpos : 0 < ‖v‖ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.mp hupos
  have hv0 : conj v ≠ 0 := by
    rw [map_ne_zero]
    exact norm_pos_iff.mp hvpos
  have hvu : ‖v - conj u‖ ≤ K0 := norm_G_sub_conj_le h hu1
  have hε1 := h.approx u hu1
  have hε2 := h.approx v hGu.le
  have hb : (bcoef e : ℂ) = e + conj e := by
    rw [Complex.add_conj]; simp [bcoef]
  have key : G v - (u + 1 + (bcoef e : ℂ) / u) =
      (G v - (conj v + 1 / 2 + e / conj v)) + conj (v - (conj u + 1 / 2 + e / conj u)) +
        (e / conj v - e / u) := by
    rw [hb]
    simp only [map_sub, map_add, map_div₀, Complex.conj_conj, map_one, map_ofNat]
    ring
  have h3 : ‖e / conj v - e / u‖ ≤ 2 * ‖e‖ * K0 / ‖u‖ ^ 2 := by
    rw [div_sub_div _ _ hv0 hu0]
    have hid : e * u - conj v * e = e * conj (conj u - v) := by
      simp only [map_sub, Complex.conj_conj]; ring
    rw [hid, norm_div, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_sub_rev,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hvu (by positivity : (0 : ℝ) ≤ ‖e‖ * ‖u‖ ^ 2),
      mul_le_mul_of_nonneg_left hGu2 (by positivity : (0 : ℝ) ≤ ‖e‖ * K0 * ‖u‖)]
  have h4 : C / ‖v‖ ^ 2 ≤ 4 * C / ‖u‖ ^ 2 := by
    calc C / ‖v‖ ^ 2 ≤ C / (‖u‖ / 2) ^ 2 := by
          apply div_le_div_of_nonneg_left hC (by positivity)
          have : 0 ≤ ‖u‖ / 2 := by positivity
          nlinarith
      _ = 4 * C / ‖u‖ ^ 2 := by field_simp; ring
  rw [key]
  calc ‖(G v - (conj v + 1 / 2 + e / conj v)) + conj (v - (conj u + 1 / 2 + e / conj u)) +
        (e / conj v - e / u)‖
      ≤ ‖G v - (conj v + 1 / 2 + e / conj v)‖ + ‖conj (v - (conj u + 1 / 2 + e / conj u))‖ +
        ‖e / conj v - e / u‖ := norm_add₃_le
    _ ≤ 4 * C / ‖u‖ ^ 2 + C / ‖u‖ ^ 2 + 2 * ‖e‖ * K0 / ‖u‖ ^ 2 := by
        rw [Complex.norm_conj]; linarith
    _ = (2 * ‖e‖ * K0 + 5 * C) / ‖u‖ ^ 2 := by ring

private lemma F_diff_aux {G : ℂ → ℂ} {e : ℂ} {R1 C : ℝ} (h : FatouHyp G e R1 C) {u : ℂ}
    (hu : R1 + 2 * (1 / 2 + ‖e‖ + C) ≤ ‖u‖) :
    DifferentiableAt ℂ (fun v => G (G v)) u := by
  obtain ⟨hGu, -, hu1⟩ := norm_G_ge h hu
  have hu1' : R1 < ‖u‖ := by linarith [norm_nonneg e, h.nonneg]
  set H : ℂ → ℂ := fun v => conj (G v) with hH
  have hHu : DifferentiableAt ℂ H u := h.diff u hu1'
  have hHGu : DifferentiableAt ℂ H (G u) := h.diff (G u) hGu
  have h1 : DifferentiableAt ℂ (conj ∘ H ∘ conj) (conj (G u)) := hHGu.conj_conj
  have h2 : conj (G u) = H u := rfl
  rw [h2] at h1
  have h3 := h1.comp u hHu
  convert h3 using 1
  ext v
  simp [H, Function.comp]

/-- A holomorphic map within `1/4` of `u ↦ u + 1` far out is injective far out. -/
private lemma injOn_of_near_shift {F : ℂ → ℂ} {S : ℝ} {P : Set ℂ}
    (hd : ∀ u : ℂ, S ≤ ‖u‖ → DifferentiableAt ℂ F u)
    (hb : ∀ u : ℂ, S ≤ ‖u‖ → ‖F u - (u + 1)‖ ≤ 1 / 4)
    (hP : ∀ u ∈ P, S + 2 ≤ ‖u‖) : InjOn F P := by
  intro u1 hu1 u2 hu2 heq
  have hn1 := hP u1 hu1
  have hn2 := hP u2 hu2
  have h12 : ‖u2 - u1‖ ≤ 1 / 2 := by
    have e1 := hb u1 (by linarith)
    have e2 := hb u2 (by linarith)
    calc ‖u2 - u1‖ = ‖(F u1 - (u1 + 1)) - (F u2 - (u2 + 1))‖ := by rw [heq]; congr 1; ring
      _ ≤ ‖F u1 - (u1 + 1)‖ + ‖F u2 - (u2 + 1)‖ := norm_sub_le _ _
      _ ≤ 1 / 2 := by linarith
  have hball : ∀ w ∈ closedBall u1 1, DifferentiableAt ℂ F w ∧ ‖deriv F w - 1‖ ≤ 1 / 2 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hw' : S + 1 ≤ ‖w‖ := by
      have := norm_sub_norm_le u1 w
      rw [norm_sub_rev] at this
      linarith
    have hD : ∀ z ∈ closedBall w 1,
        DifferentiableAt ℂ (fun z => F z - (z + 1)) z ∧ ‖F z - (z + 1)‖ ≤ 1 / 4 := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have hz' : S ≤ ‖z‖ := by
        have := norm_sub_norm_le w z
        rw [norm_sub_rev] at this
        linarith
      exact ⟨(hd z hz').sub (differentiableAt_id.add_const 1), hb z hz'⟩
    have hc := norm_deriv_le_of_closedBall (f := fun z => F z - (z + 1)) one_pos
      (fun z hz => (hD z hz).1) (fun z hz => (hD z hz).2)
    have hFw := hd w (by linarith)
    have hderiv : deriv (fun z => F z - (z + 1)) w = deriv F w - 1 :=
      (hFw.hasDerivAt.sub ((hasDerivAt_id w).add_const 1)).deriv
    rw [hderiv] at hc
    exact ⟨hFw, by linarith⟩
  have hu2mem : u2 ∈ closedBall u1 1 := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have := norm_sub_le_two_mul_of_deriv (convex_closedBall u1 1) hball
    (mem_closedBall_self zero_le_one) hu2mem
  rw [heq, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

private lemma norm_sub_sub_sub_le (a x y z : ℂ) : ‖a - x - y - z‖ ≤ ‖a‖ + ‖x‖ + ‖y‖ + ‖z‖ := by
  have h1 := norm_sub_le (a - x - y) z
  have h2 := norm_sub_le (a - x) y
  have h3 := norm_sub_le a x
  linarith

/-- The step of `psi` along a map close to `u ↦ u + 1 + b / u`. -/
private lemma psi_step {e u v : ℂ} {C2 : ℝ} (hu : u ∈ petal 4) (hu3 : 3 ≤ ‖u‖)
    (hv1 : ‖v - (u + 1)‖ ≤ 1 / 4) (hv2 : ‖v - (u + 1 + (bcoef e : ℂ) / u)‖ ≤ C2 / ‖u‖ ^ 2) :
    ‖psi e v - psi e u - 1‖ ≤
      (C2 + bcoef e ^ 2 + |bcoef e| * C2 + 4 * |bcoef e|) / ‖u‖ ^ 2 := by
  have hupos : 0 < ‖u‖ := by linarith
  have hu1 : (1 : ℝ) ≤ ‖u‖ := by linarith
  have hvu : ‖v - u‖ ≤ 5 / 4 := by
    calc ‖v - u‖ = ‖(v - (u + 1)) + 1‖ := by congr 1; ring
      _ ≤ ‖v - (u + 1)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 5 / 4 := by rw [norm_one]; linarith
  have hball : ∀ w : ℂ, ‖w - u‖ ≤ ‖v - u‖ → w ∈ slitPlane := by
    intro w hw
    exact mem_slitPlane_of_mem_petal (r := 2) (by norm_num)
      (by norm_num; exact hu) (by linarith)
  have hL := norm_log_sub_log_sub_le hball (by linarith)
  have hL' : ‖log v - log u - (v - u) / u‖ ≤ 4 / ‖u‖ ^ 2 := by
    calc ‖log v - log u - (v - u) / u‖ ≤ 2 * ‖v - u‖ ^ 2 / ‖u‖ ^ 2 := hL
      _ ≤ 4 / ‖u‖ ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [norm_nonneg (v - u)]
  have hid : psi e v - psi e u - 1 =
      (v - (u + 1 + (bcoef e : ℂ) / u)) - (bcoef e : ℂ) ^ 2 / u ^ 2 -
        (bcoef e : ℂ) * (v - (u + 1 + (bcoef e : ℂ) / u)) / u -
          (bcoef e : ℂ) * (log v - log u - (v - u) / u) := by
    unfold psi
    ring
  have e2 : ‖(bcoef e : ℂ) ^ 2 / u ^ 2‖ = bcoef e ^ 2 / ‖u‖ ^ 2 := by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e3 : ‖(bcoef e : ℂ) * (v - (u + 1 + (bcoef e : ℂ) / u)) / u‖ ≤
      |bcoef e| * C2 / ‖u‖ ^ 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |bcoef e| * ‖v - (u + 1 + (bcoef e : ℂ) / u)‖ / ‖u‖
        ≤ |bcoef e| * ‖v - (u + 1 + (bcoef e : ℂ) / u)‖ := div_le_self (by positivity) hu1
      _ ≤ |bcoef e| * (C2 / ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hv2 (abs_nonneg _)
      _ = |bcoef e| * C2 / ‖u‖ ^ 2 := by ring
  have e4 : ‖(bcoef e : ℂ) * (log v - log u - (v - u) / u)‖ ≤ |bcoef e| * 4 / ‖u‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hL' (abs_nonneg _)
  rw [hid]
  refine (norm_sub_sub_sub_le _ _ _ _).trans ?_
  rw [e2]
  have : (C2 + bcoef e ^ 2 + |bcoef e| * C2 + 4 * |bcoef e|) / ‖u‖ ^ 2 =
      C2 / ‖u‖ ^ 2 + bcoef e ^ 2 / ‖u‖ ^ 2 + |bcoef e| * C2 / ‖u‖ ^ 2 +
        |bcoef e| * 4 / ‖u‖ ^ 2 := by ring
  rw [this]
  linarith

/-- The step of `psi` along a map close to `u ↦ conj u + 1/2`. -/
private lemma psi_conj_step {e u w : ℂ} {A : ℝ} (hu : u ∈ petal 4) (hu3 : 3 ≤ ‖u‖)
    (hw1 : ‖w - (conj u + 1 / 2)‖ ≤ 1 / 4) (hw2 : ‖w - (conj u + 1 / 2)‖ ≤ A / ‖u‖) :
    ‖psi e w - conj (psi e u) - 1 / 2‖ ≤ (A + 2 * |bcoef e|) / ‖u‖ := by
  have hupos : 0 < ‖u‖ := by linarith
  have hu_slit : u ∈ slitPlane :=
    mem_slitPlane_of_mem_petal (r := 0) le_rfl
      (petal_anti (by norm_num) hu) (by simp)
  have hcu : conj u ∈ petal 4 := conj_mem_petal hu
  have hcn : ‖conj u‖ = ‖u‖ := Complex.norm_conj u
  have hwu : ‖w - conj u‖ ≤ 3 / 4 := by
    calc ‖w - conj u‖ = ‖(w - (conj u + 1 / 2)) + 1 / 2‖ := by congr 1; ring
      _ ≤ ‖w - (conj u + 1 / 2)‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 4 := by norm_num; linarith
  have hball : ∀ z : ℂ, ‖z - conj u‖ ≤ ‖w - conj u‖ → z ∈ slitPlane := fun z hz =>
    mem_slitPlane_of_mem_petal (r := 2) (by norm_num) (by norm_num; exact hcu) (by linarith)
  have hL := norm_log_sub_log_sub_le hball (by rw [hcn]; linarith)
  have hconj : conj (psi e u) = conj u - (bcoef e : ℂ) * log (conj u) := by
    simp only [psi, map_sub, map_mul, Complex.conj_ofReal, conj_log hu_slit]
  have hid : psi e w - conj (psi e u) - 1 / 2 =
      (w - (conj u + 1 / 2)) - (bcoef e : ℂ) * (log w - log (conj u)) := by
    rw [hconj]; unfold psi; ring
  have hlog : ‖log w - log (conj u)‖ ≤ 2 / ‖u‖ := by
    have h1 : ‖(w - conj u) / conj u‖ ≤ (3 / 4) / ‖u‖ := by
      rw [norm_div, hcn]
      exact div_le_div_of_nonneg_right hwu hupos.le
    have h2 : 2 * ‖w - conj u‖ ^ 2 / ‖conj u‖ ^ 2 ≤ (9 / 8) / ‖u‖ := by
      rw [hcn, div_le_div_iff₀ (by positivity) hupos]
      have hx2 : ‖w - conj u‖ ^ 2 ≤ 9 / 16 := by nlinarith [norm_nonneg (w - conj u)]
      nlinarith [mul_le_mul_of_nonneg_right hx2 hupos.le]
    calc ‖log w - log (conj u)‖ =
          ‖(log w - log (conj u) - (w - conj u) / conj u) + (w - conj u) / conj u‖ := by
          congr 1; ring
      _ ≤ ‖log w - log (conj u) - (w - conj u) / conj u‖ + ‖(w - conj u) / conj u‖ :=
          norm_add_le _ _
      _ ≤ (9 / 8) / ‖u‖ + (3 / 4) / ‖u‖ := by linarith
      _ ≤ 2 / ‖u‖ := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by norm_num) hupos.le
  rw [hid]
  calc ‖(w - (conj u + 1 / 2)) - (bcoef e : ℂ) * (log w - log (conj u))‖
      ≤ ‖w - (conj u + 1 / 2)‖ + ‖(bcoef e : ℂ) * (log w - log (conj u))‖ := norm_sub_le _ _
    _ ≤ A / ‖u‖ + |bcoef e| * (2 / ‖u‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := mul_le_mul_of_nonneg_left hlog (abs_nonneg (bcoef e))
        linarith
    _ = (A + 2 * |bcoef e|) / ‖u‖ := by ring

private lemma rho_conj_add_half (u : ℂ) : rho (conj u + 1 / 2) = rho u + 1 / 2 := by
  simp [rho]
  ring

private lemma rho_add_one (u : ℂ) : rho (u + 1) = rho u + 1 := by
  simp [rho]
  ring

/-- The expansion of `F = G ∘ G`. -/
theorem FatouHyp.F_approx {G : ℂ → ℂ} {e : ℂ} {R1 C : ℝ} (h : FatouHyp G e R1 C) :
    ∃ R2 C2 : ℝ, R1 ≤ R2 ∧ 0 ≤ C2 ∧ ∀ u : ℂ, R2 ≤ ‖u‖ →
      ‖G (G u) - (u + 1 + (bcoef e : ℂ) / u)‖ ≤ C2 / ‖u‖ ^ 2 := by
  have hC := h.nonneg
  have he := norm_nonneg e
  refine ⟨R1 + 2 * (1 / 2 + ‖e‖ + C), 2 * ‖e‖ * (1 / 2 + ‖e‖ + C) + 5 * C, by linarith,
    by positivity, fun u hu => F_approx_aux h hu⟩

/-- `F = G ∘ G` is holomorphic near `∞`. -/
theorem FatouHyp.F_diff {G : ℂ → ℂ} {e : ℂ} {R1 C : ℝ} (h : FatouHyp G e R1 C) :
    ∃ R2 : ℝ, R1 ≤ R2 ∧ ∀ u : ℂ, R2 < ‖u‖ → DifferentiableAt ℂ (fun v => G (G v)) u := by
  have hC := h.nonneg
  have he := norm_nonneg e
  exact ⟨R1 + 2 * (1 / 2 + ‖e‖ + C), by linarith, fun u hu => F_diff_aux h hu.le⟩

/-- All the estimates hold on every petal far enough out, with one constant `K`. -/
theorem FatouHyp.exists_good {G : ℂ → ℂ} {e : ℂ} {R1 C : ℝ} (h : FatouHyp G e R1 C) :
    ∃ K R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → Good G e R1 R K := by
  have hR1 := h.one_le
  have hC := h.nonneg
  have he := norm_nonneg e
  have hb := abs_nonneg (bcoef e)
  obtain ⟨R2, C2, hR2, hC2, hFa⟩ := h.F_approx
  obtain ⟨R2', hR2', hFd⟩ := h.F_diff
  obtain ⟨R3, hR3⟩ : ∃ R3 : ℝ, R3 = R2 + R2' + 4 * (‖e‖ + C + |bcoef e| + C2) + 1 :=
    ⟨_, rfl⟩
  -- the basic estimates for `‖u‖ ≥ R3`
  have hG : ∀ u : ℂ, R3 ≤ ‖u‖ → ‖G u - (conj u + 1 / 2)‖ ≤ 1 / 4 := by
    intro u hu
    have hu1 : R1 ≤ ‖u‖ := by linarith
    have hupos : 0 < ‖u‖ := by linarith
    calc ‖G u - (conj u + 1 / 2)‖ ≤ (‖e‖ + C) / ‖u‖ := norm_G_sub_le h hu1
      _ ≤ 1 / 4 := by rw [div_le_iff₀ hupos]; linarith
  have hF : ∀ u : ℂ, R3 ≤ ‖u‖ → ‖G (G u) - (u + 1)‖ ≤ 1 / 4 := by
    intro u hu
    have hupos : 0 < ‖u‖ := by linarith
    have hu1 : (1 : ℝ) ≤ ‖u‖ := by linarith
    have h1 := hFa u (by linarith)
    have h2 : ‖(bcoef e : ℂ) / u‖ = |bcoef e| / ‖u‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    have h3 : C2 / ‖u‖ ^ 2 ≤ C2 / ‖u‖ := div_le_div_of_nonneg_left hC2 hupos (by nlinarith)
    calc ‖G (G u) - (u + 1)‖ =
          ‖(G (G u) - (u + 1 + (bcoef e : ℂ) / u)) + (bcoef e : ℂ) / u‖ := by congr 1; ring
      _ ≤ ‖G (G u) - (u + 1 + (bcoef e : ℂ) / u)‖ + ‖(bcoef e : ℂ) / u‖ := norm_add_le _ _
      _ ≤ C2 / ‖u‖ + |bcoef e| / ‖u‖ := by rw [h2]; linarith
      _ = (C2 + |bcoef e|) / ‖u‖ := by ring
      _ ≤ 1 / 4 := by rw [div_le_iff₀ hupos]; linarith
  have hFd' : ∀ u : ℂ, R3 ≤ ‖u‖ → DifferentiableAt ℂ (fun v => G (G v)) u := fun u hu =>
    hFd u (by linarith)
  refine ⟨(C2 + bcoef e ^ 2 + |bcoef e| * C2 + 4 * |bcoef e|) + (‖e‖ + C + 2 * |bcoef e|),
    2 * R3 + 16, ?_⟩
  intro R hR
  have hnorm : ∀ u ∈ petal R, R3 + 8 < ‖u‖ := fun u hu => by
    have := half_lt_norm_of_mem_petal hu
    linarith
  have hpetal4 : ∀ u ∈ petal R, u ∈ petal 4 := fun u hu => petal_anti (by linarith) hu
  have hK1 : 0 ≤ C2 + bcoef e ^ 2 + |bcoef e| * C2 + 4 * |bcoef e| := by
    have := sq_nonneg (bcoef e)
    have := mul_nonneg hb hC2
    linarith
  exact
    { eight_le := by linarith
      K_nonneg := by linarith
      norm_gt := fun u hu => by linarith [hnorm u hu]
      diffG := fun u hu => h.diff u (by linarith [hnorm u hu])
      diffF := fun u hu => hFd' u (by linarith [hnorm u hu])
      mapsG := by
        intro u hu
        have hu' : R < rho u := hu
        have h1 := abs_rho_sub_le (G u) (conj u + 1 / 2)
        rw [rho_conj_add_half] at h1
        have h2 := hG u (by linarith [hnorm u hu])
        have h3 := (abs_le.mp h1).1
        show R < rho (G u)
        linarith
      stepF := by
        intro u hu
        have h1 := abs_rho_sub_le (G (G u)) (u + 1)
        rw [rho_add_one] at h1
        have h2 := hF u (by linarith [hnorm u hu])
        have h3 := (abs_le.mp h1).1
        linarith
      stepF_re := by
        intro u hu
        have h2 := hF u (by linarith)
        have h3 := Complex.abs_re_le_norm (G (G u) - (u + 1))
        rw [Complex.sub_re, Complex.add_re, Complex.one_re] at h3
        have h4 := (abs_le.mp h3).1
        linarith
      injF := injOn_of_near_shift hFd' hF (fun u hu => by linarith [hnorm u hu])
      delta := by
        intro u hu
        have hun := hnorm u hu
        have hupos : 0 < ‖u‖ := by linarith
        refine (psi_step (hpetal4 u hu) (by linarith) (hF u (by linarith))
          (hFa u (by linarith))).trans ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      eta := by
        intro u hu
        have hun := hnorm u hu
        have hupos : 0 < ‖u‖ := by linarith
        refine (psi_conj_step (hpetal4 u hu) (by linarith) (hG u (by linarith))
          (norm_G_sub_le h (by linarith))).trans ?_
        apply div_le_div_of_nonneg_right _ hupos.le
        linarith }

end Submission.Obl.normalized_fatou_coordinates_five
