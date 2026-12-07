import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1Gen

/-!
# Pointwise tame estimates (worker CoreB1)

Leibniz bounds on open sets, the tame bound for `exp (-2 u)`, and the bounds for the nonlinearity
`k + exp (-2 u) (a ∂∂u + b ∂u - K)` and for its remainder after extraction of the top-order term.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time
namespace B1

/-- The norm of the `j`-th derivative at a point. -/
noncomputable def nD (j : ℕ) (g : R2 → ℝ) (z : R2) : ℝ := ‖iteratedFDeriv ℝ j g z‖

/-- The sum of the norms of the derivatives of order `≤ N`. -/
noncomputable def Sd (N : ℕ) (g : R2 → ℝ) (z : R2) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), nD j g z

theorem nD_nonneg (j : ℕ) (g : R2 → ℝ) (z : R2) : 0 ≤ nD j g z := norm_nonneg _

theorem Sd_nonneg (N : ℕ) (g : R2 → ℝ) (z : R2) : 0 ≤ Sd N g z :=
  Finset.sum_nonneg fun _ _ => nD_nonneg _ _ _

theorem nD_le_Sd {j N : ℕ} (h : j ≤ N) (g : R2 → ℝ) (z : R2) : nD j g z ≤ Sd N g z :=
  Finset.single_le_sum (f := fun j => nD j g z) (fun _ _ => nD_nonneg _ _ _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le h))

theorem Sd_mono {N N' : ℕ} (h : N ≤ N') (g : R2 → ℝ) (z : R2) : Sd N g z ≤ Sd N' g z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => nD_nonneg _ _ _

theorem Sd_le_of_low {s N : ℕ} (hN : N ≤ s) {L : ℝ} (g : R2 → ℝ) (z : R2)
    (hlow : ∀ j ≤ s, nD j g z ≤ L) : Sd N g z ≤ (s + 1) * L := by
  have hL : 0 ≤ L := (nD_nonneg 0 g z).trans (hlow 0 (Nat.zero_le _))
  calc Sd N g z ≤ ∑ _j ∈ Finset.range (N + 1), L :=
        Finset.sum_le_sum fun j hj => hlow j (by simp at hj; omega)
    _ = (N + 1) * L := by simp
    _ ≤ (s + 1) * L := by gcongr

theorem nD_zero (g : R2 → ℝ) (z : R2) : nD 0 g z = |g z| := by
  simp [nD, norm_iteratedFDeriv_zero]

theorem abs_dw_le_nD {j : ℕ} (wd : Fin j → Fin 2) (g : R2 → ℝ) (z : R2) :
    |dw wd g z| ≤ nD j g z := abs_dw_le wd g z

/-! ### Linearity of word derivatives -/

theorem dw_add {f g : R2 → ℝ} {z : R2} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    {j : ℕ} (wd : Fin j → Fin 2) :
    dw wd (fun y => f y + g y) z = dw wd f z + dw wd g z := by
  have := iteratedFDeriv_add_apply (i := j) (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top))
  simp only [dw]
  rw [show (fun y => f y + g y) = f + g from rfl, this]
  rfl

theorem dw_sub {f g : R2 → ℝ} {z : R2} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    {j : ℕ} (wd : Fin j → Fin 2) :
    dw wd (fun y => f y - g y) z = dw wd f z - dw wd g z := by
  have := iteratedFDeriv_sub_apply (i := j) (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top))
  simp only [dw]
  rw [show (fun y => f y - g y) = f - g from rfl, this]
  rfl

theorem dw_const_mul {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ ∞ g z) (c : ℝ)
    {j : ℕ} (wd : Fin j → Fin 2) :
    dw wd (fun y => c * g y) z = c * dw wd g z := by
  have := iteratedFDeriv_const_smul_apply' (i := j) (a := c) (hg.of_le (by exact_mod_cast le_top))
  simp only [dw]
  rw [show (fun y => c * g y) = fun y => c • g y from rfl, this]
  rfl

theorem dw_sum {ι : Type*} (s : Finset ι) {f : ι → R2 → ℝ} {z : R2}
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) z) {j : ℕ} (wd : Fin j → Fin 2) :
    dw wd (fun y => ∑ i ∈ s, f i y) z = ∑ i ∈ s, dw wd (f i) z := by
  have := iteratedFDeriv_fun_sum_apply (n := j) (u := s) (x := z) (f := f)
    (fun i hi => (hf i hi).of_le (by exact_mod_cast le_top))
  simp only [dw]
  rw [this]
  simp

theorem dw_const {j : ℕ} (wd : Fin j → Fin 2) (c : ℝ) (z : R2) :
    |dw wd (fun _ => c) z| ≤ |c| := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [dw]
  · simp [dw, iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.1 hj)]

/-! ### Norm bounds -/

theorem nD_add_le {f g : R2 → ℝ} {z : R2} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (j : ℕ) : nD j (fun y => f y + g y) z ≤ nD j f z + nD j g z := by
  have := iteratedFDeriv_add_apply (i := j) (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top))
  simp only [nD]
  rw [show (fun y => f y + g y) = f + g from rfl, this]
  exact norm_add_le _ _

theorem nD_sub_le {f g : R2 → ℝ} {z : R2} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (j : ℕ) : nD j (fun y => f y - g y) z ≤ nD j f z + nD j g z := by
  have := iteratedFDeriv_sub_apply (i := j) (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top))
  simp only [nD]
  rw [show (fun y => f y - g y) = f - g from rfl, this]
  exact norm_sub_le _ _

theorem nD_sum_le {ι : Type*} (s : Finset ι) {f : ι → R2 → ℝ} {z : R2}
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) z) (j : ℕ) :
    nD j (fun y => ∑ i ∈ s, f i y) z ≤ ∑ i ∈ s, nD j (f i) z := by
  have := iteratedFDeriv_fun_sum_apply (n := j) (u := s) (x := z) (f := f)
    (fun i hi => (hf i hi).of_le (by exact_mod_cast le_top))
  simp only [nD]
  rw [this]
  exact norm_sum_le _ _

theorem nD_const_le (j : ℕ) (c : ℝ) (z : R2) : nD j (fun _ => c) z ≤ |c| := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [nD_zero]
  · simp [nD, iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.1 hj)]

theorem nD_const_mul {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ ∞ g z) (c : ℝ) (j : ℕ) :
    nD j (fun y => c * g y) z = |c| * nD j g z := by
  have := iteratedFDeriv_const_smul_apply' (i := j) (a := c) (hg.of_le (by exact_mod_cast le_top))
  simp only [nD]
  rw [show (fun y => c * g y) = fun y => c • g y from rfl, this, norm_smul, Real.norm_eq_abs]

theorem nD_pd_le {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ ∞ g z) (v : R2) (j : ℕ) :
    nD j (pd v g) z ≤ ‖v‖ * nD (j + 1) g z := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) z := hg.fderiv_right (by simp)
  have := norm_iteratedFDeriv_clm_apply_const (c := v) (n := j) h1 (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at this
  exact this

theorem nD_pd_eb_le {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ ∞ g z) (a : Fin 2) (j : ℕ) :
    nD j (pd (eb a) g) z ≤ nD (j + 1) g z := by
  have := nD_pd_le hg (eb a) j
  rwa [norm_eb, one_mul] at this

/-- Leibniz bound at a point of an open set. -/
theorem nD_mul_le {T : Set R2} (hT : IsOpen T) {f g : R2 → ℝ} (hf : ContDiffOn ℝ ∞ f T)
    (hg : ContDiffOn ℝ ∞ g T) {z : R2} (hz : z ∈ T) (n : ℕ) :
    nD n (fun y => f y * g y) z ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * nD i f z * nD (n - i) g z := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hT.uniqueDiffOn hz (n := n)
    (by exact_mod_cast le_top)
  have e : ∀ (m : ℕ) (F : R2 → ℝ), iteratedFDerivWithin ℝ m F T z = iteratedFDeriv ℝ m F z :=
    fun m F => iteratedFDerivWithin_of_isOpen m hT hz
  simp only [e] at h
  exact h

theorem nD_smul_le {T : Set R2} (hT : IsOpen T) {f : R2 → ℝ} {g : R2 → (R2 →L[ℝ] ℝ)}
    (hf : ContDiffOn ℝ ∞ f T) (hg : ContDiffOn ℝ ∞ g T) {z : R2} (hz : z ∈ T) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y • g y) z‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * nD i f z *
        ‖iteratedFDeriv ℝ (n - i) g z‖ := by
  have h := norm_iteratedFDerivWithin_smul_le hf hg hT.uniqueDiffOn hz (n := n)
    (by exact_mod_cast le_top)
  have e : ∀ (m : ℕ) (F : R2 → ℝ), iteratedFDerivWithin ℝ m F T z = iteratedFDeriv ℝ m F z :=
    fun m F => iteratedFDerivWithin_of_isOpen m hT hz
  have e' : ∀ (m : ℕ) (F : R2 → (R2 →L[ℝ] ℝ)),
      iteratedFDerivWithin ℝ m F T z = iteratedFDeriv ℝ m F z :=
    fun m F => iteratedFDerivWithin_of_isOpen m hT hz
  simp only [e, e'] at h
  exact h

/-- A product with a coefficient whose derivatives are bounded by `B`. -/
theorem nD_coef_mul_le {T : Set R2} (hT : IsOpen T) {c g : R2 → ℝ} (hc : ContDiffOn ℝ ∞ c T)
    (hg : ContDiffOn ℝ ∞ g T) {z : R2} (hz : z ∈ T) (n : ℕ) {B : ℝ}
    (hB : ∀ i ≤ n, nD i c z ≤ B) :
    nD n (fun y => c y * g y) z ≤ 2 ^ n * B * Sd n g z := by
  have hB0 : 0 ≤ B := (nD_nonneg 0 c z).trans (hB 0 (Nat.zero_le _))
  refine (nD_mul_le hT hc hg hz n).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * nD i c z * nD (n - i) g z
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (B * Sd n g z) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := by simp at hi; omega
        have h2 := hB i hi'
        have h3 : nD (n - i) g z ≤ Sd n g z := nD_le_Sd (by omega) g z
        have := nD_nonneg i c z
        have := nD_nonneg (n - i) g z
        rw [mul_assoc]
        gcongr
    _ = 2 ^ n * B * Sd n g z := by
        rw [← Finset.sum_mul]
        have : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [this]; ring

/-- Leibniz with the zeroth-order term of the coefficient removed. -/
theorem dw_mul_sub_le {T : Set R2} (hT : IsOpen T) {c g : R2 → ℝ} (hc : ContDiffOn ℝ ∞ c T)
    (hg : ContDiffOn ℝ ∞ g T) {z : R2} (hz : z ∈ T) {N : ℕ} (wd : Fin N → Fin 2) :
    |dw wd (fun y => c y * g y) z - c z * dw wd g z| ≤
      ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (if i = 0 then 0 else nD i c z) *
        nD (N - i) g z := by
  have hcz : ContDiffAt ℝ ∞ c z := hc.contDiffAt (hT.mem_nhds hz)
  have hgz : ContDiffAt ℝ ∞ g z := hg.contDiffAt (hT.mem_nhds hz)
  have e : dw wd (fun y => c y * g y) z - c z * dw wd g z =
      dw wd (fun y => (c y - c z) * g y) z := by
    have : (fun y => (c y - c z) * g y) = fun y => c y * g y - c z * g y := by
      funext y; ring
    rw [this, dw_sub (hcz.mul hgz) (contDiffAt_const.mul hgz), dw_const_mul hgz]
  rw [e]
  refine (abs_dw_le_nD wd _ z).trans ?_
  have hc' : ContDiffOn ℝ ∞ (fun y => c y - c z) T := hc.sub contDiffOn_const
  refine (nD_mul_le hT hc' hg hz N).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  split_ifs with hi
  · subst hi; simp [nD_zero]
  · have := iteratedFDeriv_sub_apply (i := i) (x := z) (hcz.of_le (by exact_mod_cast le_top))
      (contDiffAt_const (c := c z))
    simp only [nD]
    rw [show (fun y => c y - c z) = c - fun _ => c z from rfl, this,
      iteratedFDeriv_const_of_ne hi, Pi.zero_apply, sub_zero]

theorem dw_coef_mul_sub_le {T : Set R2} (hT : IsOpen T) {c g : R2 → ℝ}
    (hc : ContDiffOn ℝ ∞ c T) (hg : ContDiffOn ℝ ∞ g T) {z : R2} (hz : z ∈ T) {N : ℕ}
    (wd : Fin N → Fin 2) {B : ℝ} (hB : ∀ i ≤ N, nD i c z ≤ B) :
    |dw wd (fun y => c y * g y) z - c z * dw wd g z| ≤ 2 ^ N * B * Sd (N - 1) g z := by
  have hB0 : 0 ≤ B := (nD_nonneg 0 c z).trans (hB 0 (Nat.zero_le _))
  refine (dw_mul_sub_le hT hc hg hz wd).trans ?_
  calc ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (if i = 0 then 0 else nD i c z) *
        nD (N - i) g z
      ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (B * Sd (N - 1) g z) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ N := by simp at hi; omega
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        split_ifs with h0
        · rw [zero_mul]; exact mul_nonneg hB0 (Sd_nonneg _ _ _)
        · exact mul_le_mul (hB i hi') (nD_le_Sd (by omega) g z) (nD_nonneg _ _ _) hB0
    _ = 2 ^ N * B * Sd (N - 1) g z := by
        rw [← Finset.sum_mul]
        have : (∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ)) = 2 ^ N := by
          exact_mod_cast Nat.sum_range_choose N
        rw [this]; ring

theorem Sd_pd_le {g : R2 → ℝ} {z : R2} (hg : ContDiffAt ℝ ∞ g z) (a : Fin 2) (m : ℕ) :
    Sd m (pd (eb a) g) z ≤ Sd (m + 1) g z := by
  unfold Sd
  rw [Finset.sum_range_succ' (fun j => nD j g z) (m + 1)]
  have h1 : ∑ j ∈ Finset.range (m + 1), nD j (pd (eb a) g) z ≤
      ∑ j ∈ Finset.range (m + 1), nD (j + 1) g z :=
    Finset.sum_le_sum fun j _ => nD_pd_eb_le hg a j
  have h2 := nD_nonneg 0 g z
  linarith

/-! ### The exponential -/

theorem fderiv_exp_neg2 {u : R2 → ℝ} {y : R2} (hu : DifferentiableAt ℝ u y) :
    fderiv ℝ (fun y => Real.exp (-2 * u y)) y = (-2 * Real.exp (-2 * u y)) • fderiv ℝ u y := by
  have h1 : HasFDerivAt (fun y => -2 * u y) ((-2 : ℝ) • fderiv ℝ u y) y :=
    hu.hasFDerivAt.const_mul (-2)
  have h2 := (Real.hasDerivAt_exp (-2 * u y)).comp_hasFDerivAt y h1
  rw [show (fun y => Real.exp (-2 * u y)) = Real.exp ∘ (fun y => -2 * u y) from rfl, h2.fderiv,
    smul_smul, mul_comm]

theorem exp_contDiffOn {T : Set R2} {u : R2 → ℝ} (hu : ContDiffOn ℝ ∞ u T) :
    ContDiffOn ℝ ∞ (fun y => Real.exp (-2 * u y)) T :=
  Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hu)

theorem exp_rec {T : Set R2} (hT : IsOpen T) {u : R2 → ℝ} (hu : ContDiffOn ℝ ∞ u T) {z : R2}
    (hz : z ∈ T) (N : ℕ) :
    nD (N + 1) (fun y => Real.exp (-2 * u y)) z ≤
      ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
        (2 * nD i (fun y => Real.exp (-2 * u y)) z) * nD (N - i + 1) u z := by
  set G := fun y => Real.exp (-2 * u y) with hG
  have hGs : ContDiffOn ℝ ∞ G T := exp_contDiffOn hu
  have e1 : nD (N + 1) G z = ‖iteratedFDeriv ℝ N (fderiv ℝ G) z‖ := by
    rw [nD, norm_iteratedFDeriv_fderiv]
  have e2 : fderiv ℝ G =ᶠ[𝓝 z] fun y => (-2 * G y) • fderiv ℝ u y := by
    filter_upwards [hT.mem_nhds hz] with y hy
    exact fderiv_exp_neg2 ((hu.contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp))
  rw [e1, (e2.iteratedFDeriv ℝ N).eq_of_nhds]
  have hf : ContDiffOn ℝ ∞ (fun y => -2 * G y) T := contDiffOn_const.mul hGs
  have hg : ContDiffOn ℝ ∞ (fderiv ℝ u) T := hu.fderiv_of_isOpen hT (by simp)
  refine (nD_smul_le hT hf hg hz N).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := by simp at hi; omega
  rw [nD_const_mul (hGs.contDiffAt (hT.mem_nhds hz)), norm_iteratedFDeriv_fderiv]
  have : N - i + 1 = N + 1 - i := by omega
  rw [this]
  simp only [nD]
  ring

theorem exp_tame (s : ℕ) {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (hN : N ≤ 2 * s + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Set R2), IsOpen T → ∀ (u : R2 → ℝ), ContDiffOn ℝ ∞ u T →
      ∀ z ∈ T, (∀ j ≤ s, nD j u z ≤ L) →
      ∀ i ≤ N, nD i (fun y => Real.exp (-2 * u y)) z ≤ C * (1 + Sd i u z) := by
  induction N with
  | zero =>
    refine ⟨Real.exp (2 * L), (Real.exp_pos _).le, ?_⟩
    intro T hT u hu z hz hlow i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [nD_zero]
    have h0 := hlow 0 (Nat.zero_le _)
    rw [nD_zero] at h0
    have h1 : Real.exp (-2 * u z) ≤ Real.exp (2 * L) := by
      apply Real.exp_le_exp.2
      have := neg_abs_le (u z)
      linarith
    rw [abs_of_pos (Real.exp_pos _)]
    have h2 := Sd_nonneg 0 u z
    have h3 := Real.exp_pos (2 * L)
    nlinarith
  | succ N ih =>
    obtain ⟨C₀, hC₀, hC⟩ := ih (by omega)
    set A := C₀ * (1 + (s + 1) * L) + C₀ * L with hA
    have hA0 : 0 ≤ A := by positivity
    refine ⟨max C₀ (2 ^ (N + 1) * A), le_max_of_le_left hC₀, ?_⟩
    intro T hT u hu z hz hlow i hi
    rcases Nat.lt_or_ge i (N + 1) with hi' | hi'
    · refine (hC T hT u hu z hz hlow i (by omega)).trans ?_
      have := Sd_nonneg i u z
      gcongr
      exact le_max_left _ _
    · have hiN : i = N + 1 := by omega
      subst hiN
      refine (exp_rec hT hu hz N).trans ?_
      set S := Sd (N + 1) u z with hS
      have hS0 : 0 ≤ S := Sd_nonneg _ _ _
      have hterm : ∀ i ∈ Finset.range (N + 1),
          (N.choose i : ℝ) * (2 * nD i (fun y => Real.exp (-2 * u y)) z) * nD (N - i + 1) u z ≤
            (N.choose i : ℝ) * (2 * (A * (1 + S))) := by
        intro i hi
        have hi' : i ≤ N := by simp at hi; omega
        have hg := hC T hT u hu z hz hlow i hi'
        have hg0 := nD_nonneg i (fun y => Real.exp (-2 * u y)) z
        have hv0 := nD_nonneg (N - i + 1) u z
        have key : nD i (fun y => Real.exp (-2 * u y)) z * nD (N - i + 1) u z ≤ A * (1 + S) := by
          rcases Nat.lt_or_ge s i with hsi | hsi
          · have hv : nD (N - i + 1) u z ≤ L := hlow _ (by omega)
            have hSi : Sd i u z ≤ S := Sd_mono (by omega) u z
            calc nD i (fun y => Real.exp (-2 * u y)) z * nD (N - i + 1) u z
                ≤ (C₀ * (1 + S)) * L := by
                  apply mul_le_mul _ hv hv0 (by positivity)
                  exact hg.trans (by gcongr)
              _ ≤ A * (1 + S) := by
                  rw [hA]
                  have : 0 ≤ C₀ * (1 + (s + 1) * L) * (1 + S) := by positivity
                  nlinarith
          · have hSi : Sd i u z ≤ (s + 1) * L := Sd_le_of_low hsi u z hlow
            have hv : nD (N - i + 1) u z ≤ S := nD_le_Sd (by omega) u z
            calc nD i (fun y => Real.exp (-2 * u y)) z * nD (N - i + 1) u z
                ≤ (C₀ * (1 + (s + 1) * L)) * S := by
                  apply mul_le_mul _ hv hv0 (by positivity)
                  exact hg.trans (by gcongr)
              _ ≤ A * (1 + S) := by
                  rw [hA]
                  have : 0 ≤ C₀ * L * (1 + S) := by positivity
                  have : 0 ≤ C₀ * (1 + (s + 1) * L) := by positivity
                  nlinarith
        have hc0 : (0 : ℝ) ≤ N.choose i := by positivity
        calc (N.choose i : ℝ) * (2 * nD i (fun y => Real.exp (-2 * u y)) z) * nD (N - i + 1) u z
            = (N.choose i : ℝ) * (2 * (nD i (fun y => Real.exp (-2 * u y)) z *
                nD (N - i + 1) u z)) := by ring
          _ ≤ (N.choose i : ℝ) * (2 * (A * (1 + S))) := by gcongr
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have : (∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ)) = 2 ^ N := by
        exact_mod_cast Nat.sum_range_choose N
      rw [this]
      calc (2 : ℝ) ^ N * (2 * (A * (1 + S))) = 2 ^ (N + 1) * A * (1 + S) := by ring
        _ ≤ max C₀ (2 ^ (N + 1) * A) * (1 + S) := by gcongr; exact le_max_right _ _

/-! ### The chart expression of the operator -/

/-- The chart expression `∑ a_{jl} ∂_j ∂_l u + ∑ b_j ∂_j u - K`. -/
noncomputable def Qf (a : Fin 2 → Fin 2 → R2 → ℝ) (b : Fin 2 → R2 → ℝ) (Kf u : R2 → ℝ) :
    R2 → ℝ :=
  fun y => ∑ j, ∑ l, a j l y * pd (eb j) (pd (eb l) u) y + ∑ j, b j y * pd (eb j) u y - Kf y

/-- Smoothness of the coefficients on `T`. -/
def CoefOK (T : Set R2) (a : Fin 2 → Fin 2 → R2 → ℝ) (b : Fin 2 → R2 → ℝ) (Kf : R2 → ℝ) :
    Prop :=
  (∀ j l, ContDiffOn ℝ ∞ (a j l) T) ∧ (∀ j, ContDiffOn ℝ ∞ (b j) T) ∧ ContDiffOn ℝ ∞ Kf T

/-- Bounds on the derivatives of the coefficients at `z`, up to order `M`. -/
def CoefBd (a : Fin 2 → Fin 2 → R2 → ℝ) (b : Fin 2 → R2 → ℝ) (Kf : R2 → ℝ) (z : R2) (M : ℕ)
    (B : ℝ) : Prop :=
  ∀ i ≤ M, (∀ j l, nD i (a j l) z ≤ B) ∧ (∀ j, nD i (b j) z ≤ B) ∧ nD i Kf z ≤ B

theorem Qf_contDiffOn {T : Set R2} (hT : IsOpen T) {a b Kf} (hc : CoefOK T a b Kf)
    {u : R2 → ℝ} (hu : ContDiffOn ℝ ∞ u T) : ContDiffOn ℝ ∞ (Qf a b Kf u) T := by
  obtain ⟨ha, hb, hK⟩ := hc
  unfold Qf
  refine ContDiffOn.sub (ContDiffOn.add ?_ ?_) hK
  · exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
      (ha j l).mul (pd_contDiffOn hT (pd_contDiffOn hT hu _) _)
  · exact ContDiffOn.sum fun j _ => (hb j).mul (pd_contDiffOn hT hu _)

theorem Q_bound (M : ℕ) {B : ℝ} (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Set R2), IsOpen T →
    ∀ a b Kf, CoefOK T a b Kf → ∀ u, ContDiffOn ℝ ∞ u T → ∀ z ∈ T, CoefBd a b Kf z M B →
    ∀ m ≤ M, nD m (Qf a b Kf u) z ≤ C * (1 + Sd (m + 2) u z) := by
  refine ⟨6 * 2 ^ M * B + B, by positivity, ?_⟩
  intro T hT a b Kf hc u hu z hz hB' m hm
  obtain ⟨ha, hb, hK⟩ := hc
  have hzT := hT.mem_nhds hz
  have huz : ContDiffAt ℝ ∞ u z := hu.contDiffAt hzT
  set S := Sd (m + 2) u z
  have hS0 : 0 ≤ S := Sd_nonneg _ _ _
  have h2m : (2 : ℝ) ^ m ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hm
  -- smoothness of the pieces
  have hA : ∀ j l, ContDiffOn ℝ ∞ (fun y => a j l y * pd (eb j) (pd (eb l) u) y) T :=
    fun j l => (ha j l).mul (pd_contDiffOn hT (pd_contDiffOn hT hu _) _)
  have hBb : ∀ j, ContDiffOn ℝ ∞ (fun y => b j y * pd (eb j) u y) T :=
    fun j => (hb j).mul (pd_contDiffOn hT hu _)
  have hA2 : ContDiffOn ℝ ∞ (fun y => ∑ j, ∑ l, a j l y * pd (eb j) (pd (eb l) u) y) T :=
    ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ => hA j l
  have hB2 : ContDiffOn ℝ ∞ (fun y => ∑ j, b j y * pd (eb j) u y) T :=
    ContDiffOn.sum fun j _ => hBb j
  -- bounds on the pieces
  have bA : ∀ j l, nD m (fun y => a j l y * pd (eb j) (pd (eb l) u) y) z ≤ 2 ^ m * B * S := by
    intro j l
    refine (nD_coef_mul_le hT (ha j l) (pd_contDiffOn hT (pd_contDiffOn hT hu _) _) hz m
      (fun i hi => (hB' i (hi.trans hm)).1 j l)).trans ?_
    have h1 := Sd_pd_le (pd_contDiffAt huz (eb l)) j m
    have h2 := Sd_pd_le huz l (m + 1)
    gcongr
    exact h1.trans h2
  have bB : ∀ j, nD m (fun y => b j y * pd (eb j) u y) z ≤ 2 ^ m * B * S := by
    intro j
    refine (nD_coef_mul_le hT (hb j) (pd_contDiffOn hT hu _) hz m
      (fun i hi => (hB' i (hi.trans hm)).2.1 j)).trans ?_
    have h1 := Sd_pd_le huz j m
    gcongr
    exact h1.trans (Sd_mono (by omega) u z)
  have bK : nD m Kf z ≤ B := (hB' m hm).2.2
  unfold Qf
  calc nD m (fun y => ∑ j, ∑ l, a j l y * pd (eb j) (pd (eb l) u) y +
          ∑ j, b j y * pd (eb j) u y - Kf y) z
      ≤ nD m (fun y => ∑ j, ∑ l, a j l y * pd (eb j) (pd (eb l) u) y +
          ∑ j, b j y * pd (eb j) u y) z + nD m Kf z :=
        nD_sub_le ((hA2.add hB2).contDiffAt hzT) (hK.contDiffAt hzT) m
    _ ≤ (nD m (fun y => ∑ j, ∑ l, a j l y * pd (eb j) (pd (eb l) u) y) z +
          nD m (fun y => ∑ j, b j y * pd (eb j) u y) z) + nD m Kf z := by
        gcongr
        exact nD_add_le (hA2.contDiffAt hzT) (hB2.contDiffAt hzT) m
    _ ≤ (∑ j : Fin 2, ∑ l : Fin 2, 2 ^ m * B * S + ∑ j : Fin 2, 2 ^ m * B * S) + B := by
        gcongr
        · refine (nD_sum_le Finset.univ (fun j _ => ?_) m).trans
            (Finset.sum_le_sum fun j _ => ?_)
          · exact (ContDiffOn.sum fun l _ => hA j l).contDiffAt hzT
          · exact (nD_sum_le Finset.univ (fun l _ => (hA j l).contDiffAt hzT) m).trans
              (Finset.sum_le_sum fun l _ => bA j l)
        · exact (nD_sum_le Finset.univ (fun j _ => (hBb j).contDiffAt hzT) m).trans
              (Finset.sum_le_sum fun j _ => bB j)
    _ = 6 * 2 ^ m * B * S + B := by simp; ring
    _ ≤ (6 * 2 ^ M * B + B) * (1 + S) := by
        have : 6 * 2 ^ m * B * S ≤ 6 * 2 ^ M * B * S := by gcongr
        have h1 : 0 ≤ 6 * 2 ^ M * B := by positivity
        have h2 : 0 ≤ B * S := by positivity
        nlinarith

/-- The per-term bound in the Leibniz expansion of `exp (-2 u) * Q`. -/
theorem GQ_term (s : ℕ) {L : ℝ} (hL : 0 ≤ L) {CG CQ : ℝ} (hCG : 0 ≤ CG) (hCQ : 0 ≤ CQ)
    (u : R2 → ℝ) (z : R2) (hlow : ∀ j ≤ s, nD j u z ≤ L) {m i t : ℕ} {g q : ℝ}
    (hg : g ≤ CG * (1 + Sd i u z)) (hq : q ≤ CQ * (1 + Sd (m - i + 2) u z)) (hg0 : 0 ≤ g)
    (hq0 : 0 ≤ q) (hi : i ≤ m) (hm : m + 1 ≤ 2 * s) (ht1 : m - i + 2 ≤ t) (ht2 : i ≤ t) :
    g * q ≤ CG * CQ * (1 + (s + 1) * L) ^ 2 * (1 + Sd t u z) := by
  have hSt : 0 ≤ Sd t u z := Sd_nonneg _ _ _
  have hsL : 0 ≤ (s + 1) * L := by positivity
  rcases Nat.lt_or_ge s i with hsi | hsi
  · have h1 : Sd (m - i + 2) u z ≤ (s + 1) * L := Sd_le_of_low (by omega) u z hlow
    have h2 : Sd i u z ≤ Sd t u z := Sd_mono ht2 u z
    calc g * q ≤ (CG * (1 + Sd t u z)) * (CQ * (1 + (s + 1) * L)) := by
          apply mul_le_mul _ _ hq0 (by positivity)
          · exact hg.trans (by gcongr)
          · exact hq.trans (by gcongr)
      _ ≤ CG * CQ * (1 + (s + 1) * L) ^ 2 * (1 + Sd t u z) := by
          have : (1 + (s + 1) * L) ≤ (1 + (s + 1) * L) ^ 2 := by nlinarith
          have h3 : 0 ≤ CG * CQ * (1 + Sd t u z) := by positivity
          nlinarith
  · have h1 : Sd i u z ≤ (s + 1) * L := Sd_le_of_low hsi u z hlow
    have h2 : Sd (m - i + 2) u z ≤ Sd t u z := Sd_mono ht1 u z
    calc g * q ≤ (CG * (1 + (s + 1) * L)) * (CQ * (1 + Sd t u z)) := by
          apply mul_le_mul _ _ hq0 (by positivity)
          · exact hg.trans (by gcongr)
          · exact hq.trans (by gcongr)
      _ ≤ CG * CQ * (1 + (s + 1) * L) ^ 2 * (1 + Sd t u z) := by
          have : (1 + (s + 1) * L) ≤ (1 + (s + 1) * L) ^ 2 := by nlinarith
          have h3 : 0 ≤ CG * CQ * (1 + Sd t u z) := by positivity
          nlinarith

/-- The nonlinearity `k + exp (-2u) Q` in a chart. -/
noncomputable def Ff (k : ℝ) (a : Fin 2 → Fin 2 → R2 → ℝ) (b : Fin 2 → R2 → ℝ) (Kf u : R2 → ℝ) :
    R2 → ℝ :=
  fun y => k + Real.exp (-2 * u y) * Qf a b Kf u y

theorem Ff_contDiffOn {T : Set R2} (hT : IsOpen T) (k : ℝ) {a b Kf} (hc : CoefOK T a b Kf)
    {u : R2 → ℝ} (hu : ContDiffOn ℝ ∞ u T) : ContDiffOn ℝ ∞ (Ff k a b Kf u) T :=
  contDiffOn_const.add ((exp_contDiffOn hu).mul (Qf_contDiffOn hT hc hu))

theorem F_bound (s : ℕ) {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (k : ℝ) (N : ℕ)
    (hN : N + 1 ≤ 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Set R2), IsOpen T → ∀ a b Kf, CoefOK T a b Kf →
      ∀ u, ContDiffOn ℝ ∞ u T → ∀ z ∈ T, CoefBd a b Kf z N B → (∀ j ≤ s, nD j u z ≤ L) →
      ∀ m ≤ N, nD m (Ff k a b Kf u) z ≤ C * (1 + Sd (m + 2) u z) := by
  obtain ⟨CG, hCG, hG⟩ := exp_tame s hL N (by omega)
  obtain ⟨CQ, hCQ, hQ⟩ := Q_bound N hB
  set A := CG * CQ * (1 + (s + 1) * L) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨|k| + 2 ^ N * A, by positivity, ?_⟩
  intro T hT a b Kf hc u hu z hz hcb hlow m hm
  have hzT := hT.mem_nhds hz
  have hGs := exp_contDiffOn hu
  have hQs := Qf_contDiffOn hT hc hu
  set S := Sd (m + 2) u z
  have hS0 : 0 ≤ S := Sd_nonneg _ _ _
  have h1 : nD m (Ff k a b Kf u) z ≤ |k| +
      nD m (fun y => Real.exp (-2 * u y) * Qf a b Kf u y) z := by
    unfold Ff
    refine (nD_add_le contDiffAt_const ((hGs.mul hQs).contDiffAt hzT) m).trans ?_
    gcongr
    exact nD_const_le m k z
  have h2 : nD m (fun y => Real.exp (-2 * u y) * Qf a b Kf u y) z ≤ 2 ^ m * (A * (1 + S)) := by
    refine (nD_mul_le hT hGs hQs hz m).trans ?_
    calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * nD i (fun y => Real.exp (-2 * u y)) z *
          nD (m - i) (Qf a b Kf u) z
        ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (A * (1 + S)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ m := by simp at hi; omega
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact GQ_term s hL hCG hCQ u z hlow (hG T hT u hu z hz hlow i (by omega))
            (hQ T hT a b Kf hc u hu z hz hcb (m - i) (by omega)) (nD_nonneg _ _ _)
            (nD_nonneg _ _ _) hi' (by omega) (by omega) (by omega)
      _ = 2 ^ m * (A * (1 + S)) := by
          rw [← Finset.sum_mul]
          have : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = 2 ^ m := by
            exact_mod_cast Nat.sum_range_choose m
          rw [this]
  have h2m : (2 : ℝ) ^ m ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hm
  calc nD m (Ff k a b Kf u) z ≤ |k| + 2 ^ m * (A * (1 + S)) := h1.trans (by linarith)
    _ ≤ (|k| + 2 ^ N * A) * (1 + S) := by
        have : 2 ^ m * (A * (1 + S)) ≤ 2 ^ N * (A * (1 + S)) := by gcongr
        have : |k| ≤ |k| * (1 + S) := by nlinarith [abs_nonneg k]
        nlinarith

theorem R_bound (s : ℕ) {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (k : ℝ) (N : ℕ)
    (hN : N + 1 ≤ 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Set R2), IsOpen T → ∀ a b Kf, CoefOK T a b Kf →
      ∀ u, ContDiffOn ℝ ∞ u T → ∀ z ∈ T, CoefBd a b Kf z N B → (∀ j ≤ s, nD j u z ≤ L) →
      ∀ wd : Fin N → Fin 2,
      |dw wd (Ff k a b Kf u) z -
        Real.exp (-2 * u z) * ∑ j, ∑ l, a j l z * pd (eb j) (pd (eb l) (dw wd u)) z| ≤
        C * (1 + Sd (N + 1) u z) := by
  obtain ⟨CG, hCG, hG⟩ := exp_tame s hL N (by omega)
  obtain ⟨CQ, hCQ, hQ⟩ := Q_bound N hB
  set A := CG * CQ * (1 + (s + 1) * L) ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨|k| + 2 ^ N * A + Real.exp (2 * L) * (6 * 2 ^ N * B + B), by positivity, ?_⟩
  intro T hT a b Kf hc u hu z hz hcb hlow wd
  obtain ⟨ha, hb, hK⟩ := hc
  have hzT := hT.mem_nhds hz
  have huz : ContDiffAt ℝ ∞ u z := hu.contDiffAt hzT
  have hGs := exp_contDiffOn hu
  have hQs := Qf_contDiffOn hT ⟨ha, hb, hK⟩ hu
  set G := fun y => Real.exp (-2 * u y) with hGdef
  set S := Sd (N + 1) u z
  have hS0 : 0 ≤ S := Sd_nonneg _ _ _
  have hGz : |G z| ≤ Real.exp (2 * L) := by
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.2
    have h0 := hlow 0 (Nat.zero_le _)
    rw [nD_zero] at h0
    have := neg_abs_le (u z)
    linarith
  -- pieces
  have hA' : ∀ j l, ContDiffOn ℝ ∞ (fun y => a j l y * pd (eb j) (pd (eb l) u) y) T :=
    fun j l => (ha j l).mul (pd_contDiffOn hT (pd_contDiffOn hT hu _) _)
  have hBb : ∀ j, ContDiffOn ℝ ∞ (fun y => b j y * pd (eb j) u y) T :=
    fun j => (hb j).mul (pd_contDiffOn hT hu _)
  have hA2 : ContDiffOn ℝ ∞ (fun y => ∑ j, ∑ l, a j l y * pd (eb j) (pd (eb l) u) y) T :=
    ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ => hA' j l
  have hB2 : ContDiffOn ℝ ∞ (fun y => ∑ j, b j y * pd (eb j) u y) T :=
    ContDiffOn.sum fun j _ => hBb j
  -- the decomposition
  have eF : dw wd (Ff k a b Kf u) z = dw wd (fun _ => k) z +
      dw wd (fun y => G y * Qf a b Kf u y) z := by
    unfold Ff
    exact dw_add contDiffAt_const ((hGs.mul hQs).contDiffAt hzT) wd
  have eQ : dw wd (Qf a b Kf u) z = ∑ j, ∑ l, dw wd (fun y => a j l y * pd (eb j) (pd (eb l) u) y) z
      + ∑ j, dw wd (fun y => b j y * pd (eb j) u y) z - dw wd Kf z := by
    unfold Qf
    rw [dw_sub ((hA2.add hB2).contDiffAt hzT) (hK.contDiffAt hzT),
      dw_add (hA2.contDiffAt hzT) (hB2.contDiffAt hzT),
      dw_sum _ (fun j _ => (ContDiffOn.sum fun l _ => hA' j l).contDiffAt hzT),
      dw_sum _ (fun j _ => (hBb j).contDiffAt hzT)]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    exact dw_sum _ (fun l _ => (hA' j l).contDiffAt hzT) wd
  have eA : ∀ j l, a j l z * pd (eb j) (pd (eb l) (dw wd u)) z =
      a j l z * dw wd (pd (eb j) (pd (eb l) u)) z := by
    intro j l
    rw [dw_pd_pd hT hu _ _ wd hz]
  -- bounds
  have bE1 : |dw wd (fun y => G y * Qf a b Kf u y) z - G z * dw wd (Qf a b Kf u) z| ≤
      2 ^ N * (A * (1 + S)) := by
    refine (dw_mul_sub_le hT hGs hQs hz wd).trans ?_
    calc ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (if i = 0 then 0 else nD i G z) *
          nD (N - i) (Qf a b Kf u) z
        ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (A * (1 + S)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ N := by simp at hi; omega
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs with h0
          · rw [zero_mul]; positivity
          · exact GQ_term s hL hCG hCQ u z hlow (hG T hT u hu z hz hlow i (by omega))
              (hQ T hT a b Kf ⟨ha, hb, hK⟩ u hu z hz hcb (N - i) (by omega)) (nD_nonneg _ _ _)
              (nD_nonneg _ _ _) hi' (by omega) (by omega) (by omega)
      _ = 2 ^ N * (A * (1 + S)) := by
          rw [← Finset.sum_mul]
          have : (∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ)) = 2 ^ N := by
            exact_mod_cast Nat.sum_range_choose N
          rw [this]
  have bEA : ∀ j l, |dw wd (fun y => a j l y * pd (eb j) (pd (eb l) u) y) z -
      a j l z * dw wd (pd (eb j) (pd (eb l) u)) z| ≤ 2 ^ N * B * S := by
    intro j l
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0
      rw [dw_zero, dw_zero, sub_self, abs_zero]
      exact mul_nonneg (by positivity) hS0
    refine (dw_coef_mul_sub_le hT (ha j l) (pd_contDiffOn hT (pd_contDiffOn hT hu _) _) hz wd
      (fun i hi => (hcb i hi).1 j l)).trans ?_
    have h1 := Sd_pd_le (pd_contDiffAt huz (eb l)) j (N - 1)
    have h2 := Sd_pd_le huz l (N - 1 + 1)
    gcongr
    exact h1.trans (h2.trans (Sd_mono (by omega) u z))
  have bB : ∀ j, |dw wd (fun y => b j y * pd (eb j) u y) z| ≤ 2 ^ N * B * S := by
    intro j
    refine (abs_dw_le_nD wd _ z).trans ?_
    refine (nD_coef_mul_le hT (hb j) (pd_contDiffOn hT hu _) hz N
      (fun i hi => (hcb i hi).2.1 j)).trans ?_
    have h1 := Sd_pd_le huz j N
    gcongr
  have bK : |dw wd Kf z| ≤ B := (abs_dw_le_nD wd _ z).trans (hcb N le_rfl).2.2
  have bk : |dw wd (fun _ => k) z| ≤ |k| := dw_const wd k z
  -- assemble
  set E1 := dw wd (fun y => G y * Qf a b Kf u y) z - G z * dw wd (Qf a b Kf u) z
  set EA := fun j l => dw wd (fun y => a j l y * pd (eb j) (pd (eb l) u) y) z -
      a j l z * dw wd (pd (eb j) (pd (eb l) u)) z
  have key : dw wd (Ff k a b Kf u) z -
      G z * ∑ j, ∑ l, a j l z * pd (eb j) (pd (eb l) (dw wd u)) z =
      dw wd (fun _ => k) z + E1 + G z * (∑ j, ∑ l, EA j l +
        ∑ j, dw wd (fun y => b j y * pd (eb j) u y) z - dw wd Kf z) := by
    simp only [eA, E1, EA, eF, eQ]
    simp only [Finset.sum_sub_distrib]
    ring
  rw [key]
  have bEAs : |∑ j, ∑ l, EA j l| ≤ 4 * (2 ^ N * B * S) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |∑ l, EA j l| ≤ ∑ j : Fin 2, ∑ l : Fin 2, 2 ^ N * B * S := by
          refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun l _ => bEA j l
      _ = 4 * (2 ^ N * B * S) := by simp; ring
  have bBs : |∑ j, dw wd (fun y => b j y * pd (eb j) u y) z| ≤ 2 * (2 ^ N * B * S) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |dw wd (fun y => b j y * pd (eb j) u y) z| ≤ ∑ _j : Fin 2, 2 ^ N * B * S :=
          Finset.sum_le_sum fun j _ => bB j
      _ = 2 * (2 ^ N * B * S) := by simp
  have hinner : |∑ j, ∑ l, EA j l + ∑ j, dw wd (fun y => b j y * pd (eb j) u y) z -
      dw wd Kf z| ≤ 6 * 2 ^ N * B * S + B := by
    calc _ ≤ |∑ j, ∑ l, EA j l + ∑ j, dw wd (fun y => b j y * pd (eb j) u y) z| +
          |dw wd Kf z| := abs_sub _ _
      _ ≤ (|∑ j, ∑ l, EA j l| + |∑ j, dw wd (fun y => b j y * pd (eb j) u y) z|) +
          |dw wd Kf z| := by gcongr; exact abs_add_le _ _
      _ ≤ 6 * 2 ^ N * B * S + B := by linarith
  calc |dw wd (fun _ => k) z + E1 + G z * (∑ j, ∑ l, EA j l +
        ∑ j, dw wd (fun y => b j y * pd (eb j) u y) z - dw wd Kf z)|
      ≤ |dw wd (fun _ => k) z| + |E1| + |G z| * |∑ j, ∑ l, EA j l +
        ∑ j, dw wd (fun y => b j y * pd (eb j) u y) z - dw wd Kf z| := by
        rw [← abs_mul]
        exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ |k| + 2 ^ N * (A * (1 + S)) + Real.exp (2 * L) * (6 * 2 ^ N * B * S + B) := by
        gcongr
    _ ≤ (|k| + 2 ^ N * A + Real.exp (2 * L) * (6 * 2 ^ N * B + B)) * (1 + S) := by
        have he := Real.exp_pos (2 * L)
        have : |k| ≤ |k| * (1 + S) := by nlinarith [abs_nonneg k]
        have : Real.exp (2 * L) * (6 * 2 ^ N * B * S + B) ≤
            Real.exp (2 * L) * (6 * 2 ^ N * B + B) * (1 + S) := by
          have : 6 * 2 ^ N * B * S + B ≤ (6 * 2 ^ N * B + B) * (1 + S) := by
            have : 0 ≤ 6 * 2 ^ N * B := by positivity
            nlinarith
          calc Real.exp (2 * L) * (6 * 2 ^ N * B * S + B)
              ≤ Real.exp (2 * L) * ((6 * 2 ^ N * B + B) * (1 + S)) := by gcongr
            _ = _ := by ring
        nlinarith

end B1
end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
