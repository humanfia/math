import Mathlib
import Submission.Lib.CliffordStripTrials
import Submission.Obl.Clifford__stripCompactness.ReflectBound

/-! # A linear extension operator from the triangle `|q| ≤ r ≤ 1`

In barycentric coordinates the triangle is the simplex in the closed octant of
`ℝ × ℝ × ℝ`. The map `psi` is smooth on the whole space, sends the octant into
the triangle and inverts the barycentric embedding. A function on the plane is
pulled back by `psi`, cut off, and reflected across the three coordinate planes
with the Seeley reflection of `CliffordEven`. Restricting to the plane of the
simplex gives a function `E f` that agrees with `f` on the triangle, depends
only on `f` there, and whose derivatives of each order are bounded on the whole
plane by the derivatives of `f` through the same order on the triangle.
`Ext f` is its symmetrization in `q`.
-/

open Set Filter
open scoped ContDiff Topology Nat
open Submission.Lib.CliffordEven.Seeley
open Submission.Lib.CliffordStripTrials (domain)

set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__stripCompactness

/-! ### Linear algebra on the three coordinates -/

theorem abs_c1_le (z : Space) : |z.1| ≤ ‖z‖ := norm_fst_le z
theorem abs_c2_le (z : Space) : |z.2.1| ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
theorem abs_c3_le (z : Space) : |z.2.2| ≤ ‖z‖ := (norm_snd_le z.2).trans (norm_snd_le z)

theorem norm_mk_le {a b c R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) (hc : |c| ≤ R) :
    ‖((a,(b,c)) : Space)‖ ≤ R := by
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_le ha (max_le hb hc)

/-- Exchange the first and the second coordinate. -/
def s2 : Space →L[ℝ] Space :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).prod
    ((ContinuousLinearMap.fst ℝ ℝ Plane).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)))

/-- Exchange the first and the third coordinate. -/
def s3 : Space →L[ℝ] Space :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)).prod
      (ContinuousLinearMap.fst ℝ ℝ Plane))

theorem s2_apply (z : Space) : s2 z = (z.2.1,(z.1,z.2.2)) := rfl
theorem s3_apply (z : Space) : s3 z = (z.2.2,(z.2.1,z.1)) := rfl
theorem s2_s2 (z : Space) : s2 (s2 z) = z := rfl
theorem s3_s3 (z : Space) : s3 (s3 z) = z := rfl

theorem s2_norm : ‖s2‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, s2_apply]
    exact norm_mk_le (abs_c2_le z) (abs_c1_le z) (abs_c3_le z)

theorem s3_norm : ‖s3‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, s3_apply]
    exact norm_mk_le (abs_c3_le z) (abs_c2_le z) (abs_c1_le z)

/-- Composition on the right with a linear map of norm at most one does not
increase iterated derivatives. -/
theorem norm_iteratedFDeriv_comp_clm_le {G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : G →L[ℝ] E) (hT : ‖T‖ ≤ 1) {f : E → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : G) :
    ‖iteratedFDeriv ℝ n (f ∘ T) x‖ ≤ ‖iteratedFDeriv ℝ n f (T x)‖ := by
  rw [T.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  calc ‖(iteratedFDeriv ℝ n f (T x)).compContinuousLinearMap fun _ => T‖
      ≤ ‖iteratedFDeriv ℝ n f (T x)‖ * ∏ _i : Fin n, ‖T‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ n f (T x)‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Finset.prod_const]
        exact pow_le_one₀ (norm_nonneg _) hT
    _ = ‖iteratedFDeriv ℝ n f (T x)‖ := mul_one _

/-! ### Functions supported in the cube -/

/-- Smooth functions that vanish as soon as one coordinate exceeds two. -/
structure Cube (g : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  vanish : ∀ z : Space, (2 < z.1 ∨ 2 < z.2.1 ∨ 2 < z.2.2) → g z = 0

variable {g g₁ g₂ : Space → ℝ}

theorem Cube.ready (h : Cube g) : Ready g :=
  ⟨h.smooth.contDiffOn, fun z hz => h.vanish z (Or.inl hz)⟩

theorem Cube.reflect (h : Cube g) : Cube (reflect 0 g) := by
  refine ⟨h.ready.reflect_smooth 0, fun z hz => ?_⟩
  rcases hz with hz | hz
  · rw [reflect_of_pos 0 g (by linarith)]
    exact h.vanish z (Or.inl hz)
  · exact reflect_eq_zero 0 (fun w _ hw => h.vanish w (Or.inr (by rw [hw]; exact hz)))

theorem Cube.comp_s2 (h : Cube g) : Cube (g ∘ s2) :=
  ⟨h.smooth.comp s2.contDiff, fun z hz => h.vanish _ (by
    simp only [s2_apply]
    tauto)⟩

theorem Cube.comp_s3 (h : Cube g) : Cube (g ∘ s3) :=
  ⟨h.smooth.comp s3.contDiff, fun z hz => h.vanish _ (by
    simp only [s3_apply]
    tauto)⟩

/-- Reflection across the coordinate plane that `T` moves to the first one. -/
def refl (T : Space →L[ℝ] Space) (g : Space → ℝ) (z : Space) : ℝ := reflect 0 (g ∘ T) (T z)

theorem Cube.refl_s2 (h : Cube g) : Cube (refl s2 g) := h.comp_s2.reflect.comp_s2
theorem Cube.refl_s3 (h : Cube g) : Cube (refl s3 g) := h.comp_s3.reflect.comp_s3

theorem refl_of_pos (T : Space →L[ℝ] Space) (hT : ∀ z, T (T z) = z) (g : Space → ℝ)
    {z : Space} (hz : 0 ≤ (T z).1) : refl T g z = g z := by
  rw [refl, reflect_of_pos 0 _ hz, Function.comp_apply, hT]

theorem refl_sub (T : Space →L[ℝ] Space) (h₁ : Cube (g₁ ∘ T)) (h₂ : Cube (g₂ ∘ T)) :
    refl T (g₁ - g₂) = refl T g₁ - refl T g₂ := by
  funext z
  exact reflect_sub h₁.ready h₂.ready 0 (T z)

theorem refl_bound (T : Space →L[ℝ] Space) (hT : ‖T‖ ≤ 1) (hg : ContDiff ℝ ∞ g)
    (hc : Cube (g ∘ T)) (n : ℕ) (z : Space) (B : ℝ)
    (hB : ∀ w : Space, 0 ≤ w.1 → w.2 = (T z).2 → ‖iteratedFDeriv ℝ n g (T w)‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (refl T g) z‖ ≤ K n 0 * B := by
  have he : refl T g = reflect 0 (g ∘ T) ∘ T := rfl
  rw [he]
  refine (norm_iteratedFDeriv_comp_clm_le T hT (hc.ready.reflect_smooth 0) n z).trans ?_
  refine reflect_iteratedFDeriv_le' hc.smooth (fun w hw => hc.vanish w (Or.inl hw)) n 0 (T z) B
    (fun w hw hz => ?_)
  exact (norm_iteratedFDeriv_comp_clm_le T hT hg n w).trans (hB w hw hz)

/-! ### The cutoff and the chart -/

def phi (x : ℝ) : ℝ := Real.smoothTransition (2 - x)

theorem phi_smooth : ContDiff ℝ ∞ phi :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem phi_one {x : ℝ} (hx : x ≤ 1) : phi x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem phi_zero {x : ℝ} (hx : 2 ≤ x) : phi x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

def omega (z : Space) : ℝ := phi z.1 * phi z.2.1 * phi z.2.2

theorem omega_smooth : ContDiff ℝ ∞ omega :=
  ((phi_smooth.comp contDiff_fst).mul (phi_smooth.comp contDiff_snd.fst)).mul
    (phi_smooth.comp contDiff_snd.snd)

def den (z : Space) : ℝ := (1 + (z.1 + z.2.1 + z.2.2)^2) / 2

theorem den_pos (z : Space) : 0 < den z := by unfold den; positivity

theorem den_smooth : ContDiff ℝ ∞ den :=
  (contDiff_const.add (((contDiff_fst.add contDiff_snd.fst).add contDiff_snd.snd).pow 2)).div_const 2

/-- Smooth map from the space to the plane taking the octant into the triangle. -/
def psi (z : Space) : ℝ × ℝ := ((z.1 + z.2.1) / den z, (z.1 - z.2.1) / den z)

theorem psi_smooth : ContDiff ℝ ∞ psi :=
  ((contDiff_fst.add contDiff_snd.fst).div den_smooth (fun z => (den_pos z).ne')).prodMk
    ((contDiff_fst.sub contDiff_snd.fst).div den_smooth (fun z => (den_pos z).ne'))

theorem psi_mem {z : Space} (h1 : 0 ≤ z.1) (h2 : 0 ≤ z.2.1) (h3 : 0 ≤ z.2.2) :
    psi z ∈ domain := by
  have hd := den_pos z
  constructor
  · change |(z.1 - z.2.1) / den z| ≤ (z.1 + z.2.1) / den z
    rw [abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hd.le
  · change (z.1 + z.2.1) / den z ≤ 1
    rw [div_le_one hd]
    unfold den
    nlinarith [sq_nonneg (z.1 + z.2.1 + z.2.2 - 1)]

/-- Linear part of the barycentric embedding of the plane. -/
def betaL : (ℝ × ℝ) →L[ℝ] Space :=
  ((1/2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (((1/2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (-ContinuousLinearMap.fst ℝ ℝ ℝ))

def beta0 : Space := (0,(0,1))

theorem beta_apply (p : ℝ × ℝ) :
    betaL p + beta0 = ((p.1 + p.2)/2,((p.1 - p.2)/2,1 - p.1)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [betaL, beta0] <;> ring

theorem betaL_norm : ‖betaL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    have h1 : |p.1| ≤ ‖p‖ := norm_fst_le p
    have h2 : |p.2| ≤ ‖p‖ := norm_snd_le p
    have e : betaL p = ((p.1 + p.2)/2,((p.1 - p.2)/2,-p.1)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [betaL] <;> ring
    rw [one_mul, e]
    refine norm_mk_le ?_ ?_ ?_
    · rw [abs_le]
      constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
    · rw [abs_le]
      constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
    · rwa [abs_neg]

theorem psi_beta (p : ℝ × ℝ) : psi (betaL p + beta0) = p := by
  rw [beta_apply]
  have hd : den ((p.1 + p.2)/2,((p.1 - p.2)/2,1 - p.1)) = 1 := by
    unfold den
    ring
  unfold psi
  rw [hd]
  refine Prod.ext ?_ ?_ <;> simp <;> ring

/-! ### The operator -/

variable {f f₁ f₂ : ℝ × ℝ → ℝ}

def U0 (f : ℝ × ℝ → ℝ) (z : Space) : ℝ := omega z * f (psi z)

theorem U0_cube (hf : ContDiff ℝ ∞ f) : Cube (U0 f) := by
  refine ⟨omega_smooth.mul (hf.comp psi_smooth), fun z hz => ?_⟩
  have h0 : omega z = 0 := by
    unfold omega
    rcases hz with hz | hz | hz
    · rw [phi_zero hz.le, zero_mul, zero_mul]
    · rw [phi_zero hz.le, mul_zero, zero_mul]
    · rw [phi_zero hz.le, mul_zero]
  rw [U0, h0, zero_mul]

def U1 (f : ℝ × ℝ → ℝ) : Space → ℝ := reflect 0 (U0 f)
def U2 (f : ℝ × ℝ → ℝ) : Space → ℝ := refl s2 (U1 f)
def U3 (f : ℝ × ℝ → ℝ) : Space → ℝ := refl s3 (U2 f)

theorem U1_cube (hf : ContDiff ℝ ∞ f) : Cube (U1 f) := (U0_cube hf).reflect
theorem U2_cube (hf : ContDiff ℝ ∞ f) : Cube (U2 f) := (U1_cube hf).refl_s2
theorem U3_cube (hf : ContDiff ℝ ∞ f) : Cube (U3 f) := (U2_cube hf).refl_s3

theorem U3_of_octant (f : ℝ × ℝ → ℝ) {z : Space} (h1 : 0 ≤ z.1) (h2 : 0 ≤ z.2.1)
    (h3 : 0 ≤ z.2.2) : U3 f z = U0 f z := by
  rw [U3, refl_of_pos s3 s3_s3 _ (show 0 ≤ (s3 z).1 from h3),
    U2, refl_of_pos s2 s2_s2 _ (show 0 ≤ (s2 z).1 from h2), U1, reflect_of_pos 0 _ h1]

theorem U3_sub (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) :
    U3 (f₁ - f₂) = U3 f₁ - U3 f₂ := by
  have e0 : U0 (f₁ - f₂) = U0 f₁ - U0 f₂ := by
    funext z
    simp only [U0, Pi.sub_apply, mul_sub]
  have e1 : U1 (f₁ - f₂) = U1 f₁ - U1 f₂ := by
    funext z
    rw [U1, e0]
    exact reflect_sub (U0_cube hf₁).ready (U0_cube hf₂).ready 0 z
  have e2 : U2 (f₁ - f₂) = U2 f₁ - U2 f₂ := by
    rw [U2, e1]
    exact refl_sub s2 (U1_cube hf₁).comp_s2 (U1_cube hf₂).comp_s2
  rw [U3, e2]
  exact refl_sub s3 (U2_cube hf₁).comp_s3 (U2_cube hf₂).comp_s3

/-- The extension of the restriction of `f` to the triangle. -/
def E (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := U3 f (betaL p + beta0)

theorem E_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (E f) :=
  (U3_cube hf).smooth.comp (betaL.contDiff.add contDiff_const)

theorem E_eq (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ domain) : E f p = f p := by
  obtain ⟨h1, h2⟩ := hp
  have ha := abs_le.mp h1
  rw [E, beta_apply, U3_of_octant f (by simp only; linarith) (by simp only; linarith)
    (by simp only; linarith), U0, ← beta_apply, psi_beta, beta_apply]
  unfold omega
  simp only
  rw [phi_one (by linarith), phi_one (by linarith), phi_one (by linarith)]
  ring

theorem E_sub (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) (p : ℝ × ℝ) :
    E (f₁ - f₂) p = E f₁ p - E f₂ p := by
  rw [E, U3_sub hf₁ hf₂]
  rfl

/-! ### Bounds -/

theorem origin_mem : ((0,0) : ℝ × ℝ) ∈ domain := by
  constructor <;> simp

theorem U0_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → ∀ B : ℝ,
    (∀ i ≤ n, ∀ p ∈ domain, ‖iteratedFDeriv ℝ i f p‖ ≤ B) →
    ∀ i ≤ n, ∀ z : Space, 0 ≤ z.1 → 0 ≤ z.2.1 → 0 ≤ z.2.2 →
      ‖iteratedFDeriv ℝ i (U0 f) z‖ ≤ C * B := by
  let Q : Set Space := Icc 0 2 ×ˢ (Icc 0 2 ×ˢ Icc 0 2)
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  choose a ha using fun i : ℕ => hQ.exists_bound_of_continuousOn
    (omega_smooth.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
  choose d hd using fun i : ℕ => hQ.exists_bound_of_continuousOn
    (psi_smooth.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
  let Aω : ℝ := ∑ i ∈ Finset.range (n+1), |a i|
  let Dψ : ℝ := 1 + ∑ i ∈ Finset.range (n+1), |d i|
  have hAω : 0 ≤ Aω := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDψ : 1 ≤ Dψ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have ha' : ∀ i ≤ n, ∀ z ∈ Q, ‖iteratedFDeriv ℝ i omega z‖ ≤ Aω := fun i hi z hz =>
    ((ha i z hz).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hd' : ∀ i ≤ n, ∀ z ∈ Q, ‖iteratedFDeriv ℝ i psi z‖ ≤ Dψ := fun i hi z hz =>
    (((hd i z hz).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |d i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨2^n * Aω * n ! * Dψ^n, by positivity, fun f hf B hB m hm z h1 h2 h3 => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le n) (0,0) origin_mem)
  by_cases hz : z.1 ≤ 2 ∧ z.2.1 ≤ 2 ∧ z.2.2 ≤ 2
  · have hzQ : z ∈ Q := ⟨⟨h1, hz.1⟩, ⟨h2, hz.2.1⟩, ⟨h3, hz.2.2⟩⟩
    have hcomp : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (f ∘ psi) z‖ ≤ n ! * B * Dψ^n := by
      intro j hj
      have hjn : j ≤ n := hj.trans hm
      have h := norm_iteratedFDeriv_comp_le (n := j) hf psi_smooth (by exact_mod_cast le_top) z
        (C := B) (D := Dψ)
        (fun i hi => hB i (hi.trans hjn) _ (psi_mem h1 h2 h3))
        (fun i hi1 hi => (hd' i (hi.trans hjn) z hzQ).trans
          (le_self_pow₀ hDψ (Nat.one_le_iff_ne_zero.mp hi1)))
      refine h.trans ?_
      have hfac : (j ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hjn
      have hpow : Dψ^j ≤ Dψ^n := pow_le_pow_right₀ hDψ hjn
      have hjpos : (0:ℝ) ≤ j ! := by positivity
      have hDj : 0 ≤ Dψ^j := by positivity
      calc (j ! : ℝ) * B * Dψ^j ≤ n ! * B * Dψ^j := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hB0) hDj
        _ ≤ n ! * B * Dψ^n := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hmul := norm_iteratedFDeriv_mul_le (n := m) omega_smooth (hf.comp psi_smooth) z
      (by exact_mod_cast le_top)
    have hU : U0 f = fun y => omega y * (f ∘ psi) y := rfl
    rw [hU]
    refine hmul.trans ?_
    have hterm : ∀ i ∈ Finset.range (m+1),
        (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i omega z‖ * ‖iteratedFDeriv ℝ (m - i) (f ∘ psi) z‖
          ≤ (m.choose i : ℝ) * (Aω * (n ! * B * Dψ^n)) := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul (ha' i (him.trans hm) z hzQ) (hcomp (m - i) (Nat.sub_le m i))
        (norm_nonneg _) hAω
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    have h2 : ((2^m : ℕ) : ℝ) ≤ 2^n := by
      push_cast
      exact pow_le_pow_right₀ (by norm_num) hm
    have hnn : 0 ≤ Aω * (n ! * B * Dψ^n) := by positivity
    calc ((2^m : ℕ) : ℝ) * (Aω * (n ! * B * Dψ^n)) ≤ 2^n * (Aω * (n ! * B * Dψ^n)) :=
          mul_le_mul_of_nonneg_right h2 hnn
      _ = 2^n * Aω * n ! * Dψ^n * B := by ring
  · have hopen : ∀ᶠ y in 𝓝 z, U0 f y = (fun _ => (0:ℝ)) y := by
      have hz' : 2 < z.1 ∨ 2 < z.2.1 ∨ 2 < z.2.2 := by
        by_contra hcon
        exact hz ⟨not_lt.mp fun h => hcon (Or.inl h),
          not_lt.mp fun h => hcon (Or.inr (Or.inl h)),
          not_lt.mp fun h => hcon (Or.inr (Or.inr h))⟩
      have o1 : IsOpen {y : Space | (2:ℝ) < y.1} := isOpen_lt continuous_const continuous_fst
      have o2 : IsOpen {y : Space | (2:ℝ) < y.2.1} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
      have o3 : IsOpen {y : Space | (2:ℝ) < y.2.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
      filter_upwards [(o1.union (o2.union o3)).mem_nhds hz'] with y hy
      exact (U0_cube hf).vanish y hy
    have he : iteratedFDeriv ℝ m (U0 f) z = iteratedFDeriv ℝ m (fun _ : Space => (0:ℝ)) z :=
      (Filter.EventuallyEq.iteratedFDeriv ℝ hopen m).eq_of_nhds
    have h0 : iteratedFDeriv ℝ m (fun _ : Space => (0:ℝ)) z = 0 := by
      rw [iteratedFDeriv_fun_zero]
      rfl
    rw [he, h0, norm_zero]
    positivity

theorem U3_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → ∀ B : ℝ,
    (∀ i ≤ n, ∀ p ∈ domain, ‖iteratedFDeriv ℝ i f p‖ ≤ B) →
    ∀ i ≤ n, ∀ z : Space, ‖iteratedFDeriv ℝ i (U3 f) z‖ ≤ C * B := by
  obtain ⟨C₀, hC₀, h0⟩ := U0_bound n
  let S : ℝ := ∑ i ∈ Finset.range (n+1), K i 0
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => K_nonneg i 0
  have hK : ∀ i ≤ n, K i 0 ≤ S := fun i hi =>
    Finset.single_le_sum (f := fun i => K i 0) (fun i _ => K_nonneg i 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨S * (S * (S * C₀)), by positivity, fun f hf B hB i hi z => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le n) (0,0) origin_mem)
  have b0 := h0 f hf B hB i hi
  have hKi := hK i hi
  have hKn := K_nonneg i 0
  have e0 : 0 ≤ C₀ * B := mul_nonneg hC₀ hB0
  -- first reflection
  have b1 : ∀ z : Space, 0 ≤ z.2.1 → 0 ≤ z.2.2 →
      ‖iteratedFDeriv ℝ i (U1 f) z‖ ≤ S * (C₀ * B) := by
    intro z h2 h3
    have h := reflect_iteratedFDeriv_le' (U0_cube hf).smooth
      (fun w hw => (U0_cube hf).vanish w (Or.inl hw)) i 0 z (C₀ * B)
      (fun w hw hz => b0 w hw (by rw [hz]; exact h2) (by rw [hz]; exact h3))
    exact h.trans (mul_le_mul_of_nonneg_right hKi e0)
  have e1 : 0 ≤ S * (C₀ * B) := mul_nonneg hS e0
  -- second reflection
  have b2 : ∀ z : Space, 0 ≤ z.2.2 → ‖iteratedFDeriv ℝ i (U2 f) z‖ ≤ S * (S * (C₀ * B)) := by
    intro z h3
    have h := refl_bound s2 s2_norm (U1_cube hf).smooth (U1_cube hf).comp_s2 i z (S * (C₀ * B))
      (fun w hw hz => b1 (s2 w) (show 0 ≤ w.1 from hw) (by
        have : w.2.2 = (s2 z).2.2 := congrArg Prod.snd hz
        change 0 ≤ w.2.2
        rw [this]
        exact h3))
    exact h.trans (mul_le_mul_of_nonneg_right hKi e1)
  have e2 : 0 ≤ S * (S * (C₀ * B)) := mul_nonneg hS e1
  -- third reflection
  have h := refl_bound s3 s3_norm (U2_cube hf).smooth (U2_cube hf).comp_s3 i z
    (S * (S * (C₀ * B))) (fun w hw _ => b2 (s3 w) (show 0 ≤ w.1 from hw))
  calc ‖iteratedFDeriv ℝ i (U3 f) z‖ ≤ K i 0 * (S * (S * (C₀ * B))) := h
    _ ≤ S * (S * (S * (C₀ * B))) := mul_le_mul_of_nonneg_right hKi e2
    _ = S * (S * (S * C₀)) * B := by ring

theorem E_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → ∀ B : ℝ,
    (∀ i ≤ n, ∀ p ∈ domain, ‖iteratedFDeriv ℝ i f p‖ ≤ B) →
    ∀ i ≤ n, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i (E f) p‖ ≤ C * B := by
  obtain ⟨C, hC, h⟩ := U3_bound n
  refine ⟨C, hC, fun f hf B hB i hi p => ?_⟩
  have hs : ContDiff ℝ ∞ (fun z : Space => U3 f (z + beta0)) :=
    (U3_cube hf).smooth.comp (contDiff_id.add contDiff_const)
  have he : E f = (fun z : Space => U3 f (z + beta0)) ∘ betaL := rfl
  rw [he]
  refine (norm_iteratedFDeriv_comp_clm_le betaL betaL_norm hs i p).trans ?_
  rw [iteratedFDeriv_comp_add_right]
  exact h f hf B hB i hi _

/-! ### Symmetrization -/

/-- The reflection of the plane in the axis `q = 0`. -/
def sigma : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem sigma_apply (p : ℝ × ℝ) : sigma p = (p.1,-p.2) := rfl

theorem sigma_norm : ‖sigma‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul, sigma_apply, Prod.norm_def, Prod.norm_def, norm_neg]

/-- The even extension of the restriction of `f` to the triangle. -/
def Ext (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (1/2 : ℝ) * (E f p + E f (sigma p))

theorem Ext_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Ext f) :=
  contDiff_const.mul ((E_smooth hf).add ((E_smooth hf).comp sigma.contDiff))

theorem Ext_even (f : ℝ × ℝ → ℝ) (r q : ℝ) : Ext f (r,-q) = Ext f (r,q) := by
  simp only [Ext, sigma_apply, neg_neg]
  ring

theorem Ext_eq (hfe : ∀ r q : ℝ, f (r,-q) = f (r,q)) {p : ℝ × ℝ} (hp : p ∈ domain) :
    Ext f p = f p := by
  have hp' : sigma p ∈ domain := by
    rw [sigma_apply]
    exact ⟨by simpa using hp.1, hp.2⟩
  rw [Ext, E_eq f hp, E_eq f hp', sigma_apply, hfe]
  ring

theorem Ext_sub (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) (p : ℝ × ℝ) :
    Ext (f₁ - f₂) p = Ext f₁ p - Ext f₂ p := by
  simp only [Ext, E_sub hf₁ hf₂]
  ring

theorem Ext_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → ∀ B : ℝ,
    (∀ i ≤ n, ∀ p ∈ domain, ‖iteratedFDeriv ℝ i f p‖ ≤ B) →
    ∀ i ≤ n, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i (Ext f) p‖ ≤ C * B := by
  obtain ⟨C, hC, h⟩ := E_bound n
  refine ⟨C, hC, fun f hf B hB i hi p => ?_⟩
  have hE := E_smooth hf
  have hEs : ContDiff ℝ ∞ (E f ∘ sigma) := hE.comp sigma.contDiff
  have he : Ext f = (1/2 : ℝ) • (E f + E f ∘ sigma) := by
    funext p
    simp [Ext]
  have hi' : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hsum : ContDiffAt ℝ i (E f + E f ∘ sigma) p := (hE.add hEs).contDiffAt.of_le hi'
  rw [he, iteratedFDeriv_const_smul_apply hsum,
    iteratedFDeriv_add_apply (hE.contDiffAt.of_le hi') (hEs.contDiffAt.of_le hi'), norm_smul]
  have b1 := h f hf B hB i hi p
  have b2 := (norm_iteratedFDeriv_comp_clm_le sigma sigma_norm hE i p).trans
    (h f hf B hB i hi (sigma p))
  have hn : ‖(1/2 : ℝ)‖ = 1/2 := by norm_num
  rw [hn]
  have := norm_add_le (iteratedFDeriv ℝ i (E f) p) (iteratedFDeriv ℝ i (E f ∘ sigma) p)
  linarith

end Submission.Obl.Clifford__stripCompactness
