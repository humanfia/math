import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.nonsymmetric_parabolic_five_witness.Dynamics
import Submission.Obl.simple_parabolic_five_component_gate.Dynamics
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

/-!
# The fold of fifth-return fixed points at a simple parabolic parameter

Let `z` be a fixed point of `g_c = f_c^5` (`f_c = Tantibar c`) which is simple parabolic for
`F_c = f_c^10` (`F_c'(z) = 1`, `F_c''(z) ≠ 0`), with a transverse parameter unfolding. Then every
parameter `a` near `c` having a `g_a`-fixed point near `z` is a limit of parameters having an
*attracting* `g_a`-fixed point near `z` (`fold_closure`).

Proof (Lyapunov–Schmidt reduction and the implicit function theorem).

* `g_a` is antiholomorphic: its real derivative in the point is `ξ ↦ μ · conj ξ` with
  `μ = (jet a w 5).a`, and at a fixed point `F_a' = |μ|²`.
* Let `η² = μ(c, z)` with `|η| = 1`, oriented so that `Re (conj η ^ 3 · b) > 0` where
  `b = (jet c z 5).b` (this is `F_c''(z) ≠ 0`), and pick a parameter direction `e` with
  `Re (conj η · ∂_a g (c, z)[e]) > 0` (this is the transversality).
* In the charts `a = c + (s + t i) e`, `w = z + (x + y i) η`, the fixed-point equation can be
  solved for the unknowns `(s, y)` in terms of `(t, x)`: `ψ (t, x) = (σ, Y)`.
* Along the solution surface `σ_x · D = 1 - m` where `m = |μ|²` and `D > 0`, and `m` is
  strictly increasing in `x` (from `F_c''(z) ≠ 0`). So `σ (t, ·)` is unimodal, increasing where
  the fixed point is attracting; `fold_core` turns this into the approximation statement.
-/

open Set Filter Function
open scoped Topology ContDiff ComplexConjugate
open LeanEval.ComplexAnalysis
open Submission.Obl.nonsymmetric_parabolic_five_witness

namespace Submission.Obl.simple_parabolic_five_component_gate

/-! ### The fifth return is antiholomorphic -/

private theorem holoJet_five_conj (a w : ℂ) : holoJet a 5 (conj w) = jet a w 5 := by
  simp [holoJet, Function.iterate_succ_apply]

/-- The real derivative of `w ↦ f_a^5 w` is `ξ ↦ μ · conj ξ`. -/
private theorem hasFDerivAt_five (a w : ℂ) :
    HasFDerivAt (fun w => (Tantibar a)^[5] w)
      ((jet a w 5).a • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) w := by
  have h1 := ((holoJet_hasDerivAt a 5 (conj w)).1.hasFDerivAt.restrictScalars ℝ).comp w
    (Complex.conjCLE.hasFDerivAt (x := w))
  have he : (fun w => (Tantibar a)^[5] w) =
      (fun x => (holoJet a 5 x).v) ∘ (Complex.conjCLE : ℂ → ℂ) := by
    funext w
    simp [holoJet_five_conj]
  rw [he]
  refine h1.congr_fderiv ?_
  ext v
  simp [holoJet_five_conj, mul_comm]

/-- The multiplier `μ = (jet a w 5).a` is antiholomorphic in `w`, with derivative `2 b`. -/
private theorem hasFDerivAt_five_slope (a w : ℂ) :
    HasFDerivAt (fun w => (jet a w 5).a)
      ((2 * (jet a w 5).b) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) w := by
  have h1 := ((holoJet_hasDerivAt a 5 (conj w)).2.hasFDerivAt.restrictScalars ℝ).comp w
    (Complex.conjCLE.hasFDerivAt (x := w))
  have he : (fun w => (jet a w 5).a) =
      (fun x => (holoJet a 5 x).a) ∘ (Complex.conjCLE : ℂ → ℂ) := by
    funext w
    simp [holoJet_five_conj]
  rw [he]
  refine h1.congr_fderiv ?_
  ext v
  simp [holoJet_five_conj, mul_comm]

/-- Joint smoothness of the slope of the jet. -/
private theorem contDiff_jet_slope (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => (jet p.1 p.2 n).a) := by
  induction n with
  | zero => simpa [jet] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℂ × ℂ => (1 : ℂ)))
  | succ n ih =>
    have hv : ContDiff ℝ ∞ (fun p : ℂ × ℂ => (jet p.1 p.2 n).v) := by
      simpa only [jet_value] using contDiff_iterate n
    simp only [jet]
    exact (contDiff_const.mul (Complex.conjCLE.contDiff.comp hv)).mul
      (Complex.conjCLE.contDiff.comp ih)

/-- The partial derivative in the second variable is the derivative of the slice. -/
private theorem fderiv_inr_of_slice {F : ℂ × ℂ → ℂ} {a w : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hF : DifferentiableAt ℝ F (a, w)) (hs : HasFDerivAt (fun w => F (a, w)) L w) (ξ : ℂ) :
    fderiv ℝ F (a, w) (0, ξ) = L ξ := by
  have h1 := hF.hasFDerivAt.comp w ((hasFDerivAt_const a w).prodMk (hasFDerivAt_id w))
  have heq := h1.unique hs
  simpa using congrArg (fun A : ℂ →L[ℝ] ℂ => A ξ) heq

/-! ### Jets of the tenth return at a fixed point of the fifth return -/

/-- Second-order composition rule for jets. -/
private theorem jet_b_add (c z : ℂ) (n m : ℕ) :
    (jet c z (n + m)).b = (jet c (jet c z n).v m).a * (conj : ℂ → ℂ)^[m] (jet c z n).b +
      (jet c (jet c z n).v m).b * ((conj : ℂ → ℂ)^[m] (jet c z n).a) ^ 2 := by
  induction m with
  | zero => simp [jet]
  | succ m ih =>
    have hv : (jet c z (n + m)).v = (jet c (jet c z n).v m).v := by
      simp only [jet_value]
      rw [Nat.add_comm n m, Function.iterate_add_apply]
    have ha := jet_slope_add c z n m
    rw [show n + (m + 1) = (n + m) + 1 by omega]
    simp only [jet, ih, hv, ha, Function.iterate_succ_apply', map_mul, map_add, map_pow]
    ring

private theorem deriv_ten_of_fixed {a w : ℂ} (h : (Tantibar a)^[5] w = w) :
    deriv ((Tantibar a)^[10]) w = (jet a w 5).a * conj (jet a w 5).a := by
  have hv : (jet a w 5).v = w := by simpa using h
  rw [deriv_ten, show (10 : ℕ) = 5 + 5 by rfl, jet_slope_add, hv]
  simp [Function.iterate_succ_apply]

private theorem deriv_deriv_ten_of_fixed {a w : ℂ} (h : (Tantibar a)^[5] w = w) :
    deriv (deriv ((Tantibar a)^[10])) w = 2 * ((jet a w 5).a * conj (jet a w 5).b +
      (jet a w 5).b * conj (jet a w 5).a ^ 2) := by
  have hv : (jet a w 5).v = w := by simpa using h
  rw [deriv_deriv_ten, show (10 : ℕ) = 5 + 5 by rfl, jet_b_add, hv]
  simp [Function.iterate_succ_apply]

/-- At a fixed point of the fifth return, `‖F_a'‖ = |μ|²`. -/
private theorem norm_deriv_ten_of_fixed {a w : ℂ} (h : (Tantibar a)^[5] w = w) :
    ‖deriv ((Tantibar a)^[10]) w‖ = ‖(jet a w 5).a‖ ^ 2 := by
  rw [deriv_ten_of_fixed h, norm_mul, Complex.norm_conj, sq]

/-! ### The fifth return as a function of parameter and point -/

/-- The fifth return as a function of parameter and point. -/
private noncomputable def G5 : ℂ × ℂ → ℂ := fun p => (Tantibar p.1)^[5] p.2

/-- The antiholomorphic multiplier of the fifth return. -/
private noncomputable def Mu : ℂ × ℂ → ℂ := fun p => (jet p.1 p.2 5).a

private lemma G5_contDiff : ContDiff ℝ ∞ G5 := contDiff_iterate 5

private lemma Mu_contDiff : ContDiff ℝ ∞ Mu := contDiff_jet_slope 5

private lemma fderiv_G5_apply (a w α ξ : ℂ) :
    fderiv ℝ G5 (a, w) (α, ξ) = fderiv ℝ G5 (a, w) (α, 0) + (jet a w 5).a * conj ξ := by
  have h : ((α, ξ) : ℂ × ℂ) = (α, 0) + (0, ξ) := by simp
  rw [h, map_add, fderiv_inr_of_slice (G5_contDiff.differentiable (by simp) (a, w))
    (hasFDerivAt_five a w)]
  simp

private lemma fderiv_Mu_apply (a w α ξ : ℂ) :
    fderiv ℝ Mu (a, w) (α, ξ) = fderiv ℝ Mu (a, w) (α, 0) + 2 * (jet a w 5).b * conj ξ := by
  have h : ((α, ξ) : ℂ × ℂ) = (α, 0) + (0, ξ) := by simp
  rw [h, map_add, fderiv_inr_of_slice (Mu_contDiff.differentiable (by simp) (a, w))
    (hasFDerivAt_five_slope a w)]
  simp

private lemma fderiv_G5_real_smul (p : ℂ × ℂ) (s : ℝ) (e : ℂ) :
    fderiv ℝ G5 p ((s : ℂ) * e, 0) = (s : ℂ) * fderiv ℝ G5 p (e, 0) := by
  have h : (((s : ℂ) * e, 0) : ℂ × ℂ) = s • (e, 0) := by simp [Complex.real_smul]
  rw [h, map_smul, Complex.real_smul]

/-- The parameter derivative of the tenth return at a fixed point of the fifth return:
`∂_a F = X + μ · conj X` with `X = ∂_a g`. -/
private lemma fderiv_param_ten {c z : ℂ} (hfix : (Tantibar c)^[5] z = z) (h : ℂ) :
    fderiv ℝ (fun b : ℂ => (Tantibar b)^[10] z) c h =
      fderiv ℝ G5 (c, z) (h, 0) + (jet c z 5).a * conj (fderiv ℝ G5 (c, z) (h, 0)) := by
  have hG : ∀ p, HasFDerivAt G5 (fderiv ℝ G5 p) p := fun p =>
    (G5_contDiff.differentiable (by simp) p).hasFDerivAt
  have hpt : G5 (c, z) = z := by simp [G5, hfix]
  have key : HasFDerivAt (fun b : ℂ => (Tantibar b)^[10] z)
      ((fderiv ℝ G5 (c, z)).comp ((ContinuousLinearMap.id ℝ ℂ).prod
        ((fderiv ℝ G5 (c, z)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)))) c := by
    have h1 := (hG (c, z)).comp c (hasFDerivAt_prodMk_left (𝕜 := ℝ) c z)
    have hin := (hasFDerivAt_id c).prodMk h1
    have hcomp := (hG (c, G5 (c, z))).comp c hin
    rw [hpt] at hcomp
    convert hcomp using 1
    funext b
    simp only [G5, Function.comp_apply, id]
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]
  rw [key.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.inl_apply]
  rw [fderiv_G5_apply]

/-! ### The frame at the base point -/

/-- Choice of the rotation `η` (a square root of the multiplier, oriented by the
quadratic coefficient) and of a transverse parameter direction `e`. -/
private lemma exists_frame {c z : ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (htr : fderiv ℝ (fun b : ℂ => (Tantibar b)^[10] z) c ≠ 0) :
    ∃ η e : ℂ, η ^ 2 = (jet c z 5).a ∧ conj η * η = 1 ∧
      0 < (conj η ^ 3 * (jet c z 5).b).re ∧
      0 < (conj η * fderiv ℝ G5 (c, z) (e, 0)).re := by
  set μ₀ := (jet c z 5).a with hμ₀
  set b₀ := (jet c z 5).b with hb₀
  have hμ : μ₀ * conj μ₀ = 1 := by rw [← deriv_ten_of_fixed hfix]; exact hd1
  obtain ⟨η₁, hη₁⟩ := IsAlgClosed.exists_pow_nat_eq μ₀ (by norm_num : 0 < 2)
  have hη₁n : conj η₁ * η₁ = 1 := by
    have h1 : Complex.normSq μ₀ = 1 := by
      rw [Complex.mul_conj] at hμ; exact_mod_cast hμ
    have h2 : Complex.normSq η₁ ^ 2 = 1 := by rw [← map_pow, hη₁, h1]
    have h3 : Complex.normSq η₁ = 1 := by nlinarith [Complex.normSq_nonneg η₁]
    rw [← Complex.normSq_eq_conj_mul_self, h3]; simp
  -- `F_c''(z) = 4 conj η Re (conj η ^ 3 b)`: orientation of `η`
  have hquad : ∀ η : ℂ, η ^ 2 = μ₀ → conj η * η = 1 → (conj η ^ 3 * b₀).re ≠ 0 := by
    intro η hη hηn hre
    apply hd2
    rw [deriv_deriv_ten_of_fixed hfix, ← hμ₀, ← hb₀, ← hη]
    have hid : η ^ 2 * conj b₀ + b₀ * conj (η ^ 2) ^ 2 =
        conj η * (2 * ((conj η ^ 3 * b₀).re : ℂ)) := by
      rw [Complex.re_eq_add_conj]
      simp only [map_mul, map_pow, Complex.conj_conj]
      linear_combination (-(η ^ 2 * conj b₀)) * hηn
    rw [hid, hre]
    simp
  obtain ⟨η, hη, hηn, hηpos⟩ : ∃ η : ℂ, η ^ 2 = μ₀ ∧ conj η * η = 1 ∧
      0 < (conj η ^ 3 * b₀).re := by
    rcases lt_or_gt_of_ne (hquad η₁ hη₁ hη₁n) with hneg | hpos
    · refine ⟨-η₁, by rw [neg_sq, hη₁], by rw [map_neg, neg_mul_neg, hη₁n], ?_⟩
      have : (conj (-η₁) ^ 3 * b₀).re = -(conj η₁ ^ 3 * b₀).re := by
        simp [map_neg, Odd.neg_pow (by decide : Odd 3)]
      rw [this]; linarith
    · exact ⟨η₁, hη₁, hη₁n, hpos⟩
  -- `∂_a F (c, z)[h] = 2 η Re (conj η X h)`: a transverse parameter direction
  have hX : ∀ h : ℂ, fderiv ℝ (fun b : ℂ => (Tantibar b)^[10] z) c h =
      η * (2 * ((conj η * fderiv ℝ G5 (c, z) (h, 0)).re : ℂ)) := by
    intro h
    rw [fderiv_param_ten hfix h, ← hμ₀, ← hη, Complex.re_eq_add_conj]
    simp only [map_mul, Complex.conj_conj]
    linear_combination (-(fderiv ℝ G5 (c, z) (h, 0))) * hηn
  obtain ⟨h, hh⟩ : ∃ h : ℂ, (conj η * fderiv ℝ G5 (c, z) (h, 0)).re ≠ 0 := by
    by_contra hall
    push Not at hall
    apply htr
    ext1 h
    rw [hX h, hall h]
    simp
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · refine ⟨η, -h, hη, hηn, hηpos, ?_⟩
    have : fderiv ℝ G5 (c, z) (-h, 0) = -fderiv ℝ G5 (c, z) (h, 0) := by
      rw [← map_neg]; simp
    rw [this, mul_neg, Complex.neg_re]; linarith
  · exact ⟨η, h, hη, hηn, hηpos, hpos⟩

/-! ### Charts and the implicit function theorem -/

/-- Linear part of the parameter chart `((t, x), (s, y)) ↦ (s + t i) e`. -/
private noncomputable def parL (e : ℂ) : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℂ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).smulRight e +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).smulRight (Complex.I * e)

private lemma parL_apply (e : ℂ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    parL e q = ((q.2.1 : ℂ) + (q.1.1 : ℂ) * Complex.I) * e := by
  simp [parL, Complex.real_smul]; ring

/-- Linear part of the dynamical chart `((t, x), (s, y)) ↦ (x + y i) η`. -/
private noncomputable def dynL (η : ℂ) : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℂ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).smulRight η +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).smulRight (Complex.I * η)

private lemma dynL_apply (η : ℂ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    dynL η q = ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I) * η := by
  simp [dynL, Complex.real_smul]; ring

/-- The fixed-point equation of the fifth return in the charts; the parameters of the
implicit function theorem are `(t, x)`, the unknowns are `(s, y)`. -/
private noncomputable def Xi (c z e η : ℂ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  G5 (c + parL e q, z + dynL η q) - (z + dynL η q)

private lemma hasFDerivAt_Xi (c z e η : ℂ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    HasFDerivAt (Xi c z e η)
      (fderiv ℝ G5 (c + parL e q, z + dynL η q) ∘L ((parL e).prod (dynL η)) - dynL η) q := by
  have hin : HasFDerivAt (fun q => (c + parL e q, z + dynL η q)) ((parL e).prod (dynL η)) q :=
    ((parL e).hasFDerivAt.const_add c).prodMk ((dynL η).hasFDerivAt.const_add z)
  have hd : DifferentiableAt ℝ G5 (c + parL e q, z + dynL η q) :=
    G5_contDiff.differentiable (by simp) _
  have hG : HasFDerivAt G5 (fderiv ℝ G5 (c + parL e q, z + dynL η q))
      ((fun q => (c + parL e q, z + dynL η q)) q) := hd.hasFDerivAt
  have h1 := HasFDerivAt.comp q hG hin
  have h2 := h1.sub ((dynL η).hasFDerivAt.const_add z)
  have hXi : Xi c z e η = fun q => G5 (c + parL e q, z + dynL η q) - (z + dynL η q) := by
    funext q; rfl
  rw [hXi]
  exact h2

private lemma contDiff_Xi (c z e η : ℂ) : ContDiff ℝ ∞ (Xi c z e η) :=
  (G5_contDiff.comp ((contDiff_const.add (parL e).contDiff).prodMk
    (contDiff_const.add (dynL η).contDiff))).sub (contDiff_const.add (dynL η).contDiff)

private lemma Xi_zero {c z e η : ℂ} (hfix : (Tantibar c)^[5] z = z) : Xi c z e η 0 = 0 := by
  simp [Xi, G5, hfix]

/-- The real-linear map `(s, y) ↦ s P - 2 y i η` is injective when `Re (η̄ P) ≠ 0`. -/
private lemma fold_kernel {s y : ℝ} {P η : ℂ} (hηn : conj η * η = 1)
    (hP : (conj η * P).re ≠ 0)
    (h : (s : ℂ) * P + η ^ 2 * conj ((y : ℂ) * Complex.I * η) - (y : ℂ) * Complex.I * η = 0) :
    s = 0 ∧ y = 0 := by
  have h1 : (s : ℂ) * (conj η * P) - 2 * (y : ℂ) * Complex.I = 0 := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at h
    linear_combination (conj η) * h + ((y : ℂ) * Complex.I * (conj η * η + 2)) * hηn
  generalize hQ : conj η * P = Q at h1 hP
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  rcases hre with hs | hs
  · subst hs
    simp at him
    exact ⟨rfl, by linarith⟩
  · exact absurd hs hP

/-- Invertibility of an injective real-linear map `ℝ² → ℂ`. -/
private lemma isInvertible_of_injective (f : ℝ × ℝ →L[ℝ] ℂ) (hf : Function.Injective f) :
    f.IsInvertible := by
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  refine ⟨(LinearMap.linearEquivOfInjective (f : ℝ × ℝ →ₗ[ℝ] ℂ) hf hdim).toContinuousLinearEquiv,
    ?_⟩
  exact ContinuousLinearMap.ext fun v => rfl

/-- The partial derivative of the chart equation in the unknowns `(s, y)`. -/
private lemma fderiv_Xi_inr (c z e η : ℂ) (s y : ℝ) :
    (fderiv ℝ (Xi c z e η) 0 ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) (s, y) =
      (s : ℂ) * fderiv ℝ G5 (c, z) (e, 0) + (jet c z 5).a * conj ((y : ℂ) * Complex.I * η) -
        (y : ℂ) * Complex.I * η := by
  rw [(hasFDerivAt_Xi c z e η 0).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inr_apply,
    sub_apply, ContinuousLinearMap.prod_apply, map_zero, add_zero,
    parL_apply, dynL_apply, Prod.fst_zero, Prod.snd_zero, Complex.ofReal_zero, zero_mul, zero_add]
  rw [fderiv_G5_apply, fderiv_G5_real_smul]

/-- The implicit function theorem for the chart equation. -/
private lemma ift_chart {c z e η : ℂ} (hfix : (Tantibar c)^[5] z = z)
    (hη : η ^ 2 = (jet c z 5).a) (hηn : conj η * η = 1)
    (he : 0 < (conj η * fderiv ℝ G5 (c, z) (e, 0)).re) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ψ 0 = 0 ∧ ContDiffAt ℝ ∞ ψ 0 ∧
      (∀ᶠ p in 𝓝 0, Xi c z e η (p, ψ p) = 0) ∧
      (∀ᶠ q in 𝓝 0, Xi c z e η q = 0 ↔ ψ q.1 = q.2) := by
  have hcd : ContDiffAt ℝ ∞ (Xi c z e η) 0 := (contDiff_Xi c z e η).contDiffAt
  have hinv : (fderiv ℝ (Xi c z e η) 0 ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)).IsInvertible := by
    apply isInvertible_of_injective
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨s, y⟩ hv
    rw [fderiv_Xi_inr, ← hη] at hv
    obtain ⟨rfl, rfl⟩ := fold_kernel hηn he.ne' hv
    rfl
  refine ⟨hcd.implicitFunction (by simp) hinv, ?_, hcd.contDiffAt_implicitFunction (by simp) hinv,
    ?_, ?_⟩
  · simpa using hcd.implicitFunction_apply_self (by simp) hinv
  · simpa [Xi_zero hfix] using hcd.eventually_apply_implicitFunction (by simp) hinv
  · simpa [Xi_zero hfix] using hcd.eventually_apply_eq_iff_implicitFunction (by simp) hinv

/-! ### Differentiating along the solution surface -/

/-- Differentiating the chart equation along the dynamical direction `x` of the
solution surface `(t, x) ↦ ((t, x), ψ (t, x))`. -/
private lemma curve_identity {c z e η : ℂ} {ψ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ p)
    (hzero : ∀ᶠ p' in 𝓝 p, Xi c z e η (p', ψ p') = 0) :
    ((fderiv ℝ ψ p (0, 1)).1 : ℂ) *
        fderiv ℝ G5 (c + parL e (p, ψ p), z + dynL η (p, ψ p)) (e, 0) +
      (jet (c + parL e (p, ψ p)) (z + dynL η (p, ψ p)) 5).a *
        conj ((1 + ((fderiv ℝ ψ p (0, 1)).2 : ℂ) * Complex.I) * η) -
      (1 + ((fderiv ℝ ψ p (0, 1)).2 : ℂ) * Complex.I) * η = 0 := by
  set v := fderiv ℝ ψ p (0, 1) with hv
  have hline : HasDerivAt (fun x' : ℝ => ((p.1, x') : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hψc : HasDerivAt (fun x' : ℝ => ψ (p.1, x')) v p.2 :=
    hψ.hasFDerivAt.comp_hasDerivAt_of_eq p.2 hline (Prod.mk.eta)
  have hγ : HasDerivAt (fun x' : ℝ => (((p.1, x') : ℝ × ℝ), ψ (p.1, x')))
      (((0, 1) : ℝ × ℝ), v) p.2 := hline.prodMk hψc
  have hcomp := (hasFDerivAt_Xi c z e η (p, ψ p)).comp_hasDerivAt_of_eq p.2 hγ
    (by simp)
  have hev : (fun x' : ℝ => Xi c z e η (((p.1, x') : ℝ × ℝ), ψ (p.1, x'))) =ᶠ[𝓝 p.2]
      fun _ => 0 := by
    have ht : Tendsto (fun x' : ℝ => ((p.1, x') : ℝ × ℝ)) (𝓝 p.2) (𝓝 p) := by
      have := hline.continuousAt.tendsto
      simpa using this
    exact ht.eventually hzero
  have h0 : HasDerivAt (fun x' : ℝ => Xi c z e η (((p.1, x') : ℝ × ℝ), ψ (p.1, x'))) 0 p.2 :=
    (hasDerivAt_const p.2 (0 : ℂ)).congr_of_eventuallyEq hev
  have huniq := hcomp.unique h0
  have hpar : parL e (((0, 1) : ℝ × ℝ), v) = (v.1 : ℂ) * e := by rw [parL_apply]; simp
  have hdyn : dynL η (((0, 1) : ℝ × ℝ), v) = (1 + (v.2 : ℂ) * Complex.I) * η := by
    rw [dynL_apply]; simp
  simp only [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply] at huniq
  rw [hpar, hdyn, fderiv_G5_apply, fderiv_G5_real_smul] at huniq
  exact huniq

/-- The rotated slope identity: `σ_x · D = 1 - |μ̂|²`. -/
private lemma rot_identity {σx Yx : ℝ} {P μ : ℂ}
    (h : (σx : ℂ) * P + μ * (1 - (Yx : ℂ) * Complex.I) - (1 + (Yx : ℂ) * Complex.I) = 0) :
    σx * (P * (conj μ + 1)).re = 1 - Complex.normSq μ := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at hre him
  simp only [Complex.mul_re, Complex.add_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.add_im, Complex.one_im, Complex.normSq_apply]
  linear_combination (μ.re + 1) * hre + μ.im * him

/-- The slope of the parameter along the solution surface: `σ_x · D = 1 - |μ|²`. -/
private lemma slope_identity {σx Yx : ℝ} {P μ η : ℂ} (hηn : conj η * η = 1)
    (h : (σx : ℂ) * P + μ * conj ((1 + (Yx : ℂ) * Complex.I) * η) -
      (1 + (Yx : ℂ) * Complex.I) * η = 0) :
    σx * ((conj η * P) * (conj (μ * conj η ^ 2) + 1)).re = 1 - ‖μ‖ ^ 2 := by
  have h' : (σx : ℂ) * (conj η * P) + (μ * conj η ^ 2) * (1 - (Yx : ℂ) * Complex.I) -
      (1 + (Yx : ℂ) * Complex.I) = 0 := by
    simp only [map_mul, map_add, map_one, Complex.conj_ofReal, Complex.conj_I] at h
    linear_combination (conj η) * h + (1 + (Yx : ℂ) * Complex.I) * hηn
  rw [rot_identity h']
  have hn : Complex.normSq η = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self] at hηn
    exact_mod_cast hηn
  rw [map_mul, map_pow, Complex.normSq_conj, hn, one_pow, mul_one, Complex.sq_norm]

/-- The solution surface, differentiated along the dynamical direction `x`. -/
private lemma surface_hasDerivAt {c z e η : ℂ} {ψ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ p) :
    HasDerivAt (fun x' : ℝ => ((c + parL e (((p.1, x') : ℝ × ℝ), ψ (p.1, x')),
        z + dynL η (((p.1, x') : ℝ × ℝ), ψ (p.1, x'))) : ℂ × ℂ))
      (((fderiv ℝ ψ p (0, 1)).1 : ℂ) * e,
        (1 + ((fderiv ℝ ψ p (0, 1)).2 : ℂ) * Complex.I) * η) p.2 := by
  set v := fderiv ℝ ψ p (0, 1) with hv
  have hline : HasDerivAt (fun x' : ℝ => ((p.1, x') : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hψc : HasDerivAt (fun x' : ℝ => ψ (p.1, x')) v p.2 :=
    hψ.hasFDerivAt.comp_hasDerivAt_of_eq p.2 hline (Prod.mk.eta)
  have hγ : HasDerivAt (fun x' : ℝ => (((p.1, x') : ℝ × ℝ), ψ (p.1, x')))
      (((0, 1) : ℝ × ℝ), v) p.2 := hline.prodMk hψc
  have h1 := ((parL e).hasFDerivAt.comp_hasDerivAt p.2 hγ).const_add c
  have h2 := ((dynL η).hasFDerivAt.comp_hasDerivAt p.2 hγ).const_add z
  have hpar : parL e (((0, 1) : ℝ × ℝ), v) = (v.1 : ℂ) * e := by rw [parL_apply]; simp
  have hdyn : dynL η (((0, 1) : ℝ × ℝ), v) = (1 + (v.2 : ℂ) * Complex.I) * η := by
    rw [dynL_apply]; simp
  rw [hpar] at h1
  rw [hdyn] at h2
  exact h1.prodMk h2

/-- At the base point the solution surface is tangent to the kernel direction `η`. -/
private lemma base_slope {c z e η : ℂ} {ψ : ℝ × ℝ → ℝ × ℝ}
    (hη : η ^ 2 = (jet c z 5).a) (hηn : conj η * η = 1)
    (he : 0 < (conj η * fderiv ℝ G5 (c, z) (e, 0)).re)
    (hψ0 : ψ 0 = 0) (hψ : DifferentiableAt ℝ ψ 0)
    (hzero : ∀ᶠ p' in 𝓝 0, Xi c z e η (p', ψ p') = 0) :
    fderiv ℝ ψ 0 (0, 1) = 0 := by
  have h := curve_identity (p := 0) hψ hzero
  set v := fderiv ℝ ψ 0 (0, 1) with hv
  have hpt : c + parL e ((0 : ℝ × ℝ), ψ 0) = c ∧ z + dynL η ((0 : ℝ × ℝ), ψ 0) = z := by
    rw [hψ0, Prod.mk_zero_zero, map_zero, map_zero, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  rw [hpt.1, hpt.2, ← hη] at h
  have h' : (v.1 : ℂ) * fderiv ℝ G5 (c, z) (e, 0) +
      η ^ 2 * conj ((v.2 : ℂ) * Complex.I * η) - (v.2 : ℂ) * Complex.I * η = 0 := by
    simp only [map_mul, map_add, map_one, Complex.conj_ofReal, Complex.conj_I] at h ⊢
    linear_combination h - η * hηn
  obtain ⟨h1, h2⟩ := fold_kernel hηn he.ne' h'
  exact Prod.ext h1 h2

/-- The squared multiplier along the solution surface through the base point has
derivative `4 Re (conj η ^ 3 b)` in the dynamical direction (the fold is nondegenerate). -/
private lemma base_multiplier_deriv {c z e η : ℂ} {ψ : ℝ × ℝ → ℝ × ℝ}
    (hη : η ^ 2 = (jet c z 5).a)
    (hψ0 : ψ 0 = 0) (hψ : DifferentiableAt ℝ ψ 0) (hv : fderiv ℝ ψ 0 (0, 1) = 0) :
    HasDerivAt (fun x : ℝ => ‖Mu (c + parL e ((((0 : ℝ), x) : ℝ × ℝ), ψ (0, x)),
        z + dynL η ((((0 : ℝ), x) : ℝ × ℝ), ψ (0, x)))‖ ^ 2)
      (4 * (conj η ^ 3 * (jet c z 5).b).re) 0 := by
  have hcurve := surface_hasDerivAt (c := c) (z := z) (e := e) (η := η) (p := 0) hψ
  rw [hv] at hcurve
  simp only [Prod.fst_zero, Prod.snd_zero, Complex.ofReal_zero, zero_mul, add_zero, one_mul]
    at hcurve
  have hpt : ((c + parL e ((((0 : ℝ), (0 : ℝ)) : ℝ × ℝ), ψ (0, 0)),
      z + dynL η ((((0 : ℝ), (0 : ℝ)) : ℝ × ℝ), ψ (0, 0))) : ℂ × ℂ) = (c, z) := by
    rw [Prod.mk_zero_zero, hψ0, Prod.mk_zero_zero, map_zero, map_zero, add_zero, add_zero]
  have hMu := (Mu_contDiff.differentiable (by simp) (c, z)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hcurve hpt.symm
  have hnorm := hMu.norm_sq
  convert hnorm using 1
  · rfl
  rw [fderiv_Mu_apply, Function.comp_apply, hpt]
  have h0 : fderiv ℝ Mu (c, z) (0, 0) = 0 := by rw [Prod.mk_zero_zero, map_zero]
  rw [h0, zero_add, Complex.inner]
  simp only [Mu]
  rw [← hη]
  simp only [map_pow]
  have : (2 * (jet c z 5).b * conj η * conj η ^ 2) = 2 * (conj η ^ 3 * (jet c z 5).b) := by ring
  rw [this]
  generalize conj η ^ 3 * (jet c z 5).b = W
  simp [Complex.mul_re]
  ring

/-! ### The real-variable fold -/

/-- Real-variable core of the fold argument. On a box, `σ (t, ·)` increases where `m < 1`
and decreases where `m > 1`, and `m (t, ·)` is strictly increasing with `m (0, 0) = 1`. Then
for `(t, x)` near `0`, `σ (t, x)` is a limit of values `σ (t, x₁)` with `m (t, x₁) < 1`. -/
private theorem fold_core {σ m σx : ℝ × ℝ → ℝ} {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hσc : ∀ t x, |t| ≤ τ → |x| ≤ δ → ContinuousAt σ (t, x))
    (hmc : ∀ t x, |t| ≤ τ → |x| ≤ δ → ContinuousAt m (t, x))
    (hσd : ∀ t x, |t| ≤ τ → |x| ≤ δ → HasDerivAt (fun x' => σ (t, x')) (σx (t, x)) x)
    (hpos : ∀ t x, |t| ≤ τ → |x| ≤ δ → m (t, x) < 1 → 0 < σx (t, x))
    (hneg : ∀ t x, |t| ≤ τ → |x| ≤ δ → 1 < m (t, x) → σx (t, x) < 0)
    (hmono : ∀ t, |t| ≤ τ → StrictMonoOn (fun x => m (t, x)) (Icc (-δ) δ))
    (hm0 : m (0, 0) = 1) :
    ∃ κ > 0, ∀ t x, |t| < κ → |x| < κ → ∀ ε > 0,
      ∃ x₁, |x₁| < δ ∧ m (t, x₁) < 1 ∧ |σ (t, x₁) - σ (t, x)| < ε := by
  have hIcc : ∀ x, x ∈ Icc (-δ) δ ↔ |x| ≤ δ := fun x => abs_le.symm
  have hσslice : ∀ t, |t| ≤ τ → ContinuousOn (fun x => σ (t, x)) (Icc (-δ) δ) := by
    intro t ht x hx
    exact (hσd t x ht ((hIcc x).1 hx)).continuousAt.continuousWithinAt
  have hmslice : ∀ t, |t| ≤ τ → ContinuousOn (fun x => m (t, x)) (Icc (-δ) δ) := by
    intro t ht x hx
    exact ((hmc t x ht ((hIcc x).1 hx)).comp_of_eq
      (continuous_const.prodMk continuous_id).continuousAt rfl).continuousWithinAt
  have hinc : ∀ t, |t| ≤ τ → ∀ a b, -δ ≤ a → b ≤ δ → (∀ x ∈ Ioo a b, m (t, x) < 1) →
      StrictMonoOn (fun x => σ (t, x)) (Icc a b) := by
    intro t ht a b ha hb hm
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    · exact (hσslice t ht).mono (Icc_subset_Icc ha hb)
    · intro x hx
      rw [interior_Icc] at hx
      have hxd : |x| ≤ δ := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [(hσd t x ht hxd).deriv]
      exact hpos t x ht hxd (hm x hx)
  have hdec : ∀ t, |t| ≤ τ → ∀ a b, -δ ≤ a → b ≤ δ → (∀ x ∈ Ioo a b, 1 < m (t, x)) →
      StrictAntiOn (fun x => σ (t, x)) (Icc a b) := by
    intro t ht a b ha hb hm
    apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    · exact (hσslice t ht).mono (Icc_subset_Icc ha hb)
    · intro x hx
      rw [interior_Icc] at hx
      have hxd : |x| ≤ δ := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [(hσd t x ht hxd).deriv]
      exact hneg t x ht hxd (hm x hx)
  have h0 : |(0:ℝ)| ≤ τ := by simp [hτ.le]
  have hδm : |(-δ)| ≤ δ := by rw [abs_neg, abs_of_pos hδ]
  have hδp : |δ| ≤ δ := by rw [abs_of_pos hδ]
  have hmem0 : (0:ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
  have hmemm : (-δ) ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hmemp : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have hmδ : m (0, -δ) < 1 := by
    have := hmono 0 h0 hmemm hmem0 (by linarith)
    simpa [hm0] using this
  have hmδ' : 1 < m (0, δ) := by
    have := hmono 0 h0 hmem0 hmemp hδ
    simpa [hm0] using this
  have hσlt : σ (0, -δ) < σ (0, 0) := by
    have hmon := hinc 0 h0 (-δ) 0 le_rfl hδ.le (fun x hx => by
      have := hmono 0 h0 ⟨hx.1.le, by linarith [hx.2]⟩ hmem0 hx.2
      simpa [hm0] using this)
    exact hmon (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  set g := σ (0, 0) - σ (0, -δ) with hg_def
  have hg : 0 < g := by linarith
  have hfst : Continuous (fun p : ℝ × ℝ => ((p.1, -δ) : ℝ × ℝ)) :=
    continuous_fst.prodMk continuous_const
  have hfst' : Continuous (fun p : ℝ × ℝ => ((p.1, δ) : ℝ × ℝ)) :=
    continuous_fst.prodMk continuous_const
  have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), m (p.1, -δ) < 1 :=
    ((hmc 0 (-δ) h0 hδm).comp_of_eq hfst.continuousAt rfl).eventually_lt_const hmδ
  have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), 1 < m (p.1, δ) :=
    ((hmc 0 δ h0 hδp).comp_of_eq hfst'.continuousAt rfl).eventually_const_lt hmδ'
  have e3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), σ (p.1, -δ) < σ (0, -δ) + g / 2 :=
    ((hσc 0 (-δ) h0 hδm).comp_of_eq hfst.continuousAt rfl).eventually_lt_const
      (show σ (0, -δ) < σ (0, -δ) + g / 2 by linarith)
  have e4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), σ (0, 0) - g / 2 < σ p :=
    (hσc 0 0 h0 (by simp [hδ.le])).eventually_const_lt (by linarith)
  obtain ⟨κ₀, hκ₀, hball⟩ := Metric.eventually_nhds_iff.1 (((e1.and e2).and e3).and e4)
  refine ⟨min κ₀ (min τ δ), lt_min hκ₀ (lt_min hτ hδ), ?_⟩
  intro t x ht hx ε hε
  have htκ : |t| < κ₀ := ht.trans_le (min_le_left _ _)
  have hxκ : |x| < κ₀ := hx.trans_le (min_le_left _ _)
  have htτ : |t| ≤ τ := (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hxδ : |x| < δ := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdist : dist ((t, x) : ℝ × ℝ) (0, 0) < κ₀ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt htκ hxκ
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hball hdist
  simp only at h1 h2 h3 h4
  by_cases hlt : m (t, x) < 1
  · exact ⟨x, hxδ, hlt, by simpa using hε⟩
  replace hlt := not_lt.1 hlt
  have hxI : x ∈ Icc (-δ) δ := (hIcc x).2 hxδ.le
  -- the fold point `xs` on the slice
  obtain ⟨xs, hxs, hmxs⟩ : ∃ xs ∈ Icc (-δ) δ, m (t, xs) = 1 := by
    have := intermediate_value_Icc (by linarith : -δ ≤ δ) (hmslice t htτ)
    exact this ⟨h1.le, h2.le⟩
  have hxs_lt : xs < δ := lt_of_le_of_ne hxs.2 (by rintro rfl; linarith)
  have hxs_gt : -δ < xs := lt_of_le_of_ne hxs.1 (by rintro rfl; linarith)
  have hxs_le : xs ≤ x := by
    by_contra hc
    replace hc := not_le.1 hc
    have := hmono t htτ hxI hxs hc
    simp only at this
    linarith
  have hleft : ∀ y ∈ Icc (-δ) δ, y < xs → m (t, y) < 1 := by
    intro y hy hyx
    have := hmono t htτ hy hxs hyx
    simpa [hmxs] using this
  have hright : ∀ y ∈ Icc (-δ) δ, xs < y → 1 < m (t, y) := by
    intro y hy hyx
    have := hmono t htτ hxs hy hyx
    simpa [hmxs] using this
  rcases eq_or_lt_of_le hxs_le with hxeq | hxgt
  · -- parabolic slice point: approximate from the attracting side
    subst hxeq
    have hcont : ContinuousAt (fun y => σ (t, y)) xs :=
      (hσd t xs htτ hxδ.le).continuousAt
    obtain ⟨θ, hθ, hθball⟩ := Metric.continuousAt_iff.1 hcont ε hε
    set x₁ := xs - min (θ / 2) ((xs + δ) / 2) with hx₁
    have hmin_pos : 0 < min (θ / 2) ((xs + δ) / 2) := lt_min (by linarith) (by linarith)
    have hx₁lt : x₁ < xs := by linarith
    have hx₁gt : -δ < x₁ := by
      have := min_le_right (θ / 2) ((xs + δ) / 2)
      linarith
    have hx₁I : x₁ ∈ Icc (-δ) δ := ⟨hx₁gt.le, by linarith⟩
    refine ⟨x₁, abs_lt.2 ⟨hx₁gt, by linarith⟩, hleft x₁ hx₁I hx₁lt, ?_⟩
    have hd : dist x₁ xs < θ := by
      rw [Real.dist_eq, abs_lt]
      have := min_le_left (θ / 2) ((xs + δ) / 2)
      constructor <;> linarith
    have := hθball hd
    rwa [Real.dist_eq] at this
  · -- repelling slice point: its partner on the attracting side
    have hσx_lt : σ (t, x) < σ (t, xs) := by
      have hanti := hdec t htτ xs x hxs.1 hxI.2 (fun y hy => hright y
        ⟨by linarith [hy.1, hxs.1], by linarith [hy.2, hxI.2]⟩ hy.1)
      exact hanti (left_mem_Icc.2 hxgt.le) (right_mem_Icc.2 hxgt.le) hxgt
    have hσδ_lt : σ (t, -δ) < σ (t, x) := by linarith
    obtain ⟨x₁, hx₁, hσx₁⟩ : ∃ x₁ ∈ Icc (-δ) xs, σ (t, x₁) = σ (t, x) := by
      have := intermediate_value_Icc hxs.1
        ((hσslice t htτ).mono (Icc_subset_Icc le_rfl hxs.2))
      exact this ⟨hσδ_lt.le, hσx_lt.le⟩
    have hx₁ne : x₁ ≠ xs := by
      rintro rfl
      linarith
    have hx₁ne' : x₁ ≠ -δ := by
      rintro rfl
      linarith
    have hx₁lt : x₁ < xs := lt_of_le_of_ne hx₁.2 hx₁ne
    have hx₁gt : -δ < x₁ := lt_of_le_of_ne hx₁.1 (Ne.symm hx₁ne')
    refine ⟨x₁, abs_lt.2 ⟨hx₁gt, by linarith⟩,
      hleft x₁ ⟨hx₁.1, by linarith⟩ hx₁lt, ?_⟩
    rw [hσx₁, sub_self, abs_zero]
    exact hε

/-- Slices of a differentiable function of two real variables. -/
private lemma hasDerivAt_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {t x : ℝ} (hf : DifferentiableAt ℝ f (t, x)) :
    HasDerivAt (fun x' => f (t, x')) (fderiv ℝ f (t, x) (0, 1)) x :=
  hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

/-! ### The fold closure statement -/

/-- At a simple parabolic fixed point `z` of the fifth return `g_c` with a transverse parameter
unfolding, every parameter near `c` with a `g_a`-fixed point near `z` is a limit of parameters
having an attracting `g_a`-fixed point near `z`. -/
theorem fold_closure {c z : ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (htr : fderiv ℝ (fun b : ℂ => (Tantibar b)^[10] z) c ≠ 0) :
    ∀ ρ : ℝ, 0 < ρ → ∃ ε : ℝ, 0 < ε ∧ ∀ a w : ℂ, dist a c < ε → dist w z < ε →
      (Tantibar a)^[5] w = w →
      a ∈ closure {a' : ℂ | dist a' c < ρ ∧ ∃ w' : ℂ, dist w' z < ρ ∧
        (Tantibar a')^[5] w' = w' ∧ ‖deriv ((Tantibar a')^[10]) w'‖ < 1} := by
  intro ρ hρ
  obtain ⟨η, e, hη, hηn, hηpos, hepos⟩ := exists_frame hfix hd1 hd2 htr
  obtain ⟨ψ, hψ0, hψc, hψzero, hψuniq⟩ := ift_chart hfix hη hηn hepos
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [Prod.mk_zero_zero, map_zero, mul_zero, Complex.zero_re] at hepos
    exact lt_irrefl _ hepos
  -- the solution surface `S`, the squared multiplier `m` and the denominator `Dq` along it
  set S : ℝ × ℝ → ℂ × ℂ := fun p => (c + parL e (p, ψ p), z + dynL η (p, ψ p)) with hS
  set m : ℝ × ℝ → ℝ := fun p => ‖Mu (S p)‖ ^ 2 with hm
  set Dq : ℂ × ℂ → ℝ := fun q =>
    ((conj η * fderiv ℝ G5 q (e, 0)) * (conj (Mu q * conj η ^ 2) + 1)).re with hDq
  have hψd0 : DifferentiableAt ℝ ψ 0 := hψc.differentiableAt (by simp)
  have hS0 : S 0 = (c, z) := by
    simp only [hS, hψ0, Prod.mk_zero_zero, map_zero, add_zero]
  have hScd : ContDiffAt ℝ ∞ S 0 := by
    have hin : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p, ψ p)) 0 := contDiffAt_id.prodMk hψc
    exact (contDiffAt_const.add ((parL e).contDiff.contDiffAt.comp 0 hin)).prodMk
      (contDiffAt_const.add ((dynL η).contDiff.contDiffAt.comp 0 hin))
  have hmcd : ContDiffAt ℝ ∞ m 0 :=
    (contDiff_norm_sq ℝ).contDiffAt.comp 0 (Mu_contDiff.contDiffAt.comp 0 hScd)
  -- facts near the base point
  have hev_diff : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ ψ p :=
    ((hψc.of_le (by simp : ((1 : ℕ) : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun p hp => hp.differentiableAt (by simp)
  have hev_m : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ m p :=
    ((hmcd.of_le (by simp : ((1 : ℕ) : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun p hp => hp.differentiableAt (by simp)
  have hmx0 : 0 < fderiv ℝ m 0 (0, 1) := by
    have hv := base_slope hη hηn hepos hψ0 hψd0 hψzero
    have h1 := base_multiplier_deriv (e := e) hη hψ0 hψd0 hv
    have h2 := hasDerivAt_slice (t := 0) (x := 0)
      (by rw [Prod.mk_zero_zero]; exact hmcd.differentiableAt (by simp))
    rw [Prod.mk_zero_zero] at h2
    rw [h2.unique h1]
    linarith
  have hev_mx : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), 0 < fderiv ℝ m p (0, 1) :=
    ((hmcd.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).eventually_const_lt hmx0
  have hD0 : 0 < Dq (S 0) := by
    rw [hS0]
    simp only [hDq, Mu]
    rw [← hη]
    have h1 : conj (η ^ 2 * conj η ^ 2) + 1 = 2 := by
      simp only [map_mul, map_pow, Complex.conj_conj]
      linear_combination (conj η * η + 1) * hηn
    rw [h1]
    have : (conj η * fderiv ℝ G5 (c, z) (e, 0) * 2).re =
        2 * (conj η * fderiv ℝ G5 (c, z) (e, 0)).re := by
      generalize conj η * fderiv ℝ G5 (c, z) (e, 0) = W
      simp [Complex.mul_re]; ring
    rw [this]
    linarith
  have hDcont : Continuous Dq := by
    have hP : Continuous fun q : ℂ × ℂ => fderiv ℝ G5 q (e, 0) :=
      (G5_contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    exact Complex.continuous_re.comp ((continuous_const.mul hP).mul
      ((Complex.continuous_conj.comp (Mu_contDiff.continuous.mul continuous_const)).add
        continuous_const))
  have hev_D : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), 0 < Dq (S p) :=
    (hDcont.continuousAt.comp hScd.continuousAt).eventually_const_lt hD0
  have hev_ρ : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), dist (S p).1 c < ρ ∧ dist (S p).2 z < ρ := by
    have h1 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), dist (S p).1 c < ρ := by
      have hc : ContinuousAt (fun p => dist (S p).1 c) 0 :=
        (continuous_fst.continuousAt.comp hScd.continuousAt).dist continuousAt_const
      refine hc.eventually_lt_const ?_
      simp [hS0, hρ]
    have h2 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), dist (S p).2 z < ρ := by
      have hc : ContinuousAt (fun p => dist (S p).2 z) 0 :=
        (continuous_snd.continuousAt.comp hScd.continuousAt).dist continuousAt_const
      refine hc.eventually_lt_const ?_
      simp [hS0, hρ]
    exact h1.and h2
  have hev_zero := hψzero.eventually_nhds
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1
    (hev_diff.and (hev_m.and (hev_mx.and (hev_D.and (hev_ρ.and hev_zero)))))
  -- the box `|t|, |x| ≤ τ` on which the fold analysis takes place
  set τ := r₀ / 2 with hτ_def
  have hτ : 0 < τ := by positivity
  have hbox : ∀ t x : ℝ, |t| ≤ τ → |x| ≤ τ → dist ((t, x) : ℝ × ℝ) 0 < r₀ := by
    intro t x ht hx
    rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq, sub_zero,
      sub_zero]
    exact max_lt (by linarith) (by linarith)
  have hB : ∀ t x : ℝ, |t| ≤ τ → |x| ≤ τ →
      DifferentiableAt ℝ ψ (t, x) ∧ DifferentiableAt ℝ m (t, x) ∧
      0 < fderiv ℝ m (t, x) (0, 1) ∧ 0 < Dq (S (t, x)) ∧
      (dist (S (t, x)).1 c < ρ ∧ dist (S (t, x)).2 z < ρ) ∧
      ∀ᶠ p' in 𝓝 (t, x), Xi c z e η (p', ψ p') = 0 :=
    fun t x ht hx => hball (hbox t x ht hx)
  have hslope : ∀ t x : ℝ, |t| ≤ τ → |x| ≤ τ →
      (fderiv ℝ ψ (t, x) (0, 1)).1 * Dq (S (t, x)) = 1 - m (t, x) := by
    intro t x ht hx
    obtain ⟨hψd, -, -, -, -, hz⟩ := hB t x ht hx
    exact slope_identity hηn (curve_identity hψd hz)
  have hσc : ∀ t x : ℝ, |t| ≤ τ → |x| ≤ τ → ContinuousAt (fun p => (ψ p).1) (t, x) :=
    fun t x ht hx => (hB t x ht hx).1.continuousAt.fst
  have hmc : ∀ t x : ℝ, |t| ≤ τ → |x| ≤ τ → ContinuousAt m (t, x) :=
    fun t x ht hx => (hB t x ht hx).2.1.continuousAt
  have hσd : ∀ t x : ℝ, |t| ≤ τ → |x| ≤ τ →
      HasDerivAt (fun x' => (ψ (t, x')).1) ((fderiv ℝ ψ (t, x) (0, 1)).1) x :=
    fun t x ht hx => by
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := ψ (t, x))).comp_hasDerivAt x
        (hasDerivAt_slice (hB t x ht hx).1)
      exact h
  have hpos : ∀ t x : ℝ, |t| ≤ τ → |x| ≤ τ → m (t, x) < 1 →
      0 < (fderiv ℝ ψ (t, x) (0, 1)).1 := by
    intro t x ht hx hm1
    have h1 := hslope t x ht hx
    have h2 := (hB t x ht hx).2.2.2.1
    by_contra hc
    have : (fderiv ℝ ψ (t, x) (0, 1)).1 * Dq (S (t, x)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) h2.le
    linarith
  have hneg : ∀ t x : ℝ, |t| ≤ τ → |x| ≤ τ → 1 < m (t, x) →
      (fderiv ℝ ψ (t, x) (0, 1)).1 < 0 := by
    intro t x ht hx hm1
    have h1 := hslope t x ht hx
    have h2 := (hB t x ht hx).2.2.2.1
    by_contra hc
    have : 0 ≤ (fderiv ℝ ψ (t, x) (0, 1)).1 * Dq (S (t, x)) :=
      mul_nonneg (not_lt.1 hc) h2.le
    linarith
  have hmono : ∀ t : ℝ, |t| ≤ τ → StrictMonoOn (fun x => m (t, x)) (Icc (-τ) τ) := by
    intro t ht
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      exact (hasDerivAt_slice (hB t x ht (abs_le.2 hx)).2.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxa : |x| ≤ τ := abs_le.2 ⟨hx.1.le, hx.2.le⟩
      rw [(hasDerivAt_slice (hB t x ht hxa).2.1).deriv]
      exact (hB t x ht hxa).2.2.1
  have hm0 : m (0, 0) = 1 := by
    have h := norm_deriv_ten_of_fixed hfix
    rw [hd1, norm_one] at h
    simp only [hm, Prod.mk_zero_zero, hS0, Mu]
    exact h.symm
  obtain ⟨κ, hκ, hfold⟩ := fold_core (σ := fun p => (ψ p).1) (m := m)
    (σx := fun p => (fderiv ℝ ψ p (0, 1)).1) hτ hτ hσc hmc hσd hpos hneg hmono hm0
  -- coordinates of a root near the base point
  set Φ : ℂ × ℂ → (ℝ × ℝ) × (ℝ × ℝ) := fun q =>
    (((((q.1 - c) / e).im, (conj η * (q.2 - z)).re) : ℝ × ℝ),
      ((((q.1 - c) / e).re, (conj η * (q.2 - z)).im) : ℝ × ℝ)) with hΦ
  have hΦc : Continuous Φ := by fun_prop
  have hΦ0 : Φ (c, z) = 0 := by simp [hΦ]
  have hΦpar : ∀ q : ℂ × ℂ, c + parL e (Φ q) = q.1 := by
    intro q
    rw [parL_apply]
    simp only [hΦ]
    rw [Complex.re_add_im, div_mul_cancel₀ _ he0]
    ring
  have hΦdyn : ∀ q : ℂ × ℂ, z + dynL η (Φ q) = q.2 := by
    intro q
    rw [dynL_apply]
    simp only [hΦ]
    rw [Complex.re_add_im]
    linear_combination (q.2 - z) * hηn
  have hΦt : Tendsto Φ (𝓝 (c, z)) (𝓝 0) := by
    have := hΦc.continuousAt (x := (c, z))
    rwa [ContinuousAt, hΦ0] at this
  have hκ' : 0 < min κ τ := lt_min hκ hτ
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1
    ((hΦt.eventually hψuniq).and (hΦt.eventually (Metric.ball_mem_nhds 0 hκ')))
  refine ⟨ε, hε, ?_⟩
  intro a w ha hw hfixaw
  have hd : dist ((a, w) : ℂ × ℂ) (c, z) < ε := by
    rw [Prod.dist_eq]; exact max_lt ha hw
  obtain ⟨huniq, hsmall⟩ := hεball hd
  -- the root lies on the solution surface
  have hXi : Xi c z e η (Φ (a, w)) = 0 := by
    simp only [Xi]
    rw [hΦpar, hΦdyn]
    simp [G5, hfixaw]
  have hψq := huniq.1 hXi
  set t := (Φ (a, w)).1.1 with ht_def
  set x := (Φ (a, w)).1.2 with hx_def
  have hq1 : (Φ (a, w)).1 = (t, x) := rfl
  have hSq : S (t, x) = (a, w) := by
    simp only [hS]
    rw [← hq1, hψq, hΦpar, hΦdyn]
  have hsmall' : dist (t, x) (0 : ℝ × ℝ) < min κ τ := by
    rw [Prod.dist_eq] at hsmall
    rw [← hq1]
    exact lt_of_le_of_lt (le_max_left _ _) hsmall
  rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq, sub_zero,
    sub_zero] at hsmall'
  have htκ : |t| < κ := (le_max_left _ _).trans_lt (hsmall'.trans_le (min_le_left _ _))
  have hxκ : |x| < κ := (le_max_right _ _).trans_lt (hsmall'.trans_le (min_le_left _ _))
  have htτ : |t| ≤ τ := ((le_max_left _ _).trans_lt (hsmall'.trans_le (min_le_right _ _))).le
  -- approximation by attracting parameters along the slice `t`
  rw [Metric.mem_closure_iff]
  intro ε' hε'
  obtain ⟨x₁, hx₁, hm₁, hσ₁⟩ := hfold t x htκ hxκ (ε' / (‖e‖ + 1)) (by positivity)
  obtain ⟨-, -, -, -, ⟨hρ1, hρ2⟩, hz1⟩ := hB t x₁ htτ hx₁.le
  have hfix1 : (Tantibar (S (t, x₁)).1)^[5] (S (t, x₁)).2 = (S (t, x₁)).2 :=
    sub_eq_zero.mp hz1.self_of_nhds
  refine ⟨(S (t, x₁)).1, ⟨hρ1, (S (t, x₁)).2, hρ2, hfix1, ?_⟩, ?_⟩
  · rw [norm_deriv_ten_of_fixed hfix1]
    exact hm₁
  · have ha' : a = (S (t, x)).1 := by rw [hSq]
    have hab : a - (S (t, x₁)).1 = (((ψ (t, x)).1 - (ψ (t, x₁)).1 : ℝ) : ℂ) * e := by
      rw [ha']
      simp only [hS, parL_apply]
      push_cast
      ring
    rw [dist_eq_norm, hab, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have he1 : 0 < ‖e‖ + 1 := by positivity
    calc |(ψ (t, x₁)).1 - (ψ (t, x)).1| * ‖e‖
        ≤ |(ψ (t, x₁)).1 - (ψ (t, x)).1| * (‖e‖ + 1) := by
          gcongr; linarith
      _ < ε' / (‖e‖ + 1) * (‖e‖ + 1) := mul_lt_mul_of_pos_right hσ₁ he1
      _ = ε' := div_mul_cancel₀ _ he1.ne'

end Submission.Obl.simple_parabolic_five_component_gate
