import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p6coaxal.similarity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p6coaxal__similarity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p6coaxal__similarity/`
belong to this obligation.
-/

namespace Submission.Obl.p6coaxal__similarity

open scoped Matrix

noncomputable abbrev W : ℂ := Complex.exp ((2 * Real.pi / 3) * Complex.I)

lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1/2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
  rw [Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
  rw [Real.sin_pi_sub, Real.sin_pi_div_three]

lemma W_eq : W = ((-1/2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  unfold W
  have h : (2 * (Real.pi : ℂ) / 3) * Complex.I = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I, cos_two_pi_div_three, sin_two_pi_div_three]

lemma W_sq : W ^ 2 = ((-1/2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [W_eq, pow_two]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · simp [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma norm_sq_W_sub_one : ‖W - 1‖ ^ 2 = 3 := by
  rw [Complex.sq_norm, Complex.normSq_apply, W_eq]
  simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma norm_sq_W_sq_sub_one : ‖W ^ 2 - 1‖ ^ 2 = 3 := by
  rw [Complex.sq_norm, Complex.normSq_apply, W_sq]
  simp [Complex.sub_re, Complex.sub_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma norm_sq_W_sub_W_sq : ‖W - W ^ 2‖ ^ 2 = 3 := by
  rw [W_sq, W_eq]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]

lemma inner_W : inner ℝ (W - 1) (W ^ 2 - 1) = 3/2 := by
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  have hsub : (W - 1) - (W ^ 2 - 1) = W - W ^ 2 := by ring
  rw [hsub]
  nlinarith [norm_sq_W_sub_one, norm_sq_W_sq_sub_one, norm_sq_W_sub_W_sq]

lemma norm_sq_smul_add_of {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) (a b s : ℝ) (hx : ‖x‖ = s) (hy : ‖y‖ = s) (hxy : inner ℝ x y = s^2/2) :
    ‖a • x + b • y‖ ^ 2 = s^2 * (a^2 + a*b + b^2) := by
  rw [norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, hx, hy, hxy]
  simp only [Real.norm_eq_abs]
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  ring

def idx : Fin 2 → {x : Fin 3 // x ≠ 0}
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩

lemma idx_injective : Function.Injective idx := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [idx]

lemma linind {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (A B C : P) (hABC : AffineIndependent ℝ ![A, B, C]) :
    LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
  have h := (affineIndependent_iff_linearIndependent_vsub (k := ℝ) (p := ![A, B, C]) 0).mp hABC
  have h2 := h.comp idx idx_injective
  have hfun : ((fun i : {x : Fin 3 // x ≠ 0} => ![A, B, C] (i : Fin 3) -ᵥ ![A, B, C] 0) ∘ idx)
      = ![B -ᵥ A, C -ᵥ A] := by
    funext i
    fin_cases i <;> simp [idx]
  rwa [hfun] at h2

end Submission.Obl.p6coaxal__similarity

theorem Submission.p6coaxal.similarity : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C : P) (hABC : AffineIndependent ℝ ![A, B, C]), (⟨![A, B, C], hABC⟩ : Affine.Triangle ℝ P).Equilateral → ∃ (f : P →ᵃ[ℝ] Complex) (c : ℝ), 0 < c ∧ (∀ x y : P, dist (f x) (f y) = c * dist x y) ∧ f A = 1 ∧ f B = (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ∧ f C = (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2 := by
  intro V P hVadd hVip hPmet hPtors hfin A B C hABC he
  open scoped Matrix in
  obtain ⟨r, hr⟩ := he
  have hABne : A ≠ B := by
    intro h
    have h' : (0 : Fin 3) = 1 := hABC.injective (by simpa [h])
    exact absurd h' (by decide)
  have hAB_dist : dist A B = r := by simpa using hr 0 1 (by decide)
  have hAC_dist : dist A C = r := by simpa using hr 0 2 (by decide)
  have hBC_dist : dist B C = r := by simpa using hr 1 2 (by decide)
  have hrpos : 0 < r := by rw [← hAB_dist]; exact dist_pos.mpr hABne
  -- norm of the two edge vectors
  have hu_norm : ‖B -ᵥ A‖ = r := by rw [← dist_eq_norm_vsub' V A B]; exact hAB_dist
  have hv_norm : ‖C -ᵥ A‖ = r := by rw [← dist_eq_norm_vsub' V A C]; exact hAC_dist
  have huv_norm : ‖(B -ᵥ A) - (C -ᵥ A)‖ = r := by
    rw [vsub_sub_vsub_cancel_right, ← norm_neg, neg_vsub_eq_vsub_rev, ← dist_eq_norm_vsub' V B C]
    exact hBC_dist
  have hinner_uv : inner ℝ (B -ᵥ A) (C -ᵥ A) = r^2/2 := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      hu_norm, hv_norm, huv_norm]
    ring
  -- basis from the two edges
  let u : V := B -ᵥ A
  let v : V := C -ᵥ A
  have hli : LinearIndependent ℝ ![u, v] := by
    simpa [u, v] using Submission.Obl.p6coaxal__similarity.linind A B C hABC
  let b : Module.Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank (K := ℝ) (b := ![u, v]) hli
      (by simpa using (Fact.out : Module.finrank ℝ V = 2).symm)
  have hb0 : b 0 = u := by simp [b]
  have hb1 : b 1 = v := by simp [b]
  have hu_norm' : ‖u‖ = r := by simpa [u] using hu_norm
  have hv_norm' : ‖v‖ = r := by simpa [v] using hv_norm
  have hinner_uv' : inner ℝ u v = r^2/2 := by simpa [u, v] using hinner_uv
  -- the linear part
  let α : V →ₗ[ℝ] ℂ := b.constr ℝ ![Submission.Obl.p6coaxal__similarity.W - 1,
    Submission.Obl.p6coaxal__similarity.W ^ 2 - 1]
  have hαu : α u = Submission.Obl.p6coaxal__similarity.W - 1 := by
    rw [← hb0]
    simp [α, Module.Basis.constr_basis]
  have hαv : α v = Submission.Obl.p6coaxal__similarity.W ^ 2 - 1 := by
    rw [← hb1]
    simp [α, Module.Basis.constr_basis]
  -- the affine map
  let f : P →ᵃ[ℝ] ℂ := AffineMap.mk' (fun x => α (x -ᵥ A) +ᵥ (1 : ℂ)) α A (fun x => by simp)
  have hfA : f A = 1 := by simp [f]
  have hfB : f B = Submission.Obl.p6coaxal__similarity.W := by
    simp [f, hαu, u]
  have hfC : f C = Submission.Obl.p6coaxal__similarity.W ^ 2 := by
    simp [f, hαv, v]
  -- norm of alpha
  have hW1 : ‖Submission.Obl.p6coaxal__similarity.W - 1‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), Submission.Obl.p6coaxal__similarity.norm_sq_W_sub_one]
  have hW2 : ‖Submission.Obl.p6coaxal__similarity.W ^ 2 - 1‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), Submission.Obl.p6coaxal__similarity.norm_sq_W_sq_sub_one]
  have hWin : inner ℝ (Submission.Obl.p6coaxal__similarity.W - 1)
      (Submission.Obl.p6coaxal__similarity.W ^ 2 - 1) = (Real.sqrt 3)^2/2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    exact Submission.Obl.p6coaxal__similarity.inner_W
  have hαnorm : ∀ w : V, ‖α w‖ = (Real.sqrt 3 / r) * ‖w‖ := by
    intro w
    let a : ℝ := b.repr w 0
    let e : ℝ := b.repr w 1
    have hw : w = a • u + e • v := by
      rw [← b.sum_repr w, Fin.sum_univ_two]
      simp [a, e, hb0, hb1]
    have hαw : α w = a • (Submission.Obl.p6coaxal__similarity.W - 1) +
        e • (Submission.Obl.p6coaxal__similarity.W ^ 2 - 1) := by
      rw [hw]
      simp [hαu, hαv]
    have hsqw : ‖w‖ ^ 2 = r^2 * (a^2 + a*e + e^2) := by
      rw [hw]
      exact Submission.Obl.p6coaxal__similarity.norm_sq_smul_add_of u v a e r
        hu_norm' hv_norm' hinner_uv'
    have hsqa : ‖α w‖ ^ 2 = (Real.sqrt 3)^2 * (a^2 + a*e + e^2) := by
      rw [hαw]
      exact Submission.Obl.p6coaxal__similarity.norm_sq_smul_add_of
        (Submission.Obl.p6coaxal__similarity.W - 1)
        (Submission.Obl.p6coaxal__similarity.W ^ 2 - 1) a e (Real.sqrt 3) hW1 hW2 hWin
    have hsq : ‖α w‖ ^ 2 = (Real.sqrt 3 / r)^2 * ‖w‖ ^ 2 := by
      rw [hsqa, hsqw, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      field_simp
    calc ‖α w‖ = Real.sqrt (‖α w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt ((Real.sqrt 3 / r)^2 * ‖w‖ ^ 2) := by rw [hsq]
      _ = Real.sqrt ((Real.sqrt 3 / r)^2) * Real.sqrt (‖w‖ ^ 2) :=
            Real.sqrt_mul (sq_nonneg _) _
      _ = (Real.sqrt 3 / r) * ‖w‖ := by
            rw [Real.sqrt_sq (le_of_lt (div_pos (Real.sqrt_pos.mpr (by norm_num)) hrpos)),
              Real.sqrt_sq (norm_nonneg _)]
  have hsim : ∀ x y : P, dist (f x) (f y) = (Real.sqrt 3 / r) * dist x y := by
    intro x y
    have hlin : f x -ᵥ f y = α (x -ᵥ y) := by
      rw [← AffineMap.linear_apply_vsub f x y]
      rfl
    rw [dist_eq_norm_vsub, hlin, hαnorm, dist_eq_norm_vsub]
  refine ⟨f, Real.sqrt 3 / r, ?_, hsim, hfA, hfB, hfC⟩
  exact div_pos (Real.sqrt_pos.mpr (by norm_num)) hrpos

