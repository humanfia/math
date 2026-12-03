import Submission.Obl.k4_profile_adapted_degree_reduction.EngineDefs
import Submission.Obl.k4_profile_adapted_degree_reduction.GlobalIdentity
import Submission.Obl.k4_approximate_conic_taylor_decomposition
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4ChartLifting.PolyAlgebra
import Submission.Lib.K4PolynomialRemezThree.PolynomialNorm

/-!
# Global conic decomposition of the potential

If a polynomial potential `p` is bounded on the native box and its three-copy tests
`D³p[pᵢ,pᵢ,pᵢ]` are small on the box for seven directions in general position on a conic `M`,
then on the whole box
`p ≈ T₂ + M(z - zc) L + λ M(z - zc)²`
with `T₂` quadratic and `L` affine.

The accepted `Submission.k4_approximate_conic_taylor_decomposition` gives the decomposition on a
ball. Here we:
* bound its jet hypotheses from coefficient bounds (`PotJet`);
* zoom the potential (`zoomSub`);
* extend the polynomial residual back to the whole box by polynomial growth.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set
open Submission.Lib.K4CubicTests
open Submission.Lib.K4PotentialPlaneMenus

noncomputable section

local notation "Dd" => polynomialDirectionalDerivative

namespace PotJet

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A function has jets of polynomial size `a^l R^a` at `x`. -/
def JetBound (f : E3 → ℝ) (x : E3) (a : ℕ) (R : ℝ) : Prop :=
  ∀ l : ℕ, ‖iteratedFDeriv ℝ l f x‖ ≤ (a : ℝ) ^ l * R ^ a

theorem jetBound_const_one (x : E3) (R : ℝ) : JetBound (fun _ => (1 : ℝ)) x 0 R := by
  intro l
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h
    simp
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp [zero_pow (by omega : l ≠ 0)]

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ⊤ (fun y : E3 => y i) := by
  have : (fun y : E3 => y i) = ⇑(EuclideanSpace.proj i : E3 →L[ℝ] ℝ) := rfl
  rw [this]
  exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff

theorem jetBound_coord (i : Fin 3) (x : E3) (R : ℝ) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    JetBound (fun y : E3 => y i) x 1 R := by
  have hf : (fun y : E3 => y i) = ⇑(EuclideanSpace.proj i : E3 →L[ℝ] ℝ) := rfl
  have hnorm : ‖(EuclideanSpace.proj i : E3 →L[ℝ] ℝ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    have := PiLp.norm_apply_le y i
    simpa using this
  intro l
  rcases l with _ | l
  · have hxi : ‖x i‖ ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, pow_one]
    exact hxi.trans hx
  · rcases l with _ | l
    · rw [norm_iteratedFDeriv_one, hf, ContinuousLinearMap.fderiv]
      simp only [Nat.cast_one, one_pow, one_mul, pow_one]
      exact hnorm.trans hR
    · have hconst : (fun y => fderiv ℝ (fun y : E3 => y i) y) =
          fun _ => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) := by
        funext y
        rw [hf, ContinuousLinearMap.fderiv]
      rw [iteratedFDeriv_succ_eq_comp_right, hconst, iteratedFDeriv_const_of_ne (by omega)]
      have hR0 : 0 ≤ R := by linarith
      simp only [Function.comp_apply, Pi.zero_apply]
      rw [LinearIsometryEquiv.map_zero, norm_zero]
      positivity

theorem jetBound_mul {f g : E3 → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) {x : E3}
    {a b : ℕ} {R : ℝ} (hR : 1 ≤ R) (hfb : JetBound f x a R) (hgb : JetBound g x b R) :
    JetBound (fun y => f y * g y) x (a + b) R := by
  intro l
  have hL := norm_iteratedFDeriv_mul_le hf hg x (n := l) le_top
  refine hL.trans ?_
  have hR0 : 0 ≤ R := by linarith
  calc ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (l - i) g x‖
      ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * ((a : ℝ) ^ i * R ^ a) *
          ((b : ℝ) ^ (l - i) * R ^ b) := by
        apply Finset.sum_le_sum
        intro i _
        have h1 := hfb i
        have h2 := hgb (l - i)
        have hc : (0 : ℝ) ≤ l.choose i := by positivity
        have hn1 : 0 ≤ ‖iteratedFDeriv ℝ i f x‖ := norm_nonneg _
        have hn2 : 0 ≤ ‖iteratedFDeriv ℝ (l - i) g x‖ := norm_nonneg _
        have hp1 : 0 ≤ (a : ℝ) ^ i * R ^ a := by positivity
        calc (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (l - i) g x‖
            ≤ (l.choose i : ℝ) * ((a : ℝ) ^ i * R ^ a) * ‖iteratedFDeriv ℝ (l - i) g x‖ := by
              gcongr
          _ ≤ (l.choose i : ℝ) * ((a : ℝ) ^ i * R ^ a) * ((b : ℝ) ^ (l - i) * R ^ b) := by
              gcongr
    _ = ((a : ℝ) + b) ^ l * R ^ (a + b) := by
        rw [add_pow, Finset.sum_mul, pow_add]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ((a + b : ℕ) : ℝ) ^ l * R ^ (a + b) := by push_cast; ring

theorem jetBound_coord_pow (i : Fin 3) (x : E3) (R : ℝ) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (n : ℕ) :
    JetBound (fun y : E3 => (y i) ^ n) x n R := by
  induction n with
  | zero => simpa using jetBound_const_one x R
  | succ n ih =>
    have h := jetBound_mul ((contDiff_coord i).pow n) (contDiff_coord i) hR ih
      (jetBound_coord i x R hR hx)
    simpa [pow_succ] using h

theorem jetBound_monomial (d : Fin 3 →₀ ℕ) (x : E3) (R : ℝ) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    JetBound (fun y : E3 => ∏ i, (y i) ^ d i) x (d 0 + d 1 + d 2) R := by
  have h01 := jetBound_mul ((contDiff_coord 0).pow (d 0)) ((contDiff_coord 1).pow (d 1)) hR
    (jetBound_coord_pow 0 x R hR hx (d 0)) (jetBound_coord_pow 1 x R hR hx (d 1))
  have h012 := jetBound_mul (((contDiff_coord 0).pow (d 0)).mul ((contDiff_coord 1).pow (d 1)))
    ((contDiff_coord 2).pow (d 2)) hR h01 (jetBound_coord_pow 2 x R hR hx (d 2))
  simpa [Fin.prod_univ_three] using h012

theorem contDiff_monomialFun (d : Fin 3 →₀ ℕ) : ContDiff ℝ ⊤ (fun y : E3 => ∏ i, (y i) ^ d i) := by
  have h := (((contDiff_coord 0).pow (d 0)).mul ((contDiff_coord 1).pow (d 1))).mul
    ((contDiff_coord 2).pow (d 2))
  simpa [Fin.prod_univ_three] using h

theorem degree_sum_le (P : MvPolynomial (Fin 3) ℝ) {D : ℕ} (hP : P.totalDegree ≤ D)
    {d : Fin 3 →₀ ℕ} (hd : d ∈ P.support) : d 0 + d 1 + d 2 ≤ D := by
  have h := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h
  omega

/-- **Jets of a polynomial evaluation**, bounded by its coefficient mass. -/
theorem norm_iteratedFDeriv_eval_le (P : MvPolynomial (Fin 3) ℝ) {D : ℕ}
    (hP : P.totalDegree ≤ D) (x : E3) {R : ℝ} (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (l : ℕ) :
    ‖iteratedFDeriv ℝ l (fun y : E3 => eval (fun i => y i) P) x‖ ≤
      (∑ d ∈ P.support, |P.coeff d|) * (D : ℝ) ^ l * R ^ D := by
  have hfun : (fun y : E3 => eval (fun i => y i) P) =
      fun y => ∑ d ∈ P.support, P.coeff d * ∏ i, (y i) ^ d i := by
    funext y
    exact eval_eq' _ _
  rw [hfun]
  have hcd : ∀ d ∈ P.support,
      ContDiff ℝ (l : WithTop ℕ∞) (fun y : E3 => P.coeff d * ∏ i, (y i) ^ d i) := fun d _ =>
    (contDiff_const.mul (contDiff_monomialFun d)).of_le le_top
  rw [iteratedFDeriv_sum hcd]
  rw [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  have hsm : (fun y : E3 => P.coeff d * ∏ i, (y i) ^ d i) =
      P.coeff d • (fun y : E3 => ∏ i, (y i) ^ d i) := by
    funext y
    simp [smul_eq_mul]
  rw [hsm, iteratedFDeriv_const_smul_apply
    (((contDiff_monomialFun d).of_le le_top).contDiffAt), norm_smul, Real.norm_eq_abs]
  have hb := jetBound_monomial d x R hR hx l
  have hdeg := degree_sum_le P hP hd
  have hpow1 : ((d 0 + d 1 + d 2 : ℕ) : ℝ) ^ l ≤ (D : ℝ) ^ l :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdeg) l
  have hpow2 : R ^ (d 0 + d 1 + d 2) ≤ R ^ D := pow_le_pow_right₀ hR hdeg
  have hR0 : 0 ≤ R := by linarith
  calc |P.coeff d| * ‖iteratedFDeriv ℝ l (fun y : E3 => ∏ i, (y i) ^ d i) x‖
      ≤ |P.coeff d| * (((d 0 + d 1 + d 2 : ℕ) : ℝ) ^ l * R ^ (d 0 + d 1 + d 2)) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ ≤ |P.coeff d| * ((D : ℝ) ^ l * R ^ D) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
    _ = |P.coeff d| * (D : ℝ) ^ l * R ^ D := by ring

/-- The coefficient mass is bounded by the number of monomials times a coefficient bound. -/
theorem coeff_mass_le (P : MvPolynomial (Fin 3) ℝ) {D : ℕ} (hP : P.totalDegree ≤ D)
    {B : ℝ} (hB : ∀ d, |P.coeff d| ≤ B) :
    (∑ d ∈ P.support, |P.coeff d|) ≤ ((D + 1 : ℕ) : ℝ) ^ 3 * B := by
  have hcard := Submission.Lib.K4PolynomialRemezThree.card_support_le_degree_box 3 D P hP
  calc (∑ d ∈ P.support, |P.coeff d|) ≤ ∑ _d ∈ P.support, B := Finset.sum_le_sum fun d _ => hB d
    _ = (P.support.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((D + 1 : ℕ) : ℝ) ^ 3 * B := by
        have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
        apply mul_le_mul_of_nonneg_right _ hB0
        exact_mod_cast hcard

/-- Polynomial evaluation on the Euclidean base is smooth. -/
theorem contDiff_evalE (P : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ ⊤ (fun y : E3 => eval (fun i => y i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (contDiff_const : ContDiff ℝ ⊤ (fun _ : E3 => a))
  | add P Q hP hQ => simpa only [eval_add] using hP.add hQ
  | mul_X P i hP => simpa only [eval_mul, eval_X] using hP.mul (contDiff_coord i)

theorem iterate_derivative_lineRestrR (Q : MvPolynomial (Fin 3) ℝ) (v w : Fin 3 → ℝ) (j : ℕ) :
    Polynomial.derivative^[j] (lineRestrR Q v w) = lineRestrR ((Dd w)^[j] Q) v w := by
  induction j generalizing Q with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_lineRestrR, ih]

/-- **Diagonal jets of a polynomial** are its formal iterated directional derivatives. -/
theorem iteratedFDeriv_evalE_diag (P : MvPolynomial (Fin 3) ℝ) (x u : E3) (j : ℕ) :
    iteratedFDeriv ℝ j (fun y : E3 => eval (fun i => y i) P) x (fun _ => u) =
      eval (fun i => x i) ((Dd (fun i => u i))^[j] P) := by
  set f := fun y : E3 => eval (fun i => y i) P with hfdef
  have htr : iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j (fun z => f (x + z)) 0 := by
    rw [iteratedFDeriv_comp_add_left]
    simp
  rw [htr]
  have hcd : ContDiffOn ℝ (j : WithTop ℕ∞) (fun z => f (x + z)) univ :=
    (((contDiff_evalE P).comp (contDiff_const.add contDiff_id)).of_le le_top).contDiffOn
  have h := Submission.Obl.k4_approximate_conic_taylor_decomposition.line_iteratedDeriv
    isOpen_univ hcd u (t := 0) (mem_univ _) le_rfl
  rw [zero_smul] at h
  rw [← h]
  have hline : (fun t : ℝ => f (x + t • u)) =
      fun t => (lineRestrR P (fun i => x i) (fun i => u i)).eval t := by
    funext t
    rw [eval_lineRestrR]
    simp [hfdef]
  rw [hline, iteratedDeriv_polynomial_eval, iterate_derivative_lineRestrR]
  show Polynomial.eval 0 (lineRestrR _ _ _) = _
  rw [eval_lineRestrR]
  simp

end PotJet

/-! ### The zoom `u ↦ zc + ρ u` -/

/-- The zoom `u ↦ zc + ρ u` as substitution polynomials. -/
def zoomSub (zc : Fin 3 → ℝ) (ρ : ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  fun i => C (zc i) + C ρ * X i

theorem eval_bind_zoomSub (zc : Fin 3 → ℝ) (ρ : ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (u : Fin 3 → ℝ) :
    eval u (bind₁ (zoomSub zc ρ) P) = eval (fun i => zc i + ρ * u i) P := by
  rw [Submission.Lib.K4ChartLifting.eval_bind₁']
  apply congrArg (fun f : Fin 3 → ℝ => eval f P)
  funext i
  simp [zoomSub]

theorem totalDegree_bind_zoomSub (zc : Fin 3 → ℝ) (ρ : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    (bind₁ (zoomSub zc ρ) P).totalDegree ≤ P.totalDegree := by
  apply Submission.Lib.K4PotentialPlaneMenus.totalDegree_bind_affine
  intro i
  simp only [zoomSub]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp

theorem pderiv_bind_zoomSub (zc : Fin 3 → ℝ) (ρ : ℝ) (P : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    pderiv i (bind₁ (zoomSub zc ρ) P) = C ρ * bind₁ (zoomSub zc ρ) (pderiv i P) := by
  rw [Submission.Lib.K4ChartLifting.pderiv_bind₁, Finset.sum_eq_single i]
  · simp [zoomSub, pderiv_X]
    ring
  · intro j _ hji
    simp [zoomSub, pderiv_X, Pi.single_apply, Ne.symm hji]
  · simp

theorem dirDeriv_bind_zoomSub (zc : Fin 3 → ℝ) (ρ : ℝ) (d : Fin 3 → ℝ)
    (P : MvPolynomial (Fin 3) ℝ) :
    Dd d (bind₁ (zoomSub zc ρ) P) = C ρ * bind₁ (zoomSub zc ρ) (Dd d P) := by
  simp only [polynomialDirectionalDerivative, pderiv_bind_zoomSub, map_sum, map_mul,
    bind₁_C_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pd_totalDegree_dirDeriv_le (d : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    (Dd d P).totalDegree ≤ P.totalDegree := by
  unfold polynomialDirectionalDerivative
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have := Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le P i
  omega

theorem totalDegree_iterate_dirDeriv_le (d : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) (j : ℕ) :
    ((Dd d)^[j] P).totalDegree ≤ P.totalDegree := by
  induction j generalizing P with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (pd_totalDegree_dirDeriv_le d P)

theorem iterate_dirDeriv_C_mul (d : Fin 3 → ℝ) (a : ℝ) (P : MvPolynomial (Fin 3) ℝ) (j : ℕ) :
    (Dd d)^[j] (C a * P) = C a * (Dd d)^[j] P := by
  induction j generalizing P with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dirDeriv_C_mul, ih]

theorem iterate_dirDeriv_bind_zoomSub (zc : Fin 3 → ℝ) (ρ : ℝ) (d : Fin 3 → ℝ)
    (P : MvPolynomial (Fin 3) ℝ) (j : ℕ) :
    (Dd d)^[j] (bind₁ (zoomSub zc ρ) P) = C (ρ ^ j) * bind₁ (zoomSub zc ρ) ((Dd d)^[j] P) := by
  induction j generalizing P with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dirDeriv_bind_zoomSub,
      iterate_dirDeriv_C_mul, ih, ← mul_assoc, ← C_mul, pow_succ]
    ring_nf

theorem cubicJet_eq_iterate (d : Fin 3 → ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    cubicJet d P = (Dd d)^[3] P := rfl

/-! ### Small helpers -/

theorem norm_toLp_le (v : Fin 3 → ℝ) {c : ℝ} (hv : ∀ i, |v i| ≤ c) :
    ‖(WithLp.toLp 2 v : PotJet.E3)‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hv 0)
  have hsq (i : Fin 3) : v i ^ 2 ≤ c ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (v i)) (hv i) 2
    rwa [sq_abs] at this
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖(WithLp.toLp 2 v : PotJet.E3).ofLp i‖ ^ 2 ≤ (2 * c) ^ 2 := by
    simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    nlinarith [hsq 0, hsq 1, hsq 2]
  calc √(∑ i, ‖(WithLp.toLp 2 v : PotJet.E3).ofLp i‖ ^ 2) ≤ √((2 * c) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = 2 * c := Real.sqrt_sq (by positivity)

/-- The unzoom `z ↦ (z - zc)/ρ` as substitution polynomials. -/
def unzoomSub (zc : Fin 3 → ℝ) (ρ : ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  fun i => C ρ⁻¹ * (X i - C (zc i))

theorem eval_bind_unzoomSub (zc : Fin 3 → ℝ) (ρ : ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (z : Fin 3 → ℝ) :
    eval z (bind₁ (unzoomSub zc ρ) P) = eval (fun i => ρ⁻¹ * (z i - zc i)) P := by
  rw [Submission.Lib.K4ChartLifting.eval_bind₁']
  apply congrArg (fun f : Fin 3 → ℝ => eval f P)
  funext i
  simp [unzoomSub]

theorem totalDegree_bind_unzoomSub (zc : Fin 3 → ℝ) (ρ : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    (bind₁ (unzoomSub zc ρ) P).totalDegree ≤ P.totalDegree := by
  apply Submission.Lib.K4PotentialPlaneMenus.totalDegree_bind_affine
  intro i
  simp only [unzoomSub]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
  simp

/-- Halving substitution, used to put the unit cube inside the unit ball. -/
def halfSub : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i => C (1 / 2 : ℝ) * X i

theorem eval_bind_halfSub (P : MvPolynomial (Fin 3) ℝ) (s : Fin 3 → ℝ) :
    eval s (bind₁ halfSub P) = eval (fun i => s i / 2) P := by
  rw [Submission.Lib.K4ChartLifting.eval_bind₁']
  apply congrArg (fun f : Fin 3 → ℝ => eval f P)
  funext i
  simp [halfSub]
  ring

theorem totalDegree_bind_halfSub (P : MvPolynomial (Fin 3) ℝ) :
    (bind₁ halfSub P).totalDegree ≤ P.totalDegree := by
  apply Submission.Lib.K4PotentialPlaneMenus.totalDegree_bind_affine
  intro i
  simp only [halfSub]
  refine (totalDegree_mul _ _).trans ?_
  simp

/-- The quadratic form polynomial in the zoomed variables. -/
def quadU (M : Matrix (Fin 3) (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, C (M a b) * X a * X b

theorem eval_quadU (M : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    eval u (quadU M) = ∑ a : Fin 3, ∑ b : Fin 3, u a * M a b * u b := by
  simp only [quadU, map_sum, map_mul, eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem totalDegree_quadU (M : Matrix (Fin 3) (Fin 3) ℝ) : (quadU M).totalDegree ≤ 2 := by
  unfold quadU
  apply totalDegree_finsetSum_le
  intro a _
  apply totalDegree_finsetSum_le
  intro b _
  have h1 : (C (M a b) * X a : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp)
  have h2 : (X b : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by simp
  exact (totalDegree_mul _ _).trans (by omega)

/-- A linear functional as a polynomial in the zoomed variables. -/
def linU (L : PotJet.E3 →L[ℝ] ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, C (L (EuclideanSpace.single i 1)) * X i

theorem eval_linU (L : PotJet.E3 →L[ℝ] ℝ) (u : PotJet.E3) :
    eval (fun i => u i) (linU L) = L u := by
  have hu : u = ∑ i, u i • EuclideanSpace.basisFun (Fin 3) ℝ i :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u).symm
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply, linU, map_mul,
    eval_C, eval_X]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem totalDegree_linU (L : PotJet.E3 →L[ℝ] ℝ) : (linU L).totalDegree ≤ 1 := by
  unfold linU
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  simp

theorem eval_qformPoly_zoom (M : Matrix (Fin 3) (Fin 3) ℝ) (zc z : Fin 3 → ℝ) {ρ : ℝ}
    (hρ : ρ ≠ 0) :
    eval z (qformPoly M zc) = ρ ^ 2 * eval (fun i => ρ⁻¹ * (z i - zc i)) (quadU M) := by
  rw [eval_qformPoly, eval_quadU, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  field_simp

theorem pow_div_pow_le {A ρ : ℝ} (hA : 1 ≤ A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {a b N : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) : A ^ a / ρ ^ b ≤ (A / ρ) ^ N := by
  rw [div_pow]
  exact div_le_div₀ (by positivity) (pow_le_pow_right₀ hA ha) (by positivity)
    (pow_le_pow_of_le_one hρ.le hρ1 hb)

theorem abs_iteratedFDeriv_diag_le (f : PotJet.E3 → ℝ) (x u : PotJet.E3) (n : ℕ) :
    |iteratedFDeriv ℝ n f x (fun _ => u)| ≤ ‖iteratedFDeriv ℝ n f x‖ * ‖u‖ ^ n := by
  have h := (iteratedFDeriv ℝ n f x).le_opNorm (fun _ => u)
  rw [Real.norm_eq_abs] at h
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-! ### The zoomed potential and its tests -/

/-- Jets of a polynomial bounded by `B` on the unit cube, on the ball of radius two. -/
theorem jet_bound_of_cube {q : ℕ} {Cc : ℝ} (hCc : 0 < Cc)
    (hcoef : ∀ (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q → ∀ E : ℝ, 0 ≤ E →
      (∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, |eval x P| ≤ E) → ∀ d, |P.coeff d| ≤ Cc * E)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ q) {B : ℝ} (hB : 0 ≤ B)
    (hval : ∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, |eval x P| ≤ B)
    (l : ℕ) (hl : l ≤ 6) (u : PotJet.E3) (hu : ‖u‖ ≤ 2) :
    ‖iteratedFDeriv ℝ l (fun y : PotJet.E3 => eval (fun i => y i) P) u‖ ≤
      (((q + 1 : ℕ) : ℝ) ^ 3 * (Cc + 1) * ((q : ℝ) + 1) ^ 6 * 2 ^ q) * B := by
  have hc := hcoef P hP B hB hval
  have hmass := PotJet.coeff_mass_le P hP hc
  have hjet := PotJet.norm_iteratedFDeriv_eval_le P hP u (by norm_num : (1 : ℝ) ≤ 2) hu l
  have hql : (q : ℝ) ^ l ≤ ((q : ℝ) + 1) ^ 6 := by
    calc (q : ℝ) ^ l ≤ ((q : ℝ) + 1) ^ l := pow_le_pow_left₀ (by positivity) (by linarith) l
      _ ≤ ((q : ℝ) + 1) ^ 6 := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]) hl
  have hm0 : 0 ≤ ∑ d ∈ P.support, |P.coeff d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc ‖iteratedFDeriv ℝ l (fun y : PotJet.E3 => eval (fun i => y i) P) u‖
      ≤ (∑ d ∈ P.support, |P.coeff d|) * (q : ℝ) ^ l * 2 ^ q := hjet
    _ ≤ (((q + 1 : ℕ) : ℝ) ^ 3 * (Cc * B)) * ((q : ℝ) + 1) ^ 6 * 2 ^ q := by
        gcongr
    _ ≤ (((q + 1 : ℕ) : ℝ) ^ 3 * (Cc + 1) * ((q : ℝ) + 1) ^ 6 * 2 ^ q) * B := by
        have : Cc * B ≤ (Cc + 1) * B := by nlinarith
        have h3 : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 3 := by positivity
        have h6 : (0 : ℝ) ≤ ((q : ℝ) + 1) ^ 6 := by positivity
        calc (((q + 1 : ℕ) : ℝ) ^ 3 * (Cc * B)) * ((q : ℝ) + 1) ^ 6 * 2 ^ q
            ≤ (((q + 1 : ℕ) : ℝ) ^ 3 * ((Cc + 1) * B)) * ((q : ℝ) + 1) ^ 6 * 2 ^ q := by gcongr
          _ = _ := by ring

/-! ### Constants fixed once -/

/-- The exponent of the accepted conic Taylor decomposition. -/
def decK : ℕ := Classical.choose Submission.k4_approximate_conic_taylor_decomposition

/-- The degree-`D` coefficient constant on the unit cube. -/
def coefC (D : ℕ) : ℝ :=
  Classical.choose (Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 3 D)

theorem coefC_pos (D : ℕ) : 0 < coefC D :=
  (Classical.choose_spec
    (Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 3 D)).1

theorem coefC_spec (D : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ D) (E : ℝ)
    (hE : 0 ≤ E) (hb : ∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, |eval x P| ≤ E) (d : Fin 3 →₀ ℕ) :
    |P.coeff d| ≤ coefC D * E :=
  (Classical.choose_spec
    (Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 3 D)).2
      P hP E hE hb d

/-- The jet constant of the zoomed potential. -/
def jetConst (q : ℕ) : ℝ := ((q + 1 : ℕ) : ℝ) ^ 3 * (coefC q + 1) * ((q : ℝ) + 1) ^ 6 * 2 ^ q

theorem one_le_jetConst (q : ℕ) : 1 ≤ jetConst q := by
  have h1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos q)
  have h2 : (1 : ℝ) ≤ coefC q + 1 := by linarith [coefC_pos q]
  have h3 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 6 :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)])
  have h4 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4

/-! ### The zoomed potential, its residual and the native polynomials -/

/-- The zoomed, normalized potential `u ↦ p(zc + ρ u)/Mp`. -/
def zoomedPot (p : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) (ρ Mp : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C Mp⁻¹ * bind₁ (zoomSub zc ρ) p

/-- The residual of the conic Taylor decomposition, in the zoomed variables. -/
def residualU (Rp : MvPolynomial (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (L : PotJet.E3 →L[ℝ] ℝ) (lam : ℝ) : MvPolynomial (Fin 3) ℝ :=
  Rp - polynomialQuadraticTaylor Rp 0 - quadU M * linU L - C lam * quadU M ^ 2

/-- The quadratic part, in the native variables. -/
def nativeT2 (p : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) (ρ Mp : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C Mp * bind₁ (unzoomSub zc ρ) (polynomialQuadraticTaylor (zoomedPot p zc ρ Mp) 0)

/-- The affine factor, in the native variables. -/
def nativeL (L : PotJet.E3 →L[ℝ] ℝ) (zc : Fin 3 → ℝ) (ρ Mp : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C (Mp / ρ ^ 2) * bind₁ (unzoomSub zc ρ) (linU L)

theorem totalDegree_zoomedPot (p : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) (ρ Mp : ℝ) :
    (zoomedPot p zc ρ Mp).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_bind_zoomSub zc ρ p

theorem eval_zoomedPot (p : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) (ρ Mp : ℝ)
    (u : Fin 3 → ℝ) :
    eval u (zoomedPot p zc ρ Mp) = Mp⁻¹ * eval (fun i => zc i + ρ * u i) p := by
  rw [zoomedPot, eval_mul, eval_C, eval_bind_zoomSub]

theorem totalDegree_residualU (Rp : MvPolynomial (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (L : PotJet.E3 →L[ℝ] ℝ) (lam : ℝ) {q : ℕ} (hRp : Rp.totalDegree ≤ q) :
    (residualU Rp M L lam).totalDegree ≤ max q 4 := by
  have h1 : Rp.totalDegree ≤ max q 4 := hRp.trans (le_max_left _ _)
  have h2 : (polynomialQuadraticTaylor Rp 0).totalDegree ≤ max q 4 :=
    (polynomialQuadraticTaylor_totalDegree_le Rp 0).trans (by omega)
  have h3 : (quadU M * linU L).totalDegree ≤ max q 4 :=
    (totalDegree_mul _ _).trans (by
      have := totalDegree_quadU M
      have := totalDegree_linU L
      omega)
  have h4 : (C lam * quadU M ^ 2).totalDegree ≤ max q 4 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_quadU M
    omega
  unfold residualU
  refine (totalDegree_sub _ _).trans (max_le ?_ h4)
  refine (totalDegree_sub _ _).trans (max_le ?_ h3)
  exact (totalDegree_sub _ _).trans (max_le h1 h2)

/-- The Taylor terms of the zoomed potential are the quadratic Taylor polynomial. -/
theorem taylor_terms_eq (Rp : MvPolynomial (Fin 3) ℝ) (u : PotJet.E3) :
    eval (fun i => (0 : PotJet.E3) i) Rp +
        fderiv ℝ (fun y : PotJet.E3 => eval (fun i => y i) Rp) 0 u +
        iteratedFDeriv ℝ 2 (fun y : PotJet.E3 => eval (fun i => y i) Rp) 0 (fun _ => u) / 2 =
      eval (fun i => u i) (polynomialQuadraticTaylor Rp 0) := by
  have h1 : fderiv ℝ (fun y : PotJet.E3 => eval (fun i => y i) Rp) 0 u =
      iteratedFDeriv ℝ 1 (fun y : PotJet.E3 => eval (fun i => y i) Rp) 0 (fun _ => u) := by
    rw [iteratedFDeriv_one_apply]
  rw [h1, PotJet.iteratedFDeriv_evalE_diag Rp 0 u 1, PotJet.iteratedFDeriv_evalE_diag Rp 0 u 2,
    eval_polynomialQuadraticTaylor]
  have hz : (fun i => (0 : PotJet.E3) i) = (0 : Fin 3 → ℝ) := by
    funext i
    simp
  simp only [hz, Function.iterate_one, Function.iterate_succ, Function.comp_apply,
    Function.iterate_zero, id_eq]

set_option maxHeartbeats 1600000 in
/-- **The zoomed decomposition.** -/
theorem zoomed_decomposition (q : ℕ) (p : MvPolynomial (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3)) (zc : Fin 3 → ℝ) (A ρ h ε Mp : ℝ)
    (hp : p.totalDegree ≤ q) (hM : M.IsSymm) (hA : 2 ≤ A) (hMlo : A⁻¹ ≤ qmass M)
    (hMhi : qmass M ≤ A) (hP7 : ∀ i, P7 i 0 = 1 ∧ ‖P7 i‖ ≤ A)
    (hdet : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![P7 i, P7 j, P7 k] r) t)|)
    (hh : 0 < h) (hqf : ∀ i, |qform M (P7 i)| ≤ h)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hzc : ∀ i, 0 ≤ zc i ∧ zc i + ρ ≤ 1)
    (hMp : 0 < Mp) (hpbox : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z p| ≤ Mp)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (htest : ∀ i, ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
      |eval z (cubicJet (fun k => P7 i k) p)| ≤ ε * Mp)
    (hsmall : h * (jetConst q * A) ^ decK ≤ ε) :
    ∃ (L : PotJet.E3 →L[ℝ] ℝ) (lam : ℝ),
      ‖L‖ ≤ (jetConst q * A) ^ decK ∧ |lam| ≤ (jetConst q * A) ^ decK ∧
      (∀ j : ℕ, j ≤ 6 → ‖iteratedFDeriv ℝ j
        (fun y : PotJet.E3 => eval (fun i => y i) (zoomedPot p zc ρ Mp)) 0‖ ≤ jetConst q * A) ∧
      ∀ u : PotJet.E3, ‖u‖ ≤ 1 →
        |eval (fun i => u i) (residualU (zoomedPot p zc ρ Mp) M L lam)| ≤
          (jetConst q * A) ^ decK * ε := by
  obtain ⟨_, hdec⟩ := Classical.choose_spec Submission.k4_approximate_conic_taylor_decomposition
  have hCc := coefC_pos q
  have hcoef := coefC_spec q
  have hA₁1 := one_le_jetConst q
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  set A₁ := jetConst q with hA₁
  set A' : ℝ := A₁ * A with hA'
  have hAA' : A ≤ A' := by
    calc A = 1 * A := (one_mul A).symm
      _ ≤ A₁ * A := mul_le_mul_of_nonneg_right hA₁1 hA0.le
  have hA'2 : 2 ≤ A' := hA.trans hAA'
  have hA'1 : 1 ≤ A' := by linarith
  have hA₁A' : A₁ ≤ A' := by
    calc A₁ = A₁ * 1 := (mul_one A₁).symm
      _ ≤ A₁ * A := mul_le_mul_of_nonneg_left hA1 (by linarith)
  set Rp : MvPolynomial (Fin 3) ℝ := zoomedPot p zc ρ Mp with hRp
  have hRpdeg : Rp.totalDegree ≤ q := (totalDegree_zoomedPot p zc ρ Mp).trans hp
  have hzoombox : ∀ u ∈ Icc (0 : Fin 3 → ℝ) 1,
      (fun i => zc i + ρ * u i) ∈ Icc (0 : Fin 3 → ℝ) 1 := by
    intro u hu
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 : 0 ≤ u i := hu.1 i
      have h2 := (hzc i).1
      show (0 : ℝ) ≤ zc i + ρ * u i
      nlinarith
    · have h1 : u i ≤ 1 := hu.2 i
      have h0 : 0 ≤ u i := hu.1 i
      have h2 := (hzc i).2
      show zc i + ρ * u i ≤ 1
      nlinarith
  have hRpval : ∀ u ∈ Icc (0 : Fin 3 → ℝ) 1, |eval u Rp| ≤ 1 := by
    intro u hu
    rw [hRp, eval_zoomedPot, abs_mul, abs_of_pos (inv_pos.mpr hMp)]
    have hb := hpbox _ (hzoombox u hu)
    calc Mp⁻¹ * |eval (fun i => zc i + ρ * u i) p| ≤ Mp⁻¹ * Mp :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hMp.le)
      _ = 1 := inv_mul_cancel₀ hMp.ne'
  set R : PotJet.E3 → ℝ := fun y => eval (fun i => y i) Rp with hRdef
  have hjetR : ∀ j : ℕ, j ≤ 6 → ∀ u ∈ Metric.closedBall (0 : PotJet.E3) 2,
      ‖iteratedFDeriv ℝ j R u‖ ≤ A' := by
    intro j hj u hu
    have hu2 : ‖u‖ ≤ 2 := by simpa using hu
    have hb := jet_bound_of_cube hCc hcoef Rp hRpdeg zero_le_one hRpval j hj u hu2
    rw [mul_one] at hb
    exact hb.trans hA₁A'
  have htestfun : ∀ i : Fin 7,
      (fun v : PotJet.E3 => iteratedFDeriv ℝ 3 R v (fun _ => P7 i)) =
        fun v => eval (fun k => v k) ((Dd (fun k => P7 i k))^[3] Rp) := by
    intro i
    funext v
    exact PotJet.iteratedFDeriv_evalE_diag Rp v (P7 i) 3
  have hGeq : ∀ i : Fin 7, (Dd (fun k => P7 i k))^[3] Rp =
      C Mp⁻¹ * (C (ρ ^ 3) * bind₁ (zoomSub zc ρ) (cubicJet (fun k => P7 i k) p)) := by
    intro i
    rw [hRp, zoomedPot, iterate_dirDeriv_C_mul, iterate_dirDeriv_bind_zoomSub, cubicJet_eq_iterate]
  have hGdeg : ∀ i : Fin 7, ((Dd (fun k => P7 i k))^[3] Rp).totalDegree ≤ q := fun i =>
    (totalDegree_iterate_dirDeriv_le _ Rp 3).trans hRpdeg
  have hGval : ∀ i : Fin 7, ∀ v ∈ Icc (0 : Fin 3 → ℝ) 1,
      |eval v ((Dd (fun k => P7 i k))^[3] Rp)| ≤ ε := by
    intro i v hv
    rw [hGeq, eval_mul, eval_C, eval_mul, eval_C, eval_bind_zoomSub, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hMp), abs_of_pos (by positivity : (0 : ℝ) < ρ ^ 3)]
    have ht := htest i _ (hzoombox v hv)
    have hρ3 : ρ ^ 3 ≤ 1 := pow_le_one₀ hρ.le hρ1
    calc Mp⁻¹ * (ρ ^ 3 * |eval (fun k => zc k + ρ * v k) (cubicJet (fun k => P7 i k) p)|)
        ≤ Mp⁻¹ * (1 * (ε * Mp)) := by
          gcongr
      _ = ε := by field_simp
  have hjetG : ∀ i : Fin 7, ∀ j : ℕ, j ≤ 2 → ∀ u ∈ Metric.closedBall (0 : PotJet.E3) 2,
      ‖iteratedFDeriv ℝ j (fun v : PotJet.E3 => iteratedFDeriv ℝ 3 R v (fun _ => P7 i)) u‖ ≤
        A' * ε := by
    intro i j hj u hu
    have hu2 : ‖u‖ ≤ 2 := by simpa using hu
    rw [htestfun i]
    have hb := jet_bound_of_cube hCc hcoef _ (hGdeg i) hε.le (hGval i) j (by omega) u hu2
    exact hb.trans (mul_le_mul_of_nonneg_right hA₁A' hε.le)
  have hA'4 : A ≤ A' ^ 4 := hAA'.trans (le_self_pow₀ hA'1 (by norm_num))
  have hMlo' : (A' ^ 4)⁻¹ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |M i j| :=
    (inv_anti₀ hA0 hA'4).trans hMlo
  have hMhi' : (∑ i : Fin 3, ∑ j : Fin 3, |M i j|) ≤ A' ^ 4 := hMhi.trans hA'4
  have hqf' : ∀ i : Fin 7,
      |(fun u : PotJet.E3 => ∑ a : Fin 3, ∑ b : Fin 3, u a * M a b * u b) (P7 i)| ≤ A' * h := by
    intro i
    have hq := hqf i
    have hAh : h ≤ A' * h := by nlinarith
    exact hq.trans hAh
  obtain ⟨L, lam, hL, hlam, hres⟩ := hdec A' ε h M R P7 hA'2 hε hε1 hh hsmall hM hMlo' hMhi'
    (fun i => ⟨(hP7 i).1, (hP7 i).2.trans hAA'⟩)
    (fun i j k hij hik hjk => (inv_anti₀ hA0 hAA').trans (hdet i j k hij hik hjk))
    hqf' (((PotJet.contDiff_evalE Rp).of_le le_top).contDiffOn) hjetR hjetG
  refine ⟨L, lam, hL, hlam, fun j hj => hjetR j hj 0 (by simp), ?_⟩
  intro u hu
  have h := hres u (by simpa using hu)
  have hT := taylor_terms_eq Rp u
  have hRu : R u = eval (fun i => u i) Rp := rfl
  have hR0 : R 0 = eval (fun i => (0 : PotJet.E3) i) Rp := rfl
  rw [hRu, hR0, hT] at h
  have hval : eval (fun i => u i) (residualU Rp M L lam) =
      eval (fun i => u i) Rp - (eval (fun i => u i) (polynomialQuadraticTaylor Rp 0) +
        (∑ a : Fin 3, ∑ b : Fin 3, u a * M a b * u b) * L u +
        lam * (∑ a : Fin 3, ∑ b : Fin 3, u a * M a b * u b) ^ 2) := by
    rw [residualU]
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_quadU, eval_linU]
    ring
  rw [hval]
  exact h

/-! ### From the zoomed ball to the native box -/

/-- A polynomial small on the unit ball is controlled on the cube of radius `1/ρ`. -/
theorem residual_box_bound (D' : ℕ) (Res : MvPolynomial (Fin 3) ℝ) (hdeg : Res.totalDegree ≤ D')
    (η : ℝ) (hη : 0 ≤ η) (hball : ∀ u : PotJet.E3, ‖u‖ ≤ 1 → |eval (fun i => u i) Res| ≤ η)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (v : Fin 3 → ℝ) (hv : ∀ i, |v i| ≤ 1 / ρ) :
    |eval v Res| ≤ growthConst D' * (2 / ρ) ^ D' * η := by
  have hdeg' : (bind₁ halfSub Res).totalDegree ≤ D' := (totalDegree_bind_halfSub Res).trans hdeg
  have hcube : ∀ s ∈ unitCube, |eval s (bind₁ halfSub Res)| ≤ η := by
    intro s hs
    rw [eval_bind_halfSub]
    have hsi : ∀ i, |s i / 2| ≤ 1 / 2 := by
      intro i
      have h1 := (hs i).1
      have h2 := (hs i).2
      rw [abs_le]
      constructor <;> linarith
    have hnorm := norm_toLp_le (fun i => s i / 2) hsi
    have hu : ‖(WithLp.toLp 2 (fun i => s i / 2) : PotJet.E3)‖ ≤ 1 := by linarith
    have h := hball _ hu
    simpa using h
  have h2ρ : 1 ≤ 2 / ρ := by
    rw [le_div_iff₀ hρ]
    linarith
  have hs : ∀ i, |(fun i => 2 * v i) i| ≤ 2 / ρ := by
    intro i
    have h := hv i
    show |2 * v i| ≤ 2 / ρ
    rw [abs_mul, abs_two]
    calc 2 * |v i| ≤ 2 * (1 / ρ) := by linarith
      _ = 2 / ρ := by ring
  have hg := abs_eval_le_of_unitCube D' (bind₁ halfSub Res) hdeg' η hη hcube (2 / ρ) h2ρ _ hs
  rw [eval_bind_halfSub] at hg
  have he : (fun i => (fun i => 2 * v i) i / 2) = v := by
    funext i
    simp only
    ring
  rwa [he] at hg

/-- The decomposition identity in the native variables. -/
theorem native_identity (p : MvPolynomial (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (L : PotJet.E3 →L[ℝ] ℝ) (lam : ℝ) (zc : Fin 3 → ℝ) {ρ Mp : ℝ} (hρ : ρ ≠ 0) (hMp : Mp ≠ 0)
    (z : Fin 3 → ℝ) :
    eval z p - eval z (nativeT2 p zc ρ Mp) - eval z (qformPoly M zc) * eval z (nativeL L zc ρ Mp) -
        (Mp * lam / ρ ^ 4) * (eval z (qformPoly M zc)) ^ 2 =
      Mp * eval (fun i => ρ⁻¹ * (z i - zc i)) (residualU (zoomedPot p zc ρ Mp) M L lam) := by
  have hzu : (fun i => zc i + ρ * (ρ⁻¹ * (z i - zc i))) = z := by
    funext i
    field_simp
    ring
  have hp' : eval z p = Mp * eval (fun i => ρ⁻¹ * (z i - zc i)) (zoomedPot p zc ρ Mp) := by
    rw [eval_zoomedPot, hzu]
    field_simp
  rw [hp', eval_qformPoly_zoom M zc z hρ, nativeT2, nativeL, residualU]
  simp only [eval_mul, eval_C, eval_bind_unzoomSub, eval_sub, eval_pow]
  field_simp

/-- Values of the native quadratic part. -/
theorem nativeT2_val (p : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) {ρ Mp A' : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hMp : 0 < Mp) (hA' : 0 ≤ A')
    (hjet : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j
      (fun y : PotJet.E3 => eval (fun i => y i) (zoomedPot p zc ρ Mp)) 0‖ ≤ A')
    (z : Fin 3 → ℝ) (hz : ∀ i, |ρ⁻¹ * (z i - zc i)| ≤ 1 / ρ) :
    |eval z (nativeT2 p zc ρ Mp)| ≤ Mp * (5 * A' / ρ ^ 2) := by
  set Rp := zoomedPot p zc ρ Mp with hRp
  set R : PotJet.E3 → ℝ := fun y => eval (fun i => y i) Rp with hR
  set v : Fin 3 → ℝ := fun i => ρ⁻¹ * (z i - zc i) with hv
  set u : PotJet.E3 := WithLp.toLp 2 v with hu
  have hun : ‖u‖ ≤ 2 / ρ := by
    have := norm_toLp_le v hz
    calc ‖u‖ ≤ 2 * (1 / ρ) := this
      _ = 2 / ρ := by ring
  have hT : eval z (nativeT2 p zc ρ Mp) =
      Mp * (eval (fun i => (0 : PotJet.E3) i) Rp + fderiv ℝ R 0 u +
        iteratedFDeriv ℝ 2 R 0 (fun _ => u) / 2) := by
    rw [taylor_terms_eq Rp u, nativeT2, eval_mul, eval_C, eval_bind_unzoomSub]
  rw [hT, abs_mul, abs_of_pos hMp]
  apply mul_le_mul_of_nonneg_left _ hMp.le
  have h0 : |eval (fun i => (0 : PotJet.E3) i) Rp| ≤ A' := by
    have := hjet 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this
  have h1 : |fderiv ℝ R 0 u| ≤ A' * (2 / ρ) := by
    have hf : fderiv ℝ R 0 u = iteratedFDeriv ℝ 1 R 0 (fun _ => u) := by
      rw [iteratedFDeriv_one_apply]
    rw [hf]
    refine (abs_iteratedFDeriv_diag_le R 0 u 1).trans ?_
    rw [pow_one]
    exact mul_le_mul (hjet 1 (by norm_num)) hun (norm_nonneg _) hA'
  have h2 : |iteratedFDeriv ℝ 2 R 0 (fun _ => u)| ≤ A' * (2 / ρ) ^ 2 := by
    refine (abs_iteratedFDeriv_diag_le R 0 u 2).trans ?_
    exact mul_le_mul (hjet 2 (by norm_num)) (pow_le_pow_left₀ (norm_nonneg _) hun 2)
      (by positivity) hA'
  have hsum : |eval (fun i => (0 : PotJet.E3) i) Rp + fderiv ℝ R 0 u +
      iteratedFDeriv ℝ 2 R 0 (fun _ => u) / 2| ≤ A' + A' * (2 / ρ) + A' * (2 / ρ) ^ 2 / 2 := by
    have k1 := abs_add_le (eval (fun i => (0 : PotJet.E3) i) Rp + fderiv ℝ R 0 u)
      (iteratedFDeriv ℝ 2 R 0 (fun _ => u) / 2)
    have k2 := abs_add_le (eval (fun i => (0 : PotJet.E3) i) Rp) (fderiv ℝ R 0 u)
    have k3 : |iteratedFDeriv ℝ 2 R 0 (fun _ => u) / 2| ≤ A' * (2 / ρ) ^ 2 / 2 := by
      rw [abs_div, abs_two]
      linarith
    linarith
  refine hsum.trans ?_
  have hρinv : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hr2 : 1 / ρ ≤ 1 / ρ ^ 2 := by
    rw [div_le_div_iff₀ hρ (by positivity)]
    nlinarith
  have e : A' + A' * (2 / ρ) + A' * (2 / ρ) ^ 2 / 2 =
      A' + 2 * A' * (1 / ρ) + 2 * A' * (1 / ρ ^ 2) := by
    field_simp
  have e3 : 5 * A' / ρ ^ 2 = 5 * A' * (1 / ρ ^ 2) := by ring
  rw [e, e3]
  have hr1 : 1 ≤ 1 / ρ ^ 2 := hρinv.trans hr2
  nlinarith

/-- Values of the native affine factor. -/
theorem nativeL_val (L : PotJet.E3 →L[ℝ] ℝ) (zc : Fin 3 → ℝ) {ρ Mp B : ℝ}
    (hρ : 0 < ρ) (hMp : 0 < Mp) (hL : ‖L‖ ≤ B)
    (z : Fin 3 → ℝ) (hz : ∀ i, |ρ⁻¹ * (z i - zc i)| ≤ 1 / ρ) :
    |eval z (nativeL L zc ρ Mp)| ≤ Mp * (2 * B / ρ ^ 3) := by
  set v : Fin 3 → ℝ := fun i => ρ⁻¹ * (z i - zc i) with hv
  have hun : ‖(WithLp.toLp 2 v : PotJet.E3)‖ ≤ 2 / ρ := by
    have := norm_toLp_le v hz
    calc ‖(WithLp.toLp 2 v : PotJet.E3)‖ ≤ 2 * (1 / ρ) := this
      _ = 2 / ρ := by ring
  have hlin : eval v (linU L) = L (WithLp.toLp 2 v) := by
    rw [← eval_linU L (WithLp.toLp 2 v)]
  rw [nativeL, eval_mul, eval_C, eval_bind_unzoomSub, hlin, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < Mp / ρ ^ 2)]
  have hB : 0 ≤ B := (norm_nonneg _).trans hL
  have hLu : |L (WithLp.toLp 2 v)| ≤ B * (2 / ρ) := by
    have := L.le_opNorm (WithLp.toLp 2 v)
    rw [Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul hL hun (norm_nonneg _) hB)
  calc Mp / ρ ^ 2 * |L (WithLp.toLp 2 v)| ≤ Mp / ρ ^ 2 * (B * (2 / ρ)) :=
        mul_le_mul_of_nonneg_left hLu (by positivity)
    _ = Mp * (2 * B / ρ ^ 3) := by
        field_simp

theorem totalDegree_nativeT2 (p : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) (ρ Mp : ℝ) :
    (nativeT2 p zc ρ Mp).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_bind_unzoomSub zc ρ _).trans (polynomialQuadraticTaylor_totalDegree_le _ 0)

theorem totalDegree_nativeL (L : PotJet.E3 →L[ℝ] ℝ) (zc : Fin 3 → ℝ) (ρ Mp : ℝ) :
    (nativeL L zc ρ Mp).totalDegree ≤ 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_bind_unzoomSub zc ρ _).trans (totalDegree_linU L)

/-- **Global conic decomposition of the potential.** Seven directions in general position on a
conic `M` (`|M(Pᵢ)| ≤ h`), three-copy tests of the potential bounded by `ε Mp` on the native box,
and the box bound `Mp` give, on the whole box,
`|p - T₂ - M(z - zc) L - λ M(z - zc)²| ≤ Cd (A/ρ)^N₀ Mp ε`. The zoom center `zc` and radius `ρ`
only need the cube `zc + [0, ρ]³` inside the box. -/
theorem exists_global_conic_decomposition (q : ℕ) :
    ∃ (Cd : ℝ) (N₀ : ℕ), 1 ≤ Cd ∧ ∀ (p : MvPolynomial (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
      (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3)) (zc : Fin 3 → ℝ) (A ρ h ε Mp : ℝ),
      p.totalDegree ≤ q → M.IsSymm → 2 ≤ A → A⁻¹ ≤ qmass M → qmass M ≤ A →
      (∀ i, P7 i 0 = 1 ∧ ‖P7 i‖ ≤ A) →
      (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![P7 i, P7 j, P7 k] r) t)|) →
      0 < h → (∀ i, |qform M (P7 i)| ≤ h) →
      0 < ρ → ρ ≤ 1 → (∀ i, 0 ≤ zc i ∧ zc i + ρ ≤ 1) →
      0 < Mp → (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z p| ≤ Mp) →
      0 < ε → ε ≤ 1 →
      (∀ i, ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (cubicJet (fun k => P7 i k) p)| ≤ ε * Mp) →
      h * (Cd * A) ^ N₀ ≤ ε →
      ∃ (T₂ L : MvPolynomial (Fin 3) ℝ) (lam : ℝ), T₂.totalDegree ≤ 2 ∧ L.totalDegree ≤ 1 ∧
        (∀ e, |T₂.coeff e| ≤ Cd * (A / ρ) ^ N₀ * Mp) ∧
        (∀ e, |L.coeff e| ≤ Cd * (A / ρ) ^ N₀ * Mp) ∧
        |lam| ≤ Cd * (A / ρ) ^ N₀ * Mp ∧
        ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
          |eval z p - eval z T₂ - eval z (qformPoly M zc) * eval z L -
            lam * (eval z (qformPoly M zc)) ^ 2| ≤ Cd * (A / ρ) ^ N₀ * Mp * ε := by
  set D' : ℕ := max q 4 with hD'
  set K : ℕ := decK with hK
  set A₁ : ℝ := jetConst q with hA₁
  have hA₁1 : 1 ≤ A₁ := one_le_jetConst q
  have hgc := growthConst_pos D'
  have hc1 := coefC_pos 1
  have hc2 := coefC_pos 2
  set Cd : ℝ := (growthConst D' * 2 ^ D' + 1 + 2 * coefC 1 + 7 * coefC 2) * A₁ ^ K + 1 with hCd
  have hA₁K : 1 ≤ A₁ ^ K := one_le_pow₀ hA₁1
  have hCd1 : 1 ≤ Cd := by
    have : 0 ≤ (growthConst D' * 2 ^ D' + 1 + 2 * coefC 1 + 7 * coefC 2) * A₁ ^ K := by
      positivity
    linarith
  have hCdA₁ : A₁ ^ K ≤ Cd := by
    have h0 : 0 ≤ growthConst D' * 2 ^ D' + 2 * coefC 1 + 7 * coefC 2 := by positivity
    nlinarith
  refine ⟨Cd, K + D' + 4, hCd1, ?_⟩
  intro p M P7 zc A ρ h ε Mp hp hM hA hMlo hMhi hP7 hdet hh hqf hρ hρ1 hzc hMp hpbox hε hε1
    htest hsmall
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hρ0 : ρ ≠ 0 := hρ.ne'
  -- the smallness needed by the zoomed decomposition
  have hsmall' : h * (A₁ * A) ^ K ≤ ε := by
    have hA₁K' : A₁ ≤ A₁ ^ K := le_self_pow₀ hA₁1 (by
      have := (Classical.choose_spec Submission.k4_approximate_conic_taylor_decomposition).1
      rw [hK, decK]
      omega)
    have hCdA : A₁ * A ≤ Cd * A := mul_le_mul_of_nonneg_right (hA₁K'.trans hCdA₁) hA0.le
    have hA₁A1 : 1 ≤ A₁ * A := one_le_mul_of_one_le_of_one_le hA₁1 hA1
    have hCdA1 : 1 ≤ Cd * A := hA₁A1.trans hCdA
    have hpow : (A₁ * A) ^ K ≤ (Cd * A) ^ (K + D' + 4) :=
      (pow_le_pow_left₀ (by linarith) hCdA K).trans (pow_le_pow_right₀ hCdA1 (by omega))
    calc h * (A₁ * A) ^ K ≤ h * (Cd * A) ^ (K + D' + 4) := mul_le_mul_of_nonneg_left hpow hh.le
      _ ≤ ε := hsmall
  obtain ⟨L, lam, hL, hlam, hjet0, hball⟩ := zoomed_decomposition q p M P7 zc A ρ h ε Mp hp hM hA
    hMlo hMhi hP7 hdet hh hqf hρ hρ1 hzc hMp hpbox hε hε1 htest hsmall'
  have hzbox : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i, |ρ⁻¹ * (z i - zc i)| ≤ 1 / ρ := by
    intro z hz i
    have h1 : 0 ≤ z i := hz.1 i
    have h2 : z i ≤ 1 := hz.2 i
    have h3 := (hzc i).1
    have h4 := (hzc i).2
    have hd : |z i - zc i| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_mul, abs_of_pos (inv_pos.mpr hρ), one_div]
    calc ρ⁻¹ * |z i - zc i| ≤ ρ⁻¹ * 1 := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hρ.le)
      _ = ρ⁻¹ := mul_one _
  have hpowA : ∀ a b : ℕ, a ≤ K + D' + 4 → b ≤ K + D' + 4 →
      A ^ a / ρ ^ b ≤ (A / ρ) ^ (K + D' + 4) := fun a b ha hb =>
    pow_div_pow_le hA1 hρ hρ1 ha hb
  have hA'K : (A₁ * A) ^ K = A₁ ^ K * A ^ K := mul_pow _ _ _
  have hResdeg : (residualU (zoomedPot p zc ρ Mp) M L lam).totalDegree ≤ D' :=
    totalDegree_residualU _ M L lam ((totalDegree_zoomedPot p zc ρ Mp).trans hp)
  refine ⟨nativeT2 p zc ρ Mp, nativeL L zc ρ Mp, Mp * lam / ρ ^ 4,
    totalDegree_nativeT2 p zc ρ Mp, totalDegree_nativeL L zc ρ Mp, ?_, ?_, ?_, ?_⟩
  · intro e
    have hval : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
        |eval z (nativeT2 p zc ρ Mp)| ≤ Mp * (5 * (A₁ * A) / ρ ^ 2) := fun z hz =>
      nativeT2_val p zc hρ hρ1 hMp (by positivity)
        (fun j hj => hjet0 j (by omega)) z (hzbox z hz)
    have hc := coefC_spec 2 _ (totalDegree_nativeT2 p zc ρ Mp) _ (by positivity) hval e
    refine hc.trans ?_
    have hb : A ^ 1 / ρ ^ 2 ≤ (A / ρ) ^ (K + D' + 4) := hpowA 1 2 (by omega) (by omega)
    have hA₁K' : A₁ ≤ A₁ ^ K := le_self_pow₀ hA₁1 (by
      have := (Classical.choose_spec Submission.k4_approximate_conic_taylor_decomposition).1
      rw [hK, decK]
      omega)
    have hCd7 : 7 * coefC 2 * A₁ ^ K ≤ Cd := by
      have h0 : 0 ≤ (growthConst D' * 2 ^ D' + 1 + 2 * coefC 1) * A₁ ^ K := by positivity
      nlinarith
    have hNpos : 0 ≤ (A / ρ) ^ (K + D' + 4) := by positivity
    calc coefC 2 * (Mp * (5 * (A₁ * A) / ρ ^ 2)) = 5 * coefC 2 * A₁ * (A ^ 1 / ρ ^ 2) * Mp := by
          ring
      _ ≤ 7 * coefC 2 * A₁ ^ K * (A / ρ) ^ (K + D' + 4) * Mp := by
          have h5 : 5 * coefC 2 * A₁ ≤ 7 * coefC 2 * A₁ ^ K := by nlinarith
          gcongr
      _ ≤ Cd * (A / ρ) ^ (K + D' + 4) * Mp := by gcongr
  · intro e
    have hval : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
        |eval z (nativeL L zc ρ Mp)| ≤ Mp * (2 * (A₁ * A) ^ K / ρ ^ 3) := fun z hz =>
      nativeL_val L zc hρ hMp hL z (hzbox z hz)
    have hc := coefC_spec 1 _ (totalDegree_nativeL L zc ρ Mp) _ (by positivity) hval e
    refine hc.trans ?_
    have hb : A ^ K / ρ ^ 3 ≤ (A / ρ) ^ (K + D' + 4) := hpowA K 3 (by omega) (by omega)
    have hCd2 : 2 * coefC 1 * A₁ ^ K ≤ Cd := by
      have h0 : 0 ≤ (growthConst D' * 2 ^ D' + 1 + 7 * coefC 2) * A₁ ^ K := by positivity
      nlinarith
    calc coefC 1 * (Mp * (2 * (A₁ * A) ^ K / ρ ^ 3)) =
          2 * coefC 1 * A₁ ^ K * (A ^ K / ρ ^ 3) * Mp := by
          rw [hA'K]
          ring
      _ ≤ 2 * coefC 1 * A₁ ^ K * (A / ρ) ^ (K + D' + 4) * Mp := by gcongr
      _ ≤ Cd * (A / ρ) ^ (K + D' + 4) * Mp := by gcongr
  · have hb : A ^ K / ρ ^ 4 ≤ (A / ρ) ^ (K + D' + 4) := hpowA K 4 (by omega) (by omega)
    rw [abs_div, abs_mul, abs_of_pos hMp, abs_of_pos (by positivity : (0 : ℝ) < ρ ^ 4)]
    calc Mp * |lam| / ρ ^ 4 ≤ Mp * (A₁ * A) ^ K / ρ ^ 4 := by gcongr
      _ = A₁ ^ K * (A ^ K / ρ ^ 4) * Mp := by
          rw [hA'K]
          ring
      _ ≤ A₁ ^ K * (A / ρ) ^ (K + D' + 4) * Mp := by gcongr
      _ ≤ Cd * (A / ρ) ^ (K + D' + 4) * Mp := by gcongr
  · intro z hz
    have hid := native_identity p M L lam zc hρ0 hMp.ne' z
    rw [hid, abs_mul, abs_of_pos hMp]
    have hr := residual_box_bound D' _ hResdeg _ (by positivity) hball hρ hρ1 _ (hzbox z hz)
    have hb : A ^ K / ρ ^ D' ≤ (A / ρ) ^ (K + D' + 4) := hpowA K D' (by omega) (by omega)
    have hCdg : growthConst D' * 2 ^ D' * A₁ ^ K ≤ Cd := by
      have h0 : 0 ≤ (1 + 2 * coefC 1 + 7 * coefC 2) * A₁ ^ K := by positivity
      nlinarith
    calc Mp * |eval (fun i => ρ⁻¹ * (z i - zc i)) (residualU (zoomedPot p zc ρ Mp) M L lam)|
        ≤ Mp * (growthConst D' * (2 / ρ) ^ D' * ((A₁ * A) ^ K * ε)) :=
          mul_le_mul_of_nonneg_left hr hMp.le
      _ = growthConst D' * 2 ^ D' * A₁ ^ K * (A ^ K / ρ ^ D') * Mp * ε := by
          rw [hA'K, div_pow]
          ring
      _ ≤ growthConst D' * 2 ^ D' * A₁ ^ K * (A / ρ) ^ (K + D' + 4) * Mp * ε := by gcongr
      _ ≤ Cd * (A / ρ) ^ (K + D' + 4) * Mp * ε := by gcongr

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
