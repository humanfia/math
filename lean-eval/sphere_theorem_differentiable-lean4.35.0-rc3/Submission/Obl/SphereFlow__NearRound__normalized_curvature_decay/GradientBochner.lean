import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Bochner

/-!
Relocated from the same-tree o083/x0300 shared development.

# The evolution of `|∇ f|²`, in a differential ring

`R` is a commutative `ℝ`-algebra with commuting derivations `d i` (space) and `dt` (time),
`g` a symmetric matrix over `R` with two-sided symmetric inverse `P` (as in the accepted modules
`positive_ricci_finite_lifetime.Ring` and `ricci_pinching.Bochner`).

* `cov1 u c i = ∂꜀ uᵢ - Γᵐ꜀ᵢ uₘ` (covariant derivative of a `1`-form); `hessR f = cov1 (∂ f)`.
* `gradDot f h = Pⁱʲ ∂ᵢ f ∂ⱼ h`.
* `d_pair`: `∂꜀ (Pⁱʲ uᵢ vⱼ) = Pⁱʲ (∇꜀ u)ᵢ vⱼ + Pⁱʲ uᵢ (∇꜀ v)ⱼ`.
* `trace_leibniz_cov2`: `∂꜀ (Pⁱʲ Tᵢⱼ) = Pⁱʲ (∇꜀ T)ᵢⱼ`.
* `ricci_identity_cov1`: `(∇ₐ ∇u)ᵦ꜀ - (∇ᵦ ∇u)ₐ꜀ = -(Fₐᵦ)ᵖ꜀ uₚ`, with `F` the curvature of the
  connection matrices.
* `lap_gradDot_self` (Bochner): `Δ |∇f|² = 2 |∇²f|² + 2 ⟪∇f, ∇Δf⟫ + 2 Ric(∇f, ∇f)`.
* `dt_gradDot_self`: under the Ricci flow, if `∂ₜ f = Δ f + F`, then
  `∂ₜ |∇f|² = Δ |∇f|² - 2 |∇²f|² + 2 ⟪∇f, ∇F⟫`.
-/

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

namespace GradRing

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-- The covariant derivative of a `1`-form: `∂꜀ uᵢ - Γᵐ꜀ᵢ uₘ`. -/
noncomputable def cov1 (D : Fin n → R → R) (g P : Fin n → Fin n → R) (u : Fin n → R)
    (c i : Fin n) : R :=
  D c (u i) - ∑ m, christ D g P m c i * u m

/-- The Hessian `∂ₐ∂ᵦ f - Γᵐₐᵦ ∂ₘ f`. -/
noncomputable def hessR (D : Fin n → R → R) (g P : Fin n → Fin n → R) (f : R) (a b : Fin n) :
    R :=
  cov1 D g P (fun i => D i f) a b

/-- The pairing `⟪∇f, ∇h⟫ = Pⁱʲ ∂ᵢ f ∂ⱼ h`. -/
def gradDot (D : Fin n → R → R) (P : Fin n → Fin n → R) (f h : R) : R :=
  ∑ i, ∑ j, P i j * D i f * D j h

/-- `Ric(∇f, ∇f) = Pⁱᵃ Pʲᵇ Ricₐᵦ ∂ᵢ f ∂ⱼ f`. -/
noncomputable def ricGrad (D : Fin n → R → R) (g P : Fin n → Fin n → R) (f : R) : R :=
  ∑ i, ∑ j, ∑ a, ∑ b, P i a * P j b * ricci D g P a b * D i f * D j f

theorem lap_eq_hessR (D : Fin n → R → R) (g P : Fin n → Fin n → R) (f : R) :
    lap D g P f = ∑ a, ∑ b, P a b * hessR D g P f a b := rfl

/-! ### Product rules -/

omit [Algebra ℝ R] in
theorem gradDot_comm (D : Fin n → R → R) (P : Fin n → Fin n → R) (hP : ∀ i j, P i j = P j i)
    (f h : R) : gradDot D P f h = gradDot D P h f := by
  simp only [gradDot]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hP j i]; ring

section Product

variable (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
  (hP : ∀ i j, P i j = P j i)

theorem gradDot_mul_right (f h k : R) :
    gradDot (fun k => ⇑(d k)) P f (h * k) =
      h * gradDot (fun k => ⇑(d k)) P f k + k * gradDot (fun k => ⇑(d k)) P f h := by
  simp only [gradDot, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

include hP in
theorem lap_mul (f h : R) :
    lap (fun k => ⇑(d k)) g P (f * h) =
      f * lap (fun k => ⇑(d k)) g P h + h * lap (fun k => ⇑(d k)) g P f
        + 2 * gradDot (fun k => ⇑(d k)) P f h := by
  have e2 : ∑ i, ∑ j, P i j * (d j f * d i h + d i f * d j h) =
      2 * gradDot (fun k => ⇑(d k)) P f h := by
    have e3 : ∑ i, ∑ j, P i j * (d j f * d i h + d i f * d j h) =
        ∑ i, ∑ j, P i j * (d j f * d i h) + ∑ i, ∑ j, P i j * d i f * d j h := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e4 : ∑ i, ∑ j, P i j * (d j f * d i h) = ∑ i, ∑ j, P i j * d i f * d j h := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hP j i]; ring
    rw [e3, e4, gradDot]
    ring
  have hd2 : ∀ i j, d i (d j (f * h)) =
      f * d i (d j h) + h * d i (d j f) + (d j f * d i h + d i f * d j h) := by
    intro i j; simp only [Derivation.leibniz, smul_eq_mul, map_add]; ring
  have hd1 : ∀ k, d k (f * h) = f * d k h + h * d k f := by
    intro k; simp only [Derivation.leibniz, smul_eq_mul]
  have hterm : ∀ i j, P i j * (d i (d j (f * h)) -
        ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k (f * h)) =
      f * (P i j * (d i (d j h) - ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k h))
      + h * (P i j * (d i (d j f) - ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k f))
      + P i j * (d j f * d i h + d i f * d j h) := by
    intro i j
    have hs : ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k (f * h) =
        f * ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k h
          + h * ∑ k, christ (fun k => ⇑(d k)) g P k i j * d k f := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hd1 k]; ring
    rw [hs, hd2 i j]
    ring
  rw [← e2]
  simp only [lap]
  simp only [hterm, Finset.sum_add_distrib, Finset.mul_sum]

end Product

omit [Algebra ℝ R] in
/-- Moving the outermost of four sums to the third position. -/
theorem sum_move13 {M : Type*} [AddCommMonoid M] (F : Fin n → Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, ∑ e, F a b c e = ∑ b, ∑ c, ∑ a, ∑ e, F a b c e := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

section Identities

variable (d : Fin n → Derivation ℝ R R) (hd : ∀ i j f, d i (d j f) = d j (d i f))
  (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
  (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
  (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)

include hd hg in
theorem hessR_symm (f : R) (a b : Fin n) :
    hessR (fun k => ⇑(d k)) g P f a b = hessR (fun k => ⇑(d k)) g P f b a := by
  simp only [hessR, cov1]
  rw [hd a b]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by rw [BianchiAux.christ_symm d g P hg m a b]

include hg hP hgP hPg in
/-- `P` is parallel, entrywise: `∂꜀ Pⁱʲ = -(Γⁱ꜀ₐ Pᵃʲ + Pⁱᵃ Γʲ꜀ₐ)`. -/
theorem dP_entry (c i j : Fin n) :
    d c (P i j) = -(∑ a, christ (fun k => ⇑(d k)) g P i c a * P a j
      + ∑ a, P i a * christ (fun k => ⇑(d k)) g P j c a) := by
  have := congrFun (congrFun (BianchiAux.nablaP d g P hg hP hgP hPg c) i) j
  simp only [BianchiAux.bdM_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, BianchiAux.bAM] at this
  exact this

include hg hP hgP hPg in
/-- The Leibniz rule for the pairing of two `1`-forms. -/
theorem d_pair (u v : Fin n → R) (c : Fin n) :
    d c (∑ i, ∑ j, P i j * u i * v j) =
      ∑ i, ∑ j, P i j * cov1 (fun k => ⇑(d k)) g P u c i * v j
        + ∑ i, ∑ j, P i j * u i * cov1 (fun k => ⇑(d k)) g P v c j := by
  set Γ := christ (fun k => ⇑(d k)) g P with hΓ
  have hdP : ∀ i j, d c (P i j) = -(∑ a, Γ i c a * P a j + ∑ a, P i a * Γ j c a) :=
    dP_entry d g P hg hP hgP hPg c
  -- the derivative, expanded
  have hL : d c (∑ i, ∑ j, P i j * u i * v j) =
      ∑ i, ∑ j, P i j * d c (u i) * v j + ∑ i, ∑ j, P i j * u i * d c (v j)
        - ∑ i, ∑ j, ∑ a, Γ i c a * P a j * u i * v j
        - ∑ i, ∑ j, ∑ a, P i a * Γ j c a * u i * v j := by
    have hterm : ∀ i j, d c (P i j * u i * v j) =
        P i j * d c (u i) * v j + P i j * u i * d c (v j)
          - ∑ a, Γ i c a * P a j * u i * v j - ∑ a, P i a * Γ j c a * u i * v j := by
      intro i j
      have e1 : ∑ a, Γ i c a * P a j * u i * v j = (∑ a, Γ i c a * P a j) * u i * v j := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : ∑ a, P i a * Γ j c a * u i * v j = (∑ a, P i a * Γ j c a) * u i * v j := by
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [e1, e2]
      simp only [Derivation.leibniz, smul_eq_mul, hdP]
      ring
    simp only [map_sum, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- the right side, expanded
  have hR : ∑ i, ∑ j, P i j * cov1 (fun k => ⇑(d k)) g P u c i * v j
        + ∑ i, ∑ j, P i j * u i * cov1 (fun k => ⇑(d k)) g P v c j =
      ∑ i, ∑ j, P i j * d c (u i) * v j + ∑ i, ∑ j, P i j * u i * d c (v j)
        - ∑ i, ∑ j, ∑ m, P i j * Γ m c i * u m * v j
        - ∑ i, ∑ j, ∑ m, P i j * u i * Γ m c j * v m := by
    simp only [cov1, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    have e1 : ∑ i, ∑ j, ∑ m, P i j * (Γ m c i * u m) * v j =
        ∑ i, ∑ j, ∑ m, P i j * Γ m c i * u m * v j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun m _ => by ring
    have e2 : ∑ i, ∑ j, ∑ m, P i j * u i * (Γ m c j * v m) =
        ∑ i, ∑ j, ∑ m, P i j * u i * Γ m c j * v m :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun m _ => by ring
    rw [e1, e2]
    ring
  -- matching the Christoffel sums
  have m1 : ∑ i, ∑ j, ∑ a, Γ i c a * P a j * u i * v j =
      ∑ i, ∑ j, ∑ m, P i j * Γ m c i * u m * v j := by
    rw [BochnerAux.rev3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => ?_
    ring
  have m2 : ∑ i, ∑ j, ∑ a, P i a * Γ j c a * u i * v j =
      ∑ i, ∑ j, ∑ m, P i j * u i * Γ m c j * v m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hL, hR, m1, m2]

include hg hP hgP hPg in
/-- The trace commutes with covariant differentiation: `∂꜀ (Pⁱʲ Tᵢⱼ) = Pⁱʲ (∇꜀ T)ᵢⱼ`. -/
theorem trace_leibniz_cov2 (T : Fin n → Fin n → R) (c : Fin n) :
    d c (∑ i, ∑ j, P i j * T i j) =
      ∑ i, ∑ j, P i j * cov2 (fun k => ⇑(d k)) g P T c i j := by
  set Γ := christ (fun k => ⇑(d k)) g P with hΓ
  have hdP : ∀ i j, d c (P i j) = -(∑ a, Γ i c a * P a j + ∑ a, P i a * Γ j c a) :=
    dP_entry d g P hg hP hgP hPg c
  have hL : d c (∑ i, ∑ j, P i j * T i j) =
      ∑ i, ∑ j, P i j * d c (T i j)
        - ∑ i, ∑ j, ∑ a, Γ i c a * P a j * T i j
        - ∑ i, ∑ j, ∑ a, P i a * Γ j c a * T i j := by
    have hterm : ∀ i j, d c (P i j * T i j) =
        P i j * d c (T i j) - ∑ a, Γ i c a * P a j * T i j - ∑ a, P i a * Γ j c a * T i j := by
      intro i j
      have e1 : ∑ a, Γ i c a * P a j * T i j = (∑ a, Γ i c a * P a j) * T i j := by
        rw [Finset.sum_mul]
      have e2 : ∑ a, P i a * Γ j c a * T i j = (∑ a, P i a * Γ j c a) * T i j := by
        rw [Finset.sum_mul]
      rw [e1, e2]
      simp only [Derivation.leibniz, smul_eq_mul, hdP]
      ring
    simp only [map_sum, hterm, Finset.sum_sub_distrib]
  have hR : ∑ i, ∑ j, P i j * cov2 (fun k => ⇑(d k)) g P T c i j =
      ∑ i, ∑ j, P i j * d c (T i j)
        - ∑ i, ∑ j, ∑ m, P i j * Γ m c i * T m j
        - ∑ i, ∑ j, ∑ m, P i j * Γ m c j * T i m := by
    simp only [cov2, mul_sub, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have e1 : ∑ i, ∑ j, ∑ m, P i j * (Γ m c i * T m j) =
        ∑ i, ∑ j, ∑ m, P i j * Γ m c i * T m j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun m _ => by ring
    have e2 : ∑ i, ∑ j, ∑ m, P i j * (Γ m c j * T i m) =
        ∑ i, ∑ j, ∑ m, P i j * Γ m c j * T i m :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun m _ => by ring
    rw [e1, e2]
    ring
  have m1 : ∑ i, ∑ j, ∑ a, Γ i c a * P a j * T i j =
      ∑ i, ∑ j, ∑ m, P i j * Γ m c i * T m j := by
    rw [BochnerAux.rev3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => ?_
    ring
  have m2 : ∑ i, ∑ j, ∑ a, P i a * Γ j c a * T i j =
      ∑ i, ∑ j, ∑ m, P i j * Γ m c j * T i m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hL, hR, m1, m2]

include hg hP hgP hPg in
/-- `∂꜀ |∇f|² = 2 Pⁱʲ (∇²f)꜀ᵢ ∂ⱼ f`. -/
theorem d_gradDot_self (f : R) (c : Fin n) :
    d c (gradDot (fun k => ⇑(d k)) P f f) =
      2 * ∑ i, ∑ j, P i j * hessR (fun k => ⇑(d k)) g P f c i * d j f := by
  have h := d_pair d g P hg hP hgP hPg (fun i => d i f) (fun i => d i f) c
  have e : ∑ i, ∑ j, P i j * d i f * cov1 (fun k => ⇑(d k)) g P (fun i => d i f) c j =
      ∑ i, ∑ j, P i j * hessR (fun k => ⇑(d k)) g P f c i * d j f := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hP j i]
    simp only [hessR]
    ring
  simp only [gradDot]
  rw [h, e]
  simp only [hessR]
  ring

/-- The connection matrices. -/
local notation "𝔸" => BianchiAux.bAM d g P

include hd hg in
/-- The Ricci identity for a `1`-form:
`(∇ₐ ∇u)ᵦ꜀ - (∇ᵦ ∇u)ₐ꜀ = -Σₚ (Fₐᵦ)ₚ꜀ uₚ`. -/
theorem ricci_identity_cov1 (u : Fin n → R) (a b c : Fin n) :
    cov2 (fun k => ⇑(d k)) g P (cov1 (fun k => ⇑(d k)) g P u) a b c
      - cov2 (fun k => ⇑(d k)) g P (cov1 (fun k => ⇑(d k)) g P u) b a c =
      -∑ p, BianchiAux.bFM d (BianchiAux.bAM d g P) a b p c * u p := by
  set Γ := christ (fun k => ⇑(d k)) g P with hΓ
  set T := cov1 (fun k => ⇑(d k)) g P u with hT
  have hs : ∀ m i j, Γ m i j = Γ m j i := fun m i j => BianchiAux.christ_symm d g P hg m i j
  have hF : ∀ p, BianchiAux.bFM d (BianchiAux.bAM d g P) a b p c =
      d a (Γ p b c) - d b (Γ p a c) + ∑ m, Γ p a m * Γ m b c - ∑ m, Γ p b m * Γ m a c := by
    intro p
    simp only [BianchiAux.bFM, Matrix.add_apply, Matrix.sub_apply, BianchiAux.bdM_apply,
      Matrix.mul_apply, BianchiAux.bAM, Matrix.of_apply]
    rfl
  -- expansion of the second covariant derivative
  have hexp : ∀ x y, cov2 (fun k => ⇑(d k)) g P T x y c =
      d x (d y (u c)) - ∑ m, d x (Γ m y c) * u m - ∑ m, Γ m y c * d x (u m)
        - ∑ m, Γ m x y * T m c - ∑ m, Γ m x c * d y (u m)
        + ∑ m, ∑ p, Γ m x c * Γ p y m * u p := by
    intro x y
    have e1 : d x (T y c) = d x (d y (u c)) - ∑ m, d x (Γ m y c) * u m
        - ∑ m, Γ m y c * d x (u m) := by
      simp only [hT, cov1, map_sub, map_sum, Derivation.leibniz, smul_eq_mul,
        Finset.sum_add_distrib]
      rw [sub_sub]
      congr 1
      rw [add_comm]
      congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring
    have e2 : ∑ m, Γ m x c * T y m =
        ∑ m, Γ m x c * d y (u m) - ∑ m, ∑ p, Γ m x c * Γ p y m * u p := by
      simp only [hT, cov1, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => by ring
    simp only [cov2, Finset.sum_add_distrib]
    rw [e1, e2]
    ring
  rw [hexp a b, hexp b a, hd a b (u c)]
  have hsym : ∑ m, Γ m a b * T m c = ∑ m, Γ m b a * T m c :=
    Finset.sum_congr rfl fun m _ => by rw [hs m a b]
  have r1 : ∑ m, ∑ p, Γ m a c * Γ p b m * u p = ∑ p, (∑ m, Γ p b m * Γ m a c) * u p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  have r2 : ∑ m, ∑ p, Γ m b c * Γ p a m * u p = ∑ p, (∑ m, Γ p a m * Γ m b c) * u p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hsym, r1, r2]
  simp only [hF, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

include hg hP hgP hPg in
/-- The covariant derivative of `ψᵦ = Pⁱʲ (∇²f)ᵦᵢ ∂ⱼ f`. -/
theorem cov_psi (f : R) (a b : Fin n) :
    d a (∑ i, ∑ j, P i j * hessR (fun k => ⇑(d k)) g P f b i * d j f)
      - ∑ m, christ (fun k => ⇑(d k)) g P m a b *
          (∑ i, ∑ j, P i j * hessR (fun k => ⇑(d k)) g P f m i * d j f) =
      ∑ i, ∑ j, P i j * (cov2 (fun k => ⇑(d k)) g P (hessR (fun k => ⇑(d k)) g P f) a b i
          * d j f + hessR (fun k => ⇑(d k)) g P f b i * hessR (fun k => ⇑(d k)) g P f a j) := by
  set Γ := christ (fun k => ⇑(d k)) g P with hΓ
  set h := hessR (fun k => ⇑(d k)) g P f with hh
  have hpair := d_pair d g P hg hP hgP hPg (fun i => h b i) (fun j => d j f) a
  have hc1 : ∀ i, cov1 (fun k => ⇑(d k)) g P (fun i => h b i) a i =
      cov2 (fun k => ⇑(d k)) g P h a b i + ∑ m, Γ m a b * h m i := by
    intro i
    simp only [cov1, cov2, Finset.sum_add_distrib]
    ring
  have hc2 : ∀ j, cov1 (fun k => ⇑(d k)) g P (fun j => d j f) a j = h a j := fun j => rfl
  rw [hpair]
  simp only [hc1, hc2]
  have hm : ∑ i, ∑ j, P i j * (∑ m, Γ m a b * h m i) * d j f =
      ∑ m, Γ m a b * ∑ i, ∑ j, P i j * h m i * d j f := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [BochnerAux.rot3]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsplit : ∑ i, ∑ j, P i j * (cov2 (fun k => ⇑(d k)) g P h a b i + ∑ m, Γ m a b * h m i)
        * d j f =
      ∑ i, ∑ j, P i j * cov2 (fun k => ⇑(d k)) g P h a b i * d j f
        + ∑ i, ∑ j, P i j * (∑ m, Γ m a b * h m i) * d j f := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, hm]
  have hfin : ∑ i, ∑ j, P i j * (cov2 (fun k => ⇑(d k)) g P h a b i * d j f + h b i * h a j) =
      ∑ i, ∑ j, P i j * cov2 (fun k => ⇑(d k)) g P h a b i * d j f
        + ∑ i, ∑ j, P i j * h b i * h a j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hfin]
  ring

include hd hg hP hgP hPg in
/-- The contracted Ricci identity: `Pᵃᵇ (∇ₐ∇²f)ᵦᵢ = ∂ᵢ Δf + Pᵖ𝓆 Ricᵢ𝓆 ∂ₚ f`. -/
theorem trace_cov_hess (f : R) (i : Fin n) :
    ∑ a, ∑ b, P a b * cov2 (fun k => ⇑(d k)) g P (hessR (fun k => ⇑(d k)) g P f) a b i =
      d i (lap (fun k => ⇑(d k)) g P f)
        + ∑ p, ∑ q, P p q * ricci (fun k => ⇑(d k)) g P i q * d p f := by
  set h := hessR (fun k => ⇑(d k)) g P f with hh
  have hsymh : ∀ x y, h x y = h y x := hessR_symm d hd g P hg f
  -- symmetry in the last two indices, then the Ricci identity
  have h1 : ∀ a b, cov2 (fun k => ⇑(d k)) g P h a b i =
      cov2 (fun k => ⇑(d k)) g P h i a b
        - ∑ p, BianchiAux.bFM d (BianchiAux.bAM d g P) a i p b * d p f := by
    intro a b
    rw [BochnerAux.cov2_symm _ g P h hsymh a b i]
    have e : h = cov1 (fun k => ⇑(d k)) g P (fun k => d k f) := rfl
    have := ricci_identity_cov1 d hd g P hg (fun k => d k f) a i b
    rw [e]
    linear_combination this
  -- the curvature contraction
  have h2 : ∀ p, ∑ a, ∑ b, P a b * BianchiAux.bFM d (BianchiAux.bAM d g P) a i p b =
      -∑ q, P p q * ricci (fun k => ⇑(d k)) g P i q := by
    intro p
    have e : ∀ a b, BianchiAux.bFM d (BianchiAux.bAM d g P) a i p b =
        ∑ q, P p q * riemLow (fun k => ⇑(d k)) g P a i b q := by
      intro a b
      rw [BianchiAux.F_eq d g P hg hP hgP hPg a i]
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, BianchiAux.bLM]
    have L : ∑ a, ∑ b, P a b * BianchiAux.bFM d (BianchiAux.bAM d g P) a i p b =
        ∑ q, ∑ a, ∑ b, P p q * (P a b * riemLow (fun k => ⇑(d k)) g P a i b q) := by
      rw [← BochnerAux.rot3]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [L, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [ricci, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [riemLow_skew34 d hd g P hg hP a i q b]
    ring
  have h3 : ∑ a, ∑ b, P a b * cov2 (fun k => ⇑(d k)) g P h i a b =
      d i (lap (fun k => ⇑(d k)) g P f) := by
    rw [lap_eq_hessR, trace_leibniz_cov2 d g P hg hP hgP hPg h i]
  simp only [h1, mul_sub, Finset.sum_sub_distrib]
  rw [h3]
  have h4 : ∑ a, ∑ b, P a b * ∑ p, BianchiAux.bFM d (BianchiAux.bAM d g P) a i p b * d p f =
      -∑ p, ∑ q, P p q * ricci (fun k => ⇑(d k)) g P i q * d p f := by
    have e : ∑ a, ∑ b, P a b * ∑ p, BianchiAux.bFM d (BianchiAux.bAM d g P) a i p b * d p f =
        ∑ p, (∑ a, ∑ b, P a b * BianchiAux.bFM d (BianchiAux.bAM d g P) a i p b) * d p f := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [BochnerAux.rot3]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e]
    simp only [h2, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [h4]
  ring

include hd hg hP hgP hPg in
/-- The Bochner formula `Δ |∇f|² = 2 |∇²f|² + 2 ⟪∇f, ∇Δf⟫ + 2 Ric(∇f, ∇f)`. -/
theorem lap_gradDot_self (f : R) :
    lap (fun k => ⇑(d k)) g P (gradDot (fun k => ⇑(d k)) P f f) =
      2 * sqOf P (hessR (fun k => ⇑(d k)) g P f)
        + 2 * gradDot (fun k => ⇑(d k)) P f (lap (fun k => ⇑(d k)) g P f)
        + 2 * ricGrad (fun k => ⇑(d k)) g P f := by
  have hd1 : ∀ b, d b (gradDot (fun k => ⇑(d k)) P f f) =
      2 * ∑ i, ∑ j, P i j * hessR (fun k => ⇑(d k)) g P f b i * d j f :=
    d_gradDot_self d g P hg hP hgP hPg f
  have h2 : ∀ (a : Fin n) (x : R), d a (2 * x) = 2 * d a x := by
    intro a x
    have h0 : d a (2 : R) = 0 := by
      have : (2 : R) = 1 + 1 := by norm_num
      rw [this, map_add, Derivation.map_one_eq_zero, add_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h0, mul_zero, add_zero]
  have hinner : ∀ a b, d a (d b (gradDot (fun k => ⇑(d k)) P f f))
        - ∑ k, christ (fun k => ⇑(d k)) g P k a b * d k (gradDot (fun k => ⇑(d k)) P f f) =
      2 * ∑ i, ∑ j, P i j * (cov2 (fun k => ⇑(d k)) g P (hessR (fun k => ⇑(d k)) g P f) a b i
          * d j f + hessR (fun k => ⇑(d k)) g P f b i * hessR (fun k => ⇑(d k)) g P f a j) := by
    intro a b
    rw [← cov_psi d g P hg hP hgP hPg f a b, hd1 b, h2]
    simp only [hd1]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hlap : lap (fun k => ⇑(d k)) g P (gradDot (fun k => ⇑(d k)) P f f) =
      2 * ∑ a, ∑ b, P a b * ∑ i, ∑ j, P i j *
          cov2 (fun k => ⇑(d k)) g P (hessR (fun k => ⇑(d k)) g P f) a b i * d j f
        + 2 * ∑ a, ∑ b, P a b * ∑ i, ∑ j, P i j *
          hessR (fun k => ⇑(d k)) g P f b i * hessR (fun k => ⇑(d k)) g P f a j := by
    rw [lap]
    simp only [hinner]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;>
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  -- the third-derivative term
  have hthird : ∑ a, ∑ b, P a b * ∑ i, ∑ j, P i j *
        cov2 (fun k => ⇑(d k)) g P (hessR (fun k => ⇑(d k)) g P f) a b i * d j f =
      gradDot (fun k => ⇑(d k)) P f (lap (fun k => ⇑(d k)) g P f)
        + ricGrad (fun k => ⇑(d k)) g P f := by
    have e : ∑ a, ∑ b, P a b * ∑ i, ∑ j, P i j *
          cov2 (fun k => ⇑(d k)) g P (hessR (fun k => ⇑(d k)) g P f) a b i * d j f =
        ∑ i, ∑ j, P i j * (∑ a, ∑ b, P a b *
          cov2 (fun k => ⇑(d k)) g P (hessR (fun k => ⇑(d k)) g P f) a b i) * d j f := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [BochnerAux.swap22]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [e]
    simp only [trace_cov_hess d hd g P hg hP hgP hPg f, mul_add, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · simp only [gradDot]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hP j i]; ring
    · simp only [ricGrad, Finset.mul_sum, Finset.sum_mul]
      rw [sum_move13]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hP i j]; ring
  have hsq : ∑ a, ∑ b, P a b * ∑ i, ∑ j, P i j *
        hessR (fun k => ⇑(d k)) g P f b i * hessR (fun k => ⇑(d k)) g P f a j =
      sqOf P (hessR (fun k => ⇑(d k)) g P f) := by
    simp only [sqOf, Finset.mul_sum]
    rw [sum_move13]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hP a b]; ring
  rw [hlap, hthird, hsq]
  ring

end Identities

section Evolution

variable (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
  (hd : ∀ i j f, d i (d j f) = d j (d i f)) (hdt : ∀ i f, dt (d i f) = d i (dt f))
  (g P : Fin n → Fin n → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
  (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
  (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
  (hflow : ∀ i j, dt (g i j) =
    -(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i))

include hd hdt hg hP hgP hPg hflow in
/-- Under the Ricci flow, if `∂ₜ f = Δ f + F` then
`∂ₜ |∇f|² = Δ |∇f|² - 2 |∇²f|² + 2 ⟪∇f, ∇F⟫`. -/
theorem dt_gradDot_self (f F : R) (hf : dt f = lap (fun k => ⇑(d k)) g P f + F) :
    dt (gradDot (fun k => ⇑(d k)) P f f) =
      lap (fun k => ⇑(d k)) g P (gradDot (fun k => ⇑(d k)) P f f)
        - 2 * sqOf P (hessR (fun k => ⇑(d k)) g P f)
        + 2 * gradDot (fun k => ⇑(d k)) P f F := by
  have hRs : ∀ i j, ricci (fun k => ⇑(d k)) g P i j = ricci (fun k => ⇑(d k)) g P j i :=
    ricci_symm_abstract d hd g P hg hP hgP hPg
  have hdtP : ∀ i j, dt (P i j) =
      ∑ a, ∑ b, P i a * (2 * ricci (fun k => ⇑(d k)) g P a b) * P b j := by
    intro i j
    have := congrFun (congrFun (BochnerAux.dtP_flow dt g P (ricci (fun k => ⇑(d k)) g P)
      hgP hPg hRs hflow) i) j
    simp only [BianchiAux.bdM_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply] at this
    rw [this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hterm : ∀ i j, dt (P i j * d i f * d j f) =
      dt (P i j) * d i f * d j f
        + (P i j * d i (lap (fun k => ⇑(d k)) g P f) * d j f + P i j * d i F * d j f)
        + (P i j * d i f * d j (lap (fun k => ⇑(d k)) g P f) + P i j * d i f * d j F) := by
    intro i j
    simp only [Derivation.leibniz, smul_eq_mul, hdt, hf, map_add]
    ring
  have hfirst : ∑ i, ∑ j, dt (P i j) * d i f * d j f = 2 * ricGrad (fun k => ⇑(d k)) g P f := by
    simp only [hdtP, ricGrad, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hP b j]; ring
  have hsw : ∀ h : R, ∑ i, ∑ j, P i j * d i h * d j f = gradDot (fun k => ⇑(d k)) P f h := by
    intro h
    simp only [gradDot]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hP j i]; ring
  have hdt' : dt (gradDot (fun k => ⇑(d k)) P f f) =
      2 * ricGrad (fun k => ⇑(d k)) g P f
        + 2 * gradDot (fun k => ⇑(d k)) P f (lap (fun k => ⇑(d k)) g P f)
        + 2 * gradDot (fun k => ⇑(d k)) P f F := by
    simp only [gradDot, map_sum, hterm, Finset.sum_add_distrib]
    rw [hfirst]
    have h1 := hsw (lap (fun k => ⇑(d k)) g P f)
    have h2 := hsw F
    simp only [gradDot] at h1 h2 ⊢
    rw [h1, h2]
    ring
  rw [hdt', lap_gradDot_self d hd g P hg hP hgP hPg f]
  ring

end Evolution

end GradRing

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
