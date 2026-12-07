import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.CovBasic

/-!
# The evolution of the curvature tensor

Under Ricci flow `(∂ₜ - Δ) Rm` is a quadratic expression in `Rm`, given by a parallel bilinear
operation `Qop`.

## Proof outline

* `∂ₜ Rm`: write `Rm_{ijkl} = g_{lp} R^p_{ijk}` (`rup`); with `A = ∂ₜΓ`,
  `∂ₜ R^p_{ijk} = (∇ᵢA)^p_{jk} - (∇ⱼA)^p_{ik}`, and lowering the index of `A` gives
  `Ψ_{jkl} = -(∇ⱼRic_{kl} + ∇ₖRic_{jl} - ∇ₗRic_{jk})`. The Ricci identity and the symmetry of
  `Ric` then express `∂ₜ Rm` by `∇∇Ric` and quadratic terms.
* `Δ Rm`: the second Bianchi identity (obtained from its gauge form `gauge_bianchi` by lowering
  an index), the Ricci identity and the contracted Bianchi identity
  `Pᵃᵇ ∇ₐRm_{jbkl} = ∇ₖRic_{lj} - ∇ₗRic_{kj}` (which uses the pair symmetry of `Rm`, derived from
  the first Bianchi identity) express `Δ Rm` by the same `∇∇Ric` terms and quadratic terms.
* The `∇∇Ric` terms cancel in `(∂ₜ - Δ) Rm`; the rest is `Qop` evaluated at `(Rm, Rm)`.
-/

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
namespace Shi

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

/-! ### Permutations of index slots -/

/-- `J ∘ rmhC201 = (J₂, J₀, J₁)`. -/
def rmhC201 : Fin 3 ≃ Fin 3 where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv := by decide
  right_inv := by decide

/-- `J ∘ rmhC120 = (J₁, J₂, J₀)`. -/
def rmhC120 : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by decide
  right_inv := by decide

/-- `J ∘ rmhP2301 = (J₂, J₃, J₀, J₁)`. -/
def rmhP2301 : Fin 4 ≃ Fin 4 where
  toFun := ![2, 3, 0, 1]
  invFun := ![2, 3, 0, 1]
  left_inv := by decide
  right_inv := by decide

/-- `J ∘ rmhP2031 = (J₂, J₀, J₃, J₁)`. -/
def rmhP2031 : Fin 4 ≃ Fin 4 where
  toFun := ![2, 0, 3, 1]
  invFun := ![1, 3, 0, 2]
  left_inv := by decide
  right_inv := by decide

/-- `J ∘ rmhS1 = (J₁, J₂, J₀, J₃, J₄)`. -/
def rmhS1 : Fin 5 ≃ Fin 5 where
  toFun := ![1, 2, 0, 3, 4]
  invFun := ![2, 0, 1, 3, 4]
  left_inv := by decide
  right_inv := by decide

/-- `J ∘ rmhS2 = (J₂, J₀, J₁, J₃, J₄)`. -/
def rmhS2 : Fin 5 ≃ Fin 5 where
  toFun := ![2, 0, 1, 3, 4]
  invFun := ![1, 2, 0, 3, 4]
  left_inv := by decide
  right_inv := by decide

/-- `(a, b, i, j, k, l) ∘ qopPerm6 = (a, i, j, b, k, l)`. -/
def qopPerm6 : Fin 6 ≃ Fin 6 where
  toFun := ![0, 2, 3, 1, 4, 5]
  invFun := ![0, 3, 1, 2, 4, 5]
  left_inv := by decide
  right_inv := by decide

/-- `X_{ijkl} = Pᵃᵇ (R ⊙ Rm)_{a i j b k l}`, where `R ⊙ T` is the action of the curvature
operator of `∇` on all indices of `T`. -/
noncomputable def qopX : BOp 4 4 4 :=
  BOp.ct (BOp.re qopPerm6 (BOp.passL (BOp.passL (BOp.actAll 4))))

/-- The quadratic term of the evolution of `Rm`:
`Q(Rm, Rm)_{ijkl} = -2 Ric_l^p Rm_{ijkp} + (R ⊙ Ric)_{ijkl} - X_{ijkl} + X_{jikl}`. -/
noncomputable def Qop : BOp 4 4 4 :=
  BOp.add (BOp.smul (-2) (BOp.lx ricL (BOp.act1 3)))
    (BOp.add (BOp.ly ricL (BOp.passL (BOp.passL (BOp.actAll 2))))
      (BOp.add (BOp.smul (-1) qopX) (BOp.re (Equiv.swap 0 1) qopX)))

section EvalAux

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

theorem rmh_actAll_eval (P : Fin n → Fin n → R) (k : ℕ) (A : Ten R n 2) (S : Ten R n k)
    (J : Fin k → Fin n) :
    (BOp.actAll k).eval P A S J = ∑ s, (BOp.act1 s).eval P A S J := by
  have h : ∀ l : List (Fin k),
      (l.foldr (fun s op => BOp.add (BOp.act1 s) op) BOp.zero).eval P A S J =
        (l.map fun s => (BOp.act1 s).eval P A S J).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons s l ih =>
      rw [List.foldr_cons, List.map_cons, List.sum_cons, ← ih]
      rfl
  rw [BOp.actAll, h, Fin.sum_univ_def]

theorem rmh_ppA (P : Fin n → Fin n → R) {k : ℕ} (A : Ten R n 4) (T : Ten R n k)
    (a b : Fin n) (K : Fin k → Fin n) :
    (BOp.passL (BOp.passL (BOp.actAll k))).eval P A T (Fin.cons a (Fin.cons b K)) =
      ∑ s, ∑ p, ∑ x, P p x * A (Fin.cons a (Fin.cons b ![K s, x])) *
        T (Function.update K s p) := by
  show (BOp.actAll k).eval P (fun J => A (Fin.cons a (Fin.cons b J))) T K = _
  rw [rmh_actAll_eval]
  rfl

end EvalAux

namespace RFData

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ} (D : RFData R n)

/-! ### Elementary helpers -/

theorem rmh_gP (c : Fin n) (Y : Fin n → R) : ∑ p, D.g c p * ∑ x, D.P p x * Y x = Y c := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ x, ∑ p, D.g c p * (D.P p x * Y x) = (if c = x then 1 else 0) * Y x := by
    intro x
    rw [← D.hgP c x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem rmh_rl_eq (i j k l : Fin n) :
    riemLow D.D' D.g D.P i j k l = ∑ p, D.g l p * rup D.D' D.Γ p i j k := by
  simp only [D.rup_eq]
  exact (D.rmh_gP l fun x => riemLow D.D' D.g D.P i j k x).symm

theorem rmh_cvp_add {k : ℕ} (S T : Ten R n k) (I : Fin (k + 1) → Fin n) :
    D.cv (fun J => S J + T J) I = D.cv S I + D.cv T I :=
  congrFun (D.cv_add S T) I

theorem rmh_cvp_sub {k : ℕ} (S T : Ten R n k) (I : Fin (k + 1) → Fin n) :
    D.cv (fun J => S J - T J) I = D.cv S I - D.cv T I :=
  congrFun (D.cv_sub S T) I

theorem rmh_cvp_neg {k : ℕ} (S : Ten R n k) (I : Fin (k + 1) → Fin n) :
    D.cv (fun J => -S J) I = -D.cv S I := by
  have h := congrFun (D.cv_sub 0 S) I
  simp only [D.cv_zero, Pi.sub_apply, Pi.zero_apply, zero_sub] at h
  exact h

/-! ### Algebraic symmetries of the curvature tensor -/

theorem rmh_skew12 (i j k l : Fin n) :
    riemLow D.D' D.g D.P j i k l = -riemLow D.D' D.g D.P i j k l := by
  simp only [riemLow]; ring

theorem rmh_skew34 (i j k l : Fin n) :
    riemLow D.D' D.g D.P i j l k = -riemLow D.D' D.g D.P i j k l := by
  have h := congrFun (congrFun (BianchiAux.L_skew D.d D.hd D.g D.P D.hg D.hP i j) k) l
  simp only [BianchiAux.bLM, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply] at h
  exact h

/-- The first Bianchi identity. -/
theorem rmh_bianchi1 (i j k l : Fin n) :
    riemLow D.D' D.g D.P i j k l + riemLow D.D' D.g D.P j k i l
      + riemLow D.D' D.g D.P k i j l = 0 := by
  have hK : ∀ x y z, chrisK D.D' D.g x y z = chrisK D.D' D.g y x z :=
    fun x y z => BianchiAux.chrisK_symm D.d D.g D.hg x y z
  simp only [riemLow, hK k j, hK i k, hK j i]
  ring

/-- Pair symmetry `Rm_{ijkl} = Rm_{klij}`. -/
theorem rmh_pair (i j k l : Fin n) :
    riemLow D.D' D.g D.P i j k l = riemLow D.D' D.g D.P k l i j := by
  have h1 := D.rmh_bianchi1 i k j l
  have h2 := D.rmh_bianchi1 k j l i
  have h3 := D.rmh_bianchi1 j l i k
  have h4 := D.rmh_bianchi1 l i k j
  rw [D.rmh_skew12 i j k l] at h1
  rw [D.rmh_skew34 k j i l, D.rmh_skew34 j l i k, D.rmh_skew12 k l j i, D.rmh_skew34 k l i j] at h2
  rw [D.rmh_skew12 i l j k, D.rmh_skew34 i j k l] at h3
  rw [D.rmh_skew12 i l k j, D.rmh_skew34 i l j k, D.rmh_skew34 i k j l] at h4
  have h : 2 * (riemLow D.D' D.g D.P i j k l - riemLow D.D' D.g D.P k l i j) = 0 := by
    linear_combination -(h1 + h2 + h3 + h4)
  have h' := congrArg (fun x : R => (1 / 2 : ℝ) • x) h
  simp only [BianchiAux.half_smul_two_mul, smul_zero] at h'
  exact sub_eq_zero.mp h'

/-! ### The second Bianchi identity -/

theorem rmh_F_entry (b j p q : Fin n) :
    BianchiAux.bFM D.d (BianchiAux.bAM D.d D.g D.P) b j p q = rup D.D' D.Γ p b j q := by
  simp only [BianchiAux.bFM, BianchiAux.bdM_apply, BianchiAux.bAM, Matrix.add_apply,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, rup, cb_Γ_eq, cb_D'_eq]
  rw [Finset.sum_sub_distrib]
  ring

theorem rmh_gauge (a b c p q : Fin n) :
    (D.d a (rup D.D' D.Γ p b c q) + ∑ m, D.Γ p a m * rup D.D' D.Γ m b c q
        - ∑ m, rup D.D' D.Γ p b c m * D.Γ m a q)
    + (D.d b (rup D.D' D.Γ p c a q) + ∑ m, D.Γ p b m * rup D.D' D.Γ m c a q
        - ∑ m, rup D.D' D.Γ p c a m * D.Γ m b q)
    + (D.d c (rup D.D' D.Γ p a b q) + ∑ m, D.Γ p c m * rup D.D' D.Γ m a b q
        - ∑ m, rup D.D' D.Γ p a b m * D.Γ m c q) = 0 := by
  have h := congrFun (congrFun (BianchiAux.gauge_bianchi D.d D.hd
    (BianchiAux.bAM D.d D.g D.P) a b c) p) q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, BianchiAux.bdM_apply,
    Matrix.zero_apply, rmh_F_entry] at h
  simp only [BianchiAux.bAM, Matrix.of_apply] at h
  exact h

theorem rmh_low_G (a b c q l : Fin n) :
    ∑ p, D.g l p * (D.d a (rup D.D' D.Γ p b c q) + ∑ m, D.Γ p a m * rup D.D' D.Γ m b c q
        - ∑ m, rup D.D' D.Γ p b c m * D.Γ m a q)
      = D.d a (riemLow D.D' D.g D.P b c q l)
        - ∑ m, D.Γ m a q * riemLow D.D' D.g D.P b c m l
        - ∑ m, D.Γ m a l * riemLow D.D' D.g D.P b c q m := by
  have e1 : D.d a (riemLow D.D' D.g D.P b c q l) =
      ∑ x, D.Γ x a l * riemLow D.D' D.g D.P b c q x
      + ∑ x, D.g l x * ∑ p, D.Γ x a p * rup D.D' D.Γ p b c q
      + ∑ p, D.g l p * D.d a (rup D.D' D.Γ p b c q) := by
    rw [D.rmh_rl_eq b c q l, map_sum]
    simp only [cb_leib, D.dg, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
    congr 1
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [D.rmh_rl_eq b c q x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : ∑ p, D.g l p * ∑ m, rup D.D' D.Γ p b c m * D.Γ m a q =
      ∑ m, D.Γ m a q * riemLow D.D' D.g D.P b c m l := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [D.rmh_rl_eq b c m l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [e1]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e2]
  ring

theorem rmh_cvRm (a b c q l : Fin n) : D.cv (D.N 0) (Fin.cons a ![b, c, q, l]) =
    D.d a (riemLow D.D' D.g D.P b c q l)
    - ∑ m, D.Γ m a b * riemLow D.D' D.g D.P m c q l
    - ∑ m, D.Γ m a c * riemLow D.D' D.g D.P b m q l
    - ∑ m, D.Γ m a q * riemLow D.D' D.g D.P b c m l
    - ∑ m, D.Γ m a l * riemLow D.D' D.g D.P b c q m := by
  rw [D.cb_cv_cons, Fin.sum_univ_four]
  simp [RFData.N, nab, rm]
  ring

theorem rmh_pc (x y z q l : Fin n) :
    ∑ m, D.Γ m x y * riemLow D.D' D.g D.P m z q l
      + ∑ m, D.Γ m y x * riemLow D.D' D.g D.P z m q l = 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [D.Γ_symm m y x, D.rmh_skew12 m z q l]
  ring

/-- The second Bianchi identity `∇ₐRm_{bcql} + ∇_bRm_{caql} + ∇_cRm_{abql} = 0`. -/
theorem rmh_bianchi2 (a b c q l : Fin n) :
    D.cv (D.N 0) (Fin.cons a ![b, c, q, l]) + D.cv (D.N 0) (Fin.cons b ![c, a, q, l])
      + D.cv (D.N 0) (Fin.cons c ![a, b, q, l]) = 0 := by
  have h0 : ∑ p, D.g l p *
      ((D.d a (rup D.D' D.Γ p b c q) + ∑ m, D.Γ p a m * rup D.D' D.Γ m b c q
        - ∑ m, rup D.D' D.Γ p b c m * D.Γ m a q)
      + (D.d b (rup D.D' D.Γ p c a q) + ∑ m, D.Γ p b m * rup D.D' D.Γ m c a q
        - ∑ m, rup D.D' D.Γ p c a m * D.Γ m b q)
      + (D.d c (rup D.D' D.Γ p a b q) + ∑ m, D.Γ p c m * rup D.D' D.Γ m a b q
        - ∑ m, rup D.D' D.Γ p a b m * D.Γ m c q)) = 0 := by
    simp only [D.rmh_gauge, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun p _ => mul_add _ _ _, Finset.sum_add_distrib,
    Finset.sum_congr rfl fun p _ => mul_add _ _ _, Finset.sum_add_distrib,
    D.rmh_low_G, D.rmh_low_G, D.rmh_low_G] at h0
  rw [D.rmh_cvRm, D.rmh_cvRm, D.rmh_cvRm]
  linear_combination h0 - D.rmh_pc a b c q l - D.rmh_pc c a b q l - D.rmh_pc b c a q l

/-! ### The time derivative of `Rm` -/

theorem rmh_dt_rup (p i j k : Fin n) :
    D.dt (rup D.D' D.Γ p i j k) =
      D.d i (D.dt (D.Γ p j k)) - D.d j (D.dt (D.Γ p i k))
      + ∑ r, (D.dt (D.Γ p i r) * D.Γ r j k + D.Γ p i r * D.dt (D.Γ r j k)
        - D.dt (D.Γ p j r) * D.Γ r i k - D.Γ p j r * D.dt (D.Γ r i k)) := by
  simp only [rup, RFData.D', map_add, map_sub, map_sum, cb_leib, D.hdt]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by ring

/-- Lowering the upper index of a `(1,2)`-tensor `Aᵖ_{ab}`: `(rmhLow A)_{abc} = g_{cp} Aᵖ_{ab}`. -/
noncomputable def rmhLow (A : Fin n → Fin n → Fin n → R) : Ten R n 3 :=
  fun J => ∑ p, D.g (J 2) p * A p (J 0) (J 1)

theorem rmh_cv_low (A : Fin n → Fin n → Fin n → R) (i j k l : Fin n) :
    D.cv (D.rmhLow A) (Fin.cons i ![j, k, l]) =
      ∑ p, D.g l p * (D.d i (A p j k) + ∑ r, D.Γ p i r * A r j k
        - ∑ q, D.Γ q i j * A p q k - ∑ q, D.Γ q i k * A p j q) := by
  rw [D.cb_cv_cons, Fin.sum_univ_three]
  have u0 : ∀ p, D.rmhLow A (Function.update ![j, k, l] 0 p) = ∑ x, D.g l x * A x p k :=
    fun p => by simp [rmhLow]
  have u1 : ∀ p, D.rmhLow A (Function.update ![j, k, l] 1 p) = ∑ x, D.g l x * A x j p :=
    fun p => by simp [rmhLow]
  have u2 : ∀ p, D.rmhLow A (Function.update ![j, k, l] 2 p) = ∑ x, D.g p x * A x j k :=
    fun p => by simp [rmhLow]
  have u : D.rmhLow A ![j, k, l] = ∑ x, D.g l x * A x j k := rfl
  have e0 : (![j, k, l] : Fin 3 → Fin n) 0 = j := rfl
  have e1 : (![j, k, l] : Fin 3 → Fin n) 1 = k := rfl
  have e2 : (![j, k, l] : Fin 3 → Fin n) 2 = l := rfl
  simp only [u0, u1, u2, u, e0, e1, e2, map_sum, cb_leib, Finset.sum_add_distrib]
  have h1 : ∑ x, D.d i (D.g l x) * A x j k =
      ∑ c, D.Γ c i l * ∑ x, D.g c x * A x j k + ∑ p, D.g l p * ∑ r, D.Γ p i r * A r j k := by
    simp only [D.dg, Finset.sum_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => by ring
  have h2 : ∑ p, D.Γ p i j * ∑ x, D.g l x * A x p k =
      ∑ p, D.g l p * ∑ q, D.Γ q i j * A p q k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => by ring
  have h3 : ∑ p, D.Γ p i k * ∑ x, D.g l x * A x j p =
      ∑ p, D.g l p * ∑ q, D.Γ q i k * A p j q := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => by ring
  rw [h1, h2, h3]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem rmh_dt_rl (i j k l : Fin n) :
    D.dt (riemLow D.D' D.g D.P i j k l) =
      ∑ p, D.dt (D.g l p) * rup D.D' D.Γ p i j k
      + (D.cv (D.rmhLow fun p a b => D.dt (D.Γ p a b)) (Fin.cons i ![j, k, l])
        - D.cv (D.rmhLow fun p a b => D.dt (D.Γ p a b)) (Fin.cons j ![i, k, l])) := by
  rw [D.rmh_cv_low, D.rmh_cv_low, ← Finset.sum_sub_distrib, D.rmh_rl_eq, map_sum]
  simp only [cb_leib, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_sub, D.rmh_dt_rup]
  congr 1
  have s1 : ∑ q, D.Γ q j i * D.dt (D.Γ p q k) = ∑ q, D.Γ q i j * D.dt (D.Γ p q k) :=
    Finset.sum_congr rfl fun q _ => by rw [D.Γ_symm q j i]
  have s2 : ∑ q, D.Γ q j k * D.dt (D.Γ p i q) = ∑ r, D.dt (D.Γ p i r) * D.Γ r j k :=
    Finset.sum_congr rfl fun q _ => by ring
  have s3 : ∑ q, D.Γ q i k * D.dt (D.Γ p j q) = ∑ r, D.dt (D.Γ p j r) * D.Γ r i k :=
    Finset.sum_congr rfl fun q _ => by ring
  rw [s1, s2, s3]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem rmh_low_eq (J : Fin 3 → Fin n) :
    D.rmhLow (fun p a b => D.dt (D.Γ p a b)) J =
      -(D.cv D.ric J + D.cv D.ric (J ∘ Equiv.swap 0 1) - D.cv D.ric (J ∘ rmhC201)) := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, J = Fin.cons a ![b, c] :=
    ⟨J 0, J 1, J 2, by funext t; fin_cases t <;> rfl⟩
  have t1 : (Fin.cons a ![b, c] : Fin 3 → Fin n) ∘ Equiv.swap 0 1 = Fin.cons b ![a, c] := by
    funext t; fin_cases t <;> rfl
  have t2 : (Fin.cons a ![b, c] : Fin 3 → Fin n) ∘ rmhC201 = Fin.cons c ![a, b] := by
    funext t; fin_cases t <;> rfl
  rw [t1, t2]
  show ∑ p, D.g c p * D.dt (D.Γ p a b) = _
  simp only [D.dt_Γ, mul_neg, Finset.sum_neg_distrib]
  rw [D.rmh_gP]
  rfl

theorem rmh_cvΨ (i j k l : Fin n) :
    D.cv (D.rmhLow fun p a b => D.dt (D.Γ p a b)) (Fin.cons i ![j, k, l]) =
      -(D.cv (D.cv D.ric) (Fin.cons i (Fin.cons j ![k, l]))
        + D.cv (D.cv D.ric) (Fin.cons i (Fin.cons k ![j, l]))
        - D.cv (D.cv D.ric) (Fin.cons i (Fin.cons l ![j, k]))) := by
  have hf : D.rmhLow (fun p a b => D.dt (D.Γ p a b)) = fun J =>
      -(D.cv D.ric J + D.cv D.ric (J ∘ Equiv.swap 0 1) - D.cv D.ric (J ∘ rmhC201)) :=
    funext D.rmh_low_eq
  rw [hf, rmh_cvp_neg, rmh_cvp_sub, rmh_cvp_add, D.cv_reindex, D.cv_reindex]
  have t1 : (![j, k, l] : Fin 3 → Fin n) ∘ Equiv.swap 0 1 = Fin.cons k ![j, l] := by
    funext t; fin_cases t <;> rfl
  have t2 : (![j, k, l] : Fin 3 → Fin n) ∘ rmhC201 = Fin.cons l ![j, k] := by
    funext t; fin_cases t <;> rfl
  rw [t1, t2]
  rfl

theorem rmh_ric_fun : D.ric = fun J => D.ric (J ∘ Equiv.swap 0 1) := by
  funext J
  obtain ⟨x, y, rfl⟩ : ∃ x y, J = ![x, y] := ⟨J 0, J 1, by funext t; fin_cases t <;> rfl⟩
  have t : (![x, y] : Fin 2 → Fin n) ∘ Equiv.swap 0 1 = ![y, x] := by
    funext t; fin_cases t <;> rfl
  rw [t]
  exact ricci_symm_abstract D.d D.hd D.g D.P D.hg D.hP D.hgP D.hPg x y

theorem rmh_cvric_fun : D.cv D.ric = fun J => D.cv D.ric (J ∘ Equiv.swap 1 2) := by
  funext J
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, J = Fin.cons a ![b, c] :=
    ⟨J 0, J 1, J 2, by funext t; fin_cases t <;> rfl⟩
  have t : (Fin.cons a ![b, c] : Fin 3 → Fin n) ∘ Equiv.swap 1 2 = Fin.cons a ![c, b] := by
    funext t; fin_cases t <;> rfl
  rw [t]
  conv_lhs => rw [D.rmh_ric_fun]
  rw [D.cv_reindex]
  have t2 : (![b, c] : Fin 2 → Fin n) ∘ Equiv.swap 0 1 = ![c, b] := by
    funext t; fin_cases t <;> rfl
  rw [t2]

theorem rmh_cvcvric_symm (a b c d : Fin n) :
    D.cv (D.cv D.ric) (Fin.cons a (Fin.cons b ![c, d])) =
      D.cv (D.cv D.ric) (Fin.cons a (Fin.cons b ![d, c])) := by
  conv_lhs => rw [D.rmh_cvric_fun]
  rw [D.cv_reindex]
  have t : (Fin.cons b ![c, d] : Fin 3 → Fin n) ∘ Equiv.swap 1 2 = Fin.cons b ![d, c] := by
    funext t; fin_cases t <;> rfl
  rw [t]

/-- `∂ₜ Rm` under Ricci flow. -/
theorem rmh_dt_final (i j k l : Fin n) :
    D.dt (riemLow D.D' D.g D.P i j k l) =
      -(2 * ∑ p, D.ric ![l, p] * rup D.D' D.Γ p i j k)
      + ∑ s, ∑ p, rup D.D' D.Γ p i j (![k, l] s) * D.ric (Function.update ![k, l] s p)
      - D.cv (D.cv D.ric) (Fin.cons i (Fin.cons k ![l, j]))
      + D.cv (D.cv D.ric) (Fin.cons i (Fin.cons l ![k, j]))
      + D.cv (D.cv D.ric) (Fin.cons j (Fin.cons k ![l, i]))
      - D.cv (D.cv D.ric) (Fin.cons j (Fin.cons l ![k, i])) := by
  have hg : ∀ p, D.dt (D.g l p) = -(2 * D.ric ![l, p]) := by
    intro p
    rw [D.hflow l p, ricci_symm_abstract D.d D.hd D.g D.P D.hg D.hP D.hgP D.hPg p l]
    show _ = -(2 * ricci (fun k => ⇑(D.d k)) D.g D.P l p)
    ring
  have hS : ∑ p, D.dt (D.g l p) * rup D.D' D.Γ p i j k =
      -(2 * ∑ p, D.ric ![l, p] * rup D.D' D.Γ p i j k) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [hg p]; ring
  have hR := D.ricci_id D.ric i j ![k, l]
  rw [D.rmh_dt_rl, hS, D.rmh_cvΨ, D.rmh_cvΨ, D.rmh_cvcvric_symm i k j l,
    D.rmh_cvcvric_symm i l j k, D.rmh_cvcvric_symm j k i l, D.rmh_cvcvric_symm j l i k]
  linear_combination -hR


/-! ### The Laplacian of `Rm` -/

theorem rmh_rm_skew_fun : D.N 0 = fun J => -D.N 0 (J ∘ Equiv.swap 0 1) := by
  funext J
  obtain ⟨i, j, k, l, rfl⟩ : ∃ i j k l, J = ![i, j, k, l] :=
    ⟨J 0, J 1, J 2, J 3, by funext t; fin_cases t <;> rfl⟩
  have t : (![i, j, k, l] : Fin 4 → Fin n) ∘ Equiv.swap 0 1 = ![j, i, k, l] := by
    funext t; fin_cases t <;> rfl
  rw [t]
  show riemLow D.D' D.g D.P i j k l = -riemLow D.D' D.g D.P j i k l
  rw [D.rmh_skew12 i j k l, neg_neg]

theorem rmh_rm_pair_fun : D.N 0 = fun J => D.N 0 (J ∘ rmhP2301) := by
  funext J
  obtain ⟨i, j, k, l, rfl⟩ : ∃ i j k l, J = ![i, j, k, l] :=
    ⟨J 0, J 1, J 2, J 3, by funext t; fin_cases t <;> rfl⟩
  have t : (![i, j, k, l] : Fin 4 → Fin n) ∘ rmhP2301 = ![k, l, i, j] := by
    funext t; fin_cases t <;> rfl
  rw [t]
  exact D.rmh_pair i j k l

theorem rmh_cvRm_skew (a b c d e : Fin n) :
    D.cv (D.N 0) (Fin.cons a ![b, c, d, e]) = -D.cv (D.N 0) (Fin.cons a ![c, b, d, e]) := by
  conv_lhs => rw [D.rmh_rm_skew_fun]
  rw [rmh_cvp_neg, D.cv_reindex]
  have t : (![b, c, d, e] : Fin 4 → Fin n) ∘ Equiv.swap 0 1 = ![c, b, d, e] := by
    funext t; fin_cases t <;> rfl
  rw [t]

theorem rmh_cvRm_skew_fun : D.cv (D.N 0) = fun J => -D.cv (D.N 0) (J ∘ Equiv.swap 1 2) := by
  funext J
  obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, J = Fin.cons a ![b, c, d, e] :=
    ⟨J 0, J 1, J 2, J 3, J 4, by funext t; fin_cases t <;> rfl⟩
  have t : (Fin.cons a ![b, c, d, e] : Fin 5 → Fin n) ∘ Equiv.swap 1 2 =
      Fin.cons a ![c, b, d, e] := by
    funext t; fin_cases t <;> rfl
  rw [t]
  exact D.rmh_cvRm_skew a b c d e

theorem rmh_cvRm_bianchi_fun :
    D.cv (D.N 0) = fun J => -D.cv (D.N 0) (J ∘ rmhS1) - D.cv (D.N 0) (J ∘ rmhS2) := by
  funext J
  obtain ⟨b, i, j, k, l, rfl⟩ : ∃ b i j k l, J = Fin.cons b ![i, j, k, l] :=
    ⟨J 0, J 1, J 2, J 3, J 4, by funext t; fin_cases t <;> rfl⟩
  have t1 : (Fin.cons b ![i, j, k, l] : Fin 5 → Fin n) ∘ rmhS1 = Fin.cons i ![j, b, k, l] := by
    funext t; fin_cases t <;> rfl
  have t2 : (Fin.cons b ![i, j, k, l] : Fin 5 → Fin n) ∘ rmhS2 = Fin.cons j ![b, i, k, l] := by
    funext t; fin_cases t <;> rfl
  rw [t1, t2]
  linear_combination D.rmh_bianchi2 b i j k l

theorem rmh_cvcvRm_skew (a b c d e f : Fin n) :
    D.cv (D.cv (D.N 0)) (Fin.cons a (Fin.cons b ![c, d, e, f])) =
      -D.cv (D.cv (D.N 0)) (Fin.cons a (Fin.cons b ![d, c, e, f])) := by
  conv_lhs => rw [D.rmh_cvRm_skew_fun]
  rw [rmh_cvp_neg, D.cv_reindex]
  have t : (Fin.cons b ![c, d, e, f] : Fin 5 → Fin n) ∘ Equiv.swap 1 2 =
      Fin.cons b ![d, c, e, f] := by
    funext t; fin_cases t <;> rfl
  rw [t]

theorem rmh_cvcvRm_bianchi (a b i j k l : Fin n) :
    D.cv (D.cv (D.N 0)) (Fin.cons a (Fin.cons b ![i, j, k, l])) =
      -D.cv (D.cv (D.N 0)) (Fin.cons a (Fin.cons i ![j, b, k, l]))
      + D.cv (D.cv (D.N 0)) (Fin.cons a (Fin.cons j ![i, b, k, l])) := by
  conv_lhs => rw [D.rmh_cvRm_bianchi_fun]
  rw [rmh_cvp_sub, rmh_cvp_neg, D.cv_reindex, D.cv_reindex]
  have t1 : (Fin.cons b ![i, j, k, l] : Fin 5 → Fin n) ∘ rmhS1 = Fin.cons i ![j, b, k, l] := by
    funext t; fin_cases t <;> rfl
  have t2 : (Fin.cons b ![i, j, k, l] : Fin 5 → Fin n) ∘ rmhS2 = Fin.cons j ![b, i, k, l] := by
    funext t; fin_cases t <;> rfl
  rw [t1, t2, D.rmh_cvcvRm_skew a j b i k l]
  ring

theorem rmh_contr1 : contr D.P (fun J => D.N 0 (J ∘ rmhP2031)) = fun J => -D.ric J := by
  funext J
  obtain ⟨x, y, rfl⟩ : ∃ x y, J = ![x, y] := ⟨J 0, J 1, by funext t; fin_cases t <;> rfl⟩
  have t : ∀ a b, (Fin.cons a (Fin.cons b ![x, y]) : Fin 4 → Fin n) ∘ rmhP2031 = ![x, a, y, b] := by
    intro a b; funext t; fin_cases t <;> rfl
  show ∑ a, ∑ b, D.P a b * D.N 0 ((Fin.cons a (Fin.cons b ![x, y]) : Fin 4 → Fin n) ∘ rmhP2031)
    = -ricci D.D' D.g D.P x y
  simp only [t]
  have hs : ∀ a b, D.N 0 ![x, a, y, b] = -riemLow D.D' D.g D.P a x y b :=
    fun a b => D.rmh_skew12 a x y b
  simp only [hs, mul_neg, Finset.sum_neg_distrib]
  rfl

theorem rmh_contr2 : contr D.P (fun J => D.N 0 (J ∘ perm0231)) = D.ric := by
  funext J
  rfl

/-- The contracted second Bianchi identity `Pᵃᵇ ∇ₐRm_{jbkl} = ∇_kRic_{lj} - ∇_lRic_{kj}`. -/
theorem rmh_contrB (j k l : Fin n) :
    ∑ a, ∑ b, D.P a b * D.cv (D.N 0) (Fin.cons a ![j, b, k, l]) =
      D.cv D.ric (Fin.cons k ![l, j]) - D.cv D.ric (Fin.cons l ![k, j]) := by
  have hp : ∀ a b, D.cv (D.N 0) (Fin.cons a ![j, b, k, l]) =
      D.cv (D.N 0) (Fin.cons a ![k, l, j, b]) := by
    intro a b
    conv_lhs => rw [D.rmh_rm_pair_fun]
    rw [D.cv_reindex]
    have t : (![j, b, k, l] : Fin 4 → Fin n) ∘ rmhP2301 = ![k, l, j, b] := by
      funext t; fin_cases t <;> rfl
    rw [t]
  have hb : ∀ a b, D.cv (D.N 0) (Fin.cons a ![k, l, j, b]) =
      -D.cv (D.N 0) (Fin.cons k ![l, a, j, b]) - D.cv (D.N 0) (Fin.cons l ![a, k, j, b]) := by
    intro a b
    linear_combination D.rmh_bianchi2 a k l j b
  have hc1 : ∑ a, ∑ b, D.P a b * D.cv (D.N 0) (Fin.cons k ![l, a, j, b]) =
      -D.cv D.ric (Fin.cons k ![l, j]) := by
    have h := D.cv_contr (fun J => D.N 0 (J ∘ rmhP2031)) k ![l, j]
    rw [D.rmh_contr1, rmh_cvp_neg] at h
    rw [h]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [D.cv_reindex]
    have t : (Fin.cons a (Fin.cons b ![l, j]) : Fin 4 → Fin n) ∘ rmhP2031 = ![l, a, j, b] := by
      funext t; fin_cases t <;> rfl
    rw [t]
  have hc2 : ∑ a, ∑ b, D.P a b * D.cv (D.N 0) (Fin.cons l ![a, k, j, b]) =
      D.cv D.ric (Fin.cons l ![k, j]) := by
    have h := D.cv_contr (fun J => D.N 0 (J ∘ perm0231)) l ![k, j]
    rw [D.rmh_contr2] at h
    rw [h]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [D.cv_reindex]
    have t : (Fin.cons a (Fin.cons b ![k, j]) : Fin 4 → Fin n) ∘ perm0231 = ![a, k, j, b] := by
      funext t; fin_cases t <;> rfl
    rw [t]
  simp only [hp, hb, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hc1, hc2]
  ring

/-- `Pᵃᵇ ∇ᵢ∇ₐRm_{jbkl} = ∇ᵢ∇ₖRic_{lj} - ∇ᵢ∇ₗRic_{kj}`. -/
theorem rmh_div (i j k l : Fin n) :
    ∑ a, ∑ b, D.P a b * D.cv (D.cv (D.N 0)) (Fin.cons i (Fin.cons a ![j, b, k, l])) =
      D.cv (D.cv D.ric) (Fin.cons i (Fin.cons k ![l, j]))
        - D.cv (D.cv D.ric) (Fin.cons i (Fin.cons l ![k, j])) := by
  have hT : contr D.P (fun J => D.cv (D.N 0) (J ∘ Equiv.swap 1 2)) =
      fun J => D.cv D.ric (J ∘ rmhC120) - D.cv D.ric (J ∘ Equiv.swap 0 2) := by
    funext J
    obtain ⟨x, y, z, rfl⟩ : ∃ x y z, J = ![x, y, z] :=
      ⟨J 0, J 1, J 2, by funext t; fin_cases t <;> rfl⟩
    have t : ∀ a b, (Fin.cons a (Fin.cons b ![x, y, z]) : Fin 5 → Fin n) ∘ Equiv.swap 1 2 =
        Fin.cons a ![x, b, y, z] := by
      intro a b; funext t; fin_cases t <;> rfl
    have t1 : (![x, y, z] : Fin 3 → Fin n) ∘ rmhC120 = Fin.cons y ![z, x] := by
      funext t; fin_cases t <;> rfl
    have t2 : (![x, y, z] : Fin 3 → Fin n) ∘ Equiv.swap 0 2 = Fin.cons z ![y, x] := by
      funext t; fin_cases t <;> rfl
    show ∑ a, ∑ b, D.P a b *
      D.cv (D.N 0) ((Fin.cons a (Fin.cons b ![x, y, z]) : Fin 5 → Fin n) ∘ Equiv.swap 1 2) = _
    simp only [t, D.rmh_contrB x y z]
    rw [t1, t2]
  have h := D.cv_contr (fun J => D.cv (D.N 0) (J ∘ Equiv.swap 1 2)) i ![j, k, l]
  rw [hT, rmh_cvp_sub, D.cv_reindex, D.cv_reindex] at h
  have t1 : (![j, k, l] : Fin 3 → Fin n) ∘ rmhC120 = Fin.cons k ![l, j] := by
    funext t; fin_cases t <;> rfl
  have t2 : (![j, k, l] : Fin 3 → Fin n) ∘ Equiv.swap 0 2 = Fin.cons l ![k, j] := by
    funext t; fin_cases t <;> rfl
  rw [t1, t2] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [D.cv_reindex]
  have t : (Fin.cons a (Fin.cons b ![j, k, l]) : Fin 5 → Fin n) ∘ Equiv.swap 1 2 =
      Fin.cons a ![j, b, k, l] := by
    funext t; fin_cases t <;> rfl
  rw [t]

/-- `Δ Rm` written with `∇∇Ric` and curvature terms. -/
theorem rmh_lp_final (i j k l : Fin n) :
    ∑ a, ∑ b, D.P a b * D.cv (D.cv (D.N 0)) (Fin.cons a (Fin.cons b ![i, j, k, l])) =
      -D.cv (D.cv D.ric) (Fin.cons i (Fin.cons k ![l, j]))
      + D.cv (D.cv D.ric) (Fin.cons i (Fin.cons l ![k, j]))
      + D.cv (D.cv D.ric) (Fin.cons j (Fin.cons k ![l, i]))
      - D.cv (D.cv D.ric) (Fin.cons j (Fin.cons l ![k, i]))
      + ∑ a, ∑ b, D.P a b * ∑ s, ∑ p, rup D.D' D.Γ p a i (![j, b, k, l] s) *
          D.N 0 (Function.update ![j, b, k, l] s p)
      - ∑ a, ∑ b, D.P a b * ∑ s, ∑ p, rup D.D' D.Γ p a j (![i, b, k, l] s) *
          D.N 0 (Function.update ![i, b, k, l] s p) := by
  have h1 : ∀ a b, D.cv (D.cv (D.N 0)) (Fin.cons a (Fin.cons b ![i, j, k, l])) =
      -(D.cv (D.cv (D.N 0)) (Fin.cons i (Fin.cons a ![j, b, k, l]))
        - ∑ s, ∑ p, rup D.D' D.Γ p a i (![j, b, k, l] s) *
          D.N 0 (Function.update ![j, b, k, l] s p))
      + (D.cv (D.cv (D.N 0)) (Fin.cons j (Fin.cons a ![i, b, k, l]))
        - ∑ s, ∑ p, rup D.D' D.Γ p a j (![i, b, k, l] s) *
          D.N 0 (Function.update ![i, b, k, l] s p)) := by
    intro a b
    rw [D.rmh_cvcvRm_bianchi a b i j k l]
    have r1 := D.ricci_id (D.N 0) a i ![j, b, k, l]
    have r2 := D.ricci_id (D.N 0) a j ![i, b, k, l]
    linear_combination -r1 + r2
  simp only [h1, mul_add, mul_neg, mul_sub, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, D.rmh_div i j k l, D.rmh_div j i k l]
  ring

/-! ### Evaluation of `Qop` -/

theorem rmh_ricL : ricL.eval D.P (D.N 0) = D.ric := by
  funext J
  rfl

theorem rmh_X_eval (x y z w : Fin n) :
    qopX.eval D.P (D.N 0) (D.N 0) ![x, y, z, w] =
      ∑ a, ∑ b, D.P a b * ∑ s, ∑ p, rup D.D' D.Γ p a x (![y, b, z, w] s) *
        D.N 0 (Function.update ![y, b, z, w] s p) := by
  show ∑ a, ∑ b, D.P a b * (BOp.passL (BOp.passL (BOp.actAll 4))).eval D.P (D.N 0) (D.N 0)
    ((Fin.cons a (Fin.cons b ![x, y, z, w]) : Fin 6 → Fin n) ∘ qopPerm6) = _
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have t : (Fin.cons a (Fin.cons b ![x, y, z, w]) : Fin 6 → Fin n) ∘ qopPerm6 =
      Fin.cons a (Fin.cons x ![y, b, z, w]) := by
    funext t; fin_cases t <;> rfl
  rw [t, rmh_ppA]
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
  rw [D.rup_eq, Finset.sum_mul]
  rfl

theorem rmh_Q_eval (i j k l : Fin n) :
    Qop.eval D.P (D.N 0) (D.N 0) ![i, j, k, l] =
      -(2 * ∑ p, D.ric ![l, p] * rup D.D' D.Γ p i j k)
      + ∑ s, ∑ p, rup D.D' D.Γ p i j (![k, l] s) * D.ric (Function.update ![k, l] s p)
      - ∑ a, ∑ b, D.P a b * ∑ s, ∑ p, rup D.D' D.Γ p a i (![j, b, k, l] s) *
          D.N 0 (Function.update ![j, b, k, l] s p)
      + ∑ a, ∑ b, D.P a b * ∑ s, ∑ p, rup D.D' D.Γ p a j (![i, b, k, l] s) *
          D.N 0 (Function.update ![i, b, k, l] s p) := by
  have hE1 : (BOp.lx ricL (BOp.act1 3)).eval D.P (D.N 0) (D.N 0) ![i, j, k, l] =
      ∑ p, D.ric ![l, p] * rup D.D' D.Γ p i j k := by
    show ∑ p, ∑ x, D.P p x * (ricL.eval D.P (D.N 0)) ![l, x] *
      D.N 0 (Function.update ![i, j, k, l] 3 p) = _
    rw [D.rmh_ricL]
    simp only [D.rup_eq, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
    have hu : D.N 0 (Function.update ![i, j, k, l] 3 x) = riemLow D.D' D.g D.P i j k x := by
      simp [RFData.N, nab, rm]
    rw [hu, D.hP x p]
    ring
  have hE2 : (BOp.ly ricL (BOp.passL (BOp.passL (BOp.actAll 2)))).eval D.P (D.N 0) (D.N 0)
      ![i, j, k, l] =
      ∑ s, ∑ p, rup D.D' D.Γ p i j (![k, l] s) * D.ric (Function.update ![k, l] s p) := by
    show (BOp.passL (BOp.passL (BOp.actAll 2))).eval D.P (D.N 0) (ricL.eval D.P (D.N 0))
      (Fin.cons i (Fin.cons j ![k, l])) = _
    rw [D.rmh_ricL, rmh_ppA]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
    rw [D.rup_eq, Finset.sum_mul]
    rfl
  have hsw : (![i, j, k, l] : Fin 4 → Fin n) ∘ Equiv.swap 0 1 = ![j, i, k, l] := by
    funext t; fin_cases t <;> rfl
  show (-2 : ℝ) • (BOp.lx ricL (BOp.act1 3)).eval D.P (D.N 0) (D.N 0) ![i, j, k, l]
      + ((BOp.ly ricL (BOp.passL (BOp.passL (BOp.actAll 2)))).eval D.P (D.N 0) (D.N 0)
          ![i, j, k, l]
        + ((-1 : ℝ) • qopX.eval D.P (D.N 0) (D.N 0) ![i, j, k, l]
          + qopX.eval D.P (D.N 0) (D.N 0) ((![i, j, k, l] : Fin 4 → Fin n) ∘ Equiv.swap 0 1)))
    = _
  rw [hE1, hE2, hsw, D.rmh_X_eval, D.rmh_X_eval, neg_smul, neg_smul, one_smul, two_smul]
  ring

end RFData

/-! ### The evolution equation -/

namespace RFData

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ} (D : RFData R n)

/-- `(∂ₜ - Δ) Rm = Q(Rm, Rm)`. -/
theorem heat_rm : D.heat (D.N 0) = Qop.eval D.P (D.N 0) (D.N 0) := by
  funext I
  obtain ⟨i, j, k, l, rfl⟩ : ∃ i j k l, I = ![i, j, k, l] :=
    ⟨I 0, I 1, I 2, I 3, by funext t; fin_cases t <;> rfl⟩
  show D.dt (riemLow D.D' D.g D.P i j k l)
      - ∑ a, ∑ b, D.P a b * D.cv (D.cv (D.N 0)) (Fin.cons a (Fin.cons b ![i, j, k, l])) = _
  rw [D.rmh_dt_final, D.rmh_lp_final, D.rmh_Q_eval]
  ring

end RFData

end Shi
end Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
