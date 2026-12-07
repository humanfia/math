import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Ring
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Bianchi

/-!
# Basic identities of the covariant derivative

Symmetry of the Christoffel symbols, parallelism of `g` and `P`, linearity of `∇`, its
commutation with reindexing and with contraction, the Ricci identity, and the time derivative
of `∇` and of the Christoffel symbols under Ricci flow.
-/

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
namespace Shi

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

namespace RFData

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ} (D : RFData R n)

/-- The Ricci tensor as a `2`-tensor. -/
noncomputable def ric : Ten R n 2 := fun I => ricci D.D' D.g D.P (I 0) (I 1)

/-! ### Helper lemmas (prefixed `cb_`) -/

theorem cb_D'_eq : D.D' = fun k => ⇑(D.d k) := rfl

theorem cb_Γ_eq : D.Γ = christ (fun k => ⇑(D.d k)) D.g D.P := rfl

/-- Leibniz rule in the form `δ (x * y) = δ x * y + x * δ y`. -/
theorem cb_leib (δ : Derivation ℝ R R) (x y : R) : δ (x * y) = δ x * y + x * δ y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The covariant derivative at a tuple `v :: J`. -/
theorem cb_cv_cons {k : ℕ} (S : Ten R n k) (v : Fin n) (J : Fin k → Fin n) :
    D.cv S (Fin.cons v J) =
      D.d v (S J) - ∑ l, ∑ p, D.Γ p v (J l) * S (Function.update J l p) := by
  simp only [RFData.cv, cov, RFData.D', Fin.cons_zero, Fin.tail_cons, Fin.cons_succ]

/-- Rotating three finite sums. -/
theorem cb_rot3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- Reversing three finite sums. -/
theorem cb_rev3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := cb_rot3 f
    _ = ∑ c, ∑ b, ∑ a, f a b c := Finset.sum_comm

/-- Swapping two blocks of two finite sums. -/
theorem cb_swap22 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => cb_rot3 _
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := cb_rot3 _

/-- The derivative of the inverse metric along any derivation. -/
theorem cb_dP_gen (δ : Derivation ℝ R R) (i j : Fin n) :
    δ (D.P i j) = -∑ a, ∑ b, D.P i a * δ (D.g a b) * D.P b j := by
  have h1 : ∀ a, ∑ b, (δ (D.g a b) * D.P b j + D.g a b * δ (D.P b j)) = 0 := by
    intro a
    have h := congrArg δ (D.hgP a j)
    rw [map_sum] at h
    have h' : δ (if a = j then (1 : R) else 0) = 0 := by
      split_ifs <;> simp
    rw [h'] at h
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cb_leib]
  have h3 : ∑ a, ∑ b, D.P i a * D.g a b * δ (D.P b j) = δ (D.P i j) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, D.hPg, ite_mul, one_mul, zero_mul]
    simp
  have h2 : ∑ a, ∑ b, D.P i a * δ (D.g a b) * D.P b j
      + ∑ a, ∑ b, D.P i a * D.g a b * δ (D.P b j) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    calc ∑ b, (D.P i a * δ (D.g a b) * D.P b j + D.P i a * D.g a b * δ (D.P b j))
        = D.P i a * ∑ b, (δ (D.g a b) * D.P b j + D.g a b * δ (D.P b j)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [h1 a, mul_zero]
  rw [h3] at h2
  linear_combination h2

/-! ### The main statements -/

theorem Γ_symm (p i j : Fin n) : D.Γ p i j = D.Γ p j i := by
  exact BianchiAux.christ_symm D.d D.g D.P D.hg p i j

/-- `P` is parallel. -/
theorem dP (m i j : Fin n) :
    D.d m (D.P i j) = -∑ a, (D.P i a * D.Γ j m a + D.Γ i m a * D.P a j) := by
  have h := congrFun (congrFun (BianchiAux.nablaP D.d D.g D.P D.hg D.hP D.hgP D.hPg m) i) j
  simp only [BianchiAux.bdM_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, BianchiAux.bAM] at h
  rw [cb_Γ_eq, h, Finset.sum_add_distrib]
  ring

/-- `g` is parallel. -/
theorem dg (m a b : Fin n) :
    D.d m (D.g a b) = ∑ c, (D.Γ c m a * D.g c b + D.Γ c m b * D.g a c) := by
  have hK : ∀ x y z, ∑ c, D.Γ c x y * D.g c z = chrisK D.D' D.g x y z := by
    intro x y z
    simp only [RFData.Γ, christ, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ l, ∑ c, D.P c l * chrisK D.D' D.g x y l * D.g c z =
        chrisK D.D' D.g x y l * (if l = z then 1 else 0) := by
      intro l
      rw [← D.hPg l z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [D.hP c l]; ring
    simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : ∑ c, D.Γ c m b * D.g a c = chrisK D.D' D.g m b a := by
    rw [← hK]
    exact Finset.sum_congr rfl fun c _ => by rw [D.hg a c]
  rw [Finset.sum_add_distrib, hK, h2]
  simp only [chrisK, RFData.D']
  rw [D.hg b a]
  module

theorem cv_add {k : ℕ} (S T : Ten R n k) : D.cv (S + T) = D.cv S + D.cv T := by
  funext I
  simp only [RFData.cv, cov, RFData.D', Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  ring

theorem cv_sub {k : ℕ} (S T : Ten R n k) : D.cv (S - T) = D.cv S - D.cv T := by
  funext I
  simp only [RFData.cv, cov, RFData.D', Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
  ring

theorem cv_smul {k : ℕ} (r : ℝ) (S : Ten R n k) : D.cv (r • S) = r • D.cv S := by
  funext I
  simp only [RFData.cv, cov, RFData.D', Pi.smul_apply, Derivation.map_smul, mul_smul_comm,
    ← Finset.smul_sum, smul_sub]

theorem cv_zero {k : ℕ} : D.cv (0 : Ten R n k) = 0 := by
  funext I
  simp [RFData.cv, cov, RFData.D']

theorem cv_sum {k : ℕ} {ι : Type*} (s : Finset ι) (S : ι → Ten R n k) :
    D.cv (∑ i ∈ s, S i) = ∑ i ∈ s, D.cv (S i) := by
  classical
  refine Finset.induction_on s (by simp [D.cv_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, D.cv_add, ih]

/-- Leibniz rule for multiplication by a scalar function. -/
theorem cv_mul {k : ℕ} (f : R) (S : Ten R n k) (I : Fin (k + 1) → Fin n) :
    D.cv (fun J => f * S J) I = D.d (I 0) f * S (Fin.tail I) + f * D.cv S I := by
  have h : ∀ x y : R, x * (f * y) = f * (x * y) := fun x y => by ring
  simp only [RFData.cv, cov, RFData.D', cb_leib, h, ← Finset.mul_sum]
  ring

/-- `∇` commutes with reindexing. -/
theorem cv_reindex {c c' : ℕ} (e : Fin c ≃ Fin c') (T : Ten R n c) (v : Fin n)
    (I : Fin c' → Fin n) :
    D.cv (fun J => T (J ∘ e)) (Fin.cons v I) = D.cv T (Fin.cons v (I ∘ e)) := by
  rw [cb_cv_cons, cb_cv_cons]
  congr 1
  refine (Fintype.sum_equiv e _ _ (fun l => ?_)).symm
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Function.update_comp_eq_of_injective I e.injective l p]
  rfl

/-- `∇` commutes with contraction (`P` is parallel). -/
theorem cv_contr {k : ℕ} (T : Ten R n (k + 2)) (v : Fin n) (I : Fin k → Fin n) :
    D.cv (contr D.P T) (Fin.cons v I) =
      ∑ a, ∑ b, D.P a b * D.cv T (Fin.cons v (Fin.cons a (Fin.cons b I))) := by
  simp only [cb_cv_cons, contr, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.update_cons_zero, ← Fin.cons_update]
  have hL : D.d v (∑ a, ∑ b, D.P a b * T (Fin.cons a (Fin.cons b I))) =
      ∑ a, ∑ b, D.d v (D.P a b) * T (Fin.cons a (Fin.cons b I))
      + ∑ a, ∑ b, D.P a b * D.d v (T (Fin.cons a (Fin.cons b I))) := by
    simp only [map_sum, cb_leib, Finset.sum_add_distrib]
  have hB : ∑ l, ∑ p, D.Γ p v (I l) *
        ∑ a, ∑ b, D.P a b * T (Fin.cons a (Fin.cons b (Function.update I l p))) =
      ∑ a, ∑ b, D.P a b *
        ∑ l, ∑ p, D.Γ p v (I l) * T (Fin.cons a (Fin.cons b (Function.update I l p))) := by
    simp only [Finset.mul_sum]
    rw [cb_swap22]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  have e1 : ∑ a, ∑ b, ∑ x, D.P a x * D.Γ b v x * T (Fin.cons a (Fin.cons b I)) =
      ∑ a, ∑ b, D.P a b * ∑ p, D.Γ p v b * T (Fin.cons a (Fin.cons p I)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  have e2 : ∑ a, ∑ b, ∑ x, D.Γ a v x * D.P x b * T (Fin.cons a (Fin.cons b I)) =
      ∑ a, ∑ b, D.P a b * ∑ p, D.Γ p v a * T (Fin.cons p (Fin.cons b I)) := by
    simp only [Finset.mul_sum]
    conv_lhs => rw [cb_rev3]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a _ => ?_
    ring
  have hA : ∑ a, ∑ b, D.d v (D.P a b) * T (Fin.cons a (Fin.cons b I)) =
      -(∑ a, ∑ b, D.P a b * ∑ p, D.Γ p v a * T (Fin.cons p (Fin.cons b I)))
      - ∑ a, ∑ b, D.P a b * ∑ p, D.Γ p v b * T (Fin.cons a (Fin.cons p I)) := by
    simp only [D.dP, neg_mul, Finset.sum_mul, add_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    rw [e1, e2]
    ring
  rw [hL, hB, hA]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- The curvature `rup` lowers to `riemLow`. -/
theorem rup_eq (p i j q : Fin n) :
    rup D.D' D.Γ p i j q = ∑ x, D.P p x * riemLow D.D' D.g D.P i j q x := by
  have h := congrFun (congrFun (BianchiAux.F_eq D.d D.g D.P D.hg D.hP D.hgP D.hPg i j) p) q
  simp only [BianchiAux.bFM, BianchiAux.bdM_apply, BianchiAux.bAM, BianchiAux.bLM,
    Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply] at h
  simp only [rup, cb_Γ_eq, cb_D'_eq, Finset.sum_sub_distrib]
  linear_combination h

/-- Explicit expansion of `∇∇T` at `a :: b :: K`. -/
theorem cb_cv_cv_cons {k : ℕ} (T : Ten R n k) (a b : Fin n) (K : Fin k → Fin n) :
    D.cv (D.cv T) (Fin.cons a (Fin.cons b K)) =
      D.d a (D.d b (T K))
      - ∑ l, ∑ q, D.d a (D.Γ q b (K l)) * T (Function.update K l q)
      - ∑ l, ∑ q, D.Γ q b (K l) * D.d a (T (Function.update K l q))
      - ∑ p, D.Γ p a b * D.cv T (Fin.cons p K)
      - ∑ l, ∑ p, D.Γ p a (K l) * D.d b (T (Function.update K l p))
      + ∑ l', ∑ p, ∑ l, ∑ q, D.Γ p a (K l') * (D.Γ q b (Function.update K l' p l) *
          T (Function.update (Function.update K l' p) l q)) := by
  rw [cb_cv_cons, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update,
    D.cb_cv_cons T b]
  simp only [map_sub, map_sum, cb_leib, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

/-- A block of the quadratic terms of `∇∇T`. -/
noncomputable def cbF {k : ℕ} (T : Ten R n k) (K : Fin k → Fin n) (a b : Fin n)
    (l' l : Fin k) : R :=
  ∑ p, ∑ q, D.Γ p a (K l') * (D.Γ q b (Function.update K l' p l) *
    T (Function.update (Function.update K l' p) l q))

theorem cb_F_off {k : ℕ} (T : Ten R n k) (K : Fin k → Fin n) (a b : Fin n) (l' l : Fin k)
    (h : l' ≠ l) : D.cbF T K a b l' l = D.cbF T K b a l l' := by
  simp only [cbF, Function.update_of_ne h.symm, Function.update_of_ne h,
    Function.update_comm h.symm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

theorem cb_F_diag {k : ℕ} (T : Ten R n k) (K : Fin k → Fin n) (a b : Fin n) (l : Fin k) :
    D.cbF T K a b l l =
      ∑ q, (∑ r, D.Γ q b r * D.Γ r a (K l)) * T (Function.update K l q) := by
  simp only [cbF, Function.update_self, Function.update_idem, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  ring

theorem cb_Q_antisymm {k : ℕ} (T : Ten R n k) (a b : Fin n) (K : Fin k → Fin n) :
    (∑ l', ∑ p, ∑ l, ∑ q, D.Γ p a (K l') * (D.Γ q b (Function.update K l' p l) *
          T (Function.update (Function.update K l' p) l q)))
    - (∑ l', ∑ p, ∑ l, ∑ q, D.Γ p b (K l') * (D.Γ q a (Function.update K l' p l) *
          T (Function.update (Function.update K l' p) l q)))
    = ∑ l, ∑ q, (∑ r, (D.Γ q b r * D.Γ r a (K l) - D.Γ q a r * D.Γ r b (K l))) *
        T (Function.update K l q) := by
  have hsw : ∀ x y : Fin n, (∑ l', ∑ p, ∑ l, ∑ q, D.Γ p x (K l') *
      (D.Γ q y (Function.update K l' p l) * T (Function.update (Function.update K l' p) l q)))
      = ∑ l', ∑ l, D.cbF T K x y l' l :=
    fun x y => Finset.sum_congr rfl fun l' _ => Finset.sum_comm
  rw [hsw a b, hsw b a]
  have h2 : ∑ l', ∑ l, D.cbF T K b a l' l = ∑ l', ∑ l, D.cbF T K b a l l' := Finset.sum_comm
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l']
  · rw [cb_F_diag, cb_F_diag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_sub_distrib, sub_mul]
  · intro l _ hl
    rw [D.cb_F_off T K a b l' l (Ne.symm hl), sub_self]
  · intro h
    exact absurd (Finset.mem_univ l') h

/-- The Ricci identity. -/
theorem ricci_id {k : ℕ} (T : Ten R n k) (a b : Fin n) (K : Fin k → Fin n) :
    D.cv (D.cv T) (Fin.cons a (Fin.cons b K)) - D.cv (D.cv T) (Fin.cons b (Fin.cons a K)) =
      -∑ l, ∑ p, rup D.D' D.Γ p a b (K l) * T (Function.update K l p) := by
  rw [cb_cv_cv_cons, cb_cv_cv_cons]
  have hQ := D.cb_Q_antisymm T a b K
  have hdd : D.d a (D.d b (T K)) = D.d b (D.d a (T K)) := D.hd a b _
  have hZ : ∑ p, D.Γ p a b * D.cv T (Fin.cons p K) = ∑ p, D.Γ p b a * D.cv T (Fin.cons p K) :=
    Finset.sum_congr rfl fun p _ => by rw [D.Γ_symm p a b]
  have hR : ∑ l, ∑ p, rup D.D' D.Γ p a b (K l) * T (Function.update K l p) =
      ∑ l, ∑ q, D.d a (D.Γ q b (K l)) * T (Function.update K l q)
      - ∑ l, ∑ q, D.d b (D.Γ q a (K l)) * T (Function.update K l q)
      - ∑ l, ∑ q, (∑ r, (D.Γ q b r * D.Γ r a (K l) - D.Γ q a r * D.Γ r b (K l))) *
          T (Function.update K l q) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [rup, cb_D'_eq, Finset.sum_sub_distrib]
    ring
  rw [hR]
  linear_combination hdd - hZ + hQ

/-- The time derivative of `∇`. -/
theorem dt_cv {k : ℕ} (S : Ten R n k) (I : Fin (k + 1) → Fin n) :
    D.dt (D.cv S I) = D.cv (dtT D.dt S) I -
      ∑ l, ∑ p, D.dt (D.Γ p (I 0) (I l.succ)) * S (Function.update (Fin.tail I) l p) := by
  simp only [RFData.cv, cov, RFData.D', dtT, map_sub, map_sum, cb_leib, D.hdt,
    Finset.sum_add_distrib]
  ring

/-- The time derivative of the inverse metric. -/
theorem dtP (i j : Fin n) :
    D.dt (D.P i j) = -∑ a, ∑ b, D.P i a * D.dt (D.g a b) * D.P b j := by
  exact D.cb_dP_gen D.dt i j

/-- `∇ Ric` written out. -/
theorem cb_cv_ric (a b c : Fin n) :
    D.cv D.ric ![a, b, c] = D.d a (ricci (fun k => ⇑(D.d k)) D.g D.P b c)
      - ∑ y, D.Γ y a b * ricci (fun k => ⇑(D.d k)) D.g D.P y c
      - ∑ y, D.Γ y a c * ricci (fun k => ⇑(D.d k)) D.g D.P b y := by
  show D.cv D.ric (Fin.cons a ![b, c]) = _
  rw [cb_cv_cons, Fin.sum_univ_two]
  simp [RFData.ric, cb_D'_eq]
  ring

/-- The time derivative of the Christoffel symbols under Ricci flow. -/
theorem dt_Γ (p i j : Fin n) :
    D.dt (D.Γ p i j) = -∑ x, D.P p x *
      (D.cv D.ric ![i, j, x] + D.cv D.ric ![j, i, x] - D.cv D.ric ![x, i, j]) := by
  have hRs : ∀ x y, ricci (fun k => ⇑(D.d k)) D.g D.P x y = ricci (fun k => ⇑(D.d k)) D.g D.P y x :=
    ricci_symm_abstract D.d D.hd D.g D.P D.hg D.hP D.hgP D.hPg
  have hdtK : ∀ x y z, D.dt (chrisK D.D' D.g x y z) =
      -(D.d x (ricci (fun k => ⇑(D.d k)) D.g D.P y z)
        + D.d y (ricci (fun k => ⇑(D.d k)) D.g D.P x z)
        - D.d z (ricci (fun k => ⇑(D.d k)) D.g D.P x y)) := by
    intro x y z
    simp only [chrisK, cb_D'_eq, Derivation.map_smul, map_add, map_sub, D.hdt, D.hflow, map_neg]
    rw [hRs z y, hRs z x, hRs y x]
    module
  have hdtP : ∀ x y, D.dt (D.P x y) =
      2 * ∑ a, ∑ b, D.P x a * ricci (fun k => ⇑(D.d k)) D.g D.P a b * D.P b y := by
    intro x y
    rw [D.dtP]
    simp only [D.hflow, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hRs b a]; ring
  have hΓdef : ∀ x y z, D.Γ x y z = ∑ l, D.P x l * chrisK D.D' D.g y z l := fun _ _ _ => rfl
  have hsym : ∀ x, D.cv D.ric ![i, j, x] + D.cv D.ric ![j, i, x] - D.cv D.ric ![x, i, j] =
      (D.d i (ricci (fun k => ⇑(D.d k)) D.g D.P j x)
        + D.d j (ricci (fun k => ⇑(D.d k)) D.g D.P i x)
        - D.d x (ricci (fun k => ⇑(D.d k)) D.g D.P i j))
      - 2 * ∑ y, D.Γ y i j * ricci (fun k => ⇑(D.d k)) D.g D.P y x := by
    intro x
    rw [cb_cv_ric, cb_cv_ric, cb_cv_ric]
    have e1 : ∑ y, D.Γ y x i * ricci (fun k => ⇑(D.d k)) D.g D.P y j =
        ∑ y, D.Γ y i x * ricci (fun k => ⇑(D.d k)) D.g D.P j y :=
      Finset.sum_congr rfl fun y _ => by rw [D.Γ_symm y x i, hRs y j]
    have e2 : ∑ y, D.Γ y x j * ricci (fun k => ⇑(D.d k)) D.g D.P i y =
        ∑ y, D.Γ y j x * ricci (fun k => ⇑(D.d k)) D.g D.P i y :=
      Finset.sum_congr rfl fun y _ => by rw [D.Γ_symm y x j]
    have e3 : ∑ y, D.Γ y j i * ricci (fun k => ⇑(D.d k)) D.g D.P y x =
        ∑ y, D.Γ y i j * ricci (fun k => ⇑(D.d k)) D.g D.P y x :=
      Finset.sum_congr rfl fun y _ => by rw [D.Γ_symm y j i]
    rw [e1, e2, e3]
    ring
  simp only [hsym]
  have key : ∑ l, (2 * ∑ a, ∑ b, D.P p a * ricci (fun k => ⇑(D.d k)) D.g D.P a b * D.P b l) *
      chrisK D.D' D.g i j l =
      2 * ∑ x, D.P p x * ∑ y, D.Γ y i j * ricci (fun k => ⇑(D.d k)) D.g D.P y x := by
    simp only [hΓdef, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [cb_rot3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun l _ => ?_
    rw [hRs a b]
    ring
  rw [hΓdef p i j, map_sum]
  simp only [cb_leib, hdtK, hdtP, Finset.sum_add_distrib]
  rw [key]
  have e4 : ∑ x, D.P p x * ((D.d i (ricci (fun k => ⇑(D.d k)) D.g D.P j x)
        + D.d j (ricci (fun k => ⇑(D.d k)) D.g D.P i x)
        - D.d x (ricci (fun k => ⇑(D.d k)) D.g D.P i j))
      - 2 * ∑ y, D.Γ y i j * ricci (fun k => ⇑(D.d k)) D.g D.P y x) =
      ∑ x, D.P p x * (D.d i (ricci (fun k => ⇑(D.d k)) D.g D.P j x)
        + D.d j (ricci (fun k => ⇑(D.d k)) D.g D.P i x)
        - D.d x (ricci (fun k => ⇑(D.d k)) D.g D.P i j))
      - 2 * ∑ x, D.P p x * ∑ y, D.Γ y i j * ricci (fun k => ⇑(D.d k)) D.g D.P y x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e4]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

end RFData

end Shi
end Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
