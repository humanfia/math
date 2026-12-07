import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Defs

/-!
# Tensor calculus in a differential ring

`R` is a commutative `ℝ`-algebra with commuting derivations `d i` (space) and `dt` (time).
A covariant `k`-tensor is a function `(Fin k → Fin n) → R` of its index tuple. `cov` is the
covariant derivative of a connection with coefficients `Γ p i j = Γᵖᵢⱼ`; the new index is
placed first. `nab m` is `∇ᵐ Rm`.

Bilinear operations between tensors built from the metric are described by the syntax `BOp`
(and linear ones by `LOp`); all of them are parallel, so `∇` satisfies a Leibniz rule for
them, and they satisfy crude pointwise bounds.
-/

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
namespace Shi

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

section Defs

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-- Covariant `k`-tensors with values in `R`. -/
abbrev Ten (R : Type*) (n k : ℕ) := (Fin k → Fin n) → R

/-- The covariant derivative of a covariant tensor; the new index is the first one. -/
def cov (d : Fin n → R → R) (Γ : Fin n → Fin n → Fin n → R) {k : ℕ} (S : Ten R n k) :
    Ten R n (k + 1) :=
  fun I => d (I 0) (S (Fin.tail I)) -
    ∑ l : Fin k, ∑ p : Fin n, Γ p (I 0) (I l.succ) * S (Function.update (Fin.tail I) l p)

/-- The curvature of `Γ`: `R(∂ᵢ, ∂ⱼ) ∂_q = Σₚ (rup Γ p i j q) ∂ₚ`. -/
def rup (d : Fin n → R → R) (Γ : Fin n → Fin n → Fin n → R) (p i j q : Fin n) : R :=
  d i (Γ p j q) - d j (Γ p i q) + ∑ r, (Γ p i r * Γ r j q - Γ p j r * Γ r i q)

/-- Contraction of the first two indices with `P`. -/
def contr (P : Fin n → Fin n → R) {k : ℕ} (T : Ten R n (k + 2)) : Ten R n k :=
  fun I => ∑ a, ∑ b, P a b * T (Fin.cons a (Fin.cons b I))

/-- The rough Laplacian `Pᵃᵇ ∇ₐ ∇_b S` of a tensor. -/
def lapT (d : Fin n → R → R) (Γ : Fin n → Fin n → Fin n → R) (P : Fin n → Fin n → R)
    {k : ℕ} (S : Ten R n k) : Ten R n k :=
  contr P (cov d Γ (cov d Γ S))

/-- The pointwise inner product of two covariant `k`-tensors. -/
def inner (P : Fin n → Fin n → R) {k : ℕ} (S T : Ten R n k) : R :=
  ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, (∏ l, P (I l) (J l)) * S I * T J

/-- The Riemann tensor `Rm(∂ᵢ, ∂ⱼ, ∂ₖ, ∂ₗ) = ⟪R(∂ᵢ, ∂ⱼ) ∂ₖ, ∂ₗ⟫`. -/
noncomputable def rm (d : Fin n → R → R) (g P : Fin n → Fin n → R) : Ten R n 4 :=
  fun I => riemLow d g P (I 0) (I 1) (I 2) (I 3)

/-- `∇ᵐ Rm` for the Levi-Civita connection. -/
noncomputable def nab (d : Fin n → R → R) (g P : Fin n → Fin n → R) : (m : ℕ) → Ten R n (m + 4)
  | 0 => rm d g P
  | m + 1 => cov d (christ d g P) (nab d g P m)

/-- The time derivative of a tensor. -/
def dtT (dt : R → R) {k : ℕ} (S : Ten R n k) : Ten R n k := fun I => dt (S I)

end Defs

/-! ### The standing hypotheses -/

/-- Commuting derivations `d i` (space) and `dt` (time), a symmetric metric `g` with
two-sided inverse `P`, evolving by Ricci flow `∂ₜ g = -2 Ric`. -/
structure RFData (R : Type*) [CommRing R] [Algebra ℝ R] (n : ℕ) where
  d : Fin n → Derivation ℝ R R
  dt : Derivation ℝ R R
  g : Fin n → Fin n → R
  P : Fin n → Fin n → R
  hd : ∀ i j f, d i (d j f) = d j (d i f)
  hdt : ∀ i f, dt (d i f) = d i (dt f)
  hg : ∀ i j, g i j = g j i
  hP : ∀ i j, P i j = P j i
  hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0
  hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0
  hflow : ∀ i j, dt (g i j) =
    -(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i)

namespace RFData

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ} (D : RFData R n)

/-- The spatial derivations as functions. -/
def D' : Fin n → R → R := fun k => ⇑(D.d k)

/-- The Christoffel symbols `Γᵖᵢⱼ` of the metric. -/
noncomputable def Γ : Fin n → Fin n → Fin n → R := christ D.D' D.g D.P

/-- The covariant derivative of the metric. -/
noncomputable def cv {k : ℕ} (S : Ten R n k) : Ten R n (k + 1) := cov D.D' D.Γ S

/-- `∇ᵐ Rm`. -/
noncomputable def N (m : ℕ) : Ten R n (m + 4) := nab D.D' D.g D.P m

/-- The rough Laplacian. -/
noncomputable def lp {k : ℕ} (S : Ten R n k) : Ten R n k := lapT D.D' D.Γ D.P S

/-- The heat operator `∂ₜ - Δ` on tensors. -/
noncomputable def heat {k : ℕ} (S : Ten R n k) : Ten R n k := fun I => D.dt (S I) - D.lp S I

/-- The scalar Laplacian. -/
noncomputable def lap0 (f : R) : R := lap D.D' D.g D.P f

end RFData

/-! ### Syntax of parallel linear and bilinear operations -/

/-- Linear operations `Ten a → Ten c` built from reindexing, contraction with `P` and
passive leading indices. -/
inductive LOp : ℕ → ℕ → Type
  | id {a : ℕ} : LOp a a
  | re {a c c' : ℕ} (e : Fin c ≃ Fin c') : LOp a c → LOp a c'
  | ct {a c : ℕ} : LOp a (c + 2) → LOp a c
  | pass {a c : ℕ} : LOp a c → LOp (a + 1) (c + 1)
  | add {a c : ℕ} : LOp a c → LOp a c → LOp a c
  | smul {a c : ℕ} (r : ℝ) : LOp a c → LOp a c
  | zero {a c : ℕ} : LOp a c

/-- Bilinear operations `Ten a → Ten b → Ten c`. `act1 l` lets a `2`-tensor `A` act on the
index `l` of `S`: `(A ⋆ₗ S)_J = Σ_{p,x} Pᵖˣ A_{J_l x} S_{J[l ↦ p]}`. -/
inductive BOp : ℕ → ℕ → ℕ → Type
  | act1 {k : ℕ} (l : Fin k) : BOp 2 k k
  | passL {a b c : ℕ} : BOp a b c → BOp (a + 1) b (c + 1)
  | passR {a b c : ℕ} : BOp a b c → BOp a (b + 1) (c + 1)
  | ct {a b c : ℕ} : BOp a b (c + 2) → BOp a b c
  | re {a b c c' : ℕ} (e : Fin c ≃ Fin c') : BOp a b c → BOp a b c'
  | lx {a a' b c : ℕ} (L : LOp a' a) : BOp a b c → BOp a' b c
  | ly {a b b' c : ℕ} (L : LOp b' b) : BOp a b c → BOp a b' c
  | add {a b c : ℕ} : BOp a b c → BOp a b c → BOp a b c
  | smul {a b c : ℕ} (r : ℝ) : BOp a b c → BOp a b c
  | zero {a b c : ℕ} : BOp a b c

section Eval

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-- Evaluation of a linear operation. -/
noncomputable def LOp.eval (P : Fin n → Fin n → R) : {a c : ℕ} → LOp a c → Ten R n a → Ten R n c
  | _, _, .id, T => T
  | _, _, .re e L, T => fun I => LOp.eval P L T (I ∘ e)
  | _, _, .ct L, T => fun I => ∑ a, ∑ b, P a b * LOp.eval P L T (Fin.cons a (Fin.cons b I))
  | _, _, .pass L, T => fun I => LOp.eval P L (fun J => T (Fin.cons (I 0) J)) (Fin.tail I)
  | _, _, .add L₁ L₂, T => fun I => LOp.eval P L₁ T I + LOp.eval P L₂ T I
  | _, _, .smul r L, T => fun I => r • LOp.eval P L T I
  | _, _, .zero, _ => fun _ => 0

/-- Evaluation of a bilinear operation. -/
noncomputable def BOp.eval (P : Fin n → Fin n → R) :
    {a b c : ℕ} → BOp a b c → Ten R n a → Ten R n b → Ten R n c
  | _, _, _, .act1 l, A, S => fun J =>
      ∑ p, ∑ x, P p x * A ![J l, x] * S (Function.update J l p)
  | _, _, _, .passL op, X, Y => fun I =>
      BOp.eval P op (fun J => X (Fin.cons (I 0) J)) Y (Fin.tail I)
  | _, _, _, .passR op, X, Y => fun I =>
      BOp.eval P op X (fun J => Y (Fin.cons (I 0) J)) (Fin.tail I)
  | _, _, _, .ct op, X, Y => fun I =>
      ∑ a, ∑ b, P a b * BOp.eval P op X Y (Fin.cons a (Fin.cons b I))
  | _, _, _, .re e op, X, Y => fun I => BOp.eval P op X Y (I ∘ e)
  | _, _, _, .lx L op, X, Y => BOp.eval P op (LOp.eval P L X) Y
  | _, _, _, .ly L op, X, Y => BOp.eval P op X (LOp.eval P L Y)
  | _, _, _, .add op₁ op₂, X, Y => fun I => BOp.eval P op₁ X Y I + BOp.eval P op₂ X Y I
  | _, _, _, .smul r op, X, Y => fun I => r • BOp.eval P op X Y I
  | _, _, _, .zero, _, _ => fun _ => 0

end Eval

/-- The action of a `2`-tensor on every index of a `k`-tensor. -/
def BOp.actAll (k : ℕ) : BOp 2 k k :=
  (List.finRange k).foldr (fun s op => BOp.add (BOp.act1 s) op) BOp.zero

/-- The permutation `(0 2 3 1)` used to contract the first and last index of a `4`-tensor. -/
def perm0231 : Fin 4 ≃ Fin 4 where
  toFun := ![0, 2, 3, 1]
  invFun := ![0, 3, 1, 2]
  left_inv := by decide
  right_inv := by decide

/-- The Ricci contraction `Ric_{yz} = Σ Pˣʷ Rm_{xyzw}`. -/
def ricL : LOp 4 2 := LOp.ct (LOp.re perm0231 LOp.id)

/-- A bound for the coefficients of a linear operation, given `|Pᵃᵇ| ≤ B`. -/
def LOp.bnd (n : ℕ) (B : ℝ) : {a c : ℕ} → LOp a c → ℝ
  | _, _, .id => 1
  | _, _, .re _ L => LOp.bnd n B L
  | _, _, .ct L => (n : ℝ) ^ 2 * B * LOp.bnd n B L
  | _, _, .pass L => LOp.bnd n B L
  | _, _, .add L₁ L₂ => LOp.bnd n B L₁ + LOp.bnd n B L₂
  | _, _, .smul r L => |r| * LOp.bnd n B L
  | _, _, .zero => 0

/-- A bound for the coefficients of a bilinear operation, given `|Pᵃᵇ| ≤ B`. -/
def BOp.bnd (n : ℕ) (B : ℝ) : {a b c : ℕ} → BOp a b c → ℝ
  | _, _, _, .act1 _ => (n : ℝ) ^ 2 * B
  | _, _, _, .passL op => BOp.bnd n B op
  | _, _, _, .passR op => BOp.bnd n B op
  | _, _, _, .ct op => (n : ℝ) ^ 2 * B * BOp.bnd n B op
  | _, _, _, .re _ op => BOp.bnd n B op
  | _, _, _, .lx L op => LOp.bnd n B L * BOp.bnd n B op
  | _, _, _, .ly L op => LOp.bnd n B L * BOp.bnd n B op
  | _, _, _, .add op₁ op₂ => BOp.bnd n B op₁ + BOp.bnd n B op₂
  | _, _, _, .smul r op => |r| * BOp.bnd n B op
  | _, _, _, .zero => 0

end Shi
end Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
