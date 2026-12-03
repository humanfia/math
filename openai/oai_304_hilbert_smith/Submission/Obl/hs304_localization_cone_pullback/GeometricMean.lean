-- Written for o260 by session x1274 (o249 x1220).
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Submission.Lib.HS304TranslatedDuality
import Submission.Lib.HS304SignatureAlgebra.WittIsometry

/-!
# Lagrangians from a positive comparison (geometric mean)

Let `T = (L --i--> M --p--> D L --κ--> L[1])` be a distinguished triangle whose
connecting map is self-dual, and let `A` be a symmetric form on `M`. If an
automorphism `k` of `M` satisfies `k ≫ b ≫ D(i ≫ k) = p` (where `b` is the
pairing of `A`), then `L` is an actual lagrangian of `A`, with inclusion
`i ≫ k`: the transported triangle `k · T` is distinguished and has exactly the
lagrangian shape. No octahedron is used.

The condition holds with `k` the square root of `1 + n` whenever `n` is a
nilpotent endomorphism of `M` which is self-adjoint for `b` and satisfies
`(1 + n) ≫ b ≫ D(i) = p`. The square root is the truncated binomial series of
`(1 + X)^(1/2)`, a polynomial in `n`.

This replaces the arithmetic average `i ≫ (1 + n/2)` of the inclusion (whose
cone is unknown) by the geometric mean `i ≫ (1 + n)^(1/2)` (whose cone is the
transported one).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304SignatureAlgebra (lagrangianOfIsometry isometrySymm)

noncomputable section

section SquareRoot

open Polynomial

/-- The truncated binomial series of `(1 + X) ^ (1 / 2)`. -/
def halfBinomialPoly (N : ℕ) : ℚ[X] :=
  PowerSeries.trunc N (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))

theorem binomialSeries_half_mul_self :
    PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + PowerSeries.X := by
  rw [← PowerSeries.binomialSeries_add]
  have h : (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) := by norm_num
  rw [h, PowerSeries.binomialSeries_nat, pow_one]

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Evaluation at an element whose `N`-th power vanishes only sees the
truncation of a polynomial below degree `N`. -/
theorem aeval_trunc_of_pow_eq_zero {x : A} {N : ℕ} (hx : x ^ N = 0) (q : ℚ[X]) :
    aeval x (PowerSeries.trunc N (q : PowerSeries ℚ)) = aeval x q := by
  obtain ⟨r, hr⟩ : (X : ℚ[X]) ^ N ∣ q - PowerSeries.trunc N (q : PowerSeries ℚ) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc]
    simp [hd, Polynomial.coeff_coe]
  have h := congrArg (aeval x) hr
  rw [map_sub, map_mul, map_pow, aeval_X, hx, zero_mul, sub_eq_zero] at h
  exact h.symm

/-- The truncated half binomial series is a square root of `1 + x` for a
nilpotent `x`. -/
theorem halfBinomialPoly_mul_self {x : A} {N : ℕ} (hx : x ^ N = 0) :
    aeval x (halfBinomialPoly (N + 2)) * aeval x (halfBinomialPoly (N + 2)) = 1 + x := by
  have hx' : x ^ (N + 2) = 0 := by rw [pow_add, hx, zero_mul]
  rw [← map_mul, ← aeval_trunc_of_pow_eq_zero hx', Polynomial.coe_mul, halfBinomialPoly,
    PowerSeries.trunc_trunc_mul_trunc, binomialSeries_half_mul_self, map_add,
    PowerSeries.trunc_one, PowerSeries.trunc_X, map_add, map_one, aeval_X]

end SquareRoot

universe v u

variable {K : Type u} [Category.{v} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K]

section Twist

/-- **Geometric mean.** If an automorphism `k` of the object of a symmetric
form carries the prescribed pairing on the inclusion to the projection of a
distinguished triangle with self-dual connecting map, the first object is an
actual lagrangian, with inclusion `i ≫ k`. -/
def lagrangianOfTwist (D : Duality K) (A : D.Form) {L : K}
    (i : L ⟶ A.obj) (p : A.obj ⟶ D.obj L) (κ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk i p κ ∈ distTriang K)
    (hκ : κ ≫ (shiftFunctor K (1 : ℤ)).map (D.eta L).hom =
      (D.dualTriangle (Triangle.mk i p κ)).mor₃)
    (k : A.obj ≅ A.obj)
    (hk : k.hom ≫ A.pairing.hom ≫ D.map (i ≫ k.hom) = p) : A.Lagrangian where
  obj := L
  inclusion := i ≫ k.hom
  connecting := κ
  distinguished := by
    have h₂ : A.pairing.hom ≫ D.map (i ≫ k.hom) = k.inv ≫ p := by
      rw [← hk, Iso.inv_hom_id_assoc]
    change Triangle.mk (i ≫ k.hom) (A.pairing.hom ≫ D.map (i ≫ k.hom)) κ ∈ distTriang K
    rw [h₂]
    refine isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) k.symm (Iso.refl _) ?_ ?_ ?_)
    · simp
    · simp
    · simp
  selfdual := by
    rw [dualTriangle_mor₃] at hκ ⊢
    exact hκ

end Twist

section SelfAdjoint

variable [Linear ℚ K]

/-- A duality acts `ℚ`-linearly on morphisms. -/
theorem duality_map_ratSMul (D : Duality K) {X Y : K} (r : ℚ) (f : X ⟶ Y) :
    D.map (r • f) = r • D.map f := by
  letI := D.additive
  let μ : (X ⟶ Y) →+ (D.obj Y ⟶ D.obj X) :=
    { toFun := D.map
      map_zero' := by simp [Duality.map]
      map_add' := by intro f g; simp [Duality.map] }
  exact μ.toRatLinearMap.map_smul r f

theorem duality_map_add' (D : Duality K) {X Y : K} (f g : X ⟶ Y) :
    D.map (f + g) = D.map f + D.map g := by
  letI := D.additive
  simp [Duality.map]

/-- Polynomials in an endomorphism which is self-adjoint for a pairing are
again self-adjoint for it. -/
theorem selfAdjoint_aeval (D : Duality K) {M : K} (b : M ⟶ D.obj M) (n : End M)
    (hn : b ≫ D.map n = n ≫ b) (q : Polynomial ℚ) :
    b ≫ D.map (Polynomial.aeval n q) = Polynomial.aeval n q ≫ b := by
  have hpow : ∀ k : ℕ, b ≫ D.map (n ^ k) = (n ^ k : End M) ≫ b := by
    intro k
    induction k with
    | zero =>
      change b ≫ D.map (𝟙 M) = 𝟙 M ≫ b
      simp
    | succ k ih =>
      have hc : (n ^ k * n : End M) = n * n ^ k := pow_mul_comm' n k
      have e1 : (n ^ (k + 1) : End M) = n ≫ (n ^ k : End M) := by
        rw [pow_succ]; rfl
      have e2 : (n ^ (k + 1) : End M) = (n ^ k : End M) ≫ n := by
        rw [pow_succ, hc]; rfl
      calc
        b ≫ D.map (n ^ (k + 1)) = b ≫ D.map (n ^ k) ≫ D.map n := by
          rw [e1, Duality.map_comp]
        _ = (n ^ k : End M) ≫ b ≫ D.map n := by rw [← Category.assoc, ih, Category.assoc]
        _ = (n ^ k : End M) ≫ n ≫ b := by rw [hn]
        _ = (n ^ (k + 1) : End M) ≫ b := by rw [e2, Category.assoc]
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change b ≫ D.map (Polynomial.aeval n p + Polynomial.aeval n q) =
      (Polynomial.aeval n p + Polynomial.aeval n q) ≫ b
    rw [duality_map_add', Preadditive.comp_add, Preadditive.add_comp, hp, hq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial]
    have e : (algebraMap ℚ (End M) a * n ^ k : End M) = a • (n ^ k : End M) := by
      rw [Algebra.smul_def]
    rw [e]
    change b ≫ D.map (a • (n ^ k : M ⟶ M)) = (a • (n ^ k : M ⟶ M)) ≫ b
    rw [duality_map_ratSMul, Linear.comp_smul, Linear.smul_comp, hpow]

end SelfAdjoint

section Nilpotent

variable [Linear ℚ K]

/-- A nilpotent endomorphism `n` which is self-adjoint for a pairing `b` has a
square root of `1 + n` among the automorphisms: `k b D(k) = (1 + n) b`. -/
theorem exists_sqrt_twist (D : Duality K) {M : K} (b : M ⟶ D.obj M)
    (n : End M) (N : ℕ) (hN : n ^ N = 0) (hsa : b ≫ D.map n = n ≫ b) :
    ∃ k : M ≅ M, k.hom ≫ b ≫ D.map k.hom = ((1 : End M) + n) ≫ b := by
  let y : End M := Polynomial.aeval n (halfBinomialPoly (N + 2))
  have hy : y * y = 1 + n := halfBinomialPoly_mul_self hN
  have hysa : b ≫ D.map y = y ≫ b := selfAdjoint_aeval D b n hsa _
  have hunit : IsUnit (1 + n : End M) := IsNilpotent.isUnit_one_add ⟨N, hN⟩
  let u := hunit.unit
  have hyu : y * (u : End M) = (u : End M) * y := by
    change y * (1 + n) = (1 + n) * y
    rw [← hy, mul_assoc]
  have hcomm : Commute y (↑u⁻¹ : End M) := Commute.units_inv_right hyu
  let w : End M := y * ↑u⁻¹
  have hyw : y * w = 1 := by
    change y * (y * ↑u⁻¹) = 1
    rw [← mul_assoc, hy]
    exact u.mul_inv
  have hwy : w * y = 1 := by
    change y * ↑u⁻¹ * y = 1
    rw [hcomm.eq, mul_assoc, hy]
    exact u.inv_mul
  refine ⟨{ hom := y, inv := w, hom_inv_id := hwy, inv_hom_id := hyw }, ?_⟩
  change y ≫ b ≫ D.map y = ((1 : End M) + n) ≫ b
  have hyy : y ≫ y = ((1 : End M) + n) := hy
  rw [hysa, ← Category.assoc, hyy]

/-- **Core from a nilpotent self-adjoint correction.** If a nilpotent
endomorphism `n` of the form's object is self-adjoint for its pairing and
`(1 + n) ≫ b ≫ D(i) = p` for a distinguished triangle `(i, p, κ)` with
self-dual connecting map, the first object of the triangle is an actual
lagrangian. -/
theorem exists_lagrangian_of_nilpotent_correction (D : Duality K) (A : D.Form) {L : K}
    (i : L ⟶ A.obj) (p : A.obj ⟶ D.obj L) (κ : D.obj L ⟶ L⟦(1 : ℤ)⟧)
    (hT : Triangle.mk i p κ ∈ distTriang K)
    (hκ : κ ≫ (shiftFunctor K (1 : ℤ)).map (D.eta L).hom =
      (D.dualTriangle (Triangle.mk i p κ)).mor₃)
    (n : End A.obj) (N : ℕ) (hN : n ^ N = 0)
    (hsa : A.pairing.hom ≫ D.map n = n ≫ A.pairing.hom)
    (hp : ((1 : End A.obj) + n) ≫ A.pairing.hom ≫ D.map i = p) :
    ∃ Λ : A.Lagrangian, Λ.obj = L := by
  obtain ⟨k, hk⟩ := exists_sqrt_twist D A.pairing.hom n N hN hsa
  refine ⟨lagrangianOfTwist D A i p κ hT hκ k ?_, rfl⟩
  rw [Duality.map_comp, ← hp]
  simpa only [Category.assoc] using congrArg (· ≫ D.map i) hk

/-- Two symmetric pairings on one object whose normalized difference
`(c - b) b⁻¹` is nilpotent are isometric: the binomial square root of `c b⁻¹`
carries `b` to `c`. -/
theorem isometry_of_nilpotent_pairing_difference (D : Duality K) {Z : K}
    (b c : Z ≅ D.obj Z)
    (hb : b.hom = (D.eta Z).hom ≫ D.map b.hom)
    (hc : c.hom = (D.eta Z).hom ≫ D.map c.hom)
    (hx : IsNilpotent (R := End Z) ((c.hom - b.hom) ≫ b.inv)) :
    Nonempty ((⟨Z, c, hc⟩ : D.Form).Isometry (⟨Z, b, hb⟩ : D.Form)) := by
  letI := D.additive
  let x : End Z := (c.hom - b.hom) ≫ b.inv
  obtain ⟨N, hN⟩ := hx
  have hinv : b.hom ≫ D.map b.inv = (D.eta Z).hom := by
    rw [hb, Category.assoc, ← Duality.map_comp, Iso.inv_hom_id, Duality.map_id,
      Category.comp_id]
  have hd : c.hom - b.hom = (D.eta Z).hom ≫ D.map (c.hom - b.hom) := by
    simp only [Duality.map, op_sub, Functor.map_sub, Preadditive.comp_sub]
    exact congrArg₂ HSub.hSub hc hb
  have hsa : b.hom ≫ D.map x = x ≫ b.hom := by
    change b.hom ≫ D.map ((c.hom - b.hom) ≫ b.inv) = ((c.hom - b.hom) ≫ b.inv) ≫ b.hom
    rw [Duality.map_comp, ← Category.assoc, hinv, ← hd, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  obtain ⟨k, hk⟩ := exists_sqrt_twist D b.hom x N hN hsa
  refine ⟨⟨k, ?_⟩⟩
  change k.hom ≫ b.hom ≫ D.map k.hom = c.hom
  rw [hk]
  change (𝟙 Z + (c.hom - b.hom) ≫ b.inv) ≫ b.hom = c.hom
  rw [Preadditive.add_comp, Category.id_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  abel

/-- A lagrangian of one symmetric pairing is carried, with the same object,
to a lagrangian of every symmetric pairing with nilpotent normalized
difference from it. -/
theorem exists_lagrangian_of_nilpotent_pairing_difference (D : Duality K) {Z : K}
    (b c : Z ≅ D.obj Z)
    (hb : b.hom = (D.eta Z).hom ≫ D.map b.hom)
    (hc : c.hom = (D.eta Z).hom ≫ D.map c.hom)
    (hx : IsNilpotent (R := End Z) ((c.hom - b.hom) ≫ b.inv))
    (Λ : (⟨Z, b, hb⟩ : D.Form).Lagrangian) :
    ∃ Λ' : (⟨Z, c, hc⟩ : D.Form).Lagrangian, Λ'.obj = Λ.obj := by
  obtain ⟨e⟩ := isometry_of_nilpotent_pairing_difference D b c hb hc hx
  exact ⟨lagrangianOfIsometry (isometrySymm e) Λ, rfl⟩

end Nilpotent

end

end Submission.Obl.hs304_localization_cone_pullback
