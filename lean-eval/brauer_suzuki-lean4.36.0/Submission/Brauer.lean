import Submission.ClassSum

set_option backward.isDefEq.respectTransparency false

namespace Submission.Brauer

open scoped BigOperators

/-- The conjugacy-class sum in the group algebra over `ZMod 2`. -/
noncomputable def involutionClassSum
    (G : Type*) [Group G] [Finite G] (t : G) :
    MonoidAlgebra (ZMod 2) G :=
  ∑ a : ClassSum.conjugateClass G t, MonoidAlgebra.single a.1 1

/-- Conjugation by an ambient group element permutes the conjugacy class. -/
def conjugateClassConjEquiv
    {G : Type*} [Group G] (t g : G) :
    ClassSum.conjugateClass G t ≃ ClassSum.conjugateClass G t where
  toFun a :=
    ⟨g * a.1 * g⁻¹, a.2.trans (isConj_iff.mpr ⟨g, rfl⟩)⟩
  invFun a :=
    ⟨g⁻¹ * a.1 * g,
      a.2.trans (isConj_iff.mpr ⟨g⁻¹, by simp⟩)⟩
  left_inv a := by
    apply Subtype.ext
    change g⁻¹ * (g * a.1 * g⁻¹) * g = a.1
    group
  right_inv a := by
    apply Subtype.ext
    change g * (g⁻¹ * a.1 * g) * g⁻¹ = a.1
    group

/-- Finite sums over the conjugacy class may be reindexed by conjugation. -/
theorem sum_conjugateClassConjEquiv
    {G : Type*} [Group G] [Finite G]
    (t g : G) {M : Type*} [AddCommMonoid M]
    (f : ClassSum.conjugateClass G t → M) :
    ∑ a, f (conjugateClassConjEquiv t g a) = ∑ a, f a :=
  (conjugateClassConjEquiv t g).sum_comp f

/-- The involution class sum commutes with every group-algebra basis unit. -/
theorem involutionClassSum_mul_single
    {G : Type*} [Group G] [Finite G]
    (t g : G) :
    involutionClassSum G t * MonoidAlgebra.single g 1 =
      MonoidAlgebra.single g 1 * involutionClassSum G t := by
  classical
  have hReindex :=
    sum_conjugateClassConjEquiv t g⁻¹
      (fun a : ClassSum.conjugateClass G t =>
        MonoidAlgebra.single (g * a.1) (1 : ZMod 2))
  dsimp only [involutionClassSum]
  rw [Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ a : ClassSum.conjugateClass G t,
        MonoidAlgebra.single a.1 1 * MonoidAlgebra.single g 1) =
        ∑ a : ClassSum.conjugateClass G t,
          MonoidAlgebra.single
            (g * (conjugateClassConjEquiv t g⁻¹ a).1) 1 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [MonoidAlgebra.single_mul_single]
      simp only [one_mul]
      congr 1
      change a.1 * g = g * (g⁻¹ * a.1 * (g⁻¹)⁻¹)
      group
    _ = ∑ a : ClassSum.conjugateClass G t,
        MonoidAlgebra.single (g * a.1) 1 := hReindex
    _ = ∑ a : ClassSum.conjugateClass G t,
        MonoidAlgebra.single g 1 * MonoidAlgebra.single a.1 1 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [MonoidAlgebra.single_mul_single]
      simp

/-- The involution class sum is central in the group algebra. -/
theorem involutionClassSum_mem_center
    {G : Type*} [Group G] [Finite G] (t : G) :
    involutionClassSum G t ∈
      Subring.center (MonoidAlgebra (ZMod 2) G) := by
  rw [Subring.mem_center_iff]
  intro z
  apply MonoidAlgebra.induction_on z
  · intro g
    exact (involutionClassSum_mul_single t g).symm
  · intro x y hx hy
    simp only [add_mul, mul_add, hx, hy]
  · intro r x hx
    simp only [smul_mul_assoc, mul_smul_comm, hx]

/-- In characteristic two, an odd number of copies of an element sums to
that element. -/
theorem sum_const_conjugateClass
    {G : Type*} [Group G] [Finite G]
    (t : G) (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (x : MonoidAlgebra (ZMod 2) G) :
    (∑ _a : ClassSum.conjugateClass G t, x) = x := by
  classical
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  apply Finsupp.ext
  intro g
  change Nat.card (ClassSum.conjugateClass G t) • x g = x g
  rw [nsmul_eq_mul, hodd.natCast_zmod_two, one_mul]

/-- The exact discrepancy-sandwich identity. If
`A = ∑ b∼t [b]` and `u b = A + [b]`, then
`∑ b, u b * u a * u b = A² * u a`. -/
theorem sum_involutionDiscrepancy_sandwich
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (a : ClassSum.conjugateClass G t) :
    let A := involutionClassSum G t
    let u : ClassSum.conjugateClass G t → MonoidAlgebra (ZMod 2) G :=
      fun b ↦ A + MonoidAlgebra.single b.1 1
    ∑ b, u b * u a * u b = A ^ 2 * u a := by
  classical
  let A := involutionClassSum G t
  let B : ClassSum.conjugateClass G t → MonoidAlgebra (ZMod 2) G :=
    fun b ↦ MonoidAlgebra.single b.1 1
  let u : ClassSum.conjugateClass G t → MonoidAlgebra (ZMod 2) G :=
    fun b ↦ A + B b
  have ht2 : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  have hBsq (b : ClassSum.conjugateClass G t) : B b * B b = 1 := by
    have hb2 := ClassSum.mul_self_eq_one_of_mem_conjugateClass ht2 b
    dsimp only [B]
    rw [MonoidAlgebra.single_mul_single, one_mul, hb2,
      ← MonoidAlgebra.one_def]
  have hAcomm (b : ClassSum.conjugateClass G t) :
      A * B b = B b * A :=
    involutionClassSum_mul_single t b.1
  have hBsum : (∑ b, B b) = A := by
    rfl
  have hAddSelf (x : MonoidAlgebra (ZMod 2) G) : x + x = 0 := by
    apply Finsupp.ext
    intro g
    exact Helpers.add_self_zmod_two (x g)
  have hMidpoint :
      (∑ b, B b * B a * B b) = A := by
    have hInv (b : ClassSum.conjugateClass G t) : b.1⁻¹ = b.1 := by
      rw [inv_eq_iff_mul_eq_one]
      exact ClassSum.mul_self_eq_one_of_mem_conjugateClass ht2 b
    calc
      (∑ b, B b * B a * B b) =
          ∑ b, B (ClassSum.midpointMap t a b) := by
        apply Finset.sum_congr rfl
        intro b _
        dsimp only [B, ClassSum.midpointMap]
        rw [MonoidAlgebra.single_mul_single,
          MonoidAlgebra.single_mul_single]
        simp only [one_mul]
        congr 1
        rw [hInv b]
      _ = ∑ b, B b :=
        (ClassSum.midpointMap_bijective t ht hisolated a).sum_comp B
      _ = A := hBsum
  have hExpand (b : ClassSum.conjugateClass G t) :
      u b * u a * u b =
        A * A * A + A * A * B a +
          (A * (B a * B b) + A * (B b * B a)) +
          A + B b * B a * B b := by
    have hABA : A * B a * A = A * A * B a := by
      calc
        A * B a * A = A * (B a * A) := by rw [mul_assoc]
        _ = A * (A * B a) := by rw [← hAcomm a]
        _ = A * A * B a := by rw [mul_assoc]
    have hBAA : B b * A * A = A * A * B b := by
      calc
        B b * A * A = A * B b * A := by rw [← hAcomm b]
        _ = A * (B b * A) := by rw [mul_assoc]
        _ = A * (A * B b) := by rw [← hAcomm b]
        _ = A * A * B b := by rw [mul_assoc]
    have hBAB : B b * A * B b = A := by
      calc
        B b * A * B b = A * B b * B b := by rw [← hAcomm b]
        _ = A * (B b * B b) := by rw [mul_assoc]
        _ = A := by rw [hBsq b, mul_one]
    have hBBA : B b * B a * A = A * (B b * B a) := by
      calc
        B b * B a * A = B b * (B a * A) := by rw [mul_assoc]
        _ = B b * (A * B a) := by rw [← hAcomm a]
        _ = (B b * A) * B a := by rw [mul_assoc]
        _ = (A * B b) * B a := by rw [← hAcomm b]
        _ = A * (B b * B a) := by rw [mul_assoc]
    dsimp only [u]
    calc
      (A + B b) * (A + B a) * (A + B b) =
          A * A * A + A * A * B b +
            A * B a * A + A * B a * B b +
            B b * A * A + B b * A * B b +
            B b * B a * A + B b * B a * B b := by
        noncomm_ring
      _ = A * A * A + A * A * B a +
          (A * (B a * B b) + A * (B b * B a)) +
          A + B b * B a * B b := by
        rw [hABA, hBAA, hBAB, hBBA]
        calc
          A * A * A + A * A * B b +
                A * A * B a + A * B a * B b +
                A * A * B b + A +
                A * (B b * B a) + B b * B a * B b =
              (A * A * B b + A * A * B b) +
                (A * A * A + A * A * B a +
                  (A * (B a * B b) + A * (B b * B a)) +
                  A + B b * B a * B b) := by
            simp only [mul_assoc]
            abel
          _ = A * A * A + A * A * B a +
                (A * (B a * B b) + A * (B b * B a)) +
                A + B b * B a * B b := by
            rw [hAddSelf, zero_add]
  dsimp only
  change (∑ b, u b * u a * u b) = A ^ 2 * u a
  simp_rw [hExpand]
  repeat' rw [Finset.sum_add_distrib]
  rw [sum_const_conjugateClass t hodd]
  rw [sum_const_conjugateClass t hodd]
  rw [sum_const_conjugateClass t hodd]
  rw [hMidpoint]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hBsum]
  rw [← Finset.mul_sum, ← Finset.sum_mul, hBsum]
  dsimp only [u]
  rw [pow_two]
  have hmiddle : A * (B a * A) = A * (A * B a) := by
    rw [← hAcomm a]
  rw [hmiddle, hAddSelf (A * (A * B a))]
  simp only [add_zero]
  calc
    A * A * A + A * A * B a + A + A =
        (A + A) + (A * A * A + A * A * B a) := by
      abel
    _ = A * A * A + A * A * B a := by
      rw [hAddSelf, zero_add]
    _ = A * A * (A + B a) := by rw [mul_add]

/-- After projecting to a central idempotent, the sum of cubic discrepancy
sandwiches is the original discrepancy multiplied by the central factor
`e * A²`. -/
theorem sum_projectedDiscrepancy_sandwich_scaled
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (e : MonoidAlgebra (ZMod 2) G)
    (heIdem : e * e = e)
    (heCentral : ∀ g : G,
      e * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * e)
    (a : ClassSum.conjugateClass G t) :
    let A := involutionClassSum G t
    let d : ClassSum.conjugateClass G t → MonoidAlgebra (ZMod 2) G :=
      fun b ↦ e * (A + MonoidAlgebra.single b.1 1)
    ∑ b, d b * d a * d b = (e * A ^ 2) * d a := by
  classical
  let A := involutionClassSum G t
  let u : ClassSum.conjugateClass G t → MonoidAlgebra (ZMod 2) G :=
    fun b ↦ A + MonoidAlgebra.single b.1 1
  let d : ClassSum.conjugateClass G t → MonoidAlgebra (ZMod 2) G :=
    fun b ↦ e * u b
  have heA : e * A = A * e := by
    dsimp only [A, involutionClassSum]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    exact heCentral b.1
  have heu (b : ClassSum.conjugateClass G t) :
      e * u b = u b * e := by
    dsimp only [u]
    rw [mul_add, add_mul, heA, heCentral b.1]
  have heMul (x y : MonoidAlgebra (ZMod 2) G)
      (hx : e * x = x * e) :
      (e * x) * (e * y) = e * (x * y) := by
    calc
      (e * x) * (e * y) = e * (x * e) * y := by
        simp only [mul_assoc]
      _ = e * (e * x) * y := by rw [← hx]
      _ = (e * e) * (x * y) := by simp only [mul_assoc]
      _ = e * (x * y) := by rw [heIdem]
  have heuMul (b c : ClassSum.conjugateClass G t) :
      e * (u b * u c) = (u b * u c) * e := by
    calc
      e * (u b * u c) = (e * u b) * u c := by rw [mul_assoc]
      _ = (u b * e) * u c := by rw [heu b]
      _ = u b * (e * u c) := by rw [mul_assoc]
      _ = u b * (u c * e) := by rw [heu c]
      _ = (u b * u c) * e := by rw [mul_assoc]
  have hdExpand (b : ClassSum.conjugateClass G t) :
      d b * d a * d b = e * (u b * u a * u b) := by
    dsimp only [d]
    rw [heMul (u b) (u a) (heu b)]
    rw [heMul (u b * u a) (u b) (heuMul b a)]
  have hSandwich :=
    sum_involutionDiscrepancy_sandwich t ht hisolated hodd a
  dsimp only at hSandwich
  change (∑ b, d b * d a * d b) = (e * A ^ 2) * d a
  simp_rw [hdExpand]
  rw [← Finset.mul_sum, hSandwich]
  dsimp only [d, u, A]
  have heASq : e * involutionClassSum G t ^ 2 =
      involutionClassSum G t ^ 2 * e := by
    rw [pow_two]
    calc
      e * (involutionClassSum G t * involutionClassSum G t) =
          (e * involutionClassSum G t) * involutionClassSum G t := by
        rw [mul_assoc]
      _ = (involutionClassSum G t * e) *
          involutionClassSum G t := by rw [heA]
      _ = involutionClassSum G t *
          (e * involutionClassSum G t) := by rw [mul_assoc]
      _ = (involutionClassSum G t * involutionClassSum G t) * e := by
        rw [heA, mul_assoc]
  have heASqe :
      (e * involutionClassSum G t ^ 2) * e =
        e * involutionClassSum G t ^ 2 := by
    calc
      (e * involutionClassSum G t ^ 2) * e =
          e * (involutionClassSum G t ^ 2 * e) := by rw [mul_assoc]
      _ = e * (e * involutionClassSum G t ^ 2) := by rw [← heASq]
      _ = (e * e) * involutionClassSum G t ^ 2 := by rw [mul_assoc]
      _ = e * involutionClassSum G t ^ 2 := by rw [heIdem]
  calc
    e * (involutionClassSum G t ^ 2 *
        (involutionClassSum G t + MonoidAlgebra.single a.1 1)) =
        (e * involutionClassSum G t ^ 2) *
          (involutionClassSum G t + MonoidAlgebra.single a.1 1) := by
      rw [mul_assoc]
    _ = ((e * involutionClassSum G t ^ 2) * e) *
        (involutionClassSum G t + MonoidAlgebra.single a.1 1) := by
      rw [heASqe]
    _ = (e * involutionClassSum G t ^ 2) *
        (e * (involutionClassSum G t +
          MonoidAlgebra.single a.1 1)) := by
      rw [mul_assoc]

/-- If `A²` acts as the identity on the chosen central component, the scaled
sandwich identity specializes to the discrepancy itself. -/
theorem sum_projectedDiscrepancy_sandwich
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (e : MonoidAlgebra (ZMod 2) G)
    (heIdem : e * e = e)
    (heCentral : ∀ g : G,
      e * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * e)
    (hePrincipal : e * involutionClassSum G t ^ 2 = e)
    (a : ClassSum.conjugateClass G t) :
    let A := involutionClassSum G t
    let d : ClassSum.conjugateClass G t → MonoidAlgebra (ZMod 2) G :=
      fun b ↦ e * (A + MonoidAlgebra.single b.1 1)
    ∑ b, d b * d a * d b = d a := by
  have h := sum_projectedDiscrepancy_sandwich_scaled
    t ht hisolated hodd e heIdem heCentral a
  dsimp only at h ⊢
  rw [hePrincipal] at h
  simpa only [← mul_assoc, heIdem] using h

/-- On a central idempotent where the square of the involution class sum
acts as the identity, every projected discrepancy is square-zero. -/
theorem projectedDiscrepancy_sq_zero
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (e : MonoidAlgebra (ZMod 2) G)
    (heIdem : e * e = e)
    (heCentral : ∀ g : G,
      e * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * e)
    (hePrincipal : e * involutionClassSum G t ^ 2 = e)
    (a : ClassSum.conjugateClass G t) :
    let A := involutionClassSum G t
    let d := e * (A + MonoidAlgebra.single a.1 1)
    d ^ 2 = 0 := by
  classical
  let A := involutionClassSum G t
  let B := MonoidAlgebra.single a.1 (1 : ZMod 2)
  let u := A + B
  let d := e * u
  have ht2 : t * t = 1 := by
    simpa only [pow_two] using
      (show t ^ 2 = 1 by rw [← ht]; exact pow_orderOf_eq_one t)
  have hBsq : B * B = 1 := by
    have ha2 := ClassSum.mul_self_eq_one_of_mem_conjugateClass ht2 a
    dsimp only [B]
    rw [MonoidAlgebra.single_mul_single, one_mul, ha2,
      ← MonoidAlgebra.one_def]
  have hAcomm : A * B = B * A :=
    involutionClassSum_mul_single t a.1
  have heA : e * A = A * e := by
    dsimp only [A, involutionClassSum]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    exact heCentral b.1
  have heu : e * u = u * e := by
    dsimp only [u]
    rw [mul_add, add_mul, heA, heCentral a.1]
  have hAddSelf (x : MonoidAlgebra (ZMod 2) G) : x + x = 0 := by
    apply Finsupp.ext
    intro g
    exact Helpers.add_self_zmod_two (x g)
  have huSq : u * u = A ^ 2 + 1 := by
    dsimp only [u]
    calc
      (A + B) * (A + B) =
          A * A + (A * B + B * A) + B * B := by
        noncomm_ring
      _ = A * A + (A * B + A * B) + B * B := by
        rw [← hAcomm]
      _ = A * A + B * B := by rw [hAddSelf, add_zero]
      _ = A ^ 2 + 1 := by rw [pow_two, hBsq]
  dsimp only
  change d ^ 2 = 0
  rw [pow_two]
  calc
    d * d = e * (u * u) := by
      dsimp only [d]
      calc
        (e * u) * (e * u) = e * (u * e) * u := by
          simp only [mul_assoc]
        _ = e * (e * u) * u := by rw [← heu]
        _ = (e * e) * (u * u) := by simp only [mul_assoc]
        _ = e * (u * u) := by rw [heIdem]
    _ = e * (A ^ 2 + 1) := by rw [huSq]
    _ = e * A ^ 2 + e := by rw [mul_add, mul_one]
    _ = e + e := by rw [hePrincipal]
    _ = 0 := hAddSelf e

/-- A two-sided ideal contained in its cube is zero if it is nilpotent. -/
theorem ideal_eq_bot_of_le_cube_of_isNilpotent
    {R : Type*} [Semiring R] (I : Ideal R) [I.IsTwoSided]
    (hcube : I ≤ I ^ 3) (hnil : IsNilpotent I) :
    I = ⊥ := by
  have hpow_mul (m n : ℕ) : (I ^ m) ^ n = I ^ (m * n) := by
    induction n with
    | zero =>
        rw [Submodule.pow_zero, Nat.mul_zero, Submodule.pow_zero]
    | succ n ih =>
        rw [Submodule.pow_succ, ih, Nat.mul_succ,
          Ideal.IsTwoSided.pow_add]
  have hiter : ∀ k : ℕ, I ≤ I ^ (3 ^ k) := by
    intro k
    induction k with
    | zero =>
        rw [pow_zero, Submodule.pow_one]
    | succ k ih =>
        calc
          I ≤ I ^ 3 := hcube
          _ ≤ (I ^ (3 ^ k)) ^ 3 := Ideal.pow_right_mono ih 3
          _ = I ^ (3 ^ k * 3) := hpow_mul (3 ^ k) 3
          _ = I ^ (3 ^ (k + 1)) := by rw [pow_succ]
  obtain ⟨n, hn⟩ := hnil
  have hnle : n ≤ 3 ^ n := by
    calc
      n ≤ 3 * n := by omega
      _ ≤ 3 ^ n := Nat.mul_le_pow (by norm_num) n
  apply le_bot_iff.mp
  calc
    I ≤ I ^ (3 ^ n) := hiter n
    _ ≤ I ^ n := Ideal.pow_le_pow_right hnle
    _ = ⊥ := hn

/-- The two-sided ideal generated by the discrepancies after projecting to
the chosen central idempotent. -/
noncomputable def projectedDiscrepancyIdeal
    (G : Type*) [Group G] [Finite G] (t : G)
    (e : MonoidAlgebra (ZMod 2) G) :
    TwoSidedIdeal (MonoidAlgebra (ZMod 2) G) :=
  TwoSidedIdeal.span
    (Set.range fun a : ClassSum.conjugateClass G t =>
      e * (involutionClassSum G t + MonoidAlgebra.single a.1 1))

/-- The exact sandwich identity puts the ideal generated by the projected
discrepancies inside its own cube. -/
theorem projectedDiscrepancyIdeal_le_cube
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (e : MonoidAlgebra (ZMod 2) G)
    (heIdem : e * e = e)
    (heCentral : ∀ g : G,
      e * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * e)
    (hePrincipal : e * involutionClassSum G t ^ 2 = e) :
    (projectedDiscrepancyIdeal G t e).asIdeal ≤
      (projectedDiscrepancyIdeal G t e).asIdeal ^ 3 := by
  classical
  let A := involutionClassSum G t
  let d : ClassSum.conjugateClass G t → MonoidAlgebra (ZMod 2) G :=
    fun a ↦ e * (A + MonoidAlgebra.single a.1 1)
  let J : TwoSidedIdeal (MonoidAlgebra (ZMod 2) G) :=
    TwoSidedIdeal.span (Set.range d)
  let I := J.asIdeal
  change I ≤ I ^ 3
  have hd (a : ClassSum.conjugateClass G t) : d a ∈ I := by
    change d a ∈ J
    exact TwoSidedIdeal.subset_span ⟨a, rfl⟩
  have hsummand (a b : ClassSum.conjugateClass G t) :
      d b * d a * d b ∈ I ^ 3 := by
    have hba : d b * d a ∈ I * I :=
      Ideal.mul_mem_mul (hd b) (hd a)
    have hbab : (d b * d a) * d b ∈ (I * I) * I :=
      Ideal.mul_mem_mul hba (hd b)
    have hpowTwo : I ^ 2 = I * I := by
      change I ^ (1 + 1) = I * I
      rw [Submodule.pow_succ, Submodule.pow_one]
    have hpowThree : I ^ 3 = (I * I) * I := by
      change I ^ (2 + 1) = (I * I) * I
      rw [Submodule.pow_succ, hpowTwo]
    rw [hpowThree]
    exact hbab
  have hgenerator (a : ClassSum.conjugateClass G t) : d a ∈ I ^ 3 := by
    have hs := sum_projectedDiscrepancy_sandwich
      t ht hisolated hodd e heIdem heCentral hePrincipal a
    change (∑ b, d b * d a * d b) = d a at hs
    rw [← hs]
    exact Ideal.sum_mem _ fun b _ ↦ hsummand a b
  have hspan : J ≤ (I ^ 3).toTwoSided := by
    rw [TwoSidedIdeal.span_le]
    rintro x ⟨a, rfl⟩
    exact (Ideal.mem_toTwoSided).2 (hgenerator a)
  intro x hx
  exact (Ideal.mem_toTwoSided).1 (hspan hx)

/-- The projected-discrepancy ideal is contained in its cube whenever the
scaled sandwich factor `e * A²` has a left inverse relative to the component
identity `e`. -/
theorem projectedDiscrepancyIdeal_le_cube_of_relative_inverse
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (e : MonoidAlgebra (ZMod 2) G)
    (heIdem : e * e = e)
    (heCentral : ∀ g : G,
      e * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * e)
    (r : MonoidAlgebra (ZMod 2) G)
    (hr : r * (e * involutionClassSum G t ^ 2) = e) :
    (projectedDiscrepancyIdeal G t e).asIdeal ≤
      (projectedDiscrepancyIdeal G t e).asIdeal ^ 3 := by
  classical
  let A := involutionClassSum G t
  let d : ClassSum.conjugateClass G t → MonoidAlgebra (ZMod 2) G :=
    fun a ↦ e * (A + MonoidAlgebra.single a.1 1)
  let J : TwoSidedIdeal (MonoidAlgebra (ZMod 2) G) :=
    TwoSidedIdeal.span (Set.range d)
  let I := J.asIdeal
  change I ≤ I ^ 3
  have hd (a : ClassSum.conjugateClass G t) : d a ∈ I := by
    change d a ∈ J
    exact TwoSidedIdeal.subset_span ⟨a, rfl⟩
  have hsummand (a b : ClassSum.conjugateClass G t) :
      d b * d a * d b ∈ I ^ 3 := by
    have hba : d b * d a ∈ I * I :=
      Ideal.mul_mem_mul (hd b) (hd a)
    have hbab : (d b * d a) * d b ∈ (I * I) * I :=
      Ideal.mul_mem_mul hba (hd b)
    have hpowTwo : I ^ 2 = I * I := by
      change I ^ (1 + 1) = I * I
      rw [Submodule.pow_succ, Submodule.pow_one]
    have hpowThree : I ^ 3 = (I * I) * I := by
      change I ^ (2 + 1) = (I * I) * I
      rw [Submodule.pow_succ, hpowTwo]
    rw [hpowThree]
    exact hbab
  have heD (a : ClassSum.conjugateClass G t) :
      e * d a = d a := by
    dsimp only [d]
    rw [← mul_assoc, heIdem]
  have hgenerator (a : ClassSum.conjugateClass G t) : d a ∈ I ^ 3 := by
    have hs := sum_projectedDiscrepancy_sandwich_scaled
      t ht hisolated hodd e heIdem heCentral a
    change (∑ b, d b * d a * d b) =
      (e * A ^ 2) * d a at hs
    have heq :
        d a = r * (∑ b, d b * d a * d b) := by
      calc
        d a = e * d a := (heD a).symm
        _ = (r * (e * A ^ 2)) * d a := by rw [hr]
        _ = r * ((e * A ^ 2) * d a) := by rw [mul_assoc]
        _ = r * (∑ b, d b * d a * d b) := by rw [hs]
    rw [heq, Finset.mul_sum]
    exact Ideal.sum_mem _ fun b _ ↦
      (I ^ 3).mul_mem_left r (hsummand a b)
  have hspan : J ≤ (I ^ 3).toTwoSided := by
    rw [TwoSidedIdeal.span_le]
    rintro x ⟨a, rfl⟩
    exact (Ideal.mem_toTwoSided).2 (hgenerator a)
  intro x hx
  exact (Ideal.mem_toTwoSided).1 (hspan hx)

/-- Under the sandwich hypotheses, the projected-discrepancy ideal is
idempotent. The sandwich identity gives the reverse inclusion into its cube,
while powers of any two-sided ideal form a descending chain. -/
theorem projectedDiscrepancyIdeal_sq_eq_self
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (e : MonoidAlgebra (ZMod 2) G)
    (heIdem : e * e = e)
    (heCentral : ∀ g : G,
      e * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * e)
    (hePrincipal : e * involutionClassSum G t ^ 2 = e) :
    (projectedDiscrepancyIdeal G t e).asIdeal ^ 2 =
      (projectedDiscrepancyIdeal G t e).asIdeal := by
  let I := (projectedDiscrepancyIdeal G t e).asIdeal
  apply le_antisymm
  · change I ^ 2 ≤ I
    simpa only [Submodule.pow_one] using
      (Ideal.pow_le_pow_right (I := I) (by omega : 1 ≤ 2))
  · calc
      I ≤ I ^ 3 :=
        projectedDiscrepancyIdeal_le_cube
          t ht hisolated hodd e heIdem heCentral hePrincipal
      _ ≤ I ^ 2 :=
        Ideal.pow_le_pow_right (I := I) (by omega : 2 ≤ 3)

/-- Relative invertibility of the scaled sandwich factor likewise makes the
projected-discrepancy ideal idempotent. -/
theorem projectedDiscrepancyIdeal_sq_eq_self_of_relative_inverse
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (e : MonoidAlgebra (ZMod 2) G)
    (heIdem : e * e = e)
    (heCentral : ∀ g : G,
      e * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * e)
    (r : MonoidAlgebra (ZMod 2) G)
    (hr : r * (e * involutionClassSum G t ^ 2) = e) :
    (projectedDiscrepancyIdeal G t e).asIdeal ^ 2 =
      (projectedDiscrepancyIdeal G t e).asIdeal := by
  let I := (projectedDiscrepancyIdeal G t e).asIdeal
  apply le_antisymm
  · change I ^ 2 ≤ I
    simpa only [Submodule.pow_one] using
      (Ideal.pow_le_pow_right (I := I) (by omega : 1 ≤ 2))
  · calc
      I ≤ I ^ 3 :=
        projectedDiscrepancyIdeal_le_cube_of_relative_inverse
          t ht hisolated hodd e heIdem heCentral r hr
      _ ≤ I ^ 2 :=
        Ideal.pow_le_pow_right (I := I) (by omega : 2 ≤ 3)

/-- Nilpotence forces the projected-discrepancy ideal to vanish. -/
theorem projectedDiscrepancyIdeal_eq_bot_of_isNilpotent
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (e : MonoidAlgebra (ZMod 2) G)
    (heIdem : e * e = e)
    (heCentral : ∀ g : G,
      e * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * e)
    (hePrincipal : e * involutionClassSum G t ^ 2 = e)
    (hnil : IsNilpotent (projectedDiscrepancyIdeal G t e).asIdeal) :
    (projectedDiscrepancyIdeal G t e).asIdeal = ⊥ :=
  ideal_eq_bot_of_le_cube_of_isNilpotent
    (projectedDiscrepancyIdeal G t e).asIdeal
    (projectedDiscrepancyIdeal_le_cube
      t ht hisolated hodd e heIdem heCentral hePrincipal)
    hnil

/-- Under nilpotence of their generated ideal, all projected discrepancies
vanish. -/
theorem projectedDiscrepancy_eq_zero_of_isNilpotent
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (e : MonoidAlgebra (ZMod 2) G)
    (heIdem : e * e = e)
    (heCentral : ∀ g : G,
      e * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * e)
    (hePrincipal : e * involutionClassSum G t ^ 2 = e)
    (hnil : IsNilpotent (projectedDiscrepancyIdeal G t e).asIdeal)
    (a : ClassSum.conjugateClass G t) :
    e * (involutionClassSum G t + MonoidAlgebra.single a.1 1) = 0 := by
  have hzero := projectedDiscrepancyIdeal_eq_bot_of_isNilpotent
    t ht hisolated hodd e heIdem heCentral hePrincipal hnil
  have hmem :
      e * (involutionClassSum G t + MonoidAlgebra.single a.1 1) ∈
        (projectedDiscrepancyIdeal G t e).asIdeal := by
    exact TwoSidedIdeal.subset_span ⟨a, rfl⟩
  rw [hzero] at hmem
  exact Ideal.mem_bot.mp hmem

/-- Vanishing of the projected discrepancies makes the translate of the
central idempotent by the distinguished involution central. -/
theorem single_mul_mem_center_of_projectedDiscrepancyIdeal_isNilpotent
    {G : Type*} [Group G] [Finite G]
    (t : G) (ht : orderOf t = 2)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t)
    (hodd : Odd (Nat.card (ClassSum.conjugateClass G t)))
    (e : MonoidAlgebra (ZMod 2) G)
    (heIdem : e * e = e)
    (heCentral : ∀ g : G,
      e * MonoidAlgebra.single g 1 =
        MonoidAlgebra.single g 1 * e)
    (hePrincipal : e * involutionClassSum G t ^ 2 = e)
    (hnil : IsNilpotent (projectedDiscrepancyIdeal G t e).asIdeal) :
    MonoidAlgebra.single t 1 * e ∈
      Subring.center (MonoidAlgebra (ZMod 2) G) := by
  let a : ClassSum.conjugateClass G t := ⟨t, IsConj.refl t⟩
  have hzero :=
    projectedDiscrepancy_eq_zero_of_isNilpotent
      t ht hisolated hodd e heIdem heCentral hePrincipal hnil a
  have heq :
      e * involutionClassSum G t =
        e * MonoidAlgebra.single t 1 := by
    change e * (involutionClassSum G t +
      MonoidAlgebra.single t 1) = 0 at hzero
    rw [mul_add] at hzero
    apply Finsupp.ext
    intro g
    have hg := congrArg
      (fun z : MonoidAlgebra (ZMod 2) G ↦ z g) hzero
    exact (eq_neg_of_add_eq_zero_left hg).trans (by
      rw [ZMod.neg_eq_self_mod_two])
  have heCenter :
      e ∈ Subring.center (MonoidAlgebra (ZMod 2) G) := by
    rw [Subring.mem_center_iff]
    intro z
    apply MonoidAlgebra.induction_on z
    · intro g
      exact (heCentral g).symm
    · intro x y hx hy
      simp only [add_mul, mul_add, hx, hy]
    · intro r x hx
      simp only [smul_mul_assoc, mul_smul_comm, hx]
  have hcenter :
      e * involutionClassSum G t ∈
        Subring.center (MonoidAlgebra (ZMod 2) G) := by
    exact (Subring.center (MonoidAlgebra (ZMod 2) G)).mul_mem
      heCenter
      (involutionClassSum_mem_center t)
  have htranslate :
      MonoidAlgebra.single t 1 * e =
        e * involutionClassSum G t :=
    (heCentral t).symm.trans heq.symm
  rw [htranslate]
  exact hcenter

end Submission.Brauer
