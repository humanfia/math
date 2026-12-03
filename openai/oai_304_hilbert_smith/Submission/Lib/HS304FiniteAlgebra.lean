import Mathlib

/-!
# Uniform finite-exponent and fixed-lattice algebra

Adapted from: here:o004

Elementwise proofs of the finite-exponent diagram chases of Lemma 4.2 and
of the fixed-lattice equal-parts contradiction of Theorem 6.8 in the supplied
Hilbert–Smith paper. The integral group is allowed to have torsion.
-/

namespace Submission.Lib.HS304FiniteAlgebra

open scoped BigOperators

section

variable {A V : Type*} [AddCommGroup A] [AddCommGroup V] [Module ℚ V]

/-- Cancellation of the positive degree used to concentrate a test only takes
place after rationalization. -/
theorem rational_images_eq_of_positive_multiple (x y : V) (s : ℕ)
    (hs : 0 < s) (h : (s : ℚ) • x = (s : ℚ) • y) : x = y := by
  exact smul_right_injective V (show (s : ℚ) ≠ 0 by exact_mod_cast hs.ne') h

/-- Equal rational character images and their sum determine the image of a
single class, without asserting equality of the integral classes. -/
theorem equal_parts_sum (ρ : A →+ V) (u : V) (m : ℕ) (hm : 0 < m)
    (z : Fin m → A) (hsum : (∑ i, ρ (z i)) = (4 : ℚ) • u)
    (heq : ∀ i j, ρ (z i) = ρ (z j)) :
    (m : ℚ) • ρ (z ⟨0, hm⟩) = (4 : ℚ) • u := by
  have hconst : (∑ i, ρ (z i)) = m • ρ (z ⟨0, hm⟩) := by
    simp_rw [heq _ ⟨0, hm⟩]
    simp
  simpa only [Nat.cast_smul_eq_nsmul] using hconst.symm.trans hsum

/-- The fixed integral lattice forces divisibility of `4L` by the number of
equal parts. The lattice denominator is fixed before the partition is chosen. -/
theorem equal_parts_lattice_dvd (ρ : A →+ V) (u : V) (hu : u ≠ 0)
    (L m : ℕ) (hm : 0 < m)
    (hlattice : ∀ x : A, ∃ c : ℤ, (L : ℚ) • ρ x = (c : ℚ) • u)
    (z : Fin m → A) (hsum : (∑ i, ρ (z i)) = (4 : ℚ) • u)
    (heq : ∀ i j, ρ (z i) = ρ (z j)) : (m : ℤ) ∣ 4 * (L : ℤ) := by
  obtain ⟨c, hc⟩ := hlattice (z ⟨0, hm⟩)
  have hsum' := equal_parts_sum ρ u m hm z hsum heq
  have hcoef : ((m : ℚ) * c) • u = (4 * (L : ℚ)) • u := by
    calc
      ((m : ℚ) * c) • u = (m : ℚ) • ((c : ℚ) • u) := by rw [mul_smul]
      _ = (m : ℚ) • ((L : ℚ) • ρ (z ⟨0, hm⟩)) := by rw [hc]
      _ = (L : ℚ) • ((m : ℚ) • ρ (z ⟨0, hm⟩)) := by rw [smul_comm]
      _ = (L : ℚ) • ((4 : ℚ) • u) := by rw [hsum']
      _ = (4 * (L : ℚ)) • u := by rw [← mul_smul, mul_comm]
  have hrat : (m : ℚ) * c = 4 * (L : ℚ) := (smul_left_injective ℚ hu) hcoef
  refine ⟨c, ?_⟩
  exact_mod_cast hrat.symm

/-- The arithmetic contradiction in Theorem 6.8, with degree cancellation
performed in a rational vector space and the integral lattice kept fixed. -/
theorem no_unbounded_equal_parts (p : ℕ) (hp : 2 ≤ p)
    (ρ : A →+ V) (u : V) (hu : u ≠ 0) (L : ℕ) (hL : 0 < L)
    (hlattice : ∀ x : A, ∃ c : ℤ, (L : ℚ) • ρ x = (c : ℚ) • u)
    (hparts : ∀ k : ℕ, ∃ z : Fin (p ^ k) → A,
      (∑ i, ρ (z i)) = (4 : ℚ) • u ∧
      ∀ i j, ∃ s : ℕ, 0 < s ∧ (s : ℚ) • ρ (z i) = (s : ℚ) • ρ (z j)) :
    False := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 * L) (by omega : 1 < p)
  obtain ⟨z, hsum, heq⟩ := hparts k
  have hm : 0 < p ^ k := pow_pos (by omega) _
  have hdvd := equal_parts_lattice_dvd ρ u hu L (p ^ k) hm hlattice z hsum
    (fun i j => by
      obtain ⟨s, hs, hij⟩ := heq i j
      exact rational_images_eq_of_positive_multiple _ _ s hs hij)
  have hdvd' : p ^ k ∣ 4 * L := by exact_mod_cast hdvd
  have hle := Nat.le_of_dvd (by omega : 0 < 4 * L) hdvd'
  omega

end

/-- A uniform bound for both the kernel and the cokernel of an additive map. -/
def HasExponentBound {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (q : ℕ) : Prop :=
  (∀ x, f x = 0 → q • x = 0) ∧ ∀ y, ∃ x, f x = q • y

section Closure

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- An extension of an `r`-annihilated group by an `s`-annihilated group is
annihilated by `r * s`. -/
theorem annihilated_extension (f : A →+ B) (g : B →+ C)
    (hex : Function.Exact f g) (r s : ℕ)
    (hr : ∀ x : A, r • x = 0) (hs : ∀ x : C, s • x = 0) :
    ∀ x : B, (r * s) • x = 0 := by
  intro x
  obtain ⟨y, hy⟩ := (hex (s • x)).mp (by simpa using hs (g x))
  rw [← smul_smul, ← hy, ← map_nsmul, hr, map_zero]

/-- Bounds for composable maps multiply. -/
theorem HasExponentBound.comp (f : A →+ B) (g : B →+ C) (r s : ℕ)
    (hf : HasExponentBound f r) (hg : HasExponentBound g s) :
    HasExponentBound (g.comp f) (r * s) := by
  constructor
  · intro x hx
    have hgx := hg.1 (f x) hx
    have hfx : f (s • x) = 0 := by simpa using hgx
    simpa only [smul_smul] using hf.1 (s • x) hfx
  · intro y
    obtain ⟨b, hb⟩ := hg.2 y
    obtain ⟨a, ha⟩ := hf.2 b
    exact ⟨a, by simp [ha, hb, smul_smul]⟩

end Closure

section Square

variable {A A' B B' : Type*}
variable [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [AddCommGroup B']

/-- Transfer a finite exponent bound across a commuting square. When `r = 2`,
the resulting bound is the paper's `4q`. -/
theorem exponent_bound_square
    (i : A →+ A') (j : B →+ B') (f : A →+ B) (g : A' →+ B')
    (hc : ∀ x, g (i x) = j (f x)) (r q : ℕ)
    (hi : HasExponentBound i r) (hj : HasExponentBound j r)
    (hf : HasExponentBound f q) : HasExponentBound g (r * r * q) := by
  constructor
  · intro x' hx'
    obtain ⟨x, hx⟩ := hi.2 x'
    have hjx : j (f x) = 0 := by rw [← hc, hx, map_nsmul, hx', nsmul_zero]
    have hfx : f (r • x) = 0 := by simpa using hj.1 (f x) hjx
    have hqx := hf.1 (r • x) hfx
    have hix := congrArg i hqx
    simp only [map_nsmul, map_zero, hx] at hix
    simpa only [← mul_nsmul, mul_comm, mul_left_comm, mul_assoc] using hix
  · intro y'
    obtain ⟨y, hy⟩ := hj.2 y'
    obtain ⟨x, hx⟩ := hf.2 y
    refine ⟨r • i x, ?_⟩
    simp only [map_nsmul, hc, hx, hy]
    simp only [← mul_nsmul, mul_comm, mul_left_comm]

end Square

section FiveTerms

variable {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
variable [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
variable [AddCommGroup A₄] [AddCommGroup A₅]
variable [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
variable [AddCommGroup B₄] [AddCommGroup B₅]

/-- The quantitative five lemma: the common bound `q` on the four outer
vertical maps becomes `q^3` on the middle vertical map. -/
theorem exponent_bound_five_lemma
    (a₁ : A₁ →+ A₂) (a₂ : A₂ →+ A₃) (a₃ : A₃ →+ A₄) (a₄ : A₄ →+ A₅)
    (b₁ : B₁ →+ B₂) (b₂ : B₂ →+ B₃) (b₃ : B₃ →+ B₄) (b₄ : B₄ →+ B₅)
    (f₁ : A₁ →+ B₁) (f₂ : A₂ →+ B₂) (f₃ : A₃ →+ B₃)
    (f₄ : A₄ →+ B₄) (f₅ : A₅ →+ B₅)
    (hc₁ : ∀ x, b₁ (f₁ x) = f₂ (a₁ x))
    (hc₂ : ∀ x, b₂ (f₂ x) = f₃ (a₂ x))
    (hc₃ : ∀ x, b₃ (f₃ x) = f₄ (a₃ x))
    (hc₄ : ∀ x, b₄ (f₄ x) = f₅ (a₄ x))
    (ha₁ : Function.Exact a₁ a₂) (ha₂ : Function.Exact a₂ a₃)
    (ha₃ : Function.Exact a₃ a₄) (hb₁ : Function.Exact b₁ b₂)
    (hb₂ : Function.Exact b₂ b₃) (hb₃ : Function.Exact b₃ b₄)
    (q : ℕ) (hf₁ : HasExponentBound f₁ q) (hf₂ : HasExponentBound f₂ q)
    (hf₄ : HasExponentBound f₄ q) (hf₅ : HasExponentBound f₅ q) :
    HasExponentBound f₃ (q ^ 3) := by
  constructor
  · intro x hx
    have ha₃x : f₄ (a₃ x) = 0 := by rw [← hc₃, hx, map_zero]
    obtain ⟨v, hv⟩ := (ha₂ (q • x)).mp (by simpa using hf₄.1 _ ha₃x)
    have hb₂v : b₂ (f₂ v) = 0 := by rw [hc₂, hv, map_nsmul, hx, nsmul_zero]
    obtain ⟨w, hw⟩ := (hb₁ (f₂ v)).mp hb₂v
    obtain ⟨z, hz⟩ := hf₁.2 w
    have hker : f₂ (q • v - a₁ z) = 0 := by
      rw [map_sub, map_nsmul, ← hc₁, hz, map_nsmul, hw, sub_self]
    have hzero := congrArg a₂ (hf₂.1 _ hker)
    simp only [map_nsmul, map_sub, ha₁.apply_apply_eq_zero, sub_zero, hv, map_zero] at hzero
    simpa only [smul_smul, pow_succ, pow_zero, one_mul, mul_assoc] using hzero
  · intro y
    obtain ⟨v, hv⟩ := hf₄.2 (b₃ y)
    have ha₄v : f₅ (a₄ v) = 0 := by
      rw [← hc₄, hv, map_nsmul, hb₃.apply_apply_eq_zero, nsmul_zero]
    obtain ⟨w, hw⟩ := (ha₃ (q • v)).mp (by simpa using hf₅.1 _ ha₄v)
    have hb₃w : b₃ ((q * q) • y - f₃ w) = 0 := by
      rw [map_sub, map_nsmul, hc₃, hw, map_nsmul, hv, mul_nsmul, sub_self]
    obtain ⟨z, hz⟩ := (hb₂ ((q * q) • y - f₃ w)).mp hb₃w
    obtain ⟨t, ht⟩ := hf₂.2 z
    refine ⟨q • w + a₂ t, ?_⟩
    rw [map_add, map_nsmul, ← hc₂, ht, map_nsmul, hz, nsmul_sub]
    have hcancel : q • f₃ w + ((q * q * q) • y - q • f₃ w) =
        (q * q * q) • y := by abel
    simpa only [smul_smul, pow_succ, pow_zero, one_mul, mul_assoc] using hcancel

end FiveTerms

end Submission.Lib.HS304FiniteAlgebra
