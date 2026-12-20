import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p3.max_neighbors`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p3__max_neighbors`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p3__max_neighbors/`
belong to this obligation.
-/

namespace Submission.Obl.p3__max_neighbors

/-- If `p` is prime, `p * a = x ^ 2 + x + k` and `a < p`, then `x < p`. -/
lemma root_lt (p k a x : ℕ) (hp : p.Prime) (ha : p * a = x ^ 2 + x + k) (hap : a < p) :
    x < p := by
  have h1 : x * x ≤ p * a := by rw [ha]; nlinarith
  have h2 : p * a ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
  have h3 : p * (p - 1) < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h4 : x * x < p * p := lt_of_le_of_lt (le_trans h1 h2) h3
  by_contra h
  have hpx : p ≤ x := Nat.le_of_not_lt h
  have : p * p ≤ x * x := Nat.mul_le_mul hpx hpx
  omega

/-- Two distinct `p`-multiples of `x ^ 2 + x + k` with `x < p` determine the whole set of
`p`-multiples of `x ^ 2 + x + k` with `x < p`: any third one equals one of them. -/
lemma key (p k : ℕ) (hp : p.Prime) {a b x y : ℕ}
    (ha : p * a = x ^ 2 + x + k) (hb : p * b = y ^ 2 + y + k)
    (hab : a ≠ b) (hx : x < p) (hy : y < p) :
    ∀ c z, p * c = z ^ 2 + z + k → z < p → c = a ∨ c = b := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  have hxy : x ≠ y := by
    intro h
    apply hab
    have : p * a = p * b := by rw [ha, hb, h]
    exact Nat.mul_left_cancel hp0 this
  have hx0 : (x : ZMod p) ^ 2 + (x : ZMod p) + (k : ZMod p) = 0 := by
    have h := congrArg (fun t : ℕ => (t : ZMod p)) ha
    push_cast at h
    simpa using h.symm
  have hy0 : (y : ZMod p) ^ 2 + (y : ZMod p) + (k : ZMod p) = 0 := by
    have h := congrArg (fun t : ℕ => (t : ZMod p)) hb
    push_cast at h
    simpa using h.symm
  have hXY : (x : ZMod p) ≠ (y : ZMod p) := by
    intro h
    apply hxy
    have hmod := (ZMod.natCast_eq_natCast_iff' x y p).mp h
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
  have hsum : (x : ZMod p) + (y : ZMod p) + 1 = 0 := by
    have hmul : ((x : ZMod p) - y) * ((x : ZMod p) + y + 1) = 0 := by
      linear_combination hx0 - hy0
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd (sub_eq_zero.mp h) hXY
    · exact h
  have hxyk : (x : ZMod p) * (y : ZMod p) = (k : ZMod p) := by
    linear_combination (x : ZMod p) * hsum - hx0
  intro c z hc hz
  have hz0 : (z : ZMod p) ^ 2 + (z : ZMod p) + (k : ZMod p) = 0 := by
    have h := congrArg (fun t : ℕ => (t : ZMod p)) hc
    push_cast at h
    simpa using h.symm
  have hfac : ((z : ZMod p) - x) * ((z : ZMod p) - y) = 0 := by
    linear_combination (-(z : ZMod p)) * hsum + hxyk + hz0
  rcases mul_eq_zero.mp hfac with h | h
  · left
    have hzx : z = x := by
      have h1 := (ZMod.natCast_eq_natCast_iff' z x p).mp (sub_eq_zero.mp h)
      rwa [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hx] at h1
    rw [hzx] at hc
    rw [← ha] at hc
    exact Nat.mul_left_cancel hp0 hc
  · right
    have hzy : z = y := by
      have h1 := (ZMod.natCast_eq_natCast_iff' z y p).mp (sub_eq_zero.mp h)
      rwa [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hy] at h1
    rw [hzy] at hc
    rw [← hb] at hc
    exact Nat.mul_left_cancel hp0 hc

/-- For `n ≥ 3`, `finRotate n` has no fixed point. -/
lemma finRotate_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  have hsupp : Equiv.Perm.support (finRotate n) = Finset.univ := support_finRotate_of_le (by omega)
  intro h
  have : i ∈ Equiv.Perm.support (finRotate n) := by rw [hsupp]; exact Finset.mem_univ i
  exact (Equiv.Perm.mem_support.mp this) h

/-- For `n ≥ 3`, `(finRotate n)⁻¹` has no fixed point. -/
lemma finRotate_symm_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : (finRotate n).symm i ≠ i := by
  have hsupp : Equiv.Perm.support ((finRotate n).symm) = Finset.univ := by
    have h : (finRotate n).symm = (finRotate n)⁻¹ := rfl
    rw [h, Equiv.Perm.support_inv]
    exact support_finRotate_of_le (by omega)
  intro h
  have : i ∈ Equiv.Perm.support ((finRotate n).symm) := by rw [hsupp]; exact Finset.mem_univ i
  exact (Equiv.Perm.mem_support.mp this) h

/-- For `n ≥ 3`, the two neighbours of an index under `finRotate n` are distinct. -/
lemma finRotate_ne_symm {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n i ≠ (finRotate n).symm i := by
  haveI : NeZero n := ⟨by omega⟩
  intro h
  have h2 : finRotate n (finRotate n i) = i := by rw [h, Equiv.apply_symm_apply]
  rw [finRotate_apply, finRotate_apply] at h2
  have h4 : (1 + 1 : Fin n) = 0 := by
    have h' : i + (1 + 1) = i + 0 := by simpa [add_assoc] using h2
    exact add_left_cancel h'
  have hdvd : n ∣ 2 := by
    have hval : (1 + 1 : Fin n).val = (0 : Fin n).val := by rw [h4]
    simp [Fin.val_add] at hval
    exact Nat.dvd_iff_mod_eq_zero.mpr hval
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

end Submission.Obl.p3__max_neighbors

open Submission.Obl.p3__max_neighbors

theorem Submission.p3.max_neighbors : ∀ (k : ℕ) (S : Finset ℕ), 3 ≤ S.card → (∀ q ∈ S, Odd q ∧ Nat.Prime q) → ∀ (p₁ p₂ : Fin S.card ≃ ↥S), (∀ i, ∃ x : ℕ, (p₁ i : ℕ) * (p₁ (finRotate S.card i) : ℕ) = x ^ 2 + x + k) → (∀ i, ∃ x : ℕ, (p₂ i : ℕ) * (p₂ (finRotate S.card i) : ℕ) = x ^ 2 + x + k) → ∀ i₁ i₂ : Fin S.card, (∀ j, (p₁ j : ℕ) ≤ (p₁ i₁ : ℕ)) → (∀ j, (p₂ j : ℕ) ≤ (p₂ i₂ : ℕ)) → ({((p₁ (finRotate S.card i₁) : ℕ)), ((p₁ ((finRotate S.card).symm i₁) : ℕ))} : Finset ℕ) = ({((p₂ (finRotate S.card i₂) : ℕ)), ((p₂ ((finRotate S.card).symm i₂) : ℕ))} : Finset ℕ) := by
  intro k S hS3 hSodd p₁ p₂ h₁ h₂ i₁ i₂ hmax₁ hmax₂
  haveI : NeZero S.card := ⟨by omega⟩
  set P : ℕ := (p₁ i₁ : ℕ) with hP
  have hP₂val : (p₂ i₂ : ℕ) = P := by
    apply le_antisymm
    · have h := hmax₁ (p₁.symm (p₂ i₂))
      rw [Equiv.apply_symm_apply] at h
      simpa [hP] using h
    · have h := hmax₂ (p₂.symm (p₁ i₁))
      rw [Equiv.apply_symm_apply] at h
      simpa [hP] using h
  have hP_mem : P ∈ S := by
    have := (p₁ i₁).2
    simpa [hP] using this
  have hp_prime : P.Prime := (hSodd P hP_mem).2
  have hmax₁P : ∀ j, (p₁ j : ℕ) ≤ P := fun j => hmax₁ j
  have hmax₂P : ∀ j, (p₂ j : ℕ) ≤ P := fun j => by simpa [hP₂val] using hmax₂ j
  set a : ℕ := (p₁ (finRotate S.card i₁) : ℕ) with ha_def
  set b : ℕ := (p₁ ((finRotate S.card).symm i₁) : ℕ) with hb_def
  set a' : ℕ := (p₂ (finRotate S.card i₂) : ℕ) with ha'_def
  set b' : ℕ := (p₂ ((finRotate S.card).symm i₂) : ℕ) with hb'_def
  have ha_mem : a ∈ S := by rw [ha_def]; exact (p₁ (finRotate S.card i₁)).2
  have hb_mem : b ∈ S := by rw [hb_def]; exact (p₁ ((finRotate S.card).symm i₁)).2
  have ha'_mem : a' ∈ S := by rw [ha'_def]; exact (p₂ (finRotate S.card i₂)).2
  have hb'_mem : b' ∈ S := by rw [hb'_def]; exact (p₂ ((finRotate S.card).symm i₂)).2
  have ha_le : a ≤ P := by rw [ha_def]; exact hmax₁P _
  have hb_le : b ≤ P := by rw [hb_def]; exact hmax₁P _
  have ha'_le : a' ≤ P := by rw [ha'_def]; exact hmax₂P _
  have hb'_le : b' ≤ P := by rw [hb'_def]; exact hmax₂P _
  have ha_ne_P : a ≠ P := by
    rw [ha_def, hP]
    intro h
    exact finRotate_ne hS3 i₁ (p₁.injective (Subtype.ext h))
  have hb_ne_P : b ≠ P := by
    rw [hb_def, hP]
    intro h
    exact finRotate_symm_ne hS3 i₁ (p₁.injective (Subtype.ext h))
  have ha'_ne_P : a' ≠ P := by
    rw [ha'_def, ← hP₂val]
    intro h
    exact finRotate_ne hS3 i₂ (p₂.injective (Subtype.ext h))
  have hb'_ne_P : b' ≠ P := by
    rw [hb'_def, ← hP₂val]
    intro h
    exact finRotate_symm_ne hS3 i₂ (p₂.injective (Subtype.ext h))
  have ha_lt : a < P := lt_of_le_of_ne ha_le ha_ne_P
  have hb_lt : b < P := lt_of_le_of_ne hb_le hb_ne_P
  have ha'_lt : a' < P := lt_of_le_of_ne ha'_le ha'_ne_P
  have hb'_lt : b' < P := lt_of_le_of_ne hb'_le hb'_ne_P
  have ha_ne_b : a ≠ b := by
    rw [ha_def, hb_def]
    intro h
    exact finRotate_ne_symm hS3 i₁ (p₁.injective (Subtype.ext h))
  have ha'_ne_b' : a' ≠ b' := by
    rw [ha'_def, hb'_def]
    intro h
    exact finRotate_ne_symm hS3 i₂ (p₂.injective (Subtype.ext h))
  obtain ⟨x, hx⟩ := h₁ i₁
  have hxP : P * a = x ^ 2 + x + k := by
    rw [hP, ha_def]
    exact hx
  obtain ⟨y, hy⟩ := h₁ ((finRotate S.card).symm i₁)
  have hyP : P * b = y ^ 2 + y + k := by
    rw [Equiv.apply_symm_apply] at hy
    simpa [hP, hb_def, Nat.mul_comm] using hy
  obtain ⟨x', hx'⟩ := h₂ i₂
  have hx'P : P * a' = x' ^ 2 + x' + k := by
    simpa [hP₂val, ha'_def] using hx'
  obtain ⟨y', hy'⟩ := h₂ ((finRotate S.card).symm i₂)
  have hy'P : P * b' = y' ^ 2 + y' + k := by
    rw [Equiv.apply_symm_apply] at hy'
    simpa [hP₂val, hb'_def, Nat.mul_comm] using hy'
  have hx_lt : x < P := root_lt P k a x hp_prime hxP ha_lt
  have hy_lt : y < P := root_lt P k b y hp_prime hyP hb_lt
  have hchar : ∀ c : ℕ, c ∈ S → c < P → (∃ z : ℕ, P * c = z ^ 2 + z + k) → c = a ∨ c = b := by
    intro c hcS hclt hcz
    exact key P k hp_prime hxP hyP ha_ne_b hx_lt hy_lt c hcz.choose hcz.choose_spec
      (root_lt P k c hcz.choose hp_prime hcz.choose_spec hclt)
  have ha'char : a' = a ∨ a' = b := hchar a' ha'_mem ha'_lt ⟨x', hx'P⟩
  have hb'char : b' = a ∨ b' = b := hchar b' hb'_mem hb'_lt ⟨y', hy'P⟩
  have hfin : ({a, b} : Finset ℕ) = {a', b'} := by
    rcases ha'char with h1 | h1 <;> rcases hb'char with h2 | h2
    · exact absurd (h1.trans h2.symm) ha'_ne_b'
    · rw [h1, h2]
    · rw [h1, h2, Finset.pair_comm]
    · exact absurd (h1.trans h2.symm) ha'_ne_b'
  exact hfin
