import ChallengeDeps
import Submission.Helpers

open Finset BigOperators

namespace Submission

section Basics

variable {p : ℕ} [Fact p.Prime]

theorem modInv_lt (k : ℕ) : modInv p k < p := ZMod.val_lt _

theorem natCast_modInv (k : ℕ) : ((modInv p k : ℕ) : ZMod p) = ((k : ZMod p))⁻¹ :=
  ZMod.natCast_zmod_val _

theorem modInv_eq_zero_iff {k : ℕ} (hk : k < p) : modInv p k = 0 ↔ k = 0 := by
  rw [modInv, ZMod.val_eq_zero, inv_eq_zero, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hk, fun h => by rw [h]; simp⟩

theorem modInv_pos {k : ℕ} (h1 : 0 < k) (h2 : k < p) : 0 < modInv p k := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  exact h1.ne' ((modInv_eq_zero_iff h2).mp h)

theorem modInv_mul_eq_one {k : ℕ} (hk : (k : ZMod p) ≠ 0) :
    ((k * modInv p k : ℕ) : ZMod p) = 1 := by
  rw [Nat.cast_mul, natCast_modInv, mul_inv_cancel₀ hk]

theorem modInv_inv (k : ℕ) : modInv p (modInv p k) = k % p := by
  simp only [modInv]
  rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_natCast]

theorem modInv_p_sub {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) :
    modInv p (p - k) = p - modInv p k := by
  have hkp : k < p := by omega
  have h1 : p - k < p := by omega
  have h2 : modInv p k < p := modInv_lt k
  have h3 : 0 < modInv p k := modInv_pos (by omega) hkp
  have key : ((modInv p (p - k) : ℕ) : ZMod p) = ((p - modInv p k : ℕ) : ZMod p) := by
    rw [natCast_modInv, Nat.cast_sub (show k ≤ p by omega),
      Nat.cast_sub (show modInv p k ≤ p by omega), natCast_modInv]
    simp only [ZMod.natCast_self, zero_sub, inv_neg]
  have h4 := congrArg ZMod.val key
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (modInv_lt (p - k)),
    Nat.mod_eq_of_lt (show p - modInv p k < p by omega)] at h4
  exact h4

theorem modInv_one : modInv p 1 = 1 := by
  have h : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
  simp only [modInv, h, inv_one, ZMod.val_one]

theorem modInv_self_sub_one : modInv p (p - 1) = p - 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [modInv_p_sub (le_refl 1) (by omega), modInv_one]

end Basics

section Descent

variable {p : ℕ} [Fact p.Prime]

theorem modInv_ne_self_sub_one {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ p - 2) :
    modInv p k ≠ p - 1 := by
  intro h
  have h1 : ((modInv p k : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by rw [h]
  rw [natCast_modInv] at h1
  have h2 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have hh : ((p - 1 : ℕ) : ZMod p) = (p : ZMod p) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
    rw [hh, ZMod.natCast_self, zero_sub]
  rw [h2] at h1
  have h3 : (k : ZMod p) = -1 := by
    have hh := congrArg (fun x : ZMod p => x⁻¹) h1
    simpa [h2] using hh
  have h4 : ((k + 1 : ℕ) : ZMod p) = 0 := by
    rw [show ((k + 1 : ℕ) : ZMod p) = (k : ZMod p) + 1 by push_cast; ring, h3]
    ring
  have h5 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro hc
    rw [ZMod.natCast_eq_zero_iff] at hc
    have := Nat.le_of_dvd (by omega) hc
    omega
  exact h5 h4

theorem modInv_succ_eq {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ p - 2) :
    modInv p (k + 1) = p + 1 - modInv p (modInv p k + 1) := by
  have hkp : k < p := by omega
  have hk1p : k + 1 < p := by omega
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hk10 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  set a := modInv p k with ha
  set d := modInv p (a + 1) with hd
  have ha_cast : ((a : ℕ) : ZMod p) = ((k : ZMod p))⁻¹ := by
    rw [ha]; exact natCast_modInv k
  have ha0 : ((a : ℕ) : ZMod p) ≠ 0 := by rw [ha_cast]; exact inv_ne_zero hk0
  have ha_lt : a < p := by rw [ha]; exact modInv_lt k
  have ha_pos : 0 < a := by rw [ha]; exact modInv_pos (by omega) hkp
  have ha_le : a ≤ p - 2 := by
    have h := modInv_ne_self_sub_one hk1 hk2
    rw [← ha] at h
    omega
  have hb_cast : ((modInv p (k + 1) : ℕ) : ZMod p) = (((k + 1 : ℕ) : ZMod p))⁻¹ :=
    natCast_modInv (k + 1)
  have hb0 : ((modInv p (k + 1) : ℕ) : ZMod p) ≠ 0 := by
    rw [hb_cast]; exact inv_ne_zero hk10
  have hd_cast : ((d : ℕ) : ZMod p) = (((a + 1 : ℕ) : ZMod p))⁻¹ := by
    rw [hd]; exact natCast_modInv (a + 1)
  have hcast : ((a + 1 : ℕ) : ZMod p) = 1 + ((a : ℕ) : ZMod p) := by push_cast; ring
  have ha1 : 1 + ((a : ℕ) : ZMod p) ≠ 0 := by
    rw [← hcast]
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hd_lt : d < p := by rw [hd]; exact modInv_lt (a + 1)
  have hd_pos : 0 < d := by rw [hd]; exact modInv_pos (by omega) (by omega)
  have hb_lt : modInv p (k + 1) < p := modInv_lt (k + 1)
  have hz : ((modInv p (k + 1) : ℕ) : ZMod p) = 1 - ((d : ℕ) : ZMod p) := by
    have h1 : ((modInv p (k + 1) : ℕ) : ZMod p)⁻¹ = ((a : ℕ) : ZMod p)⁻¹ + 1 := by
      rw [hb_cast, inv_inv, show ((k + 1 : ℕ) : ZMod p) = (k : ZMod p) + 1 by push_cast; ring,
        ha_cast, inv_inv]
    have h2 : ((a : ℕ) : ZMod p) = (1 + ((a : ℕ) : ZMod p)) * ((modInv p (k + 1) : ℕ) : ZMod p) := by
      have key : ((modInv p (k + 1) : ℕ) : ZMod p)⁻¹ * ((a : ℕ) : ZMod p)
          = 1 + ((a : ℕ) : ZMod p) := by
        rw [h1, add_mul, inv_mul_cancel₀ ha0, one_mul]
      have key2 := congrArg (fun x : ZMod p => ((modInv p (k + 1) : ℕ) : ZMod p) * x) key
      rw [← mul_assoc, mul_inv_cancel₀ hb0, one_mul, mul_comm] at key2
      exact key2
    have h3 : ((modInv p (k + 1) : ℕ) : ZMod p)
        = ((a : ℕ) : ZMod p) * (1 + ((a : ℕ) : ZMod p))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ ha1, mul_comm]
      exact h2.symm
    have h4 : ((a : ℕ) : ZMod p) * (1 + ((a : ℕ) : ZMod p))⁻¹
        = 1 - (1 + ((a : ℕ) : ZMod p))⁻¹ := by
      have hh : ((a : ℕ) : ZMod p) = (1 + ((a : ℕ) : ZMod p)) - 1 := by ring
      nth_rw 1 [hh]
      rw [sub_mul, one_mul, mul_inv_cancel₀ ha1]
    rw [h3, h4, hd_cast, hcast]
  have hd_ne_one : d ≠ 1 := by
    intro h
    rw [h, Nat.cast_one, sub_self] at hz
    exact hb0 hz
  have hbval : modInv p (k + 1) = ZMod.val (1 - ((d : ℕ) : ZMod p)) := by
    rw [← hz, ZMod.val_natCast, Nat.mod_eq_of_lt hb_lt]
  have hval : ZMod.val (1 - ((d : ℕ) : ZMod p)) = p + 1 - d := by
    have hd1 : (1 : ZMod p) - ((d : ℕ) : ZMod p) = -(((d - 1 : ℕ)) : ZMod p) := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
      ring
    rw [hd1, ZMod.neg_val,
      if_neg (by
        intro h
        rw [ZMod.natCast_eq_zero_iff] at h
        have := Nat.le_of_dvd (by omega) h
        omega),
      ZMod.val_natCast, Nat.mod_eq_of_lt (show d - 1 < p by omega)]
    omega
  rw [hbval, hval]

theorem descent_iff {k : ℕ} (hk : k ∈ Finset.Icc 1 (p - 2)) :
    (modInv p (k + 1) < modInv p k) ↔
      (p - 1 - modInv p k) + modInv p (p - 1 - modInv p k) ≤ p - 3 := by
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk1, hk2⟩ := hk
  have hkp : k < p := by omega
  set a := modInv p k with ha
  set d := modInv p (a + 1) with hd
  have ha_lt : a < p := by rw [ha]; exact modInv_lt k
  have ha_pos : 0 < a := by rw [ha]; exact modInv_pos (by omega) hkp
  have ha_le : a ≤ p - 2 := by
    have h := modInv_ne_self_sub_one hk1 hk2
    rw [← ha] at h
    omega
  have hd_lt : d < p := by rw [hd]; exact modInv_lt (a + 1)
  have hd_pos : 0 < d := by rw [hd]; exact modInv_pos (by omega) (by omega)
  have hsucc : modInv p (k + 1) = p + 1 - d := by
    rw [hd]; exact modInv_succ_eq hk1 hk2
  have hpsub : modInv p (p - 1 - a) = p - d := by
    have h1 : p - 1 - a = p - (a + 1) := by omega
    rw [h1, modInv_p_sub (by omega) (by omega), hd]
  rw [hsucc, hpsub]
  constructor <;> intro h <;> omega

end Descent

section Counting

variable {p : ℕ} [Fact p.Prime]

theorem natCast_ne_of_ne {u v : ℕ} (hu : u < p) (hv : v < p) (h : u ≠ v) :
    (u : ZMod p) ≠ (v : ZMod p) := by
  intro hc
  apply h
  have := congrArg ZMod.val hc
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this

omit [Fact p.Prime] in
theorem eq_of_dvd_of_pos_of_lt_two_mul {n : ℕ} (h0 : 0 < n) (h2 : n < 2 * p) (h : p ∣ n) :
    n = p := by
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have hk2 : k < 2 := by
    have hh := h2
    rw [hk, show 2 * p = p * 2 by ring] at hh
    exact (Nat.mul_lt_mul_left (show 0 < p by omega)).mp hh
  have hk1 : k = 1 := by omega
  rw [hk, hk1, mul_one]

theorem psi_ne_succ_two {u : ℕ} (hu : u ∈ Finset.Icc 1 (p - 1)) :
    p - modInv p u ≠ u + 2 := by
  rw [Finset.mem_Icc] at hu
  have h1 : modInv p u < p := modInv_lt u
  have h2 : 0 < modInv p u := modInv_pos (by omega) (by omega)
  intro h
  have h3 : u + 2 ≤ p - 1 := by omega
  have h4 : modInv p u = p - (u + 2) := by omega
  have h5 : ((u : ZMod p)) ≠ 0 := by
    intro hc
    rw [ZMod.natCast_eq_zero_iff] at hc
    have := Nat.le_of_dvd (by omega) hc
    omega
  have h6 : ((u * modInv p u : ℕ) : ZMod p) = 1 := modInv_mul_eq_one h5
  rw [Nat.cast_mul, h4, Nat.cast_sub (show u + 2 ≤ p by omega), Nat.cast_add,
    Nat.cast_ofNat, ZMod.natCast_self, zero_sub] at h6
  have h7 : ((u : ZMod p) + 1) ^ 2 = 0 := by
    linear_combination -h6
  have h8 : (u : ZMod p) + 1 = 0 := sq_eq_zero_iff.mp h7
  have h9 : ((u + 1 : ℕ) : ZMod p) = 0 := by push_cast; exact h8
  rw [ZMod.natCast_eq_zero_iff] at h9
  have h10 : u + 1 = p := eq_of_dvd_of_pos_of_lt_two_mul (by omega) (by omega) h9
  have h11 : u = p - 1 := by omega
  rw [h11, modInv_self_sub_one] at h
  omega

theorem root_sum_sq_add_one {u v : ℕ} (hu : u ∈ Finset.Icc 1 (p - 1))
    (hv : v ∈ Finset.Icc 1 (p - 1)) (hne : u ≠ v)
    (h1 : ((u : ZMod p)) ^ 2 + 1 = 0) (h2 : ((v : ZMod p)) ^ 2 + 1 = 0) : u + v = p := by
  rw [Finset.mem_Icc] at hu hv
  have hcu : (u : ZMod p) ≠ (v : ZMod p) := natCast_ne_of_ne (by omega) (by omega) hne
  have key : ((u : ZMod p) - (v : ZMod p)) * ((u : ZMod p) + (v : ZMod p)) = 0 := by
    have h : ((u : ZMod p)) ^ 2 + 1 - (((v : ZMod p)) ^ 2 + 1) = 0 := by rw [h1, h2, sub_zero]
    convert h using 1
    ring
  rcases mul_eq_zero.mp key with h | h
  · exact absurd (sub_eq_zero.mp h) hcu
  · have h3 : ((u + v : ℕ) : ZMod p) = 0 := by push_cast; exact h
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := eq_of_dvd_of_pos_of_lt_two_mul (show 0 < u + v by omega)
      (show u + v < 2 * p by omega) h3
    omega

theorem root_sum_sq_add_self_add_one {u v : ℕ} (hu : u ∈ Finset.Icc 1 (p - 1))
    (hv : v ∈ Finset.Icc 1 (p - 1)) (hne : u ≠ v)
    (h1 : ((u : ZMod p)) ^ 2 + (u : ZMod p) + 1 = 0)
    (h2 : ((v : ZMod p)) ^ 2 + (v : ZMod p) + 1 = 0) : u + v + 1 = p := by
  rw [Finset.mem_Icc] at hu hv
  have hcu : (u : ZMod p) ≠ (v : ZMod p) := natCast_ne_of_ne (by omega) (by omega) hne
  have key : ((u : ZMod p) - (v : ZMod p)) * ((u : ZMod p) + (v : ZMod p) + 1) = 0 := by
    have h : ((u : ZMod p)) ^ 2 + (u : ZMod p) + 1
        - (((v : ZMod p)) ^ 2 + (v : ZMod p) + 1) = 0 := by rw [h1, h2, sub_zero]
    convert h using 1
    ring
  rcases mul_eq_zero.mp key with h | h
  · exact absurd (sub_eq_zero.mp h) hcu
  · have h3 : ((u + v + 1 : ℕ) : ZMod p) = 0 := by push_cast; exact h
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := eq_of_dvd_of_pos_of_lt_two_mul (show 0 < u + v + 1 by omega)
      (show u + v + 1 < 2 * p by omega) h3
    omega

theorem psi_mem {u : ℕ} (hu : u ∈ Finset.Icc 1 (p - 1)) :
    p - modInv p u ∈ Finset.Icc 1 (p - 1) := by
  rw [Finset.mem_Icc] at hu ⊢
  have h1 : modInv p u < p := modInv_lt u
  have h2 : 0 < modInv p u := modInv_pos (by omega) (by omega)
  omega

theorem psi_invol {u : ℕ} (hu : u ∈ Finset.Icc 1 (p - 1)) :
    p - modInv p (p - modInv p u) = u := by
  rw [Finset.mem_Icc] at hu
  have h1 : modInv p u < p := modInv_lt u
  have h2 : 0 < modInv p u := modInv_pos (by omega) (by omega)
  have h3 : modInv p (p - modInv p u) = p - modInv p (modInv p u) :=
    modInv_p_sub (by omega) (by omega)
  rw [h3, modInv_inv, Nat.mod_eq_of_lt (show u < p by omega)]
  omega

theorem fixed_root {u : ℕ} (hu : u ∈ Finset.Icc 1 (p - 1)) (h : p - modInv p u = u) :
    ((u : ZMod p)) ^ 2 + 1 = 0 := by
  rw [Finset.mem_Icc] at hu
  have h1 : modInv p u < p := modInv_lt u
  have h3 : modInv p u = p - u := by omega
  have h5 : ((u : ZMod p)) ≠ 0 := by
    intro hc
    rw [ZMod.natCast_eq_zero_iff] at hc
    have := Nat.le_of_dvd (by omega) hc
    omega
  have h6 : ((u * modInv p u : ℕ) : ZMod p) = 1 := modInv_mul_eq_one h5
  rw [Nat.cast_mul, h3, Nat.cast_sub (show u ≤ p by omega), ZMod.natCast_self, zero_sub] at h6
  linear_combination -h6

theorem gap_one_root {u : ℕ} (hu : u ∈ Finset.Icc 1 (p - 1)) (h : p - modInv p u = u + 1) :
    ((u : ZMod p)) ^ 2 + (u : ZMod p) + 1 = 0 := by
  rw [Finset.mem_Icc] at hu
  have h1 : modInv p u < p := modInv_lt u
  have h3 : modInv p u = p - (u + 1) := by omega
  have h5 : ((u : ZMod p)) ≠ 0 := by
    intro hc
    rw [ZMod.natCast_eq_zero_iff] at hc
    have := Nat.le_of_dvd (by omega) hc
    omega
  have h6 : ((u * modInv p u : ℕ) : ZMod p) = 1 := modInv_mul_eq_one h5
  rw [Nat.cast_mul, h3, Nat.cast_sub (show u + 1 ≤ p by omega), Nat.cast_add, Nat.cast_one,
    ZMod.natCast_self, zero_sub] at h6
  linear_combination -h6

theorem card_fixed_le_two :
    (Finset.filter (fun u => p - modInv p u = u) (Finset.Icc 1 (p - 1))).card ≤ 2 := by
  set Z := Finset.filter (fun u => p - modInv p u = u) (Finset.Icc 1 (p - 1)) with hZ
  rcases Z.eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
  · rw [h]; simp
  · have hu₀' : u₀ ∈ Finset.Icc 1 (p - 1) := by
      have := hu₀; rw [hZ, Finset.mem_filter] at this; exact this.1
    have hsub : Z ⊆ {u₀, p - u₀} := by
      intro u hu
      have hu' : u ∈ Finset.Icc 1 (p - 1) := by
        have := hu; rw [hZ, Finset.mem_filter] at this; exact this.1
      have hZu : p - modInv p u = u := by
        have := hu; rw [hZ, Finset.mem_filter] at this; exact this.2
      have hZu₀ : p - modInv p u₀ = u₀ := by
        have := hu₀; rw [hZ, Finset.mem_filter] at this; exact this.2
      by_cases h : u = u₀
      · simp [h]
      · have hs := root_sum_sq_add_one hu' hu₀' h (fixed_root hu' hZu) (fixed_root hu₀' hZu₀)
        have : u = p - u₀ := by omega
        simp [this]
    calc Z.card ≤ ({u₀, p - u₀} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := by
        simpa only [Finset.card_singleton] using
          Finset.card_insert_le u₀ ({p - u₀} : Finset ℕ)

theorem card_gap_one_le_two :
    (Finset.filter (fun u => p - modInv p u = u + 1) (Finset.Icc 1 (p - 1))).card ≤ 2 := by
  set G := Finset.filter (fun u => p - modInv p u = u + 1) (Finset.Icc 1 (p - 1)) with hG
  rcases G.eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
  · rw [h]; simp
  · have hu₀' : u₀ ∈ Finset.Icc 1 (p - 1) := by
      have := hu₀; rw [hG, Finset.mem_filter] at this; exact this.1
    have hsub : G ⊆ {u₀, p - 1 - u₀} := by
      intro u hu
      have hu' : u ∈ Finset.Icc 1 (p - 1) := by
        have := hu; rw [hG, Finset.mem_filter] at this; exact this.1
      have hGu : p - modInv p u = u + 1 := by
        have := hu; rw [hG, Finset.mem_filter] at this; exact this.2
      have hGu₀ : p - modInv p u₀ = u₀ + 1 := by
        have := hu₀; rw [hG, Finset.mem_filter] at this; exact this.2
      by_cases h : u = u₀
      · simp [h]
      · have hs := root_sum_sq_add_self_add_one hu' hu₀' h (gap_one_root hu' hGu)
          (gap_one_root hu₀' hGu₀)
        have : u = p - 1 - u₀ := by omega
        simp [this]
    calc G.card ≤ ({u₀, p - 1 - u₀} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := by
        simpa only [Finset.card_singleton] using
          Finset.card_insert_le u₀ ({p - 1 - u₀} : Finset ℕ)

theorem card_filter_ge :
    p ≤ 2 * (Finset.filter (fun u => u + 3 ≤ p - modInv p u) (Finset.Icc 1 (p - 1))).card + 7 := by
  set s := Finset.Icc 1 (p - 1) with hs
  set f : ℕ → ℕ := fun u => p - modInv p u with hf
  set P := s.filter (fun u => u < f u) with hP
  set N := s.filter (fun u => f u < u) with hN
  set Z := s.filter (fun u => f u = u) with hZ
  set G := s.filter (fun u => f u = u + 1) with hG
  set A := s.filter (fun u => u + 3 ≤ f u) with hA
  have hmem : ∀ u ∈ s, f u ∈ s := by
    intro u hu
    rw [hs] at hu ⊢
    rw [hf]
    exact psi_mem hu
  have hinv : ∀ u ∈ s, f (f u) = u := by
    intro u hu
    rw [hs] at hu
    rw [hf]
    exact psi_invol hu
  have hPN : P.card = N.card := by
    refine Finset.card_nbij' f f ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_coe] at hu ⊢
      simp only [hP, hN, Finset.mem_filter] at hu ⊢
      exact ⟨hmem u hu.1, by rw [hinv u hu.1]; exact hu.2⟩
    · intro u hu
      rw [Finset.mem_coe] at hu ⊢
      simp only [hN, hP, Finset.mem_filter] at hu ⊢
      exact ⟨hmem u hu.1, by rw [hinv u hu.1]; exact hu.2⟩
    · intro u hu
      rw [Finset.mem_coe] at hu
      simp only [hP, Finset.mem_filter] at hu
      exact hinv u hu.1
    · intro u hu
      rw [Finset.mem_coe] at hu
      simp only [hN, Finset.mem_filter] at hu
      exact hinv u hu.1
  have hcov : P ∪ N ∪ Z = s := by
    ext u
    simp only [hP, hN, hZ, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩) <;> exact h1
    · intro hu
      rcases lt_trichotomy u (f u) with h | h | h
      · exact Or.inl (Or.inl ⟨hu, h⟩)
      · exact Or.inr ⟨hu, h.symm⟩
      · exact Or.inl (Or.inr ⟨hu, h⟩)
  have hdPN : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [hP, Finset.mem_filter] at hu1
    simp only [hN, Finset.mem_filter] at hu2
    omega
  have hdPZ : Disjoint P Z := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [hP, Finset.mem_filter] at hu1
    simp only [hZ, Finset.mem_filter] at hu2
    omega
  have hdNZ : Disjoint N Z := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [hN, Finset.mem_filter] at hu1
    simp only [hZ, Finset.mem_filter] at hu2
    omega
  have hdPNZ : Disjoint (P ∪ N) Z := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [Finset.mem_union] at hu1
    rcases hu1 with h | h
    · exact (Finset.disjoint_left.mp hdPZ) h hu2
    · exact (Finset.disjoint_left.mp hdNZ) h hu2
  have hcard : s.card = P.card + N.card + Z.card := by
    rw [← hcov, Finset.card_union_of_disjoint hdPNZ, Finset.card_union_of_disjoint hdPN]
  have hscard : s.card = p - 1 := by
    rw [hs]
    simp
  have hZle : Z.card ≤ 2 := by
    simpa only [hZ, hs, hf] using card_fixed_le_two
  have hGle : G.card ≤ 2 := by
    simpa only [hG, hs, hf] using card_gap_one_le_two
  have hPAG : P = A ∪ G := by
    ext u
    simp only [hP, hA, hG, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hus, hlt⟩
      have hne : f u ≠ u + 2 := by
        rw [hf]
        rw [hs] at hus
        exact psi_ne_succ_two hus
      rcases lt_or_eq_of_le (show u + 1 ≤ f u by omega) with h | h
      · exact Or.inl ⟨hus, by omega⟩
      · exact Or.inr ⟨hus, by omega⟩
    · rintro (⟨hus, h⟩ | ⟨hus, h⟩)
      · exact ⟨hus, by omega⟩
      · exact ⟨hus, by omega⟩
  have hdAG : Disjoint A G := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [hA, Finset.mem_filter] at hu1
    simp only [hG, Finset.mem_filter] at hu2
    omega
  have hPA : P.card = A.card + G.card := by
    rw [hPAG, Finset.card_union_of_disjoint hdAG]
  have hZs : Z.card ≤ p - 1 := by omega
  have hAge : p - 7 ≤ 2 * A.card := by omega
  omega

theorem descentCount_eq_card :
    descentCount p
      = (Finset.filter (fun u => u + modInv p u ≤ p - 3) (Finset.Icc 1 (p - 1))).card := by
  show (Finset.filter (fun k => modInv p (k + 1) < modInv p k) (Finset.Icc 1 (p - 2))).card = _
  refine Finset.card_nbij' (fun k => p - 1 - modInv p k) (fun u => modInv p (p - 1 - u))
    ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
    have hkp : k < p := by omega
    have ha_lt : modInv p k < p := modInv_lt k
    have ha_le : modInv p k ≤ p - 2 := by
      have h := modInv_ne_self_sub_one hk1 hk2
      omega
    exact ⟨⟨by omega, by omega⟩, (descent_iff (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)).mp hk3⟩
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
    have hup : u < p := by omega
    have hle : u ≤ p - 2 := by
      have h := modInv_pos (by omega) hup
      omega
    have h1 : 1 ≤ p - 1 - u := by omega
    have h2 : p - 1 - u ≤ p - 2 := by omega
    have hkey : modInv p (modInv p (p - 1 - u)) = p - 1 - u := by
      rw [modInv_inv]
      exact Nat.mod_eq_of_lt (by omega)
    have hval : p - 1 - modInv p (modInv p (p - 1 - u)) = u := by
      rw [hkey]
      omega
    have hpsi1 : 1 ≤ modInv p (p - 1 - u) := modInv_pos (by omega) (by omega)
    have hpsi2 : modInv p (p - 1 - u) ≤ p - 2 := by
      have h := modInv_ne_self_sub_one h1 h2
      have hlt : modInv p (p - 1 - u) < p := modInv_lt (p - 1 - u)
      omega
    refine ⟨⟨hpsi1, by omega⟩, ?_⟩
    exact (descent_iff (Finset.mem_Icc.mpr ⟨hpsi1, hpsi2⟩)).mpr (by rw [hval]; exact hu3)
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
    have hkp : k < p := by omega
    have hkey : modInv p (modInv p k) = k := by
      rw [modInv_inv]
      exact Nat.mod_eq_of_lt hkp
    have hle : modInv p k ≤ p - 1 := by
      have hlt : modInv p k < p := modInv_lt k
      omega
    show modInv p (p - 1 - (p - 1 - modInv p k)) = k
    rw [show p - 1 - (p - 1 - modInv p k) = modInv p k by omega, hkey]
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hu
    obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
    have hup : u < p := by omega
    have hkey : modInv p (modInv p (p - 1 - u)) = p - 1 - u := by
      rw [modInv_inv]
      exact Nat.mod_eq_of_lt (by omega)
    show p - 1 - modInv p (modInv p (p - 1 - u)) = u
    rw [hkey]
    omega

end Counting

section Main

theorem putnam_2025_b5 (p : ℕ) (hp_prime : p.Prime) (hp_gt : 3 < p) :
    (p : ℚ) / 4 - 1 < descentCount p := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hbound : p ≤ 2 * (Finset.filter (fun u => u + 3 ≤ p - modInv p u)
      (Finset.Icc 1 (p - 1))).card + 7 := card_filter_ge
  have h1mem : 1 ∈ Finset.filter (fun u => u + 3 ≤ p - modInv p u) (Finset.Icc 1 (p - 1)) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hp5 : 5 ≤ p := by
      by_contra h
      have h4 : p ≤ 4 := by omega
      interval_cases p
      all_goals norm_num at hp_prime
    rw [modInv_one]
    omega
  have h1le : 1 ≤ (Finset.filter (fun u => u + 3 ≤ p - modInv p u)
      (Finset.Icc 1 (p - 1))).card := Finset.card_pos.mpr ⟨1, h1mem⟩
  rw [descentCount_eq_card]
  have heq : ∀ u ∈ Finset.Icc 1 (p - 1),
      (u + modInv p u ≤ p - 3) ↔ (u + 3 ≤ p - modInv p u) := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    have hlt : modInv p u < p := modInv_lt u
    constructor <;> intro h <;> omega
  rw [Finset.filter_congr heq]
  by_cases hp11 : 11 ≤ p
  · have hcast : ((p - 7 : ℕ) : ℚ) ≤ 2 * ((Finset.filter (fun u => u + 3 ≤ p - modInv p u)
        (Finset.Icc 1 (p - 1))).card : ℚ) := by
      exact_mod_cast (show (p - 7 : ℕ) ≤ 2 * (Finset.filter (fun u => u + 3 ≤ p - modInv p u)
        (Finset.Icc 1 (p - 1))).card by omega)
    have hp7q : ((p - 7 : ℕ) : ℚ) = (p : ℚ) - 7 := by
      rw [Nat.cast_sub (show 7 ≤ p by omega), Nat.cast_ofNat]
    rw [hp7q] at hcast
    have hp11' : (11 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp11
    have hlt : (p : ℚ) / 4 - 1 < ((p : ℚ) - 7) / 2 := by linarith
    linarith
  · have hp7 : p ≤ 7 := by
      by_contra h
      have h8 : 8 ≤ p := by omega
      interval_cases p
      all_goals norm_num at hp_prime
    have hcast : (1 : ℚ) ≤ ((Finset.filter (fun u => u + 3 ≤ p - modInv p u)
        (Finset.Icc 1 (p - 1))).card : ℚ) := by exact_mod_cast h1le
    have hp7' : (p : ℚ) ≤ 7 := by exact_mod_cast hp7
    have hlt : (p : ℚ) / 4 - 1 < 1 := by linarith
    linarith

end Main

end Submission
