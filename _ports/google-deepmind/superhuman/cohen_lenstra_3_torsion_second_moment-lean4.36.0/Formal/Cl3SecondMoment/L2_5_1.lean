/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_poly_content

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma dvd_intPolyContent_iff (n : ℕ) (f : Polynomial ℤ) :
    n ∣ intPolyContent f ↔ ∀ j : ℕ, (n : ℤ) ∣ f.coeff j := by
  unfold intPolyContent
  rw [Finset.dvd_gcd_iff]
  constructor
  · intro h j
    rw [Int.ofNat_dvd_left]
    by_cases hj : j ∈ f.support
    · exact h j hj
    · rw [Polynomial.notMem_support_iff.mp hj, Int.natAbs_zero]
      exact dvd_zero n
  · intro h j _
    exact Int.ofNat_dvd_left.mp (h j)

private lemma prime_dvd_intPolyContent_iff_map_eq_zero (p : ℕ) (f : Polynomial ℤ) :
    p ∣ intPolyContent f ↔ f.map (Int.castRingHom (ZMod p)) = 0 := by
  rw [dvd_intPolyContent_iff, Polynomial.ext_iff]
  constructor
  · intro h j
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff j) p).mpr (h j)
  · intro h j
    have hj := h j
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at hj
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff j) p).mp hj

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R]
    (t : Polynomial R) (a : R) (j : ℕ) :
    (t.comp (Polynomial.C a * Polynomial.X)).coeff j = t.coeff j * a ^ j := by
  induction t using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : j = n
    · subst h
      simp [Polynomial.coeff_monomial, Finsupp.single_eq_same]
    · simp [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne, Ne.symm h, h]

private lemma quartic_prim_cong_deg_zero (p : ℕ) (f : Polynomial ℤ)
    (hf : ¬ p ∣ intPolyContent f)
    (hd₀ : (f.map (Int.castRingHom (ZMod p))).natDegree = 0)
    (m : ℕ) (hm : 1 ≤ m) (s : ℤ) :
    ¬ (p : ℤ) ^ m ∣ f.eval s := by
  intro hdvd
  set φ := Int.castRingHom (ZMod p)
  set fbar := f.map φ
  have hfbar_ne : fbar ≠ 0 :=
    fun h0 => hf ((prime_dvd_intPolyContent_iff_map_eq_zero p f).mpr h0)
  have hfbar_eq : fbar = Polynomial.C (fbar.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hd₀
  have hc_ne : fbar.coeff 0 ≠ 0 := by
    intro h0
    apply hfbar_ne
    rw [hfbar_eq, h0, map_zero]
  have hp_dvd : (p : ℤ) ∣ f.eval s :=
    dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hdvd
  have heval0 : fbar.eval (s : ZMod p) = 0 := by
    have h1 : fbar.eval (φ s) = φ (f.eval s) := Polynomial.eval_map_apply φ s
    simpa [φ] using h1.trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval s) p).mpr hp_dvd)
  rw [hfbar_eq, Polynomial.eval_C] at heval0
  exact hc_ne heval0

private lemma quartic_prim_cong_pos (p : ℕ) (hp : p.Prime) :
    ∀ m : ℕ, 1 ≤ m →
    ∀ (f : Polynomial ℤ), ¬ p ∣ intPolyContent f →
    ∀ d₀ : ℕ, d₀ = (f.map (Int.castRingHom (ZMod p))).natDegree →
    1 ≤ d₀ →
    ∃ R : Finset (ZMod (p ^ Nat.ceil ((m : ℚ) / (d₀ : ℚ)))),
      R.card ≤ d₀ ∧
      ∀ s : ℤ, (p : ℤ) ^ m ∣ f.eval s →
        (s : ZMod (p ^ Nat.ceil ((m : ℚ) / (d₀ : ℚ)))) ∈ R := by
  have : Fact p.Prime := ⟨hp⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm f hf d₀ hd₀ hd₀_pos
    set φ := Int.castRingHom (ZMod p)
    set fbar := f.map φ
    have hfbar_ne : fbar ≠ 0 :=
      fun h0 => hf ((prime_dvd_intPolyContent_iff_map_eq_zero p f).mpr h0)
    have hsol_root : ∀ s : ℤ, (p : ℤ) ^ m ∣ f.eval s → (s : ZMod p) ∈ fbar.roots.toFinset := by
      intro s hs
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfbar_ne, Polynomial.IsRoot]
      have hp_dvd : (p : ℤ) ∣ f.eval s :=
        dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hs
      have h1 : fbar.eval (φ s) = φ (f.eval s) := Polynomial.eval_map_apply φ s
      simpa [φ] using h1.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval s) p).mpr hp_dvd)
    by_cases hmd : m ≤ d₀
    · have hceil1 : Nat.ceil ((m : ℚ) / (d₀ : ℚ)) = 1 := by
        apply le_antisymm
        · apply Nat.ceil_le.mpr
          push_cast
          exact (div_le_one (by positivity : (0 : ℚ) < d₀)).mpr (by exact_mod_cast hmd)
        · have hpos : (0 : ℚ) < (m : ℚ) / (d₀ : ℚ) := by positivity
          exact Nat.lt_ceil.mpr (by simpa using hpos)
      rw [hceil1, pow_one]
      refine ⟨fbar.roots.toFinset, ?_, hsol_root⟩
      calc fbar.roots.toFinset.card
          ≤ fbar.roots.card := Multiset.toFinset_card_le _
        _ ≤ fbar.natDegree := Polynomial.card_roots' fbar
        _ = d₀ := hd₀.symm
    · have hmd : d₀ < m := Nat.lt_of_not_le hmd
      set a := Nat.ceil ((m : ℚ) / (d₀ : ℚ))
      have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
      set S := fbar.roots.toFinset
      have hroot_class : ∀ r ∈ S,
          ∃ Rr : Finset (ZMod (p ^ a)),
            Rr.card ≤ fbar.rootMultiplicity r ∧
            ∀ s : ℤ, (p : ℤ) ^ m ∣ f.eval s → (s : ZMod p) = r →
              (s : ZMod (p ^ a)) ∈ Rr := by
        intro r hr
        set μ := fbar.rootMultiplicity r
        have hμ_pos : 1 ≤ μ := by
          have hr' : r ∈ fbar.roots := Multiset.mem_toFinset.mp hr
          have hcnt : 0 < fbar.roots.count r := Multiset.count_pos.mpr hr'
          rw [Polynomial.count_roots] at hcnt
          omega
        have hμ_le_d₀ : μ ≤ d₀ := by
          calc μ = fbar.roots.count r := (Polynomial.count_roots fbar).symm
            _ ≤ fbar.roots.card := Multiset.count_le_card r fbar.roots
            _ ≤ fbar.natDegree := Polynomial.card_roots' fbar
            _ = d₀ := hd₀.symm
        set r₀ : ℤ := (r.val : ℤ)
        have hr₀_cast : (r₀ : ZMod p) = r := by
          simp [r₀]
        set t : Polynomial ℤ := f.comp (Polynomial.X + Polynomial.C r₀)
        set tbar : Polynomial (ZMod p) := t.map φ
        have htbar_eq : tbar = fbar.comp (Polynomial.X + Polynomial.C r) := by
          dsimp only [tbar, t, fbar]
          rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
          simp only [φ, eq_intCast, hr₀_cast]
        have hX_pow_dvd : ∀ n : ℕ, Polynomial.X ^ n ∣ tbar ↔ n ≤ μ := by
          intro n
          dsimp only [μ]
          rw [Polynomial.le_rootMultiplicity_iff hfbar_ne]
          constructor
          · rintro ⟨q, hq⟩
            refine ⟨q.comp (Polynomial.X - Polynomial.C r), ?_⟩
            have h1 := congrArg (fun P => P.comp (Polynomial.X - Polynomial.C r)) hq
            rw [htbar_eq, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
              Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X] at h1
            rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at h1
            exact h1
          · rintro ⟨q, hq⟩
            refine ⟨q.comp (Polynomial.X + Polynomial.C r), ?_⟩
            have h1 := congrArg (fun P => P.comp (Polynomial.X + Polynomial.C r)) hq
            rw [← htbar_eq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
              Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right] at h1
            exact h1
        have ht_dvd : ∀ j < μ, (p : ℤ) ∣ t.coeff j := by
          intro j hj
          have hdiv : Polynomial.X ^ μ ∣ tbar := (hX_pow_dvd μ).mpr le_rfl
          have h0 : tbar.coeff j = 0 := (Polynomial.X_pow_dvd_iff.mp hdiv) j hj
          rw [Polynomial.coeff_map, eq_intCast] at h0
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (t.coeff j) p).mp h0
        have ht_not_dvd : ¬ (p : ℤ) ∣ t.coeff μ := by
          intro hdvd
          have hdiv : Polynomial.X ^ (μ + 1) ∣ tbar := by
            rw [Polynomial.X_pow_dvd_iff]
            intro j hj
            rw [Polynomial.coeff_map, eq_intCast]
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd (t.coeff j) p).mpr
            by_cases hlt : j < μ
            · exact ht_dvd j hlt
            · have heq : j = μ := by omega
              subst heq; exact hdvd
          have hle := (hX_pow_dvd (μ + 1)).mp hdiv
          omega
        set g : Polynomial ℤ := t.comp (Polynomial.C (p : ℤ) * Polynomial.X)
        have hg_coeff : ∀ j : ℕ, g.coeff j = t.coeff j * (p : ℤ) ^ j :=
          fun j => coeff_comp_C_mul_X t (p : ℤ) j
        have hg_eval : ∀ y : ℤ, g.eval y = f.eval ((p : ℤ) * y + r₀) := by
          intro y
          simp [g, t, Polynomial.eval_comp]
        have hp_dvd_cg : p ∣ intPolyContent g := by
          rw [dvd_intPolyContent_iff]
          intro j
          rw [hg_coeff j]
          cases j with
          | zero =>
            simpa using ht_dvd 0 (by omega)
          | succ j' =>
            exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero j')) _
        have hcg_ne : intPolyContent g ≠ 0 := by
          intro h0
          have hd0' : (0 : ℕ) ∣ intPolyContent g := by rw [h0]
          have hcoeff0 : (0 : ℤ) ∣ g.coeff μ := (dvd_intPolyContent_iff 0 g).mp hd0' μ
          rw [zero_dvd_iff, hg_coeff μ, mul_eq_zero] at hcoeff0
          rcases hcoeff0 with ht0 | hp0
          · exact ht_not_dvd (by rw [ht0]; exact dvd_zero _)
          · exact pow_ne_zero μ (Nat.cast_ne_zero.mpr hp.ne_zero) hp0
        have hnot_dvd_cg : ¬ p ^ (μ + 1) ∣ intPolyContent g := by
          intro hdvd
          have hμ_dvd : ((p ^ (μ + 1) : ℕ) : ℤ) ∣ g.coeff μ :=
            (dvd_intPolyContent_iff (p ^ (μ + 1)) g).mp hdvd μ
          rw [Nat.cast_pow, hg_coeff μ, pow_succ', mul_comm (p : ℤ)] at hμ_dvd
          have hp_pow_ne : (p : ℤ) ^ μ ≠ 0 := pow_ne_zero μ (Nat.cast_ne_zero.mpr hp.ne_zero)
          rw [mul_comm (t.coeff μ)] at hμ_dvd
          exact ht_not_dvd ((mul_dvd_mul_iff_left hp_pow_ne).mp hμ_dvd)
        set k := (intPolyContent g).factorization p
        have hk_pos : 1 ≤ k := by
          have h1 : p ^ 1 ∣ intPolyContent g := by simpa using hp_dvd_cg
          exact (hp.pow_dvd_iff_le_factorization hcg_ne).mp h1
        have hk_le_μ : k ≤ μ := by
          by_contra hgt
          have hgt' : μ + 1 ≤ k := by omega
          exact hnot_dvd_cg ((hp.pow_dvd_iff_le_factorization hcg_ne).mpr hgt')
        have hpk_dvd_cg : p ^ k ∣ intPolyContent g :=
          (hp.pow_dvd_iff_le_factorization hcg_ne).mpr le_rfl
        have hpk1_not_dvd_cg : ¬ p ^ (k + 1) ∣ intPolyContent g := by
          intro h1
          have := (hp.pow_dvd_iff_le_factorization hcg_ne).mp h1
          omega
        have hC_dvd_g : Polynomial.C ((p : ℤ) ^ k) ∣ g := by
          rw [Polynomial.C_dvd_iff_dvd_coeff]
          intro j
          simpa [Nat.cast_pow] using (dvd_intPolyContent_iff (p ^ k) g).mp hpk_dvd_cg j
        obtain ⟨h, hh⟩ := hC_dvd_g
        have hh_coeff : ∀ j : ℕ, g.coeff j = (p : ℤ) ^ k * h.coeff j := by
          intro j
          rw [hh, Polynomial.coeff_C_mul]
        have hh_prim : ¬ p ∣ intPolyContent h := by
          intro hp_h
          apply hpk1_not_dvd_cg
          rw [dvd_intPolyContent_iff]
          intro j
          rw [Nat.cast_pow, pow_succ, hh_coeff j]
          exact mul_dvd_mul_left _ ((dvd_intPolyContent_iff p h).mp hp_h j)
        set d_i := (h.map φ).natDegree
        have hdi_le_k : d_i ≤ k := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj
          rw [Polynomial.coeff_map, eq_intCast]
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd (h.coeff j) p).mpr
          have heq : (p : ℤ) ^ k * h.coeff j = (p : ℤ) ^ k * (t.coeff j * (p : ℤ) ^ (j - k)) := by
            rw [← hh_coeff j, hg_coeff j]
            have hpow : (p : ℤ) ^ j = (p : ℤ) ^ k * (p : ℤ) ^ (j - k) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            rw [hpow]; ring
          have hp_pow_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
          have hhc : h.coeff j = t.coeff j * (p : ℤ) ^ (j - k) := mul_left_cancel₀ hp_pow_ne heq
          rw [hhc]
          exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _
        have hlift_dvd : ∀ s : ℤ, (p : ℤ) ^ m ∣ f.eval s → (s : ZMod p) = r →
            ∃ y : ℤ, s = (p : ℤ) * y + r₀ ∧ (p : ℤ) ^ (m - k) ∣ h.eval y := by
          intro s hs hsr
          have hsub : ((s - r₀ : ℤ) : ZMod p) = 0 := by
            rw [Int.cast_sub, hsr, hr₀_cast, sub_self]
          obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (s - r₀) p).mp hsub
          have hsy : s = (p : ℤ) * y + r₀ := by linarith
          refine ⟨y, hsy, ?_⟩
          have hg_dvd : (p : ℤ) ^ m ∣ g.eval y := by
            rw [hg_eval y, ← hsy]; exact hs
          rw [hh, Polynomial.eval_mul, Polynomial.eval_C] at hg_dvd
          have hpow : (p : ℤ) ^ m = (p : ℤ) ^ k * (p : ℤ) ^ (m - k) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow] at hg_dvd
          have hp_pow_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
          exact (mul_dvd_mul_iff_left hp_pow_ne).mp hg_dvd
        by_cases hdi0 : d_i = 0
        · refine ⟨∅, by simp, ?_⟩
          intro s hs hsr
          obtain ⟨y, _, hy_dvd⟩ := hlift_dvd s hs hsr
          exact False.elim (quartic_prim_cong_deg_zero p h hh_prim hdi0 (m - k) (by omega) y hy_dvd)
        · have hdi_pos : 1 ≤ d_i := by omega
          have hmk_lt : m - k < m := by omega
          have hmk_pos : 1 ≤ m - k := by omega
          set b := Nat.ceil (((m - k : ℕ) : ℚ) / (d_i : ℚ))
          have : NeZero (p ^ b) := ⟨pow_ne_zero _ hp.ne_zero⟩
          obtain ⟨Rh, hRh_card, hRh_mem⟩ :
              ∃ R : Finset (ZMod (p ^ b)),
                R.card ≤ d_i ∧
                ∀ y : ℤ, (p : ℤ) ^ (m - k) ∣ h.eval y → (y : ZMod (p ^ b)) ∈ R :=
            ih (m - k) hmk_lt hmk_pos h hh_prim d_i rfl hdi_pos
          have ha_le : a ≤ b + 1 := by
            have hq : (m : ℚ) / (d₀ : ℚ) ≤ 1 + ((m - k : ℕ) : ℚ) / (d_i : ℚ) := by
              rw [Nat.cast_sub (by omega)]
              have hd₀_pos' : (0 : ℚ) < d₀ := by positivity
              have hdi_pos' : (0 : ℚ) < d_i := by positivity
              rw [← sub_nonneg]
              have hid : (1 + ((m : ℚ) - k) / d_i) - (m : ℚ) / d₀ =
                  (((m : ℚ) - d₀) * (d₀ - d_i) + d₀ * (d₀ - k)) / (d₀ * d_i) := by
                field_simp
                ring
              rw [hid]
              have h1 : (0 : ℚ) ≤ (m : ℚ) - d₀ := by
                have : (d₀ : ℚ) ≤ m := by exact_mod_cast (show d₀ ≤ m by omega)
                linarith
              have h2 : (0 : ℚ) ≤ (d₀ : ℚ) - d_i := by
                have : (d_i : ℚ) ≤ d₀ := by exact_mod_cast (show d_i ≤ d₀ by omega)
                linarith
              have h3 : (0 : ℚ) ≤ (d₀ : ℚ) - k := by
                have : (k : ℚ) ≤ d₀ := by exact_mod_cast (show k ≤ d₀ by omega)
                linarith
              positivity
            have hceil : a ≤ 1 + b := by
              apply Nat.ceil_le.mpr
              push_cast
              have hle := Nat.le_ceil (((m - k : ℕ) : ℚ) / (d_i : ℚ))
              linarith
            omega
          let ψ : ZMod (p ^ b) → ZMod (p ^ a) :=
            fun z => (((p : ℤ) * (z.val : ℤ) + r₀ : ℤ) : ZMod (p ^ a))
          refine ⟨Rh.image ψ, ?_, ?_⟩
          · calc (Rh.image ψ).card
                ≤ Rh.card := Finset.card_image_le
              _ ≤ d_i := hRh_card
              _ ≤ μ := le_trans hdi_le_k hk_le_μ
          · intro s hs hsr
            obtain ⟨y, hsy, hy_dvd⟩ := hlift_dvd s hs hsr
            have hz_mem : (y : ZMod (p ^ b)) ∈ Rh := hRh_mem y hy_dvd
            refine Finset.mem_image.mpr ⟨(y : ZMod (p ^ b)), hz_mem, ?_⟩
            set z : ZMod (p ^ b) := (y : ZMod (p ^ b))
            have hz_eq : (((z.val : ℤ) - y : ℤ) : ZMod (p ^ b)) = 0 := by
              rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
            have hpb_dvd : (p : ℤ) ^ b ∣ (z.val : ℤ) - y := by
              simpa [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd ((z.val : ℤ) - y) (p ^ b)).mp hz_eq
            have hpa_dvd : (p : ℤ) ^ a ∣ ((p : ℤ) * (z.val : ℤ) + r₀) - s := by
              rw [hsy]
              have hsub_eq : (p : ℤ) * (z.val : ℤ) + r₀ - ((p : ℤ) * y + r₀) =
                  (p : ℤ) * ((z.val : ℤ) - y) := by ring
              rw [hsub_eq]
              have h1 : (p : ℤ) ^ (b + 1) ∣ (p : ℤ) * ((z.val : ℤ) - y) := by
                rw [pow_succ']
                exact mul_dvd_mul_left (p : ℤ) hpb_dvd
              exact dvd_trans (pow_dvd_pow (p : ℤ) ha_le) h1
            have hdiff0 : ((((p : ℤ) * (z.val : ℤ) + r₀) - s : ℤ) : ZMod (p ^ a)) = 0 := by
              apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ a)).mpr
              simpa [Nat.cast_pow] using hpa_dvd
            rw [Int.cast_sub, sub_eq_zero] at hdiff0
            exact hdiff0
      classical
      let F : ZMod p → Finset (ZMod (p ^ a)) :=
        fun r => if hr : r ∈ S then (hroot_class r hr).choose else ∅
      refine ⟨S.biUnion F, ?_, ?_⟩
      · calc (S.biUnion F).card
            ≤ ∑ r ∈ S, (F r).card := Finset.card_biUnion_le
          _ ≤ ∑ r ∈ S, fbar.rootMultiplicity r := by
            apply Finset.sum_le_sum
            intro r hr
            simp only [F, dif_pos hr]
            exact (hroot_class r hr).choose_spec.1
          _ = ∑ r ∈ S, fbar.roots.count r := by
            apply Finset.sum_congr rfl
            intro r _
            exact (Polynomial.count_roots fbar).symm
          _ = fbar.roots.card := Multiset.toFinset_sum_count_eq fbar.roots
          _ ≤ fbar.natDegree := Polynomial.card_roots' fbar
          _ = d₀ := hd₀.symm
      · intro s hs
        have hsr : (s : ZMod p) ∈ S := hsol_root s hs
        refine Finset.mem_biUnion.mpr ⟨(s : ZMod p), hsr, ?_⟩
        simp only [F, dif_pos hsr]
        exact (hroot_class (s : ZMod p) hsr).choose_spec.2 s hs rfl

theorem quartic_prim_cong_classes (p : ℕ) (hp : p.Prime) (f : Polynomial ℤ)
    (hf : ¬ p ∣ intPolyContent f) (d₀ : ℕ)
    (hd₀ : d₀ = (f.map (Int.castRingHom (ZMod p))).natDegree)
    (m : ℕ) (hm : 1 ≤ m) :
    (d₀ = 0 → ∀ s : ℤ, ¬ (p : ℤ) ^ m ∣ f.eval s) ∧
      (1 ≤ d₀ →
        ∃ R : Finset (ZMod (p ^ Nat.ceil ((m : ℚ) / (d₀ : ℚ)))),
          R.card ≤ d₀ ∧
          ∀ s : ℤ, (p : ℤ) ^ m ∣ f.eval s →
            (s : ZMod (p ^ Nat.ceil ((m : ℚ) / (d₀ : ℚ)))) ∈ R) :=
  ⟨fun h0 => quartic_prim_cong_deg_zero p f hf (hd₀.symm.trans h0) m hm,
   fun h1 => quartic_prim_cong_pos p hp m hm f hf d₀ hd₀ h1⟩

end Cl3SecondMoment
end
