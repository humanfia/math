import Submission.Obl.br3_rw_local_strip_abc_exclusion.Interface

/-!
# Weighted ABC against an abstract local instance

`LocalABCInstance a b g h r c` packages what the local strip-cell model of
`Submission.br3_rw_local_strip_abc_exclusion` yields at scale `r`: a weighted
ABC configuration at some scale `δ ≤ r`, with constants `c`, whose relation
`H` for each positive direction is dense and has few output bins.

`not_localABCInstance` chooses `h` and a cutoff from weighted ABC (applied to the
triple `(a + τ, b, g)`) and shows that no such instance exists below the cutoff.
-/

namespace Submission.Obl.br3_rw_local_strip_abc_exclusion

/-- Weighted robust ABC, exactly as the hypothesis of the frozen statement. -/
def WABC : Prop :=
  ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ (A : Finset ℝ) (B C : Finset ℕ) (v w ν ω : ℕ → ℝ), A.Nonempty → (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|) → (A.card : ℝ) ≤ δ ^ (-a) → (∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1) → (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1) → (∑ j ∈ B, ν j) = 1 → (∑ k ∈ C, ω k) = 1 → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ j ∈ B.filter (fun j => |v j-z| ≤ r), ν j ≤ δ ^ (-h) * r ^ b) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ k ∈ C.filter (fun k => |w k-z| ≤ r), ω k ≤ δ ^ (-h) * r ^ g) → ∃ k ∈ C, 0 < ω k ∧ ∀ H : Finset (ℝ × ℕ), H ⊆ A.product B → δ ^ e * A.card ≤ ∑ p ∈ H, ν p.2 → δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + w k*v p.2)/δ⌋)).card : ℝ)

/-- If `c * r ^ h < 1` with `0 < r ≤ 1` and `h ≤ κ`, then `c ≤ r ^ (-κ)`. -/
theorem le_rpow_neg_of_mul_rpow_lt {c r h κ : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hr1 : r ≤ 1)
    (hκ : h ≤ κ) (hcr : c * r ^ h < 1) : c ≤ r ^ (-κ) := by
  have h1 : r ^ κ ≤ r ^ h := Real.rpow_le_rpow_of_exponent_ge hr hr1 hκ
  have h2 : 0 < r ^ κ := Real.rpow_pos_of_pos hr κ
  rw [Real.rpow_neg hr.le, ← one_div, le_div_iff₀ h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc]

/-- On `H ⊆ A × B` with probability weights on `B`, the mass is at most `#A`. -/
theorem sum_snd_le_card {A : Finset ℝ} {B : Finset ℕ} {ν : ℕ → ℝ}
    (hν : ∀ j ∈ B, 0 ≤ ν j) (hsum : (∑ j ∈ B, ν j) = 1) {H : Finset (ℝ × ℕ)}
    (hH : H ⊆ A.product B) : ∑ p ∈ H, ν p.2 ≤ A.card := by
  have hnn : ∀ p ∈ A.product B, 0 ≤ ν p.2 := fun p hp =>
    hν p.2 (Finset.mem_product.1 hp).2
  calc ∑ p ∈ H, ν p.2 ≤ ∑ p ∈ A.product B, ν p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hH (fun p hp _ => hnn p hp)
    _ = ∑ x ∈ A, ∑ j ∈ B, ν j := by
        rw [← Finset.sum_product']; rfl
    _ = A.card := by simp [hsum]

/-- Weighted ABC excludes abstract local instances at all small scales, for a
suitable `h` depending only on `(a, b, g)` (and not on `c`'s smallness cutoff). -/
theorem not_localABCInstance (hW : WABC) {a b g : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (ha1 : a < 1) (hg : a - b < g) (hg1 : g ≤ 1) {c : ℝ} (hc : 1 ≤ c) :
    ∃ h D : ℝ, 0 < h ∧ 0 < D ∧ ∀ r : ℝ, 0 < r → r < D → ¬ LocalABCInstance a b g h r c := by
  set τ : ℝ := min (1 - a) (g - (a - b)) / 2 with hτdef
  have hτ0 : 0 < τ := by
    have : 0 < min (1 - a) (g - (a - b)) := lt_min (by linarith) (by linarith)
    linarith
  have hτa : a + τ < 1 := by
    have : min (1 - a) (g - (a - b)) ≤ 1 - a := min_le_left _ _
    linarith
  have hτg : a + τ - b < g := by
    have : min (1 - a) (g - (a - b)) ≤ g - (a - b) := min_le_right _ _
    linarith
  obtain ⟨e, h', D', he, hh', hD', hABC⟩ :=
    hW (a + τ) b g hb (by linarith) hτa hτg hg1
  set h : ℝ := min (min τ h') e / 10 with hhdef
  have h0 : 0 < h := by
    have : 0 < min (min τ h') e := lt_min (lt_min hτ0 hh') he
    linarith
  have hτh : 3 * h ≤ τ := by
    have : min (min τ h') e ≤ τ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hh'h : 6 * h ≤ h' := by
    have : min (min τ h') e ≤ h' := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have heh : 5 * h ≤ e := by
    have : min (min τ h') e ≤ e := min_le_right _ _
    linarith
  have hc0 : 0 < c := by linarith
  have hc2 : 0 < (c ^ 2)⁻¹ := by positivity
  set D : ℝ := min D' (((c ^ 2)⁻¹) ^ (1 / h)) with hDdef
  have hD0 : 0 < D := lt_min hD' (Real.rpow_pos_of_pos hc2 _)
  refine ⟨h, D, h0, hD0, ?_⟩
  rintro r hr hrD ⟨δ, hδ, hδr, A, B, C, v, w, ν, ω, hA, hA01, hAsep, hAcard, hB, hC, hBsum,
    hCsum, hBfr, hCfr, hH⟩
  -- the smallness of `r`
  have hrD' : r < D' := lt_of_lt_of_le hrD (min_le_left _ _)
  have hrh : r ^ h < (c ^ 2)⁻¹ := by
    have h1 : r < ((c ^ 2)⁻¹) ^ (1 / h) := lt_of_lt_of_le hrD (min_le_right _ _)
    have h2 : r ^ h < (((c ^ 2)⁻¹) ^ (1 / h)) ^ h := Real.rpow_lt_rpow hr.le h1 h0
    rwa [← Real.rpow_mul hc2.le, one_div_mul_cancel h0.ne', Real.rpow_one] at h2
  have hc2r : c ^ 2 * r ^ h < 1 := by
    have := mul_lt_mul_of_pos_left hrh (by positivity : (0:ℝ) < c ^ 2)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have hcr : c * r ^ h < 1 := by
    have : c * r ^ h ≤ c ^ 2 * r ^ h := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hr h).le
      nlinarith
    linarith
  have hr1 : r ≤ 1 := by
    refine le_of_not_gt fun hcon => ?_
    have : 1 ≤ r ^ h := Real.one_le_rpow hcon.le h0.le
    nlinarith
  -- auxiliary positivity facts
  have hT : 0 < r ^ (-a-2*h) := Real.rpow_pos_of_pos hr _
  -- the hypotheses of weighted ABC
  have hAcard' : (A.card : ℝ) ≤ δ ^ (-(a + τ)) := by
    have h1 : c ≤ r ^ (-(τ - 2*h)) :=
      le_rpow_neg_of_mul_rpow_lt hc0.le hr hr1 (by linarith) hcr
    have h2 : r ^ (-(a + τ)) = r ^ (-a-2*h) * r ^ (-(τ - 2*h)) := by
      rw [← Real.rpow_add hr]; ring_nf
    have h3 : r ^ (-(a + τ)) ≤ δ ^ (-(a + τ)) :=
      Real.rpow_le_rpow_of_nonpos hδ hδr (by linarith)
    calc (A.card : ℝ) ≤ c * r ^ (-a-2*h) := hAcard
      _ ≤ r ^ (-(τ - 2*h)) * r ^ (-a-2*h) := mul_le_mul_of_nonneg_right h1 hT.le
      _ = r ^ (-(a + τ)) := by rw [h2, mul_comm]
      _ ≤ δ ^ (-(a + τ)) := h3
  have hfr : c * r ^ (-5*h) ≤ δ ^ (-h') := by
    have h1 : c ≤ r ^ (-(h' - 5*h)) :=
      le_rpow_neg_of_mul_rpow_lt hc0.le hr hr1 (by linarith) hcr
    have h2 : r ^ (-h') = r ^ (-5*h) * r ^ (-(h' - 5*h)) := by
      rw [← Real.rpow_add hr]; ring_nf
    have h3 : r ^ (-h') ≤ δ ^ (-h') := Real.rpow_le_rpow_of_nonpos hδ hδr (by linarith)
    calc c * r ^ (-5*h) ≤ r ^ (-(h' - 5*h)) * r ^ (-5*h) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hr _).le
      _ = r ^ (-h') := by rw [h2, mul_comm]
      _ ≤ δ ^ (-h') := h3
  have hBfr' : ∀ z ρ : ℝ, δ ≤ ρ → ρ ≤ 1 →
      ∑ j ∈ B.filter (fun j => |v j-z| ≤ ρ), ν j ≤ δ ^ (-h') * ρ ^ b := by
    intro z ρ h1 h2
    have hρ : 0 ≤ ρ ^ b := Real.rpow_nonneg (hδ.le.trans h1) b
    exact (hBfr z ρ h1 h2).trans (mul_le_mul_of_nonneg_right hfr hρ)
  have hCfr' : ∀ z ρ : ℝ, δ ≤ ρ → ρ ≤ 1 →
      ∑ k ∈ C.filter (fun k => |w k-z| ≤ ρ), ω k ≤ δ ^ (-h') * ρ ^ g := by
    intro z ρ h1 h2
    have hρ : 0 ≤ ρ ^ g := Real.rpow_nonneg (hδ.le.trans h1) g
    exact (hCfr z ρ h1 h2).trans (mul_le_mul_of_nonneg_right hfr hρ)
  obtain ⟨k, hkC, hωk, hk⟩ := hABC δ hδ (lt_of_le_of_lt hδr hrD') A B C v w ν ω hA hA01
    hAsep hAcard' hB hC hBsum hCsum hBfr' hCfr'
  obtain ⟨H, hHAB, hHmass, hHimg⟩ := hH k hkC hωk
  have hmassA : ∑ p ∈ H, ν p.2 ≤ A.card :=
    sum_snd_le_card (fun j hj => (hB j hj).1) hBsum hHAB
  -- `L * r ^ h = T * r ^ (4h)`
  have hLT : r ^ (-a+h) * r ^ h = r ^ (-a-2*h) * r ^ (4*h) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
  have hsmall4 : c ^ 2 * r ^ (e - 4*h) ≤ c ^ 2 * r ^ h :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith))
      (by positivity)
  have he4 : r ^ e = r ^ (e - 4*h) * r ^ (4*h) := by
    rw [← Real.rpow_add hr]; ring_nf
  have h4h : 0 < r ^ (4*h) := Real.rpow_pos_of_pos hr _
  have hδe : δ ^ e ≤ r ^ e := Real.rpow_le_rpow hδ.le hδr he.le
  -- density of `H`
  have hdens : δ ^ e * A.card ≤ ∑ p ∈ H, ν p.2 := by
    have hAc0 : (0:ℝ) ≤ A.card := Nat.cast_nonneg _
    have key : c * (δ ^ e * A.card) ≤ r ^ (-a+h) * r ^ h := by
      calc c * (δ ^ e * A.card) ≤ c * (r ^ e * (c * r ^ (-a-2*h))) := by
            apply mul_le_mul_of_nonneg_left _ hc0.le
            exact mul_le_mul hδe hAcard hAc0 (Real.rpow_pos_of_pos hr _).le
        _ = (c ^ 2 * r ^ (e - 4*h)) * (r ^ (-a-2*h) * r ^ (4*h)) := by rw [he4]; ring
        _ ≤ 1 * (r ^ (-a-2*h) * r ^ (4*h)) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = r ^ (-a+h) * r ^ h := by rw [hLT, one_mul]
    have := key.trans hHmass
    exact le_of_mul_le_mul_left this hc0
  have hcount := hk H hHAB hdens
  -- the count contradiction
  have hδe' : r ^ (-e) ≤ δ ^ (-e) := Real.rpow_le_rpow_of_nonpos hδ hδr (by linarith)
  have hAlow : r ^ (-a-2*h) * r ^ (4*h) ≤ c * A.card := by
    rw [← hLT]; exact hHmass.trans (mul_le_mul_of_nonneg_left hmassA hc0.le)
  have hre : r ^ (-e) * r ^ e = 1 := by
    rw [← Real.rpow_add hr]; simp
  have hre0 : 0 < r ^ (-e) := Real.rpow_pos_of_pos hr _
  -- r^(-e) * (T r^(4h)) ≤ c * δ^(-e) * #A ≤ c * #image ≤ c^2 T
  have h1 : r ^ (-e) * (r ^ (-a-2*h) * r ^ (4*h)) ≤ c ^ 2 * r ^ (-a-2*h) := by
    calc r ^ (-e) * (r ^ (-a-2*h) * r ^ (4*h)) ≤ δ ^ (-e) * (c * A.card) :=
          mul_le_mul hδe' hAlow (by positivity) (Real.rpow_pos_of_pos hδ _).le
      _ = c * (δ ^ (-e) * A.card) := by ring
      _ ≤ c * (c * r ^ (-a-2*h)) :=
          mul_le_mul_of_nonneg_left (hcount.trans hHimg) hc0.le
      _ = c ^ 2 * r ^ (-a-2*h) := by ring
  -- multiply by `r ^ (e - 4h)`: `T ≤ c^2 r^(e-4h) T < T`
  have h2 : r ^ (-a-2*h) ≤ c ^ 2 * r ^ (e - 4*h) * r ^ (-a-2*h) := by
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hr (e - 4*h)).le
    have h4 : r ^ (e - 4*h) * (r ^ (-e) * (r ^ (-a-2*h) * r ^ (4*h))) = r ^ (-a-2*h) := by
      have : r ^ (e - 4*h) * r ^ (-e) * r ^ (4*h) = 1 := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf; simp
      calc r ^ (e - 4*h) * (r ^ (-e) * (r ^ (-a-2*h) * r ^ (4*h)))
          = (r ^ (e - 4*h) * r ^ (-e) * r ^ (4*h)) * r ^ (-a-2*h) := by ring
        _ = r ^ (-a-2*h) := by rw [this, one_mul]
    rw [h4] at h3
    linarith
  nlinarith

end Submission.Obl.br3_rw_local_strip_abc_exclusion
