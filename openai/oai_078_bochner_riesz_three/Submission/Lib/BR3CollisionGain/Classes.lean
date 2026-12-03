import Mathlib

/-!
# Dyadic classes of finite counts

Own code of session x0514 (o141 branch x0514).

* `exists_heavy_fiber`: pigeonhole of a weight over `J` labels.
* `count_class`: the label counts of a finite relation with fewer than `2^J` pairs have a
  dyadic class `2^k ≤ cnt < 2^(k+1)` carrying a `1/J` share of all pairs.
* `class_half_mass`: in such a class, a set of labels of at least a quarter of the class
  size carries at least `1/8` of the class mass.
-/

namespace Submission.Lib.BR3CollisionGain

open Finset

/-- Pigeonhole of a weight over `J` labels. -/
theorem exists_heavy_fiber {ι : Type*} (S : Finset ι) (g : ι → ℕ) {J : ℕ} (hJ : 0 < J)
    (hg : ∀ i ∈ S, g i < J) (w : ι → ℝ) :
    ∃ j < J, ∑ i ∈ S, w i ≤ J * ∑ i ∈ S.filter (fun i => g i = j), w i := by
  classical
  have hmaps : ∀ i ∈ S, g i ∈ range J := fun i hi => mem_range.mpr (hg i hi)
  have hsum := sum_fiberwise_of_maps_to hmaps w
  have hne : (range J).Nonempty := nonempty_range_iff.mpr hJ.ne'
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hle : ∑ _j ∈ range J, (∑ i ∈ S, w i) / J ≤
      ∑ j ∈ range J, ∑ i ∈ S.filter (fun i => g i = j), w i := by
    rw [hsum, sum_const, card_range, nsmul_eq_mul]
    apply le_of_eq
    field_simp
  obtain ⟨j, hj, hjle⟩ := exists_le_of_sum_le hne hle
  refine ⟨j, mem_range.mp hj, ?_⟩
  rw [div_le_iff₀ hJr] at hjle
  linarith

/-- The pairs of a finite relation, counted by label. -/
theorem sum_label_counts {β γ κ : Type*} [DecidableEq κ] (X : Finset β) (F : β → Finset γ)
    (lab : γ → κ) :
    ∑ τ ∈ X.biUnion (fun x => (F x).image lab),
        ∑ x ∈ X, ((F x).filter (fun l => lab l = τ)).card = ∑ x ∈ X, (F x).card := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [card_eq_sum_card_fiberwise (f := lab) (t := X.biUnion (fun x => (F x).image lab))]
  intro l hl
  exact mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨l, hl, rfl⟩⟩

/-- A dyadic class of label counts carrying a `1/J` share of the pairs. -/
theorem count_class {β γ κ : Type*} [DecidableEq κ] (X : Finset β) (F : β → Finset γ)
    (lab : γ → κ) {J : ℕ} (hJ0 : 0 < J) (hJ : ∑ x ∈ X, (F x).card < 2 ^ J) :
    ∃ k < J, ∑ x ∈ X, (F x).card ≤
      J * ∑ τ ∈ (X.biUnion (fun x => (F x).image lab)).filter
        (fun τ => Nat.log 2 (∑ x ∈ X, ((F x).filter (fun l => lab l = τ)).card) = k),
        ∑ x ∈ X, ((F x).filter (fun l => lab l = τ)).card := by
  set D := X.biUnion (fun x => (F x).image lab)
  set cnt : κ → ℕ := fun τ => ∑ x ∈ X, ((F x).filter (fun l => lab l = τ)).card
  have hcnt_le : ∀ τ, cnt τ ≤ ∑ x ∈ X, (F x).card := fun τ =>
    sum_le_sum (fun x _ => card_filter_le _ _)
  have hlog : ∀ τ ∈ D, Nat.log 2 (cnt τ) < J := by
    intro τ _
    by_cases h0 : cnt τ = 0
    · rw [h0]; simpa using hJ0
    · exact Nat.log_lt_of_lt_pow h0 ((hcnt_le τ).trans_lt hJ)
  obtain ⟨k, hk, hkle⟩ := exists_heavy_fiber D (fun τ => Nat.log 2 (cnt τ)) hJ0 hlog
    (fun τ => (cnt τ : ℝ))
  refine ⟨k, hk, ?_⟩
  have htot : ∑ τ ∈ D, cnt τ = ∑ x ∈ X, (F x).card := sum_label_counts X F lab
  have hreal : ((∑ x ∈ X, (F x).card : ℕ) : ℝ) ≤
      J * ((∑ τ ∈ D.filter (fun τ => Nat.log 2 (cnt τ) = k), cnt τ : ℕ) : ℝ) := by
    rw [← htot]; push_cast; exact hkle
  exact_mod_cast hreal

/-- Bounds of a dyadic class. -/
theorem class_bounds {κ : Type*} (D : Finset κ) (cnt : κ → ℕ) (k : ℕ)
    (hpos : ∀ τ ∈ D, 0 < cnt τ) :
    ∀ τ ∈ D.filter (fun τ => Nat.log 2 (cnt τ) = k), 2 ^ k ≤ cnt τ ∧ cnt τ < 2 ^ (k + 1) := by
  intro τ hτ
  obtain ⟨hτD, hk⟩ := mem_filter.mp hτ
  rw [← hk]
  exact ⟨Nat.pow_log_le_self 2 (hpos τ hτD).ne', Nat.lt_pow_succ_log_self (by norm_num) _⟩

/-- In a dyadic class, labels of at least a quarter of the class size carry at least `1/8`
of the class mass. -/
theorem class_half_mass {κ : Type*} (Cl C B : Finset κ) (cnt : κ → ℕ) (k : ℕ)
    (hCl : ∀ τ ∈ Cl, 2 ^ k ≤ cnt τ ∧ cnt τ < 2 ^ (k + 1))
    (hCCl : C ⊆ Cl) (hsize : Cl.card ≤ 2 * C.card) (hBC : B ⊆ C)
    (hhalf : C.card ≤ 2 * B.card) :
    ∑ τ ∈ Cl, cnt τ ≤ 8 * ∑ τ ∈ B, cnt τ := by
  have h1 : ∑ τ ∈ Cl, cnt τ ≤ Cl.card * 2 ^ (k + 1) := by
    calc ∑ τ ∈ Cl, cnt τ ≤ ∑ _τ ∈ Cl, 2 ^ (k + 1) := sum_le_sum (fun τ hτ => (hCl τ hτ).2.le)
      _ = Cl.card * 2 ^ (k + 1) := by rw [sum_const, smul_eq_mul]
  have h2 : B.card * 2 ^ k ≤ ∑ τ ∈ B, cnt τ := by
    calc B.card * 2 ^ k = ∑ _τ ∈ B, 2 ^ k := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ τ ∈ B, cnt τ := sum_le_sum (fun τ hτ => (hCl τ (hCCl (hBC hτ))).1)
  have h3 : Cl.card * 2 ^ (k + 1) ≤ 8 * (B.card * 2 ^ k) := by
    rw [pow_succ]
    have : Cl.card ≤ 4 * B.card := by omega
    calc Cl.card * (2 ^ k * 2) ≤ 4 * B.card * (2 ^ k * 2) := Nat.mul_le_mul_right _ this
      _ = 8 * (B.card * 2 ^ k) := by ring
  omega

/-- The labels of a subset of a dyadic class, against the mass they carry. -/
theorem class_card_mul_le {κ : Type*} (Cl S : Finset κ) (cnt : κ → ℕ) (k : ℕ)
    (hCl : ∀ τ ∈ Cl, 2 ^ k ≤ cnt τ) (hS : S ⊆ Cl) :
    S.card * 2 ^ k ≤ ∑ τ ∈ S, cnt τ := by
  calc S.card * 2 ^ k = ∑ _τ ∈ S, 2 ^ k := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ τ ∈ S, cnt τ := sum_le_sum (fun τ hτ => hCl τ (hS hτ))

end Submission.Lib.BR3CollisionGain
