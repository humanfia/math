import Submission.Lib.BR3IntegerEnergy.Energy

namespace Submission.Lib.BR3IntegerEnergy

open Finset

/-- In a torsion-free ordered setting, two distinct shifts prevent equality in the energy bound. -/
theorem addEnergy_lt_of_two_shifts (A B : Finset ℤ) (hA : A.Nonempty)
    (b c : ℤ) (hb : b ∈ B) (hc : c ∈ B) (hbc : b < c) :
    A.addEnergy B < A.card * B.card ^ 2 := by
  let C := ((A.product B).product (A.product B)).filter
    (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)
  let D := (A.product B).product B
  let f : (ℤ × ℤ) × (ℤ × ℤ) → (ℤ × ℤ) × ℤ := fun p => (p.1, p.2.2)
  have hinj : Set.InjOn f (C : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
    rintro ⟨⟨a, d⟩, a', d'⟩ hp ⟨⟨e, g⟩, e', g'⟩ ht h
    change ((a, d), d') = ((e, g), g') at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    have hp' := (mem_filter.mp hp).2
    have ht' := (mem_filter.mp ht).2
    have ha' : a' = e' := by dsimp at hp' ht'; omega
    subst e'
    rfl
  have hsub : C.image f ⊆ D := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨hp₁, (mem_product.mp hp₂).2⟩
  let z : (ℤ × ℤ) × ℤ := ((A.max' hA, c), b)
  have hz : z ∈ D :=
    mem_product.mpr ⟨mem_product.mpr ⟨A.max'_mem hA, hc⟩, hb⟩
  have hznot : z ∉ C.image f := by
    intro h
    obtain ⟨⟨⟨a, d⟩, a', d'⟩, hp, hpz⟩ := mem_image.mp h
    change ((a, d), d') = ((A.max' hA, c), b) at hpz
    simp only [Prod.mk.injEq] at hpz
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpz
    have ha' : a' ∈ A :=
      (mem_product.mp (mem_product.mp (mem_filter.mp hp).1).2).1
    have hmax := A.le_max' a' ha'
    have heq := (mem_filter.mp hp).2
    dsimp at heq
    omega
  have hproper : C.image f ⊂ D := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    exact hznot (heq.symm ▸ hz)
  have hlt := card_lt_card hproper
  rw [card_image_of_injOn hinj] at hlt
  have hC : C.card = A.addEnergy B := collision_count_eq_addEnergy A B
  have hD : D.card = A.card * B.card ^ 2 := by
    dsimp only [D]
    simp only [Finset.product_eq_sprod, card_product, pow_two, mul_assoc]
  simpa only [hC, hD] using hlt

/-- Equality in the asymmetric energy upper bound occurs exactly for a singleton second set. -/
theorem addEnergy_eq_max_iff (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.addEnergy B = A.card * B.card ^ 2 ↔ B.card = 1 := by
  constructor
  · intro hE
    obtain ⟨b, hb⟩ := hB
    have hall (c : ℤ) (hc : c ∈ B) : c = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h := addEnergy_lt_of_two_shifts A B hA c b hc hb hlt
        omega
      · have h := addEnergy_lt_of_two_shifts A B hA b c hb hc hlt
        omega
    have heq : B = {b} := by
      ext c
      simp only [mem_singleton]
      exact ⟨fun hc => hall c hc, fun h => h.symm ▸ hb⟩
    simp only [heq, card_singleton]
  · intro hBcard
    have hlo : A.card * B.card ≤ A.addEnergy B := Finset.le_addEnergy
    have hhi := addEnergy_le_card_mul_sq A B
    simp only [hBcard, one_pow, mul_one] at hhi hlo ⊢
    exact Nat.le_antisymm hhi hlo

/-- On a fixed finite block, the strict energy inequality has an explicit uniform gap. -/
theorem addEnergy_finite_gap (A B : Finset ℤ) (hA : A.Nonempty)
    (b c : ℤ) (hb : b ∈ B) (hc : c ∈ B) (hbc : b < c)
    (R : ℝ) (hR : 0 < R) (hAR : (A.card : ℝ) ≤ R) (hBR : (B.card : ℝ) ≤ R) :
    (A.addEnergy B : ℝ) ≤ (1 - 1 / R ^ 3) * A.card * (B.card : ℝ) ^ 2 := by
  have hlt := addEnergy_lt_of_two_shifts A B hA b c hb hc hbc
  have hgap : (A.addEnergy B : ℝ) + 1 ≤ (A.card : ℝ) * (B.card : ℝ) ^ 2 := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hmax : (A.card : ℝ) * (B.card : ℝ) ^ 2 ≤ R ^ 3 := by
    calc
      _ ≤ R * R ^ 2 := mul_le_mul hAR
        (pow_le_pow_left₀ (by positivity) hBR 2) (by positivity) hR.le
      _ = _ := by ring
  have hratio : ((A.card : ℝ) * (B.card : ℝ) ^ 2) / R ^ 3 ≤ 1 := by
    exact (div_le_iff₀ (by positivity : 0 < R ^ 3)).mpr (by simpa using hmax)
  have heq : (1 - 1 / R ^ 3) * A.card * (B.card : ℝ) ^ 2 =
      (A.card : ℝ) * (B.card : ℝ) ^ 2 - ((A.card : ℝ) * (B.card : ℝ) ^ 2) / R ^ 3 := by
    ring
  rw [heq]
  linarith

end Submission.Lib.BR3IntegerEnergy
