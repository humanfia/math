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
import Formal.Cl3DhN2Lattice.L_zeta_moebius

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma tau_div_sq_eq_sum_antidiag (d : ℕ) :
    ((Nat.divisors d).card : ℝ) / (d : ℝ) ^ 2 =
      Finset.sum (Nat.divisorsAntidiagonal d) (fun p =>
        (1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) := by
  by_cases hd : d = 0
  · subst hd
    simp
  · have hsum :
        Finset.sum (Nat.divisorsAntidiagonal d) (fun p =>
          (1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) =
        Finset.sum (Nat.divisorsAntidiagonal d) (fun _ => 1 / (d : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hmul : p.1 * p.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hmulR : (p.1 : ℝ) * (p.2 : ℝ) = (d : ℝ) := by exact_mod_cast hmul
      rw [div_mul_div_comm, one_mul, ← mul_pow, hmulR]
    have hcard : (Nat.divisorsAntidiagonal d).card = (Nat.divisors d).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hmul, hd0⟩
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, hd0⟩
      · intro p₁ hp₁ p₂ hp₂ h1
        have hm1 : p₁.1 * p₁.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
        have hm2 : p₂.1 * p₂.2 = d := (Nat.mem_divisorsAntidiagonal.mp hp₂).1
        have hp1_pos : 0 < p₁.1 :=
          Nat.pos_of_ne_zero fun h0 => hd (by simpa [h0] using hm1.symm)
        have h2 : p₁.2 = p₂.2 :=
          Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [hm1, h1, hm2])
        exact Prod.ext h1 h2
      · intro a ha
        rcases Nat.mem_divisors.mp ha with ⟨⟨b, hb⟩, hd0⟩
        exact ⟨(a, b), Nat.mem_divisorsAntidiagonal.mpr ⟨hb.symm, hd0⟩, rfl⟩
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div]

private lemma sum_tau_div_sq_eq_biUnion (s : Finset ℕ) :
    Finset.sum s (fun d => ((Nat.divisors d).card : ℝ) / (d : ℝ) ^ 2) =
      Finset.sum (s.biUnion Nat.divisorsAntidiagonal) (fun p =>
        (1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) := by
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun d _ => tau_div_sq_eq_sum_antidiag d
  · intro d₁ _ d₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Nat.mem_divisorsAntidiagonal.mp hp₁).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hp₂).1)

private lemma sum_filter_one_div_sq_le {v : ℝ} (hv : 1 ≤ v) (N : ℕ) :
    Finset.sum ((Finset.range N).filter (fun b : ℕ => v < (b : ℝ)))
      (fun b => 1 / (b : ℝ) ^ 2) ≤ 2 / v := by
  have htail := (hasSum_moebius_div_sq.2.2.2.1 v hv).1
  set t : Finset ℕ := (Finset.range N).filter (fun b : ℕ => v < (b : ℝ))
  let emb : {b // b ∈ t} ↪ {b : ℕ // v < (b : ℝ)} :=
    ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
     fun x y h => by dsimp at h; exact Subtype.ext (Subtype.mk.inj h)⟩
  have hsum_eq :
      Finset.sum t (fun b => 1 / (b : ℝ) ^ 2) =
        Finset.sum (t.attach.map emb)
          (fun b : {b : ℕ // v < (b : ℝ)} => 1 / (b.val : ℝ) ^ 2) := by
    rw [Finset.sum_map]
    exact (Finset.sum_attach t (fun b => 1 / (b : ℝ) ^ 2)).symm
  rw [hsum_eq]
  exact (htail.1.sum_le_tsum (t.attach.map emb) (fun _ _ => by positivity)).trans htail.2

theorem sum_tau_div_sq_tail :
    (Summable (fun d : ℕ => ((Nat.divisors d).card : ℝ) / (d : ℝ) ^ 2) ∧
      tsum (fun d : ℕ => ((Nat.divisors d).card : ℝ) / (d : ℝ) ^ 2) = Real.pi ^ 4 / 36) ∧
    (∀ u : ℝ, 1 ≤ u →
      Summable (fun d : ℕ =>
        if u < (d : ℝ) then ((Nat.divisors d).card : ℝ) / (d : ℝ) ^ 2 else 0) ∧
      tsum (fun d : ℕ =>
        if u < (d : ℝ) then ((Nat.divisors d).card : ℝ) / (d : ℝ) ^ 2 else 0) ≤
        (6 + 2 * Real.log u) / u) := by
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2
  let g : ℕ → ℝ := fun d => ((Nat.divisors d).card : ℝ) / (d : ℝ) ^ 2
  let S : ℕ → ℝ := fun N => Finset.sum (Finset.range N) g
  let T : ℕ → ℝ := fun N => Finset.sum (Finset.range N) f
  have hzeta : HasSum f (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hT_le : ∀ N : ℕ, T N ≤ Real.pi ^ 2 / 6 := fun N => by
    have h := hzeta.summable.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
    rwa [hzeta.tsum_eq] at h
  have hS_le : ∀ N : ℕ, S N ≤ T N * T N := fun N => by
    change Finset.sum (Finset.range N) g ≤ T N * T N
    rw [sum_tau_div_sq_eq_biUnion]
    have hsub : (Finset.range N).biUnion Nat.divisorsAntidiagonal ⊆
        Finset.range N ×ˢ Finset.range N := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨d, hd, hpd⟩
      rcases Nat.mem_divisorsAntidiagonal.mp hpd with ⟨hmul, hd0⟩
      have hdN : d < N := Finset.mem_range.mp hd
      have hp1_pos : 0 < p.1 :=
        Nat.pos_of_ne_zero fun h0 => hd0 (by simpa [h0] using hmul.symm)
      have hp2_pos : 0 < p.2 :=
        Nat.pos_of_ne_zero fun h0 => hd0 (by simpa [h0] using hmul.symm)
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
      · exact lt_of_le_of_lt (hmul ▸ Nat.le_mul_of_pos_right p.1 hp2_pos) hdN
      · exact lt_of_le_of_lt (hmul ▸ Nat.le_mul_of_pos_left p.2 hp1_pos) hdN
    calc Finset.sum ((Finset.range N).biUnion Nat.divisorsAntidiagonal)
            (fun p => f p.1 * f p.2)
        ≤ Finset.sum (Finset.range N ×ˢ Finset.range N) (fun p => f p.1 * f p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = T N * T N := by
          rw [Finset.sum_product]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
  have hg : Summable g := by
    refine summable_of_sum_range_le (c := (Real.pi ^ 2 / 6) ^ 2)
      (fun _ => by positivity) fun N => ?_
    have hT_nn : 0 ≤ T N := Finset.sum_nonneg fun _ _ => by positivity
    have h1 := hS_le N
    have h2 := hT_le N
    change S N ≤ (Real.pi ^ 2 / 6) ^ 2
    nlinarith
  have hT2_tendsto :
      Filter.Tendsto (fun N => T N * T N) Filter.atTop (nhds (Real.pi ^ 4 / 36)) := by
    have h := hzeta.tendsto_sum_nat.mul hzeta.tendsto_sum_nat
    have heq : (Real.pi ^ 2 / 6) * (Real.pi ^ 2 / 6) = Real.pi ^ 4 / 36 := by ring
    rwa [heq] at h
  have htsum_eq : tsum g = Real.pi ^ 4 / 36 := by
    refine le_antisymm ?_ ?_
    · exact le_of_tendsto_of_tendsto hg.hasSum.tendsto_sum_nat hT2_tendsto
        (Filter.Eventually.of_forall hS_le)
    · refine le_of_tendsto hT2_tendsto (Filter.Eventually.of_forall fun N => ?_)
      have hT_ico : T N = Finset.sum (Finset.Ico 1 N) f := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro a ha
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp ha).2
        · intro a ha ha'
          have haN : a < N := Finset.mem_range.mp ha
          have ha0 : a = 0 := by
            by_contra hne
            exact ha' (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hne, haN⟩)
          simp [ha0]
      have hsub : Finset.Ico 1 N ×ˢ Finset.Ico 1 N ⊆
          (Finset.range (N * N)).biUnion Nat.divisorsAntidiagonal := by
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_Ico.mp hp1 with ⟨h1l, h1r⟩
        rcases Finset.mem_Ico.mp hp2 with ⟨h2l, h2r⟩
        refine Finset.mem_biUnion.mpr ⟨p.1 * p.2, ?_, ?_⟩
        · exact Finset.mem_range.mpr (Nat.mul_lt_mul'' h1r h2r)
        · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.mul_ne_zero (by omega) (by omega)⟩
      calc T N * T N
          = Finset.sum (Finset.Ico 1 N ×ˢ Finset.Ico 1 N) (fun p => f p.1 * f p.2) := by
              rw [hT_ico, Finset.sum_product]
              simp_rw [← Finset.mul_sum]
              rw [← Finset.sum_mul]
        _ ≤ Finset.sum ((Finset.range (N * N)).biUnion Nat.divisorsAntidiagonal)
              (fun p => f p.1 * f p.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = S (N * N) := (sum_tau_div_sq_eq_biUnion (Finset.range (N * N))).symm
        _ ≤ tsum g := hg.sum_le_tsum (Finset.range (N * N)) (fun _ _ => by positivity)
  refine ⟨⟨hg, htsum_eq⟩, fun u hu => ?_⟩
  have hu_pos : 0 < u := by linarith
  let h : ℕ → ℝ := fun d => if u < (d : ℝ) then g d else 0
  have hh : Summable h :=
    hg.of_nonneg_of_le
      (fun d => by dsimp only [h]; split_ifs <;> positivity)
      (fun d => by dsimp only [h]; split_ifs; exact le_rfl; positivity)
  refine ⟨hh, le_of_tendsto hh.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)⟩
  let s : Finset ℕ := (Finset.range N).filter (fun d : ℕ => u < (d : ℝ))
  let s₁ : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (Nat.floor u) ×ˢ Finset.range N).filter
      (fun p => u / (p.1 : ℝ) < (p.2 : ℝ))
  let s₂ : Finset (ℕ × ℕ) :=
    (Finset.range N).filter (fun a : ℕ => u < (a : ℝ)) ×ˢ Finset.range N
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have ha_le : p.1 ≤ Nat.floor u :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).2
    have ha_gt : u < (p.1 : ℝ) :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
    have ha_le_u : (p.1 : ℝ) ≤ u := (Nat.le_floor_iff hu_pos.le).mp ha_le
    linarith
  have hsub : s.biUnion Nat.divisorsAntidiagonal ⊆ s₁ ∪ s₂ := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨d, hd, hpd⟩
    rcases Finset.mem_filter.mp hd with ⟨hdN, hdu⟩
    have hdN' : d < N := Finset.mem_range.mp hdN
    rcases Nat.mem_divisorsAntidiagonal.mp hpd with ⟨hmul, hd0⟩
    have hp1_pos : 0 < p.1 :=
      Nat.pos_of_ne_zero fun h0 => hd0 (by simpa [h0] using hmul.symm)
    have hp2_pos : 0 < p.2 :=
      Nat.pos_of_ne_zero fun h0 => hd0 (by simpa [h0] using hmul.symm)
    have hp1_lt : p.1 < N :=
      lt_of_le_of_lt (hmul ▸ Nat.le_mul_of_pos_right p.1 hp2_pos) hdN'
    have hp2_lt : p.2 < N :=
      lt_of_le_of_lt (hmul ▸ Nat.le_mul_of_pos_left p.2 hp1_pos) hdN'
    rcases le_or_gt p.1 (Nat.floor u) with hle | hgt
    · refine Finset.mem_union_left s₂ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp1_pos, hle⟩, Finset.mem_range.mpr hp2_lt⟩
      · have hp1R : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr hp1_pos
        rw [div_lt_iff₀ hp1R]
        have hmulR : (p.1 : ℝ) * (p.2 : ℝ) = (d : ℝ) := by exact_mod_cast hmul
        linarith
    · refine Finset.mem_union_right s₁ (Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr hp2_lt⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp1_lt, ?_⟩
      have h1 : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
      have h2 : (Nat.floor u : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast hgt
      linarith
  have hs1 : Finset.sum s₁ (fun p => f p.1 * f p.2) ≤ (2 / u) * (1 + Real.log u) := by
    have hrewrite :
        Finset.sum s₁ (fun p => f p.1 * f p.2) =
          Finset.sum (Finset.Icc 1 (Nat.floor u)) (fun a =>
            f a * Finset.sum ((Finset.range N).filter (fun b : ℕ => u / (a : ℝ) < (b : ℝ))) f) := by
      dsimp only [s₁]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [hrewrite]
    calc Finset.sum (Finset.Icc 1 (Nat.floor u)) (fun a =>
            f a * Finset.sum ((Finset.range N).filter (fun b : ℕ => u / (a : ℝ) < (b : ℝ))) f)
        ≤ Finset.sum (Finset.Icc 1 (Nat.floor u)) (fun a => (2 / u) * (1 / (a : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
          have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
          have ha_le : (a : ℝ) ≤ u := (Nat.le_floor_iff hu_pos.le).mp ha2
          have hv : 1 ≤ u / (a : ℝ) := (one_le_div ha_pos).mpr ha_le
          have hb := sum_filter_one_div_sq_le hv N
          have hstep :
              f a * Finset.sum ((Finset.range N).filter (fun b : ℕ => u / (a : ℝ) < (b : ℝ))) f
                ≤ f a * (2 / (u / (a : ℝ))) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
          have halg : f a * (2 / (u / (a : ℝ))) = (2 / u) * (1 / (a : ℝ)) := by
            have hu_ne : u ≠ 0 := hu_pos.ne'
            have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
            dsimp only [f]
            field_simp
          exact hstep.trans_eq halg
      _ = (2 / u) * Finset.sum (Finset.Icc 1 (Nat.floor u)) (fun a => 1 / (a : ℝ)) :=
          (Finset.mul_sum ..).symm
      _ ≤ (2 / u) * (1 + Real.log u) :=
          mul_le_mul_of_nonneg_left (hasSum_moebius_div_sq.2.2.2.2 u hu) (by positivity)
  have hs2 : Finset.sum s₂ (fun p => f p.1 * f p.2) ≤ (2 / u) * (Real.pi ^ 2 / 6) := by
    dsimp only [s₂]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    exact mul_le_mul (sum_filter_one_div_sq_le hu N) (hT_le N)
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hpi : Real.pi ^ 2 ≤ 12 := by
    have h1 : Real.pi < 3.15 := Real.pi_lt_d2
    have h2 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hcomb :
      (2 / u) * (1 + Real.log u) + (2 / u) * (Real.pi ^ 2 / 6) ≤
        (6 + 2 * Real.log u) / u := by
    have heq :
        (2 / u) * (1 + Real.log u) + (2 / u) * (Real.pi ^ 2 / 6) =
          (2 + Real.pi ^ 2 / 3 + 2 * Real.log u) / u := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) hu_pos.le
  calc Finset.sum (Finset.range N) h
      = Finset.sum s g := by dsimp only [h, s]; rw [Finset.sum_filter]
    _ = Finset.sum (s.biUnion Nat.divisorsAntidiagonal) (fun p => f p.1 * f p.2) :=
        sum_tau_div_sq_eq_biUnion s
    _ ≤ Finset.sum (s₁ ∪ s₂) (fun p => f p.1 * f p.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = Finset.sum s₁ (fun p => f p.1 * f p.2) + Finset.sum s₂ (fun p => f p.1 * f p.2) :=
        Finset.sum_union hdisj
    _ ≤ (2 / u) * (1 + Real.log u) + (2 / u) * (Real.pi ^ 2 / 6) := add_le_add hs1 hs2
    _ ≤ (6 + 2 * Real.log u) / u := hcomb

end Cl3DhN2Lattice
end
