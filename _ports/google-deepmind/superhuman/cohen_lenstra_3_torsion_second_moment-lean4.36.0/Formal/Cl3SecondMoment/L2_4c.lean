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
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cubic_char
import Formal.Cl3SecondMoment.L2_4a
import Formal.Cl3SecondMoment.L2_4b

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma card_fun_with_mult {α : Type*} [DecidableEq α]
    (s : Finset α) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : α → ℕ),
      ∑ a ∈ s, g a = Fintype.card ι →
      ((Fintype.piFinset (fun _ : ι => s)).filter
        (fun f => ∀ a ∈ s, (Finset.univ.filter (fun i : ι => f i = a)).card = g a)).card *
        ∏ a ∈ s, (g a).factorial = (Fintype.card ι).factorial := by
  induction s using Finset.induction_on with
  | empty =>
    intro ι _ _ g hsum
    simp only [Finset.sum_empty] at hsum
    have hcard0 : Fintype.card ι = 0 := hsum.symm
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    rw [Finset.prod_empty, mul_one, hcard0, Nat.factorial_zero]
    have hset : (Fintype.piFinset (fun _ : ι => (∅ : Finset α))).filter
        (fun f => ∀ a ∈ (∅ : Finset α),
          (Finset.univ.filter (fun i : ι => f i = a)).card = g a) =
        {IsEmpty.elim ‹IsEmpty ι›} := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, and_true, Finset.mem_singleton, true_iff]
      exact funext (fun i => isEmptyElim i)
    rw [hset, Finset.card_singleton]
  | @insert a s ha ih =>
    intro ι _ _ g hsum
    rw [Finset.sum_insert ha] at hsum
    rw [Finset.prod_insert ha]
    set T := (Fintype.piFinset (fun _ : ι => insert a s)).filter
      (fun f => ∀ b ∈ insert a s, (Finset.univ.filter (fun i : ι => f i = b)).card = g b)
    set P := (Finset.univ : Finset ι).powersetCard (g a)
    set F : ∀ A : Finset ι, Finset ({i : ι // i ∉ A} → α) := fun A =>
      (Fintype.piFinset (fun _ : {i : ι // i ∉ A} => s)).filter
        (fun f' => ∀ b ∈ s,
          (Finset.univ.filter (fun i : {i : ι // i ∉ A} => f' i = b)).card = g b)
    have hT_card : T.card = ∑ A ∈ P, (F A).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun (f : ι → α) => Finset.univ.filter (fun i : ι => f i = a))
        (s := T) (t := P)
      rw [hfib]
      · refine Finset.sum_congr rfl (fun A hA => ?_)
        have hA_card : A.card = g a := (Finset.mem_powersetCard.mp hA).2
        refine Finset.card_bij (fun f _ => fun i : {i : ι // i ∉ A} => f i.1) ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter] at hf
          obtain ⟨hfT, hfA⟩ := hf
          rw [Finset.mem_filter] at hfT
          obtain ⟨hfpi, hfmult⟩ := hfT
          rw [Fintype.mem_piFinset] at hfpi
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun i => ?_, fun b hb => ?_⟩
          · have hmem := hfpi i.1
            rw [Finset.mem_insert] at hmem
            rcases hmem with hfa | hfs
            · exfalso
              have h1 : i.1 ∈ Finset.univ.filter (fun j : ι => f j = a) := by simp [hfa]
              exact i.2 ((Finset.ext_iff.mp hfA i.1).mp h1)
            · exact hfs
          · have hba : b ≠ a := fun h => ha (h ▸ hb)
            have hbij : (Finset.univ.filter (fun i : {i : ι // i ∉ A} => f i.1 = b)).card =
                (Finset.univ.filter (fun i : ι => f i = b)).card := by
              refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact hi
              · intro i₁ _ i₂ _ h
                exact Subtype.ext h
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hiA : i ∉ A := by
                  rw [← hfA]
                  simp [hi, hba]
                exact ⟨⟨i, hiA⟩, by simp [hi], rfl⟩
            rw [hbij]
            exact hfmult b (Finset.mem_insert_of_mem hb)
        · intro f₁ hf₁ f₂ hf₂ heq
          rw [Finset.mem_filter] at hf₁ hf₂
          funext i
          by_cases hi : i ∈ A
          · have h1 : f₁ i = a := by
              have : i ∈ Finset.univ.filter (fun j : ι => f₁ j = a) := hf₁.2.symm ▸ hi
              exact (Finset.mem_filter.mp this).2
            have h2 : f₂ i = a := by
              have : i ∈ Finset.univ.filter (fun j : ι => f₂ j = a) := hf₂.2.symm ▸ hi
              exact (Finset.mem_filter.mp this).2
            rw [h1, h2]
          · exact congrFun heq ⟨i, hi⟩
        · intro f' hf'
          rw [Finset.mem_filter, Fintype.mem_piFinset] at hf'
          obtain ⟨hf'pi, hf'mult⟩ := hf'
          refine ⟨fun i => if h : i ∈ A then a else f' ⟨i, h⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            have hfiltA : Finset.univ.filter
                (fun i : ι => (if h : i ∈ A then a else f' ⟨i, h⟩) = a) = A := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i ∈ A
              · simp [hi]
              · simp only [hi, ↓reduceDIte, iff_false]
                intro hfa
                exact ha (hfa ▸ hf'pi ⟨i, hi⟩)
            refine ⟨?_, hfiltA⟩
            rw [Finset.mem_filter, Fintype.mem_piFinset]
            refine ⟨fun i => ?_, fun b hb => ?_⟩
            · by_cases hi : i ∈ A
              · simp [hi]
              · simp only [hi, ↓reduceDIte]
                exact Finset.mem_insert_of_mem (hf'pi ⟨i, hi⟩)
            · rw [Finset.mem_insert] at hb
              rcases hb with rfl | hbs
              · rw [hfiltA, hA_card]
              · have hba : b ≠ a := fun h => ha (h ▸ hbs)
                have hbij : (Finset.univ.filter
                    (fun i : ι => (if h : i ∈ A then a else f' ⟨i, h⟩) = b)).card =
                    (Finset.univ.filter (fun i : {i : ι // i ∉ A} => f' i = b)).card := by
                  refine Finset.card_bij
                    (fun i hi => ⟨i, by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                      intro hiA
                      simp only [hiA, ↓reduceDIte] at hi
                      exact hba hi.symm⟩) ?_ ?_ ?_
                  · intro i hi
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                    have hiA : i ∉ A := by
                      intro hiA
                      simp only [hiA, ↓reduceDIte] at hi
                      exact hba hi.symm
                    simpa [hiA] using hi
                  · intro i₁ _ i₂ _ h
                    exact congrArg Subtype.val h
                  · intro i hi
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                    exact ⟨i.1, by simp [i.2, hi], by ext; rfl⟩
                rw [hbij]
                exact hf'mult b hbs
          · funext i
            simp [i.2]
      · intro f hf
        rw [Finset.mem_coe, Finset.mem_filter] at hf
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, hf.2 a (Finset.mem_insert_self a s)⟩
    rw [hT_card, Finset.sum_mul]
    have hterm : ∀ A ∈ P, (F A).card * ((g a).factorial * ∏ b ∈ s, (g b).factorial) =
        (g a).factorial * (Fintype.card ι - g a).factorial := by
      intro A hA
      have hA_card : A.card = g a := (Finset.mem_powersetCard.mp hA).2
      have hcard_sub : Fintype.card {i : ι // i ∉ A} = Fintype.card ι - g a := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hA_card]
      have hsum_sub : ∑ b ∈ s, g b = Fintype.card {i : ι // i ∉ A} := by
        omega
      have hih := ih {i : ι // i ∉ A} g hsum_sub
      rw [hcard_sub] at hih
      calc (F A).card * ((g a).factorial * ∏ b ∈ s, (g b).factorial)
          = (g a).factorial * ((F A).card * ∏ b ∈ s, (g b).factorial) := by ring
        _ = (g a).factorial * (Fintype.card ι - g a).factorial := by rw [hih]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hP_card : P.card = (Fintype.card ι).choose (g a) := by
      rw [Finset.card_powersetCard, Finset.card_univ]
    rw [hP_card, ← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)

private lemma diag_le_prod_trunc
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑ f ∈ (Fintype.piFinset (fun _ : Fin (2 * k) => Q)).filter
        (fun f => ∀ i : Fin (2 * k),
          2 ≤ (Finset.univ.filter (fun j : Fin (2 * k) => f j = f i)).card),
      (2 : ℝ) ^ (2 * k) / (∏ i : Fin (2 * k), (f i : ℝ))) ≤
      ((2 * k).factorial : ℝ) * (t ^ (2 * k))⁻¹ *
        (∏ p ∈ Q, (1 + ∑ r ∈ Finset.Icc 2 (2 * k),
          (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r))) := by
  set n := 2 * k
  set R : Finset ℕ := insert 0 (Finset.Icc 2 n)
  set Diag := (Fintype.piFinset (fun _ : Fin n => Q)).filter
    (fun f => ∀ i : Fin n, 2 ≤ (Finset.univ.filter (fun j : Fin n => f j = f i)).card)
  have hprod_R : ∏ p ∈ Q, (1 + ∑ r ∈ Finset.Icc 2 n,
      (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r)) =
      ∏ p ∈ Q, ∑ r ∈ R, (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r) := by
    refine Finset.prod_congr rfl (fun p _ => ?_)
    have h0 : (0 : ℕ) ∉ Finset.Icc 2 n := by simp
    rw [Finset.sum_insert h0]
    simp
  rw [hprod_R]
  have ht_pow_pos : 0 < t ^ n := pow_pos ht n
  rw [← mul_le_mul_iff_right₀ ht_pow_pos]
  have hrhs_simp : t ^ n * ((n.factorial : ℝ) * (t ^ n)⁻¹ *
      ∏ p ∈ Q, ∑ r ∈ R, (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r)) =
      (n.factorial : ℝ) * ∏ p ∈ Q, ∑ r ∈ R,
        (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r) := by
    field_simp
  rw [hrhs_simp, Finset.mul_sum]
  have hlhs_simp : ∑ f ∈ Diag, t ^ n * ((2 : ℝ) ^ n / (∏ i : Fin n, (f i : ℝ))) =
      ∑ f ∈ Diag, (2 * t) ^ n / (∏ i : Fin n, (f i : ℝ)) := by
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [mul_pow]
    ring
  rw [hlhs_simp]
  have hprod_expand : ∏ p ∈ Q, ∑ r ∈ R, (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r) =
      ∑ g ∈ Fintype.piFinset (fun _ : Q => R),
        ∏ p : Q, (2 * t) ^ (g p) / (((g p).factorial : ℝ) * ((p : ℕ) : ℝ) ^ (g p)) := by
    calc ∏ p ∈ Q, ∑ r ∈ R, (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r)
        = ∏ p : Q, ∑ r : R, (2 * t) ^ (r : ℕ) /
            (((r : ℕ).factorial : ℝ) * ((p : ℕ) : ℝ) ^ (r : ℕ)) := by
          rw [← Finset.prod_coe_sort Q]
          refine Finset.prod_congr rfl (fun p _ => ?_)
          exact (Finset.sum_coe_sort R _).symm
      _ = ∑ g : Q → R, ∏ p : Q,
            (2 * t) ^ (g p : ℕ) / ((((g p : ℕ)).factorial : ℝ) * ((p : ℕ) : ℝ) ^ (g p : ℕ)) :=
          Fintype.prod_sum _
      _ = ∑ g ∈ Fintype.piFinset (fun _ : Q => R),
            ∏ p : Q, (2 * t) ^ (g p) / (((g p).factorial : ℝ) * ((p : ℕ) : ℝ) ^ (g p)) := by
          refine Finset.sum_bij (fun (g : Q → R) _ => fun p : Q => (g p : ℕ)) ?_ ?_ ?_ ?_
          · intro g _
            rw [Fintype.mem_piFinset]
            exact fun p => (g p).2
          · intro g₁ _ g₂ _ h
            funext p
            exact Subtype.ext (congrFun h p)
          · intro g hg
            rw [Fintype.mem_piFinset] at hg
            exact ⟨fun p => ⟨g p, hg p⟩, Finset.mem_univ _, rfl⟩
          · intro g _
            rfl
  set G_all := Fintype.piFinset (fun _ : Q => R)
  set G_sum := G_all.filter (fun g => ∑ p : Q, g p = n)
  let multMap : (Fin n → ℕ) → (Q → ℕ) :=
    fun f p => (Finset.univ.filter (fun i : Fin n => f i = p.1)).card
  have hmaps : ∀ f ∈ Diag, multMap f ∈ G_sum := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨hfpi, hfdiag⟩ := hf
    rw [Fintype.mem_piFinset] at hfpi
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun p => ?_, ?_⟩
    · simp only [R, Finset.mem_insert, Finset.mem_Icc]
      by_cases h0 : (Finset.univ.filter (fun i : Fin n => f i = p.1)).card = 0
      · left; exact h0
      · right
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have hfi : f i = p.1 := (Finset.mem_filter.mp hi).2
        refine ⟨?_, ?_⟩
        · simpa [hfi] using hfdiag i
        · calc (Finset.univ.filter (fun j : Fin n => f j = p.1)).card
              ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
            _ = n := by simp
    · calc ∑ p : Q, (Finset.univ.filter (fun i : Fin n => f i = p.1)).card
          = ∑ p ∈ Q, (Finset.univ.filter (fun i : Fin n => f i = p)).card :=
            Finset.sum_coe_sort Q (fun p => (Finset.univ.filter (fun i : Fin n => f i = p)).card)
        _ = (Finset.univ : Finset (Fin n)).card :=
            (Finset.card_eq_sum_card_fiberwise (fun i _ => hfpi i)).symm
        _ = n := by simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ g ∈ G_sum,
      ∑ f ∈ Diag.filter (fun f => multMap f = g), (2 * t) ^ n / (∏ i : Fin n, (f i : ℝ)) =
      (n.factorial : ℝ) *
        ∏ p : Q, (2 * t) ^ (g p) / (((g p).factorial : ℝ) * ((p : ℕ) : ℝ) ^ (g p)) := by
    intro g hg
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hg
    obtain ⟨hgR, hgsum⟩ := hg
    have hconst : ∀ f ∈ Diag.filter (fun f => multMap f = g),
        (2 * t) ^ n / (∏ i : Fin n, (f i : ℝ)) =
        ∏ p : Q, (2 * t) ^ (g p) / ((p : ℕ) : ℝ) ^ (g p) := by
      intro f hf
      rw [Finset.mem_filter] at hf
      obtain ⟨hfDiag, hfg⟩ := hf
      have hfpi : ∀ i : Fin n, f i ∈ Q := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hfDiag).1
      have hprod_f : ∏ i : Fin n, (f i : ℝ) = ∏ p : Q, ((p : ℕ) : ℝ) ^ (g p) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Q) (fun i _ => hfpi i)]
        rw [← Finset.prod_coe_sort Q]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        have hpeq : ∏ i ∈ Finset.univ.filter (fun i : Fin n => f i = p.1), (f i : ℝ) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin n => f i = p.1), ((p : ℕ) : ℝ) :=
          Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
        rw [hpeq, Finset.prod_const]
        congr 1
        exact congrFun hfg p
      rw [hprod_f, ← hgsum, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    let g_ext : ℕ → ℕ := fun p => if hp : p ∈ Q then g ⟨p, hp⟩ else 0
    have hset_eq : Diag.filter (fun f => multMap f = g) =
        (Fintype.piFinset (fun _ : Fin n => Q)).filter
          (fun f => ∀ p ∈ Q, (Finset.univ.filter (fun i : Fin n => f i = p)).card = g_ext p) := by
      ext f
      simp only [Diag, Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨hfpi, _⟩, hfg⟩
        refine ⟨hfpi, fun p hp => ?_⟩
        simp only [g_ext, hp, ↓reduceDIte]
        exact congrFun hfg ⟨p, hp⟩
      · rintro ⟨hfpi, hfmult⟩
        refine ⟨⟨hfpi, fun i => ?_⟩, ?_⟩
        · have hfi : f i ∈ Q := hfpi i
          have hmem := hfmult (f i) hfi
          simp only [g_ext, hfi, ↓reduceDIte] at hmem
          have hpos : 0 < (Finset.univ.filter (fun j : Fin n => f j = f i)).card :=
            Finset.card_pos.mpr ⟨i, by simp⟩
          have hgmem := hgR ⟨f i, hfi⟩
          simp only [R, Finset.mem_insert, Finset.mem_Icc] at hgmem
          omega
        · funext p
          have hmem := hfmult p.1 p.2
          simp only [g_ext, p.2, ↓reduceDIte] at hmem
          exact hmem
    have hsum_ext : ∑ p ∈ Q, g_ext p = Fintype.card (Fin n) := by
      rw [Fintype.card_fin, ← hgsum, ← Finset.sum_coe_sort Q]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp [g_ext, p.2]
    have hcard_id := card_fun_with_mult Q (Fin n) g_ext hsum_ext
    rw [Fintype.card_fin, ← hset_eq] at hcard_id
    have hprod_fact : ∏ p ∈ Q, (g_ext p).factorial = ∏ p : Q, (g p).factorial := by
      rw [← Finset.prod_coe_sort Q]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      simp [g_ext, p.2]
    rw [hprod_fact] at hcard_id
    have hcard_real : ((Diag.filter (fun f => multMap f = g)).card : ℝ) *
        (∏ p : Q, ((g p).factorial : ℝ)) = (n.factorial : ℝ) := by
      have := congrArg (fun m : ℕ => (m : ℝ)) hcard_id
      push_cast at this
      exact this
    have hfact_ne : (∏ p : Q, ((g p).factorial : ℝ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p _
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcard_div : ((Diag.filter (fun f => multMap f = g)).card : ℝ) =
        (n.factorial : ℝ) / (∏ p : Q, ((g p).factorial : ℝ)) :=
      eq_div_of_mul_eq hfact_ne hcard_real
    rw [hcard_div]
    have hdiv_prod : (∏ p : Q, (2 * t) ^ (g p) / (((g p).factorial : ℝ) * ((p : ℕ) : ℝ) ^ (g p))) =
        (∏ p : Q, (2 * t) ^ (g p) / ((p : ℕ) : ℝ) ^ (g p)) / (∏ p : Q, ((g p).factorial : ℝ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      ring
    rw [hdiv_prod]
    ring
  rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum]
  rw [hprod_expand]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
  intro g _ _
  refine Finset.prod_nonneg (fun p _ => ?_)
  have hp : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr (hQ p.1 p.2)
  positivity

private lemma prod_trunc_le_prod_exp
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p) (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 0 < t) :
    ∏ p ∈ Q, (1 + ∑ r ∈ Finset.Icc 2 (2 * k),
      (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r)) ≤
      ∏ p ∈ Q, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ)) := by
  have hA_nn : ∀ p ∈ Q, (0 : ℝ) ≤ 1 + ∑ r ∈ Finset.Icc 2 (2 * k),
      (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hQ p hp)
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 2 (2 * k),
        (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r) :=
      Finset.sum_nonneg (fun r _ => by positivity)
    linarith
  have hkey : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ g p) → ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f g _ _
      exact le_of_eq (by rw [Finset.prod_empty, Finset.prod_empty])
    | @insert a s ha ih =>
      intro f g hf hg
      rw [Finset.prod_insert ha]
      rw [Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : f a ≤ g a := hg a (Finset.mem_insert_self a s)
      have hgs : 0 ≤ ∏ p ∈ s, g p :=
        Finset.prod_nonneg (fun p hp => le_trans (hf p (Finset.mem_insert_of_mem hp)) (hg p (Finset.mem_insert_of_mem hp)))
      have ihs : ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p :=
        ih f g (fun p hp => hf p (Finset.mem_insert_of_mem hp)) (fun p hp => hg p (Finset.mem_insert_of_mem hp))
      calc f a * (∏ p ∈ s, f p) ≤ f a * (∏ p ∈ s, g p) := mul_le_mul_of_nonneg_left ihs hfa
        _ = (∏ p ∈ s, g p) * f a := mul_comm _ _
        _ ≤ (∏ p ∈ s, g p) * g a := mul_le_mul_of_nonneg_left hga hgs
        _ = g a * (∏ p ∈ s, g p) := mul_comm _ _
  have hfac : ∀ p ∈ Q,
      (1 + ∑ r ∈ Finset.Icc 2 (2 * k),
        (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r)) ≤
      Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hQ p hp)
    set u : ℝ := 2 * t / (p : ℝ)
    have hu : 0 ≤ u := by positivity
    have hrange : Finset.range (2 * k + 1) = insert 0 (insert 1 (Finset.Icc 2 (2 * k))) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hsum_eq : ∑ r ∈ Finset.range (2 * k + 1), u ^ r / (r.factorial : ℝ) =
        1 + u + ∑ r ∈ Finset.Icc 2 (2 * k),
          (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r) := by
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hterm : ∑ r ∈ Finset.Icc 2 (2 * k), u ^ r / (r.factorial : ℝ) =
          ∑ r ∈ Finset.Icc 2 (2 * k),
            (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp only [u, div_pow]
        ring
      rw [hterm]
      simp
      ring
    have hexp := Real.sum_le_exp_of_nonneg hu (2 * k + 1)
    linarith
  exact hkey Q
    (fun p => 1 + ∑ r ∈ Finset.Icc 2 (2 * k),
      (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r))
    (fun p => Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ)) hA_nn hfac

private lemma ordConnected_finset_eq_Icc (S : Finset ℤ) (hS : S.Nonempty)
    (hconn : Set.OrdConnected (S : Set ℤ)) :
    S = Finset.Icc (S.min' hS) (S.max' hS) := by
  ext m
  simp only [Finset.mem_Icc]
  constructor
  · intro hm
    exact ⟨Finset.min'_le S m hm, Finset.le_max' S m hm⟩
  · rintro ⟨h1, h2⟩
    exact hconn.out (Finset.min'_mem S hS) (Finset.max'_mem S hS) ⟨h1, h2⟩

private lemma prod_primes_dvd_of_dvd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {n : ℕ}
    (hdvd : ∀ p ∈ P, p ∣ n) : (∏ p ∈ P, p) ∣ n := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hP p (Finset.mem_insert_self p s)
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right (fun q hq =>
        (Nat.coprime_primes hp_prime (hP q (Finset.mem_insert_of_mem hq))).mpr
          (fun h => hp (h ▸ hq)))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
      (ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

private lemma prod_not_dvd_eq_powerset_sum (P₁ : Finset ℕ) (hP₁ : ∀ p ∈ P₁, p.Prime) (m : ℤ) :
    (∏ p ∈ P₁, (if (p : ℤ) ∣ m then (0 : ℂ) else 1)) =
      ∑ D ∈ P₁.powerset, (-1 : ℂ) ^ D.card * (if ((∏ p ∈ D, p : ℕ) : ℤ) ∣ m then 1 else 0) := by
  have h1 : (∏ p ∈ P₁, (if (p : ℤ) ∣ m then (0 : ℂ) else 1)) =
      ∏ p ∈ P₁, (1 + if (p : ℤ) ∣ m then (-1 : ℂ) else 0) := by
    refine Finset.prod_congr rfl (fun p _ => ?_)
    split_ifs <;> ring
  rw [h1, Finset.prod_one_add]
  refine Finset.sum_congr rfl (fun D hD => ?_)
  have hD_prime : ∀ p ∈ D, p.Prime := fun p hp => hP₁ p (Finset.mem_powerset.mp hD hp)
  have hdvd_iff : (∀ p ∈ D, (p : ℤ) ∣ m) ↔ ((∏ p ∈ D, p : ℕ) : ℤ) ∣ m := by
    have hnat : (∀ p ∈ D, p ∣ m.natAbs) ↔ (∏ p ∈ D, p) ∣ m.natAbs := by
      constructor
      · intro h
        exact prod_primes_dvd_of_dvd hD_prime h
      · intro h p hp
        exact dvd_trans (Finset.dvd_prod_of_mem _ hp) h
    simp only [Int.natCast_dvd]
    exact hnat
  by_cases h : ∀ p ∈ D, (p : ℤ) ∣ m
  · rw [if_pos (hdvd_iff.mp h), mul_one]
    calc ∏ p ∈ D, (if (p : ℤ) ∣ m then (-1 : ℂ) else 0)
        = ∏ _p ∈ D, (-1 : ℂ) := Finset.prod_congr rfl (fun p hp => if_pos (h p hp))
      _ = (-1 : ℂ) ^ D.card := Finset.prod_const _
  · rw [if_neg (mt hdvd_iff.mpr h), mul_zero]
    push Not at h
    obtain ⟨p, hpD, hndvd⟩ := h
    exact Finset.prod_eq_zero hpD (if_neg hndvd)

private lemma dirichletChar_norm_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ZMod q) : ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow]
      have hu : (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
        rw [← Units.val_pow_eq_pow_val, pow_card_eq_one (x := u), Units.val_one]
      rw [hu, map_one]
    have hnorm : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    have h1 : ‖χ (u : ZMod q)‖ = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ < 1 ^ Fintype.card (ZMod q)ˣ :=
          pow_lt_pow_left₀ hlt (norm_nonneg _) hpos.ne'
        rw [one_pow] at this; linarith
      · have : 1 ^ Fintype.card (ZMod q)ˣ < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ :=
          pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
        rw [one_pow] at this; linarith
    exact h1.le
  · rw [MulChar.map_nonunit χ hx, norm_zero]
    exact zero_le_one

private lemma zmod_ringHom_apply_eq {n : ℕ} {R : Type*} [CommRing R]
    (f g : ZMod n →+* R) (x : ZMod n) : f x = g x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  simp

private lemma exists_unit_crt {q₀ p q' : ℕ} (hq₀ : q₀ = p * q') (hcop : p.Coprime q')
    (u_p : (ZMod p)ˣ) :
    ∃ u : (ZMod q₀)ˣ,
      ZMod.castHom (hq₀ ▸ dvd_mul_right p q') (ZMod p) (u : ZMod q₀) = (u_p : ZMod p) ∧
      ZMod.castHom (hq₀ ▸ dvd_mul_left q' p) (ZMod q') (u : ZMod q₀) = 1 := by
  subst hq₀
  let e : ZMod (p * q') ≃+* ZMod p × ZMod q' := ZMod.chineseRemainder hcop
  let y : ZMod (p * q') := e.symm ((u_p : ZMod p), (1 : ZMod q'))
  have hy_unit : IsUnit y := by
    have hprod : IsUnit ((u_p : ZMod p), (1 : ZMod q')) :=
      Prod.isUnit_iff.mpr ⟨u_p.isUnit, isUnit_one⟩
    exact hprod.map e.symm.toRingHom.toMonoidHom
  obtain ⟨u, hu⟩ := hy_unit
  refine ⟨u, ?_, ?_⟩
  · rw [hu]
    rw [zmod_ringHom_apply_eq (ZMod.castHom (dvd_mul_right p q') (ZMod p))
      ((RingHom.fst (ZMod p) (ZMod q')).comp e.toRingHom)]
    simp [y, e]
  · rw [hu]
    rw [zmod_ringHom_apply_eq (ZMod.castHom (dvd_mul_left q' p) (ZMod q'))
      ((RingHom.snd (ZMod p) (ZMod q')).comp e.toRingHom)]
    simp [y, e]

private lemma mulChar_pow_apply_of_pos {R M : Type*} [CommMonoid R] [CommMonoidWithZero M]
    (χ : MulChar R M) (x : R) : ∀ {a : ℕ}, 1 ≤ a → (χ ^ a) x = (χ x) ^ a
  | 0, ha => by omega
  | 1, _ => by simp
  | a + 2, _ => by
    rw [pow_succ, MulChar.mul_apply, mulChar_pow_apply_of_pos χ x (by omega), ← pow_succ]

private lemma mulChar_finset_prod_apply_of_isUnit {α R M : Type*} [DecidableEq α]
    [CommMonoid R] [CommMonoidWithZero M] (s : Finset α) (χ : α → MulChar R M)
    {x : R} (hx : IsUnit x) :
    (∏ a ∈ s, χ a) x = ∏ a ∈ s, χ a x := by
  induction s using Finset.induction_on with
  | empty =>
    simp [MulChar.one_apply hx]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MulChar.mul_apply, ih, Finset.prod_insert ha]

private lemma isUnit_intCast_zmod_iff_coprime {n : ℕ} (hn : n ≠ 0) (m : ℤ) :
    IsUnit (m : ZMod n) ↔ m.natAbs.Coprime n := by
  have : NeZero n := ⟨hn⟩
  have hneg : ∀ x : ZMod n, IsUnit (-x) ↔ IsUnit x := by
    intro x
    simp only [isUnit_iff_exists_inv]
    exact ⟨fun ⟨y, hy⟩ => ⟨-y, by linear_combination hy⟩,
      fun ⟨y, hy⟩ => ⟨-y, by linear_combination hy⟩⟩
  rcases Int.natAbs_eq m with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, hneg, ZMod.isUnit_iff_coprime]

private lemma prod_primes_arith {P : Finset ℕ} (hP_ne : P.Nonempty)
    (hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p) :
    7 ≤ ∏ p ∈ P, p ∧ Odd (∏ p ∈ P, p) ∧ Squarefree (∏ p ∈ P, p) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p₀, hp₀⟩ := hP_ne
    calc 7 ≤ p₀ := (hP p₀ hp₀).2
      _ ≤ ∏ p ∈ P, p :=
          Finset.single_le_prod' (f := fun p => p)
            (fun p hp => le_trans (by norm_num) (hP p hp).2) hp₀
  · induction P using Finset.induction_on with
    | empty => exact odd_one
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have hp_odd : Odd p := (hP p (Finset.mem_insert_self p s)).1.odd_of_ne_two
        (by have := (hP p (Finset.mem_insert_self p s)).2; omega)
      by_cases hs : s.Nonempty
      · exact hp_odd.mul (ih hs (fun q hq => hP q (Finset.mem_insert_of_mem hq)))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.prod_empty, mul_one]
        exact hp_odd
  · clear hP_ne
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have hp_prime : p.Prime := (hP p (Finset.mem_insert_self p s)).1
      have hs_sq : Squarefree (∏ q ∈ s, q) :=
        ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right (fun q hq => ?_)
        have hq_prime : q.Prime := (hP q (Finset.mem_insert_of_mem hq)).1
        have hpq : p ≠ q := fun h => hp (h ▸ hq)
        exact (Nat.coprime_primes hp_prime hq_prime).mpr hpq
      exact Nat.squarefree_mul_iff.mpr ⟨hcop, hp_prime.squarefree, hs_sq⟩

private lemma prod_cubicChar_props {P₀ : Finset ℕ} (hP₀_ne : P₀.Nonempty)
    (hP₀ : ∀ p ∈ P₀, p.Prime ∧ p % 3 = 1 ∧ 7 ≤ p)
    (e : ℕ → ℕ) (he : ∀ p ∈ P₀, e p % 3 ≠ 0) :
    ∃ ψ₀ : DirichletCharacter ℂ (∏ p ∈ P₀, p),
      ψ₀.IsPrimitive ∧ ψ₀ ≠ 1 ∧
      ∀ m : ℤ, ψ₀ (m : ZMod (∏ p ∈ P₀, p)) = ∏ p ∈ P₀, (cubicChar p ^ (e p)) (m : ZMod p) := by
  set q₀ := ∏ p ∈ P₀, p
  have hq₀_arith := prod_primes_arith hP₀_ne (fun p hp => ⟨(hP₀ p hp).1, (hP₀ p hp).2.2⟩)
  have hq₀_ne : q₀ ≠ 0 := by omega
  have : NeZero q₀ := ⟨hq₀_ne⟩
  have hmem_dvd : ∀ r ∈ P₀, r ∣ q₀ := fun r hr => Finset.dvd_prod_of_mem (fun x => x) hr
  let ψ₀ : DirichletCharacter ℂ q₀ :=
    ∏ p ∈ P₀.attach, DirichletCharacter.changeLevel (hmem_dvd p.1 p.2)
      (cubicChar p.1 ^ (e p.1))
  have hψ₀_unit : ∀ u : (ZMod q₀)ˣ,
      ψ₀ (u : ZMod q₀) =
        ∏ p ∈ P₀.attach,
          (cubicChar p.1 ^ (e p.1))
            (ZMod.castHom (hmem_dvd p.1 p.2) (ZMod p.1) (u : ZMod q₀)) := by
    intro u
    rw [mulChar_finset_prod_apply_of_isUnit P₀.attach _ u.isUnit]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    exact DirichletCharacter.changeLevel_eq_cast_of_dvd _ (hmem_dvd p.1 p.2) u
  have hψ₀_eval : ∀ m : ℤ, ψ₀ (m : ZMod q₀) = ∏ p ∈ P₀, (cubicChar p ^ (e p)) (m : ZMod p) := by
    intro m
    by_cases hm : IsUnit (m : ZMod q₀)
    · obtain ⟨u, hu⟩ := hm
      have hrhs : ∏ p ∈ P₀, (cubicChar p ^ (e p)) (m : ZMod p) =
          ∏ p ∈ P₀.attach, (cubicChar p.1 ^ (e p.1)) (m : ZMod p.1) :=
        (Finset.prod_attach P₀ (fun p => (cubicChar p ^ (e p)) (m : ZMod p))).symm
      rw [← hu, hψ₀_unit u, hrhs]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      rw [hu, map_intCast]
    · rw [MulChar.map_nonunit ψ₀ hm]
      rw [isUnit_intCast_zmod_iff_coprime hq₀_ne] at hm
      have hex : ∃ p ∈ P₀, (p : ℤ) ∣ m := by
        by_contra hall
        push Not at hall
        apply hm
        refine Nat.Coprime.prod_right (fun p hp => ?_)
        have hndvd : ¬ p ∣ m.natAbs := by
          intro hd
          exact hall p hp (Int.natCast_dvd.mpr hd)
        exact ((hP₀ p hp).1.coprime_iff_not_dvd.mpr hndvd).symm
      obtain ⟨p, hp, hdvd⟩ := hex
      symm
      refine Finset.prod_eq_zero hp ?_
      have hm0 : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hdvd
      rw [hm0]
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by have := (hP₀ p hp).2.2; omega)
      exact MulChar.map_nonunit _ not_isUnit_zero
  have hψ₀_prim : ψ₀.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    set d := ψ₀.conductor
    have hd_dvd : d ∣ q₀ := DirichletCharacter.conductor_dvd_level ψ₀
    have hd_fac : ψ₀.FactorsThrough d := DirichletCharacter.factorsThrough_conductor ψ₀
    have hq₀_dvd : q₀ ∣ d := by
      refine prod_primes_dvd_of_dvd (fun p hp => (hP₀ p hp).1) ?_
      intro p hp
      by_contra hndvd
      set q' := ∏ r ∈ P₀.erase p, r
      have hq₀_eq : q₀ = p * q' := (Finset.mul_prod_erase P₀ (fun x => x) hp).symm
      have hp_prime : p.Prime := (hP₀ p hp).1
      have hcop_pq' : p.Coprime q' := by
        refine Nat.Coprime.prod_right (fun r hr => ?_)
        have hr_mem : r ∈ P₀ := Finset.mem_of_mem_erase hr
        have hpr : p ≠ r := (Finset.ne_of_mem_erase hr).symm
        exact (Nat.coprime_primes hp_prime (hP₀ r hr_mem).1).mpr hpr
      have hd_dvd_q' : d ∣ q' := by
        have hcop_pd : p.Coprime d := hp_prime.coprime_iff_not_dvd.mpr hndvd
        rw [hq₀_eq] at hd_dvd
        exact hcop_pd.symm.dvd_of_dvd_mul_left hd_dvd
      have hχp_ne : cubicChar p ^ (e p) ≠ 1 := by
        intro h1
        have hord := (cubic_trace_props hp_prime (hP₀ p hp).2.1).1.2.2.1
        have hd3 : 3 ∣ e p := by
          rw [← hord]
          exact orderOf_dvd_of_pow_eq_one h1
        exact he p hp (Nat.mod_eq_zero_of_dvd hd3)
      have hex_up : ∃ u_p : (ZMod p)ˣ, (cubicChar p ^ (e p)) (u_p : ZMod p) ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hχp_ne
        ext u
        rw [hall u, MulChar.one_apply u.isUnit]
      obtain ⟨u_p, hu_p⟩ := hex_up
      obtain ⟨u, hu_p_eq, hu_q'_eq⟩ := exists_unit_crt hq₀_eq hcop_pq' u_p
      have hpdvd : p ∣ q₀ := hq₀_eq ▸ dvd_mul_right p q'
      have hq'dvd : q' ∣ q₀ := hq₀_eq ▸ dvd_mul_left q' p
      have hψ₀_u_eq : ψ₀ (u : ZMod q₀) = (cubicChar p ^ (e p)) (u_p : ZMod p) := by
        rw [hψ₀_unit u]
        have hp_att : (⟨p, hp⟩ : P₀) ∈ P₀.attach := Finset.mem_attach P₀ ⟨p, hp⟩
        rw [← Finset.mul_prod_erase P₀.attach _ hp_att]
        have hfirst : (cubicChar p ^ (e p))
            (ZMod.castHom (hmem_dvd p hp) (ZMod p) (u : ZMod q₀)) =
            (cubicChar p ^ (e p)) (u_p : ZMod p) := by
          rw [zmod_ringHom_apply_eq (ZMod.castHom (hmem_dvd p hp) (ZMod p))
            (ZMod.castHom hpdvd (ZMod p)), hu_p_eq]
        have hrest : ∏ r ∈ P₀.attach.erase ⟨p, hp⟩,
            (cubicChar r.1 ^ (e r.1))
              (ZMod.castHom (hmem_dvd r.1 r.2) (ZMod r.1) (u : ZMod q₀)) = 1 := by
          refine Finset.prod_eq_one (fun r hr => ?_)
          have hr_erase : r.1 ∈ P₀.erase p := by
            rw [Finset.mem_erase]
            refine ⟨?_, r.2⟩
            intro hreq
            exact (Finset.ne_of_mem_erase hr) (Subtype.ext hreq)
          have hr_dvd_q' : r.1 ∣ q' := Finset.dvd_prod_of_mem (fun x => x) hr_erase
          have hcast1 : ZMod.castHom (hmem_dvd r.1 r.2) (ZMod r.1) (u : ZMod q₀) = 1 := by
            rw [zmod_ringHom_apply_eq (ZMod.castHom (hmem_dvd r.1 r.2) (ZMod r.1))
              ((ZMod.castHom hr_dvd_q' (ZMod r.1)).comp
                (ZMod.castHom hq'dvd (ZMod q')))]
            rw [RingHom.comp_apply, hu_q'_eq, map_one]
          rw [hcast1, map_one]
        rw [hfirst, hrest, mul_one]
      have hψ₀_u_one : ψ₀ (u : ZMod q₀) = 1 := by
        obtain ⟨hd', χ', hχ'⟩ := hd_fac
        rw [hχ', DirichletCharacter.changeLevel_eq_cast_of_dvd χ' hd' u]
        have hcastd : ZMod.castHom hd' (ZMod d) (u : ZMod q₀) = 1 := by
          rw [zmod_ringHom_apply_eq (ZMod.castHom hd' (ZMod d))
            ((ZMod.castHom hd_dvd_q' (ZMod d)).comp
              (ZMod.castHom hq'dvd (ZMod q')))]
          rw [RingHom.comp_apply, hu_q'_eq, map_one]
        change χ' (ZMod.castHom hd' (ZMod d) (u : ZMod q₀)) = 1
        rw [hcastd, map_one]
      exact hu_p (hψ₀_u_eq.symm.trans hψ₀_u_one)
    exact Nat.dvd_antisymm hd_dvd hq₀_dvd
  have hψ₀_ne : ψ₀ ≠ 1 := by
    intro h1
    have hcond : ψ₀.conductor = q₀ := by
      rwa [DirichletCharacter.isPrimitive_def] at hψ₀_prim
    rw [h1, DirichletCharacter.conductor_one] at hcond
    omega
  exact ⟨ψ₀, hψ₀_prim, hψ₀_ne, hψ₀_eval⟩

private lemma offdiag_char_sum_bound
    (B Pmax : ℝ) (hB : 2 ≤ B)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ p % 3 = 1 ∧ 7 ≤ p ∧ (p : ℝ) ≤ Pmax)
    (k : ℕ) (hPmax_pow : Pmax ^ (2 * k) ≤ B ^ (1 / 2 : ℝ))
    (S : Finset ℤ) (hS_conn : Set.OrdConnected (S : Set ℤ))
    (f : Fin (2 * k) → ℕ) (hf : ∀ i : Fin (2 * k), f i ∈ Q)
    (ε : Fin (2 * k) → Fin 2)
    (hP₀_ne : ((Finset.univ.image f).filter
      (fun p => (∑ i ∈ Finset.univ.filter (fun j : Fin (2 * k) => f j = p),
        ((ε i).val + 1)) % 3 ≠ 0)).Nonempty) :
    ‖∑ m ∈ S, ∏ i : Fin (2 * k),
      (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖ ≤
      (2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B := by
  set Pf := Finset.univ.image f
  let E : ℕ → ℕ :=
    fun p => ∑ i ∈ Finset.univ.filter (fun j : Fin (2 * k) => f j = p), ((ε i).val + 1)
  set P₀ := Pf.filter (fun p => E p % 3 ≠ 0)
  set P₁ := Pf.filter (fun p => E p % 3 = 0)
  have hPf_sub : Pf ⊆ Q := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hf i
  have hP₀_sub : P₀ ⊆ Q := Finset.Subset.trans (Finset.filter_subset _ _) hPf_sub
  have hP₁_sub : P₁ ⊆ Q := Finset.Subset.trans (Finset.filter_subset _ _) hPf_sub
  have hkey : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ g p) → ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f g _ _
      exact le_of_eq (by rw [Finset.prod_empty, Finset.prod_empty])
    | @insert a s ha ih =>
      intro f g hf hg
      rw [Finset.prod_insert ha]
      rw [Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : f a ≤ g a := hg a (Finset.mem_insert_self a s)
      have hgs : 0 ≤ ∏ p ∈ s, g p :=
        Finset.prod_nonneg (fun p hp => le_trans (hf p (Finset.mem_insert_of_mem hp)) (hg p (Finset.mem_insert_of_mem hp)))
      have ihs : ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p :=
        ih f g (fun p hp => hf p (Finset.mem_insert_of_mem hp)) (fun p hp => hg p (Finset.mem_insert_of_mem hp))
      calc f a * (∏ p ∈ s, f p) ≤ f a * (∏ p ∈ s, g p) := mul_le_mul_of_nonneg_left ihs hfa
        _ = (∏ p ∈ s, g p) * f a := mul_comm _ _
        _ ≤ (∏ p ∈ s, g p) * g a := mul_le_mul_of_nonneg_left hga hgs
        _ = g a * (∏ p ∈ s, g p) := mul_comm _ _
  set q₀ := ∏ p ∈ P₀, p
  have hq₀_arith := prod_primes_arith hP₀_ne
    (fun p hp => ⟨(hQ p (hP₀_sub hp)).1, (hQ p (hP₀_sub hp)).2.2.1⟩)
  obtain ⟨hq₀_ge, hq₀_odd, hq₀_sq⟩ := hq₀_arith
  have : NeZero q₀ := ⟨by omega⟩
  obtain ⟨ψ₀, hψ₀_prim, hψ₀_ne, hψ₀_eval⟩ := prod_cubicChar_props hP₀_ne
    (fun p hp => ⟨(hQ p (hP₀_sub hp)).1, (hQ p (hP₀_sub hp)).2.1, (hQ p (hP₀_sub hp)).2.2.1⟩)
    E (fun p hp => (Finset.mem_filter.mp hp).2)
  have hterm_eq : ∀ m : ℤ,
      ∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i)) =
        ψ₀ (m : ZMod q₀) *
          ∑ D ∈ P₁.powerset, (-1 : ℂ) ^ D.card * (if ((∏ p ∈ D, p : ℕ) : ℤ) ∣ m then 1 else 0) := by
    intro m
    have h1 : ∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i)) =
        ∏ p ∈ Pf, (cubicChar p ^ (E p)) (m : ZMod p) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Pf)
        (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i))]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hfilt_ne : (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).Nonempty := by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨i, by simp⟩
      have hE_pos : 1 ≤ E p := by
        obtain ⟨i, hi⟩ := hfilt_ne
        calc 1 ≤ (ε i).val + 1 := by omega
          _ ≤ E p := Finset.single_le_sum (f := fun j => (ε j).val + 1) (fun _ _ => by omega) hi
      calc ∏ i ∈ Finset.univ.filter (fun j : Fin (2 * k) => f j = p),
              (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))
          = ∏ i ∈ Finset.univ.filter (fun j : Fin (2 * k) => f j = p),
              (cubicChar p (m : ZMod p)) ^ ((ε i).val + 1) := by
            refine Finset.prod_congr rfl (fun i hi => ?_)
            have hfi : f i = p := (Finset.mem_filter.mp hi).2
            rw [hfi, mulChar_pow_apply_of_pos _ _ (by omega)]
        _ = (cubicChar p (m : ZMod p)) ^ (E p) := Finset.prod_pow_eq_pow_sum _ _ _
        _ = (cubicChar p ^ (E p)) (m : ZMod p) := (mulChar_pow_apply_of_pos _ _ hE_pos).symm
    rw [h1]
    have hdisj : Disjoint P₀ P₁ := by
      rw [Finset.disjoint_filter]
      intro p _ hne heq
      exact hne heq
    have hunion : P₀ ∪ P₁ = Pf := by
      ext p
      simp only [P₀, P₁, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.prod_union hdisj, ← hψ₀_eval m]
    congr 1
    rw [← prod_not_dvd_eq_powerset_sum P₁ (fun p hp => (hQ p (hP₁_sub hp)).1) m]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpQ := hQ p (hP₁_sub hp)
    have hmod0 : E p % 3 = 0 := (Finset.mem_filter.mp hp).2
    have hpow1 : cubicChar p ^ (E p) = 1 := by
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hmod0
      rw [hc, pow_mul, (cubic_trace_props hpQ.1 hpQ.2.1).1.2.2.2.1, one_pow]
    rw [hpow1]
    by_cases hdvd : (p : ℤ) ∣ m
    · rw [if_pos hdvd]
      have hm0 : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hdvd
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hpQ.1.ne_one
      rw [hm0, MulChar.map_nonunit _ not_isUnit_zero]
    · rw [if_neg hdvd]
      have : Fact p.Prime := ⟨hpQ.1⟩
      have hmne : (m : ZMod p) ≠ 0 := by
        intro h0
        exact hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0)
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hmne)
  have hsum_rewrite :
      ∑ m ∈ S, ∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i)) =
        ∑ D ∈ P₁.powerset, (-1 : ℂ) ^ D.card *
          ∑ m ∈ S.filter (fun m : ℤ => ((∏ p ∈ D, p : ℕ) : ℤ) ∣ m), ψ₀ (m : ZMod q₀) := by
    calc ∑ m ∈ S, ∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))
        = ∑ m ∈ S, ∑ D ∈ P₁.powerset,
            ψ₀ (m : ZMod q₀) * ((-1 : ℂ) ^ D.card *
              (if ((∏ p ∈ D, p : ℕ) : ℤ) ∣ m then 1 else 0)) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [hterm_eq m, Finset.mul_sum]
      _ = ∑ D ∈ P₁.powerset, ∑ m ∈ S,
            ψ₀ (m : ZMod q₀) * ((-1 : ℂ) ^ D.card *
              (if ((∏ p ∈ D, p : ℕ) : ℤ) ∣ m then 1 else 0)) := Finset.sum_comm
      _ = ∑ D ∈ P₁.powerset, (-1 : ℂ) ^ D.card *
            ∑ m ∈ S.filter (fun m : ℤ => ((∏ p ∈ D, p : ℕ) : ℤ) ∣ m), ψ₀ (m : ZMod q₀) := by
          refine Finset.sum_congr rfl (fun D _ => ?_)
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          split_ifs <;> ring
  have hD_bound : ∀ D ∈ P₁.powerset,
      ‖(-1 : ℂ) ^ D.card *
        ∑ m ∈ S.filter (fun m : ℤ => ((∏ p ∈ D, p : ℕ) : ℤ) ∣ m), ψ₀ (m : ZMod q₀)‖ ≤
        2 * Real.sqrt (q₀ : ℝ) * Real.log (q₀ : ℝ) := by
    intro D hD
    set d : ℕ := ∏ p ∈ D, p
    have hd_pos : 0 < d := Finset.prod_pos (fun p hp =>
      (hQ p (hP₁_sub (Finset.mem_powerset.mp hD hp))).1.pos)
    have hd_int_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd_pos
    set Sd : Finset ℤ := (S.filter (fun m : ℤ => (d : ℤ) ∣ m)).image (fun m => m / (d : ℤ))
    have hbij_sum : ∑ m ∈ S.filter (fun m : ℤ => (d : ℤ) ∣ m), ψ₀ (m : ZMod q₀) =
        ψ₀ ((d : ℤ) : ZMod q₀) * ∑ r ∈ Sd, ψ₀ (r : ZMod q₀) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun r _ => (d : ℤ) * r) ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
        rw [Finset.mem_filter] at hm ⊢
        rw [Int.mul_ediv_cancel' hm.2]
        exact hm
      · intro r₁ _ r₂ _ h
        exact mul_left_cancel₀ hd_int_pos.ne' h
      · intro m hm
        have hdvd : (d : ℤ) ∣ m := (Finset.mem_filter.mp hm).2
        refine ⟨m / (d : ℤ), Finset.mem_image_of_mem _ hm, Int.mul_ediv_cancel' hdvd⟩
      · intro r _
        rw [Int.cast_mul, map_mul]
    rw [hbij_sum, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hnorm_d : ‖ψ₀ ((d : ℤ) : ZMod q₀)‖ ≤ 1 := dirichletChar_norm_le_one ψ₀ _
    have hSd_bound : ‖∑ r ∈ Sd, ψ₀ (r : ZMod q₀)‖ ≤
        2 * Real.sqrt (q₀ : ℝ) * Real.log (q₀ : ℝ) := by
      by_cases hSd_ne : Sd.Nonempty
      · have hSd_conn : Set.OrdConnected (Sd : Set ℤ) := by
          rw [Set.ordConnected_iff]
          intro r₁ hr₁ r₂ hr₂ _hr₁₂ r hr
          rw [Finset.mem_coe] at hr₁ hr₂ ⊢
          obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hr₁
          obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hr₂
          rw [Finset.mem_filter] at hm₁ hm₂
          have h1 : m₁ ≤ (d : ℤ) * r := by
            calc m₁ = (d : ℤ) * (m₁ / (d : ℤ)) := (Int.mul_ediv_cancel' hm₁.2).symm
              _ ≤ (d : ℤ) * r := Int.mul_le_mul_of_nonneg_left hr.1 hd_int_pos.le
          have h2 : (d : ℤ) * r ≤ m₂ := by
            calc (d : ℤ) * r ≤ (d : ℤ) * (m₂ / (d : ℤ)) :=
                  Int.mul_le_mul_of_nonneg_left hr.2 hd_int_pos.le
              _ = m₂ := Int.mul_ediv_cancel' hm₂.2
          have hdr_S : (d : ℤ) * r ∈ S :=
            Finset.mem_coe.mp (hS_conn.out (Finset.mem_coe.mpr hm₁.1) (Finset.mem_coe.mpr hm₂.1) ⟨h1, h2⟩)
          have hdr_filt : (d : ℤ) * r ∈ S.filter (fun m : ℤ => (d : ℤ) ∣ m) :=
            Finset.mem_filter.mpr ⟨hdr_S, dvd_mul_right _ _⟩
          have hdiv : ((d : ℤ) * r) / (d : ℤ) = r := Int.mul_ediv_cancel_left r hd_int_pos.ne'
          exact hdiv ▸ Finset.mem_image_of_mem _ hdr_filt
        have hSd_Icc := ordConnected_finset_eq_Icc Sd hSd_ne hSd_conn
        set a := Sd.min' hSd_ne
        set b := Sd.max' hSd_ne
        have hab : a ≤ b := Finset.min'_le Sd b (Finset.max'_mem Sd hSd_ne)
        set M : ℤ := a - 1
        set N : ℕ := (b - a + 1).toNat
        have hIcc_eq : Sd = Finset.Icc (M + 1) (M + (N : ℤ)) := by
          rw [hSd_Icc]
          congr 1
          · omega
          · have hN : (N : ℤ) = b - a + 1 := Int.toNat_of_nonneg (by omega)
            omega
        rw [hIcc_eq]
        exact polya_vinogradov_explicit hq₀_ge hq₀_odd hq₀_sq hψ₀_prim hψ₀_ne M N
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSd_ne, Finset.sum_empty, norm_zero]
        have hq₀_gt1 : (1 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 1 < q₀)
        have hlog_pos : 0 < Real.log (q₀ : ℝ) := Real.log_pos hq₀_gt1
        positivity
    calc ‖ψ₀ ((d : ℤ) : ZMod q₀)‖ * ‖∑ r ∈ Sd, ψ₀ (r : ZMod q₀)‖
        ≤ 1 * (2 * Real.sqrt (q₀ : ℝ) * Real.log (q₀ : ℝ)) := by
          refine mul_le_mul hnorm_d hSd_bound (norm_nonneg _) zero_le_one
      _ = 2 * Real.sqrt (q₀ : ℝ) * Real.log (q₀ : ℝ) := one_mul _
  have hP₁_card : P₁.card ≤ k := by
    have hmult2 : ∀ p ∈ P₁, 2 ≤ (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card := by
      intro p hp
      have hp_Pf : p ∈ Pf := (Finset.mem_filter.mp hp).1
      have hmod0 : E p % 3 = 0 := (Finset.mem_filter.mp hp).2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp_Pf
      set s := Finset.univ.filter (fun j : Fin (2 * k) => f j = f i)
      have hi : i ∈ s := by simp [s]
      have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, hi⟩
      by_contra hlt
      have hcard1 : s.card = 1 := by omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
      have hEp : E (f i) = (ε j).val + 1 := by
        change ∑ l ∈ s, ((ε l).val + 1) = (ε j).val + 1
        rw [hj, Finset.sum_singleton]
      have hlt2 : (ε j).val < 2 := (ε j).isLt
      omega
    have h2card : 2 * P₁.card ≤ 2 * k := by
      calc 2 * P₁.card = ∑ _p ∈ P₁, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ P₁, (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card :=
            Finset.sum_le_sum hmult2
        _ ≤ ∑ p ∈ Pf, (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = (Finset.univ : Finset (Fin (2 * k))).card :=
            (Finset.card_eq_sum_card_fiberwise
              (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i))).symm
        _ = 2 * k := by simp
    omega
  have hq₀_le : (q₀ : ℝ) ≤ B ^ (1 / 2 : ℝ) := by
    obtain ⟨p₀, hp₀⟩ := hP₀_ne
    have hPmax_ge1 : 1 ≤ Pmax := by
      have hp7 : (7 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast (hQ p₀ (hP₀_sub hp₀)).2.2.1
      have hpP : (p₀ : ℝ) ≤ Pmax := (hQ p₀ (hP₀_sub hp₀)).2.2.2
      linarith
    have hP₀_card : P₀.card ≤ 2 * k := by
      calc P₀.card ≤ Pf.card := Finset.card_filter_le _ _
        _ ≤ (Finset.univ : Finset (Fin (2 * k))).card := Finset.card_image_le
        _ = 2 * k := by simp
    calc (q₀ : ℝ) = ∏ p ∈ P₀, (p : ℝ) := by push_cast [q₀]; rfl
      _ ≤ ∏ _p ∈ P₀, Pmax := by
          have hnn : ∀ p ∈ P₀, (0 : ℝ) ≤ (p : ℝ) := fun p _ => Nat.cast_nonneg p
          exact hkey P₀ (fun p => (p : ℝ)) (fun _ => Pmax) hnn
            (fun p hp => (hQ p (hP₀_sub hp)).2.2.2)
      _ = Pmax ^ P₀.card := Finset.prod_const _
      _ ≤ Pmax ^ (2 * k) := pow_le_pow_right₀ hPmax_ge1 hP₀_card
      _ ≤ B ^ (1 / 2 : ℝ) := hPmax_pow
  have hP₁_succ : P₁.card + 1 ≤ k := by
    have hPf_sum :
        ∑ p ∈ Pf, (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card = 2 * k := by
      rw [← Finset.card_eq_sum_card_fiberwise
        (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i))]
      simp
    have hP₀_lb :
        1 ≤ ∑ p ∈ P₀, (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card := by
      obtain ⟨p₀, hp₀⟩ := hP₀_ne
      have hp₀_Pf : p₀ ∈ Pf := (Finset.mem_filter.mp hp₀).1
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp₀_Pf
      have h1 : 1 ≤ (Finset.univ.filter (fun j : Fin (2 * k) => f j = p₀)).card := by
        have h0 : 0 < (Finset.univ.filter (fun j : Fin (2 * k) => f j = p₀)).card :=
          Finset.card_pos.mpr ⟨i, by simp [hi]⟩
        omega
      exact le_trans h1
        (Finset.single_le_sum
          (f := fun p => (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card)
          (fun q _ => Nat.zero_le _) hp₀)
    have hP₁_lb :
        2 * P₁.card ≤ ∑ p ∈ P₁, (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card := by
      have h2 : ∀ p ∈ P₁, 2 ≤ (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card := by
        intro p hp
        have hp_Pf : p ∈ Pf := (Finset.mem_filter.mp hp).1
        have hmod0 : E p % 3 = 0 := (Finset.mem_filter.mp hp).2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp_Pf
        set s := Finset.univ.filter (fun j : Fin (2 * k) => f j = f i)
        have hi : i ∈ s := by simp [s]
        have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, hi⟩
        by_contra hlt
        have hcard1 : s.card = 1 := by omega
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
        have hEp : E (f i) = (ε j).val + 1 := by
          change ∑ l ∈ s, ((ε l).val + 1) = (ε j).val + 1
          rw [hj, Finset.sum_singleton]
        have hlt2 : (ε j).val < 2 := (ε j).isLt
        omega
      calc 2 * P₁.card = ∑ _p ∈ P₁, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ P₁, (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card :=
            Finset.sum_le_sum h2
    have hdisj : Disjoint P₀ P₁ := by
      rw [Finset.disjoint_filter]
      intro p _ hne heq
      exact hne heq
    have hsubset : P₀ ∪ P₁ ⊆ Pf := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    have hupper :
        ∑ p ∈ P₀, (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card
          + ∑ p ∈ P₁, (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card ≤ 2 * k := by
      rw [← Finset.sum_union hdisj]
      have hmain :
          ∑ p ∈ P₀ ∪ P₁, (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card ≤
            ∑ p ∈ Pf, (Finset.univ.filter (fun j : Fin (2 * k) => f j = p)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.zero_le _)
      exact hmain.trans (le_of_eq hPf_sum)
    have htwo : 2 * P₁.card + 1 ≤ 2 * k := by omega
    omega
  have hB_pos : (0 : ℝ) < B := by linarith
  have hB_one : (1 : ℝ) ≤ B := by linarith
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < q₀)
  have hsqrts : Real.sqrt (q₀ : ℝ) ≤ B ^ (1 / 4 : ℝ) := by
    have h1 : Real.sqrt (q₀ : ℝ) ≤ Real.sqrt (B ^ (1 / 2 : ℝ)) := Real.sqrt_le_sqrt hq₀_le
    have h2 : Real.sqrt (B ^ (1 / 2 : ℝ)) = B ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hB_pos.le]
      have he : (1 : ℝ) / 2 * (1 / 2) = (1 : ℝ) / 4 := by norm_num
      rw [he]
    linarith
  have hlogs : Real.log (q₀ : ℝ) ≤ Real.log B := by
    have h1 : Real.log (q₀ : ℝ) ≤ Real.log (B ^ (1 / 2 : ℝ)) := Real.log_le_log hq₀_pos hq₀_le
    have h2 : Real.log (B ^ (1 / 2 : ℝ)) = (1 / 2 : ℝ) * Real.log B :=
      Real.log_rpow hB_pos (1 / 2)
    have h3 : (0 : ℝ) ≤ Real.log B := Real.log_nonneg hB_one
    linarith
  have h2pow : (2 : ℝ) ^ P₁.card * 2 ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) ^ P₁.card * 2 = (2 : ℝ) ^ (P₁.card + 1) := (pow_succ 2 P₁.card).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hP₁_succ
  have hP_nn : (0 : ℝ) ≤ Real.log (q₀ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₀))
  have hB14_nn : (0 : ℝ) ≤ B ^ (1 / 4 : ℝ) := Real.rpow_nonneg hB_pos.le _
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt (q₀ : ℝ) := Real.sqrt_nonneg _
  have hcard : ((P₁.powerset.card : ℕ) : ℝ) = (2 : ℝ) ^ P₁.card := by
    rw [Finset.card_powerset]
    exact Nat.cast_pow 2 P₁.card
  rw [hsum_rewrite]
  calc ‖∑ D ∈ P₁.powerset, (-1 : ℂ) ^ D.card * ∑ m ∈ S.filter (fun m : ℤ => ((∏ p ∈ D, p : ℕ) : ℤ) ∣ m), ψ₀ (m : ZMod q₀)‖
      ≤ ∑ D ∈ P₁.powerset, ‖(-1 : ℂ) ^ D.card * ∑ m ∈ S.filter (fun m : ℤ => ((∏ p ∈ D, p : ℕ) : ℤ) ∣ m), ψ₀ (m : ZMod q₀)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _D ∈ P₁.powerset, (2 * Real.sqrt (q₀ : ℝ) * Real.log (q₀ : ℝ)) :=
        Finset.sum_le_sum hD_bound
    _ = (P₁.powerset.card : ℝ) * (2 * Real.sqrt (q₀ : ℝ) * Real.log (q₀ : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ P₁.card * (2 * Real.sqrt (q₀ : ℝ) * Real.log (q₀ : ℝ)) := by
        rw [hcard]
    _ ≤ (2 : ℝ) ^ k * (B ^ (1 / 4 : ℝ) * Real.log B) := by
        have hrw : (2 : ℝ) ^ P₁.card * (2 * Real.sqrt (q₀ : ℝ) * Real.log (q₀ : ℝ)) =
            ((2 : ℝ) ^ P₁.card * 2) * (Real.sqrt (q₀ : ℝ) * Real.log (q₀ : ℝ)) := by ring
        rw [hrw]
        exact mul_le_mul h2pow (mul_le_mul hsqrts hlogs hP_nn hB14_nn)
          (mul_nonneg hsqrt_nn hP_nn) (by positivity)
    _ = (2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B := by ring

theorem cubic_char_even_moment
    (B Pmax : ℝ) (hB : 2 ≤ B) (hPmax : Pmax ≤ B ^ (1 / 10 : ℝ))
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ p % 3 = 1 ∧ 7 ≤ p ∧ (p : ℝ) ≤ Pmax)
    (k : ℕ) (hk : 1 ≤ k) (hPmax_pow : Pmax ^ (2 * k) ≤ B ^ (1 / 2 : ℝ)) :
    (∀ t : ℝ, 0 < t →
      (∑ f ∈ (Fintype.piFinset (fun _ : Fin (2 * k) => Q)).filter
          (fun f => ∀ i : Fin (2 * k),
            2 ≤ (Finset.univ.filter (fun j : Fin (2 * k) => f j = f i)).card),
        (2 : ℝ) ^ (2 * k) / (∏ i : Fin (2 * k), (f i : ℝ))) ≤
        ((2 * k).factorial : ℝ) * (t ^ (2 * k))⁻¹ *
          (∏ p ∈ Q, (1 + ∑ r ∈ Finset.Icc 2 (2 * k),
            (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r))) ∧
      ((2 * k).factorial : ℝ) * (t ^ (2 * k))⁻¹ *
          (∏ p ∈ Q, (1 + ∑ r ∈ Finset.Icc 2 (2 * k),
            (2 * t) ^ r / ((r.factorial : ℝ) * (p : ℝ) ^ r))) ≤
        ((2 * k).factorial : ℝ) * (t ^ (2 * k))⁻¹ *
          (∏ p ∈ Q, (Real.exp (2 * t / (p : ℝ)) - 2 * t / (p : ℝ)))) ∧
    (∀ (A : ℤ), A ≠ 0 →
      ∀ (a₀ U : ℝ), B ^ (0.9 : ℝ) ≤ U →
      ∀ (S : Finset ℤ),
        (∀ m ∈ S, (m : ℝ) ∈ Set.Icc a₀ (a₀ + U)) →
        Set.OrdConnected (S : Set ℤ) →
        (1 / U) * (∑ m ∈ S, (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k)) ≤
          2 * (∑ f ∈ (Fintype.piFinset (fun _ : Fin (2 * k) => Q)).filter
              (fun f => ∀ i : Fin (2 * k),
                2 ≤ (Finset.univ.filter (fun j : Fin (2 * k) => f j = f i)).card),
            (2 : ℝ) ^ (2 * k) / (∏ i : Fin (2 * k), (f i : ℝ))) +
          (2 : ℝ) ^ k * B ^ (-0.65 : ℝ) * Real.log B *
            (2 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ))) ^ (2 * k)) := by
  have _ := hPmax
  have hQ_pos : ∀ p ∈ Q, 0 < p := fun p hp => (hQ p hp).1.pos
  have hprod_le_one : ∀ (s : Finset (Fin (2 * k))) (f : Fin (2 * k) → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ 1) → ∏ i ∈ s, f i ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f _ _
      exact le_of_eq (by rw [Finset.prod_empty])
    | @insert a s ha ih =>
      intro f hf hle
      rw [Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hle_a : f a ≤ 1 := hle a (Finset.mem_insert_self a s)
      have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hs_le : ∏ i ∈ s, f i ≤ 1 :=
        ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi))
      calc f a * (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * f a := mul_comm _ _
        _ ≤ (∏ i ∈ s, f i) * 1 := mul_le_mul_of_nonneg_left hle_a hs_nn
        _ = ∏ i ∈ s, f i := mul_one _
        _ ≤ 1 := hs_le
  refine ⟨?_, ?_⟩
  · intro t ht
    refine ⟨diag_le_prod_trunc Q hQ_pos k t ht, ?_⟩
    refine mul_le_mul_of_nonneg_left (prod_trunc_le_prod_exp Q hQ_pos k hk t ht) ?_
    positivity
  · intro A _hA a₀ U hU S hS_sub hS_conn
    set T := Fintype.piFinset (fun _ : Fin (2 * k) => Q)
    set Diag := T.filter (fun f => ∀ i : Fin (2 * k),
      2 ≤ (Finset.univ.filter (fun j : Fin (2 * k) => f j = f i)).card)
    have hB_pos : 0 < B := by linarith
    have hB_gt1 : 1 < B := by linarith
    have hlogB_pos : 0 < Real.log B := Real.log_pos hB_gt1
    have hU_ge1 : 1 ≤ U := le_trans (Real.one_le_rpow (by linarith) (by norm_num)) hU
    have hU_pos : 0 < U := by linarith
    by_cases hS_ne : S.Nonempty
    · have hS_card : (S.card : ℝ) ≤ 2 * U := by
        have hS_eq := ordConnected_finset_eq_Icc S hS_ne hS_conn
        set a := S.min' hS_ne
        set b := S.max' hS_ne
        have hab : a ≤ b := Finset.min'_le S b (Finset.max'_mem S hS_ne)
        have ha : a₀ ≤ (a : ℝ) := (hS_sub a (Finset.min'_mem S hS_ne)).1
        have hb : (b : ℝ) ≤ a₀ + U := (hS_sub b (Finset.max'_mem S hS_ne)).2
        have hcard_int : (S.card : ℤ) = b + 1 - a := by
          rw [hS_eq, Int.card_Icc]
          exact Int.toNat_of_nonneg (by omega)
        have hcard_real : (S.card : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
          exact_mod_cast hcard_int
        linarith
      have hexpand : ((∑ m ∈ S, (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k) : ℝ) : ℂ) =
          ∑ f ∈ T, ∑ ε : Fin (2 * k) → Fin 2,
            ((∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (A : ZMod (f i))) /
              (∏ i : Fin (2 * k), ((f i : ℕ) : ℂ))) *
            (∑ m ∈ S, ∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))) := by
        push_cast
        have hinner : ∀ m ∈ S,
            (∑ p ∈ Q, (cubicTrace p (A * m) : ℂ) / (p : ℂ)) ^ (2 * k) =
              ∑ f ∈ T, ∑ ε : Fin (2 * k) → Fin 2,
                ((∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (A : ZMod (f i))) /
                  (∏ i : Fin (2 * k), ((f i : ℕ) : ℂ))) *
                (∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))) := by
          intro m _
          have htrace : ∀ p ∈ Q,
              (cubicTrace p (A * m) : ℂ) / (p : ℂ) =
                (∑ e : Fin 2, (cubicChar p ^ (e.val + 1)) ((A * m : ℤ) : ZMod p)) / (p : ℂ) := by
            intro p hp
            have htp := cubic_trace_props (hQ p hp).1 (hQ p hp).2.1
            rw [Fin.sum_univ_two]
            simp only [Fin.val_zero, zero_add, pow_one, Fin.val_one, Nat.reduceAdd]
            rw [← htp.1.2.2.2.2.1 ((A * m : ℤ) : ZMod p), (htp.2.1 (A * m)).1]
          rw [Finset.sum_congr rfl htrace, Finset.sum_pow']
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.prod_div_distrib, Fintype.prod_sum, Finset.sum_div]
          refine Finset.sum_congr rfl (fun ε _ => ?_)
          have hmul_Am : ∏ i : Fin (2 * k),
              (cubicChar (f i) ^ ((ε i).val + 1)) ((A * m : ℤ) : ZMod (f i)) =
              (∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (A : ZMod (f i))) *
              (∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl (fun i _ => ?_)
            rw [Int.cast_mul, map_mul]
          rw [hmul_Am, ← div_mul_eq_mul_div]
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun ε _ => ?_)
        rw [← Finset.mul_sum]
      have hreal_le_norm :
          ∑ m ∈ S, (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k) ≤
            ∑ f ∈ T, ∑ ε : Fin (2 * k) → Fin 2,
              (1 / (∏ i : Fin (2 * k), (f i : ℝ))) *
                ‖∑ m ∈ S, ∏ i : Fin (2 * k),
                  (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖ := by
        calc ∑ m ∈ S, (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k)
            = (((∑ m ∈ S, (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k) : ℝ) : ℂ)).re :=
                (Complex.ofReal_re _).symm
          _ ≤ ‖(((∑ m ∈ S, (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k) : ℝ) : ℂ))‖ :=
              Complex.re_le_norm _
          _ = ‖∑ f ∈ T, ∑ ε : Fin (2 * k) → Fin 2,
                ((∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (A : ZMod (f i))) /
                  (∏ i : Fin (2 * k), ((f i : ℕ) : ℂ))) *
                (∑ m ∈ S, ∏ i : Fin (2 * k),
                  (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i)))‖ := by
              rw [hexpand]
          _ ≤ ∑ f ∈ T, ‖∑ ε : Fin (2 * k) → Fin 2,
                ((∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (A : ZMod (f i))) /
                  (∏ i : Fin (2 * k), ((f i : ℕ) : ℂ))) *
                (∑ m ∈ S, ∏ i : Fin (2 * k),
                  (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i)))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ f ∈ T, ∑ ε : Fin (2 * k) → Fin 2,
                ‖((∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (A : ZMod (f i))) /
                  (∏ i : Fin (2 * k), ((f i : ℕ) : ℂ))) *
                (∑ m ∈ S, ∏ i : Fin (2 * k),
                  (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i)))‖ :=
              Finset.sum_le_sum (fun f _ => norm_sum_le _ _)
          _ ≤ ∑ f ∈ T, ∑ ε : Fin (2 * k) → Fin 2,
                (1 / (∏ i : Fin (2 * k), (f i : ℝ))) *
                  ‖∑ m ∈ S, ∏ i : Fin (2 * k),
                    (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖ := by
              refine Finset.sum_le_sum (fun f hf => Finset.sum_le_sum (fun ε _ => ?_))
              have hfQ : ∀ i : Fin (2 * k), f i ∈ Q := Fintype.mem_piFinset.mp hf
              rw [norm_mul, norm_div]
              have hA_le : ‖∏ i : Fin (2 * k),
                  (cubicChar (f i) ^ ((ε i).val + 1)) (A : ZMod (f i))‖ ≤ 1 := by
                rw [norm_prod]
                have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (2 * k))),
                    (0 : ℝ) ≤ ‖(cubicChar (f i) ^ ((ε i).val + 1)) (A : ZMod (f i))‖ :=
                  fun i _ => norm_nonneg _
                have hle : ∀ i ∈ (Finset.univ : Finset (Fin (2 * k))),
                    ‖(cubicChar (f i) ^ ((ε i).val + 1)) (A : ZMod (f i))‖ ≤ 1 := by
                  intro i _
                  have : NeZero (f i) := ⟨(hQ (f i) (hfQ i)).1.ne_zero⟩
                  exact dirichletChar_norm_le_one _ _
                exact hprod_le_one (Finset.univ : Finset (Fin (2 * k)))
                  (fun i => ‖(cubicChar (f i) ^ ((ε i).val + 1)) (A : ZMod (f i))‖) hnn hle
              have hden : ‖∏ i : Fin (2 * k), ((f i : ℕ) : ℂ)‖ = ∏ i : Fin (2 * k), (f i : ℝ) := by
                rw [norm_prod]
                refine Finset.prod_congr rfl (fun i _ => ?_)
                simp
              rw [hden]
              have hden_pos : 0 < ∏ i : Fin (2 * k), (f i : ℝ) :=
                Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (hQ_pos (f i) (hfQ i)))
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              exact div_le_div_of_nonneg_right hA_le hden_pos.le
      have hterm_bound : ∀ f ∈ T, ∀ ε : Fin (2 * k) → Fin 2,
          (1 / (∏ i : Fin (2 * k), (f i : ℝ))) *
            ‖∑ m ∈ S, ∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖ ≤
            (if f ∈ Diag then (2 * U) / (∏ i : Fin (2 * k), (f i : ℝ)) else 0) +
              ((2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B) / (∏ i : Fin (2 * k), (f i : ℝ)) := by
        intro f hf ε
        have hfQ : ∀ i : Fin (2 * k), f i ∈ Q := Fintype.mem_piFinset.mp hf
        have hden_pos : 0 < ∏ i : Fin (2 * k), (f i : ℝ) :=
          Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (hQ_pos (f i) (hfQ i)))
        set P₀ := (Finset.univ.image f).filter
          (fun p => (∑ i ∈ Finset.univ.filter (fun j : Fin (2 * k) => f j = p),
            ((ε i).val + 1)) % 3 ≠ 0)
        by_cases hP₀_ne : P₀.Nonempty
        · have hoff := offdiag_char_sum_bound B Pmax hB Q hQ k hPmax_pow S hS_conn f hfQ ε hP₀_ne
          have h1 : (1 / (∏ i : Fin (2 * k), (f i : ℝ))) *
              ‖∑ m ∈ S, ∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖ ≤
              ((2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B) / (∏ i : Fin (2 * k), (f i : ℝ)) := by
            rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right hoff hden_pos.le
          have hdiag_nn :
              0 ≤ (if f ∈ Diag then (2 * U) / (∏ i : Fin (2 * k), (f i : ℝ)) else 0) := by
            split_ifs
            · positivity
            · exact le_rfl
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hP₀_ne
          have hf_diag : f ∈ Diag := by
            rw [Finset.mem_filter]
            refine ⟨hf, fun i => ?_⟩
            have hnot : f i ∉ P₀ := hP₀_ne ▸ Finset.notMem_empty (f i)
            have himg : f i ∈ Finset.univ.image f :=
              Finset.mem_image_of_mem f (Finset.mem_univ i)
            have hmod0 : (∑ j ∈ Finset.univ.filter (fun l : Fin (2 * k) => f l = f i),
                ((ε j).val + 1)) % 3 = 0 := by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨himg, hne⟩)
            set s := Finset.univ.filter (fun l : Fin (2 * k) => f l = f i)
            have hi : i ∈ s := by simp [s]
            have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, hi⟩
            by_contra hlt
            have hcard1 : s.card = 1 := by omega
            obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
            have hsum_val : (∑ l ∈ s, ((ε l).val + 1)) = (ε j).val + 1 := by
              rw [hj, Finset.sum_singleton]
            have hlt2 : (ε j).val < 2 := (ε j).isLt
            omega
          have htriv : ‖∑ m ∈ S, ∏ i : Fin (2 * k),
              (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖ ≤ 2 * U := by
            calc ‖∑ m ∈ S, ∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖
                ≤ ∑ m ∈ S, ‖∏ i : Fin (2 * k),
                    (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ _m ∈ S, (1 : ℝ) := by
                  refine Finset.sum_le_sum (fun m _ => ?_)
                  rw [norm_prod]
                  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (2 * k))),
                      (0 : ℝ) ≤ ‖(cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖ :=
                    fun i _ => norm_nonneg _
                  have hle : ∀ i ∈ (Finset.univ : Finset (Fin (2 * k))),
                      ‖(cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖ ≤ 1 := by
                    intro i _
                    have : NeZero (f i) := ⟨(hQ (f i) (hfQ i)).1.ne_zero⟩
                    exact dirichletChar_norm_le_one _ _
                  exact hprod_le_one (Finset.univ : Finset (Fin (2 * k)))
                    (fun i => ‖(cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖) hnn hle
              _ = (S.card : ℝ) := by simp
              _ ≤ 2 * U := hS_card
          rw [if_pos hf_diag, one_div_mul_eq_div]
          have h2 : 0 ≤ ((2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B) /
              (∏ i : Fin (2 * k), (f i : ℝ)) := by positivity
          have h1 : ‖∑ m ∈ S, ∏ i : Fin (2 * k),
              (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖ /
              (∏ i : Fin (2 * k), (f i : ℝ)) ≤ (2 * U) / (∏ i : Fin (2 * k), (f i : ℝ)) :=
            div_le_div_of_nonneg_right htriv hden_pos.le
          linarith
      have htotal : ∑ m ∈ S, (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k) ≤
          2 * U * (∑ f ∈ Diag, (2 : ℝ) ^ (2 * k) / (∏ i : Fin (2 * k), (f i : ℝ))) +
            ((2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B) *
              (2 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ))) ^ (2 * k) := by
        have hsum_le : ∑ f ∈ T, ∑ ε : Fin (2 * k) → Fin 2,
            (1 / (∏ i : Fin (2 * k), (f i : ℝ))) *
              ‖∑ m ∈ S, ∏ i : Fin (2 * k), (cubicChar (f i) ^ ((ε i).val + 1)) (m : ZMod (f i))‖ ≤
            (∑ f ∈ T, ∑ _ε : Fin (2 * k) → Fin 2,
              if f ∈ Diag then (2 * U) / (∏ i : Fin (2 * k), (f i : ℝ)) else 0) +
            (∑ f ∈ T, ∑ _ε : Fin (2 * k) → Fin 2,
              ((2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B) / (∏ i : Fin (2 * k), (f i : ℝ))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun f hf => ?_)
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun ε _ => hterm_bound f hf ε)
        have hpart1 : ∑ f ∈ T, ∑ _ε : Fin (2 * k) → Fin 2,
            (if f ∈ Diag then (2 * U) / (∏ i : Fin (2 * k), (f i : ℝ)) else 0) =
            2 * U * ∑ f ∈ Diag, (2 : ℝ) ^ (2 * k) / (∏ i : Fin (2 * k), (f i : ℝ)) := by
          have hcard_eps : (Fintype.card (Fin (2 * k) → Fin 2) : ℝ) = (2 : ℝ) ^ (2 * k) := by
            simp
          calc ∑ f ∈ T, ∑ _ε : Fin (2 * k) → Fin 2,
                  (if f ∈ Diag then (2 * U) / (∏ i : Fin (2 * k), (f i : ℝ)) else 0)
              = ∑ f ∈ T, (2 : ℝ) ^ (2 * k) *
                  (if f ∈ Diag then (2 * U) / (∏ i : Fin (2 * k), (f i : ℝ)) else 0) := by
                refine Finset.sum_congr rfl (fun f _ => ?_)
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_eps]
            _ = ∑ f ∈ Diag, (2 : ℝ) ^ (2 * k) * ((2 * U) / (∏ i : Fin (2 * k), (f i : ℝ))) := by
                simp only [mul_ite, mul_zero, ← Finset.sum_filter]
                congr 1
                ext f
                simp [Diag]
            _ = 2 * U * ∑ f ∈ Diag, (2 : ℝ) ^ (2 * k) / (∏ i : Fin (2 * k), (f i : ℝ)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun f _ => by ring)
        have hpart2 : ∑ f ∈ T, ∑ _ε : Fin (2 * k) → Fin 2,
            ((2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B) / (∏ i : Fin (2 * k), (f i : ℝ)) =
            ((2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B) *
              (2 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ))) ^ (2 * k) := by
          have hcard_eps : (Fintype.card (Fin (2 * k) → Fin 2) : ℝ) = (2 : ℝ) ^ (2 * k) := by
            simp
          have hpow_sum : (2 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ))) ^ (2 * k) =
              ∑ f ∈ T, (2 : ℝ) ^ (2 * k) / (∏ i : Fin (2 * k), (f i : ℝ)) := by
            rw [Finset.mul_sum, Finset.sum_pow']
            refine Finset.sum_congr rfl (fun f _ => ?_)
            have : (∏ i : Fin (2 * k), (2 : ℝ) * (1 / (f i : ℝ))) =
                ∏ i : Fin (2 * k), (2 : ℝ) / (f i : ℝ) :=
              Finset.prod_congr rfl (fun i _ => by ring)
            rw [this, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hpow_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_eps]
          ring
        linarith
      have hdiv : (1 / U) * (∑ m ∈ S, (∑ p ∈ Q, cubicTrace p (A * m) / (p : ℝ)) ^ (2 * k)) ≤
          2 * (∑ f ∈ Diag, (2 : ℝ) ^ (2 * k) / (∏ i : Fin (2 * k), (f i : ℝ))) +
            (1 / U) * ((2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B) *
              (2 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ))) ^ (2 * k) := by
        have hmul := mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ 1 / U)
        have hrhs : (1 / U) *
              (2 * U * (∑ f ∈ Diag, (2 : ℝ) ^ (2 * k) / (∏ i : Fin (2 * k), (f i : ℝ))) +
                ((2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B) *
                  (2 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ))) ^ (2 * k)) =
            2 * (∑ f ∈ Diag, (2 : ℝ) ^ (2 * k) / (∏ i : Fin (2 * k), (f i : ℝ))) +
              (1 / U) * ((2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B) *
                (2 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ))) ^ (2 * k) := by
          field_simp
        linarith
      have hB_exp : (1 / U) * B ^ (1 / 4 : ℝ) ≤ B ^ (-0.65 : ℝ) := by
        calc (1 / U) * B ^ (1 / 4 : ℝ)
            ≤ (1 / B ^ (0.9 : ℝ)) * B ^ (1 / 4 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hB_pos.le _)
              exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hB_pos _) hU
          _ = B ^ (-0.9 : ℝ) * B ^ (1 / 4 : ℝ) := by
              rw [one_div, ← Real.rpow_neg hB_pos.le]
          _ = B ^ ((-0.9 : ℝ) + 1 / 4 : ℝ) := (Real.rpow_add hB_pos _ _).symm
          _ = B ^ (-0.65 : ℝ) := by norm_num
      have hsec_le : (1 / U) * ((2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B) *
            (2 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ))) ^ (2 * k) ≤
          (2 : ℝ) ^ k * B ^ (-0.65 : ℝ) * Real.log B *
            (2 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ))) ^ (2 * k) := by
        have hsum_nn : 0 ≤ (2 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ))) ^ (2 * k) := by
          refine pow_nonneg ?_ (2 * k)
          have : 0 ≤ ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_nonneg (fun p hp => by positivity)
          linarith
        have h1 : (1 / U) * ((2 : ℝ) ^ k * B ^ (1 / 4 : ℝ) * Real.log B) =
            (2 : ℝ) ^ k * ((1 / U) * B ^ (1 / 4 : ℝ)) * Real.log B := by ring
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ hsum_nn
        refine mul_le_mul_of_nonneg_right ?_ hlogB_pos.le
        exact mul_le_mul_of_nonneg_left hB_exp (by positivity)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, Finset.sum_empty, mul_zero]
      have h1 : 0 ≤ 2 * (∑ f ∈ Diag, (2 : ℝ) ^ (2 * k) / (∏ i : Fin (2 * k), (f i : ℝ))) := by
        refine mul_nonneg (by norm_num) (Finset.sum_nonneg (fun f hf => ?_))
        have hfQ : ∀ i : Fin (2 * k), f i ∈ Q := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1
        have hden : 0 < ∏ i : Fin (2 * k), (f i : ℝ) :=
          Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (hQ_pos (f i) (hfQ i)))
        positivity
      have h2 : 0 ≤ (2 : ℝ) ^ k * B ^ (-0.65 : ℝ) * Real.log B *
          (2 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ))) ^ (2 * k) := by
        have hQ_nn : 0 ≤ ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_nonneg (fun p hp => by positivity)
        positivity
      linarith

end Cl3SecondMoment
end
