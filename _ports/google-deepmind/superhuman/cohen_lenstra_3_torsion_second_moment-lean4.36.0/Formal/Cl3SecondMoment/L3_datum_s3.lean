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
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.L1_ideal_norm_conj
import Formal.Cl3SecondMoment.L1_minkowski_red_exists

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma conjIdeal_conjIdeal {D : ℕ} [Fact (IsNegFundDisc D)]
    (a : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    conjIdeal (conjIdeal a) = a := by
  unfold conjIdeal
  rw [Ideal.map_map]
  have hcomp : (conjAut D).toRingHom.comp (conjAut D).toRingHom = RingHom.id _ :=
    RingHom.ext fun x => (conjAut D).left_inv x
  rw [hcomp, Ideal.map_id]

private lemma conjIdeal_mul {D : ℕ} [Fact (IsNegFundDisc D)]
    (a b : Ideal (NumberField.RingOfIntegers (ImagQuadField D))) :
    conjIdeal (a * b) = conjIdeal a * conjIdeal b :=
  Ideal.map_mul (conjAut D).toRingHom a b

private lemma conjIdeal_span_singleton {D : ℕ} [Fact (IsNegFundDisc D)]
    (x : NumberField.RingOfIntegers (ImagQuadField D)) :
    conjIdeal (Ideal.span {x}) = Ideal.span {conjAut D x} := by
  unfold conjIdeal
  rw [Ideal.map_span, Set.image_singleton]
  rfl

private lemma conj_mkHalf {D : ℕ} (x y : ℚ) :
    ImagQuadField.conj (ImagQuadField.mkHalf D x y) = ImagQuadField.mkHalf D x (-y) := by
  ext <;> simp [ImagQuadField.conj, ImagQuadField.mkHalf, neg_div]

private lemma conj_conj {D : ℕ} (z : ImagQuadField D) :
    ImagQuadField.conj (ImagQuadField.conj z) = z :=
  star_star z

private lemma conjAut_val {D : ℕ} [Fact (IsNegFundDisc D)]
    (x : NumberField.RingOfIntegers (ImagQuadField D)) :
    ((conjAut D x : NumberField.RingOfIntegers (ImagQuadField D)) : ImagQuadField D) =
      ImagQuadField.conj (x : ImagQuadField D) :=
  rfl

private lemma closure_pair_mul_left {G : Type*} [Group G] (a b : G) :
    Subgroup.closure ({a, b} : Set G) = Subgroup.closure ({a, a * b} : Set G) := by
  apply le_antisymm <;> rw [Subgroup.closure_le]
  · intro x hx
    rcases hx with hx | hx
    · rw [hx]
      exact Subgroup.subset_closure (Set.mem_insert a _)
    · rw [Set.mem_singleton_iff.mp hx]
      have h1 : a ∈ Subgroup.closure ({a, a * b} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert a _)
      have h2 : a * b ∈ Subgroup.closure ({a, a * b} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton _))
      have h3 := (Subgroup.closure ({a, a * b} : Set G)).mul_mem
        ((Subgroup.closure ({a, a * b} : Set G)).inv_mem h1) h2
      rw [_root_.inv_mul_cancel_left] at h3
      exact h3
  · intro x hx
    rcases hx with hx | hx
    · rw [hx]
      exact Subgroup.subset_closure (Set.mem_insert a _)
    · rw [Set.mem_singleton_iff.mp hx]
      exact (Subgroup.closure ({a, b} : Set G)).mul_mem
        (Subgroup.subset_closure (Set.mem_insert a _))
        (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton _)))

private lemma closure_pair_inv_left {G : Type*} [Group G] (a b : G) :
    Subgroup.closure ({a, b} : Set G) = Subgroup.closure ({a⁻¹, b} : Set G) := by
  apply le_antisymm <;> rw [Subgroup.closure_le]
  · intro x hx
    rcases hx with hx | hx
    · rw [hx]
      have h1 : a⁻¹ ∈ Subgroup.closure ({a⁻¹, b} : Set G) :=
        Subgroup.subset_closure (Set.mem_insert a⁻¹ _)
      have h2 := (Subgroup.closure ({a⁻¹, b} : Set G)).inv_mem h1
      rw [_root_.inv_inv] at h2
      exact h2
    · rw [Set.mem_singleton_iff.mp hx]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem a⁻¹ (Set.mem_singleton _))
  · intro x hx
    rcases hx with hx | hx
    · rw [hx]
      exact (Subgroup.closure ({a, b} : Set G)).inv_mem
        (Subgroup.subset_closure (Set.mem_insert a _))
    · rw [Set.mem_singleton_iff.mp hx]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton _))

private lemma datum_c1_ne_one {p : Rank2Pair} (d : Rank2Datum p) : d.c1 ≠ 1 := by
  classical
  intro hc1
  have hc2_pow : d.c2 ^ 3 = 1 := p.pow_three_eq_one d.hc2
  have hc2_mul_sq : d.c2 * d.c2 ^ 2 = 1 := by
    rw [← _root_.pow_succ']
    exact hc2_pow
  have hc2_sq_mul : d.c2 ^ 2 * d.c2 = 1 := by
    rw [← _root_.pow_succ]
    exact hc2_pow
  have hc2_inv : d.c2⁻¹ = d.c2 ^ 2 := inv_eq_of_mul_eq_one_right hc2_mul_sq
  have hc2_sq_inv : (d.c2 ^ 2)⁻¹ = d.c2 := inv_eq_of_mul_eq_one_right hc2_sq_mul
  have hc2_sq_sq : d.c2 ^ 2 * d.c2 ^ 2 = d.c2 := by
    calc d.c2 ^ 2 * d.c2 ^ 2 = d.c2 ^ (2 + 2) := (_root_.pow_add d.c2 2 2).symm
      _ = d.c2 ^ 3 * d.c2 := by rw [_root_.pow_succ]
      _ = 1 * d.c2 := by rw [hc2_pow]
      _ = d.c2 := _root_.one_mul _
  have hmem : ∀ x ∈ p.H, x = 1 ∨ x = d.c2 ∨ x = d.c2 ^ 2 := by
    intro x hx
    rw [d.hH_gen] at hx
    refine Subgroup.closure_induction (p := fun y _ => y = 1 ∨ y = d.c2 ∨ y = d.c2 ^ 2)
      ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl)
      · exact Or.inl hc1
      · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · rintro y z _ _ (rfl | rfl | rfl) (rfl | rfl | rfl)
      · exact Or.inl (_root_.one_mul 1)
      · exact Or.inr (Or.inl (_root_.one_mul _))
      · exact Or.inr (Or.inr (_root_.one_mul _))
      · exact Or.inr (Or.inl (_root_.mul_one _))
      · exact Or.inr (Or.inr (_root_.sq d.c2).symm)
      · exact Or.inl hc2_mul_sq
      · exact Or.inr (Or.inr (_root_.mul_one _))
      · exact Or.inl hc2_sq_mul
      · exact Or.inr (Or.inl hc2_sq_sq)
    · rintro y _ (rfl | rfl | rfl)
      · exact Or.inl _root_.inv_one
      · exact Or.inr (Or.inr hc2_inv)
      · exact Or.inr (Or.inl hc2_sq_inv)
  let S : Finset (ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D))) :=
    {1, d.c2, d.c2 ^ 2}
  have hfin : _root_.Finite p.H :=
    inferInstanceAs
      (_root_.Finite {c : ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D)) // c ∈ p.H})
  let : Fintype p.H := Fintype.ofFinite p.H
  have hcard_le : Fintype.card p.H ≤ S.card := by
    rw [← Fintype.card_coe S]
    refine Fintype.card_le_of_injective
      (fun x : p.H => (⟨x.1, by
        rcases hmem x.1 x.2 with h | h | h <;> simp [S, h]⟩ : S)) ?_
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : S => z.1) hxy)
  have hS_le : S.card ≤ 3 := by
    dsimp only [S]
    have h1 := Finset.card_insert_le
      (1 : ClassGroup (NumberField.RingOfIntegers (ImagQuadField p.D))) {d.c2, d.c2 ^ 2}
    have h2 := Finset.card_insert_le d.c2 {d.c2 ^ 2}
    have h3 := Finset.card_singleton (d.c2 ^ 2)
    omega
  have h9 : Fintype.card p.H = 9 := by
    rw [← Nat.card_eq_fintype_card]
    exact p.natCard_eq_nine
  omega

private lemma datum_c1_ne_inv {p : Rank2Pair} (d : Rank2Datum p) : d.c1 ≠ d.c1⁻¹ := by
  intro h
  apply datum_c1_ne_one d
  have h2 : d.c1 ^ 2 = 1 := by
    rw [_root_.sq]
    conv_rhs => rw [← _root_.mul_inv_cancel d.c1]
    rw [← h]
  calc d.c1 = 1 * d.c1 := (_root_.one_mul _).symm
    _ = d.c1 ^ 2 * d.c1 := by rw [h2]
    _ = d.c1 ^ 3 := (_root_.pow_succ d.c1 2).symm
    _ = 1 := p.pow_three_eq_one d.hc1

private lemma datum_conj_a1_red_prim {p : Rank2Pair} (d : Rank2Datum p) :
    IsMinkowskiReducedIdeal (conjIdeal d.a1) ∧ IsPrimitiveIdeal (conjIdeal d.a1) := by
  obtain ⟨a, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne⟩ :=
    exists_minkowski_reduced_ideal d.c1
  obtain ⟨_, _, _, _, _, _, huniq, _, _, hred, hprim, _⟩ :=
    hne (datum_c1_ne_one d) (datum_c1_ne_inv d)
  have ha_eq : d.a1 = a :=
    huniq d.a1 (ideal_mem_nonZeroDivisors_of_ne_bot d.ha1_prim.1) d.ha1_class d.ha1_red
  rw [ha_eq]
  exact ⟨hred, hprim⟩

/-- The 3-cycle `(2 3 4)` acting on a rank-2 datum: replaces `c₂` by `c₁ c₂` and cycles
indices `(2, 3, 4) ↦ (3, 4, 2)`. -/
private def datumCycle {p : Rank2Pair} (d : Rank2Datum p) : Rank2Datum p where
  c1 := d.c1
  c2 := d.c1 * d.c2
  hc1 := d.hc1
  hc2 := p.H.mul_mem d.hc1 d.hc2
  hH_gen := d.hH_gen.trans (closure_pair_mul_left d.c1 d.c2)
  a1 := d.a1
  a2 := d.a3
  a3 := d.a4
  a4 := d.a2
  ha1_red := d.ha1_red
  ha2_red := d.ha3_red
  ha3_red := d.ha4_red
  ha4_red := d.ha2_red
  ha1_prim := d.ha1_prim
  ha2_prim := d.ha3_prim
  ha3_prim := d.ha4_prim
  ha4_prim := d.ha2_prim
  ha1_class := d.ha1_class
  ha2_class := d.ha3_class
  ha3_class := by
    rw [d.ha4_class, ← _root_.mul_assoc]
    congr 1
    apply inv_eq_of_mul_eq_one_right
    rw [← _root_.sq, ← _root_.pow_succ']
    exact p.pow_three_eq_one d.hc1
  ha4_class := by
    rw [_root_.inv_mul_cancel_left]
    exact d.ha2_class
  y1 := d.y1
  y2 := d.y3
  y3 := d.y4
  y4 := d.y2
  hy1_def := d.hy1_def
  hy2_def := d.hy3_def
  hy3_def := d.hy4_def
  hy4_def := d.hy2_def
  hy1_gt := d.hy1_gt
  hy2_gt := d.hy3_gt
  hy3_gt := d.hy4_gt
  hy4_gt := d.hy2_gt
  hy1_sq := d.hy1_sq
  hy2_sq := d.hy3_sq
  hy3_sq := d.hy4_sq
  hy4_sq := d.hy2_sq
  hy2_le_y1 := d.hy3_le_y1
  hy3_le_y1 := d.hy4_le_y1
  hy4_le_y1 := d.hy2_le_y1
  beta1 := d.beta1
  beta2 := d.beta3
  beta3 := d.beta4
  beta4 := d.beta2
  u1 := d.u1
  u2 := d.u3
  u3 := d.u4
  u4 := d.u2
  v1 := d.v1
  v2 := d.v3
  v3 := d.v4
  v4 := d.v2
  hbeta1_eq := d.hbeta1_eq
  hbeta2_eq := d.hbeta3_eq
  hbeta3_eq := d.hbeta4_eq
  hbeta4_eq := d.hbeta2_eq
  hbeta1_span := by rw [d.hbeta1_span]; ac_rfl
  hbeta2_span := by rw [d.hbeta3_span]; ac_rfl
  hbeta3_span := by rw [d.hbeta4_span]; ac_rfl
  hbeta4_span := d.hbeta2_span
  hbeta1_sign := d.hbeta1_sign
  alpha2 := d.alpha3
  alpha3 := d.alpha4
  alpha4 := d.alpha2
  halpha2_def := by rw [d.halpha3_def]; congr 1 <;> ring
  halpha3_def := by rw [d.halpha4_def]; congr 1 <;> ring
  halpha4_def := d.halpha2_def
  w2 := d.w3
  w3 := d.w4
  w4 := d.w2
  q2 := d.q3
  q3 := d.q4
  q4 := d.q2
  halpha2_eq := d.halpha3_eq
  halpha3_eq := d.halpha4_eq
  halpha4_eq := d.halpha2_eq
  halpha2_span := d.halpha3_span
  halpha3_span := d.halpha4_span
  halpha4_span := d.halpha2_span
  gamma2 := d.gamma3
  gamma3 := d.gamma4
  gamma4 := d.gamma2
  hgamma2_def := d.hgamma3_def
  hgamma3_def := d.hgamma4_def
  hgamma4_def := d.hgamma2_def
  r2 := d.r3
  r3 := d.r4
  r4 := d.r2
  n2 := d.n3
  n3 := d.n4
  n4 := d.n2
  hgamma2_eq := d.hgamma3_eq
  hgamma3_eq := d.hgamma4_eq
  hgamma4_eq := d.hgamma2_eq

/-- The transposition `(3 4)` acting on a rank-2 datum: replaces `(c₁, 𝔞₁)` by `(c₁⁻¹, 𝔞̄₁)`,
sets `(β₂', β₃', β₄') = (β̄₂, β̄₄, β̄₃)`, and swaps indices `3 ↔ 4`. -/
private def datumSwap {p : Rank2Pair} (d : Rank2Datum p) : Rank2Datum p where
  c1 := d.c1⁻¹
  c2 := d.c2
  hc1 := p.H.inv_mem d.hc1
  hc2 := d.hc2
  hH_gen := d.hH_gen.trans (closure_pair_inv_left d.c1 d.c2)
  a1 := conjIdeal d.a1
  a2 := d.a2
  a3 := d.a4
  a4 := d.a3
  ha1_red := (datum_conj_a1_red_prim d).1
  ha2_red := d.ha2_red
  ha3_red := d.ha4_red
  ha4_red := d.ha3_red
  ha1_prim := (datum_conj_a1_red_prim d).2
  ha2_prim := d.ha2_prim
  ha3_prim := d.ha4_prim
  ha4_prim := d.ha3_prim
  ha1_class := by
    rw [(ideal_mul_conj_eq_norm d.ha1_prim.1).2.2.1.2
      (ideal_mem_nonZeroDivisors_of_ne_bot d.ha1_prim.1)
      (ideal_mem_nonZeroDivisors_of_ne_bot (datum_conj_a1_red_prim d).2.1),
      d.ha1_class]
  ha2_class := d.ha2_class
  ha3_class := d.ha4_class
  ha4_class := by rw [_root_.inv_inv]; exact d.ha3_class
  y1 := d.y1
  y2 := d.y2
  y3 := d.y4
  y4 := d.y3
  hy1_def := by
    rw [(ideal_mul_conj_eq_norm d.ha1_prim.1).1.1]
    exact d.hy1_def
  hy2_def := d.hy2_def
  hy3_def := d.hy4_def
  hy4_def := d.hy3_def
  hy1_gt := d.hy1_gt
  hy2_gt := d.hy2_gt
  hy3_gt := d.hy4_gt
  hy4_gt := d.hy3_gt
  hy1_sq := d.hy1_sq
  hy2_sq := d.hy2_sq
  hy3_sq := d.hy4_sq
  hy4_sq := d.hy3_sq
  hy2_le_y1 := d.hy2_le_y1
  hy3_le_y1 := d.hy4_le_y1
  hy4_le_y1 := d.hy3_le_y1
  beta1 := d.beta1
  beta2 := conjAut p.D d.beta2
  beta3 := conjAut p.D d.beta4
  beta4 := conjAut p.D d.beta3
  u1 := d.u1
  u2 := d.u2
  u3 := d.u4
  u4 := d.u3
  v1 := d.v1
  v2 := -d.v2
  v3 := -d.v4
  v4 := -d.v3
  hbeta1_eq := d.hbeta1_eq
  hbeta2_eq := by rw [conjAut_val, d.hbeta2_eq, conj_mkHalf, Int.cast_neg]
  hbeta3_eq := by rw [conjAut_val, d.hbeta4_eq, conj_mkHalf, Int.cast_neg]
  hbeta4_eq := by rw [conjAut_val, d.hbeta3_eq, conj_mkHalf, Int.cast_neg]
  hbeta1_span := by rw [d.hbeta1_span]; ac_rfl
  hbeta2_span := by
    rw [← conjIdeal_span_singleton, d.hbeta2_span]
    simp only [conjIdeal_mul, conjIdeal_conjIdeal]
    ac_rfl
  hbeta3_span := by
    rw [← conjIdeal_span_singleton, d.hbeta4_span]
    simp only [conjIdeal_mul, conjIdeal_conjIdeal]
  hbeta4_span := by
    rw [← conjIdeal_span_singleton, d.hbeta3_span]
    simp only [conjIdeal_mul, conjIdeal_conjIdeal]
  hbeta1_sign := d.hbeta1_sign
  alpha2 := d.alpha2
  alpha3 := d.alpha4
  alpha4 := d.alpha3
  halpha2_def := by
    rw [conjAut_val, conjAut_val, conj_conj, d.halpha2_def]
    congr 1 <;> ring
  halpha3_def := by
    rw [conjAut_val, conjAut_val, conj_conj, d.halpha4_def]
  halpha4_def := by
    rw [conjAut_val, conjAut_val, conj_conj, d.halpha3_def]
  w2 := d.w2
  w3 := d.w4
  w4 := d.w3
  q2 := d.q2
  q3 := d.q4
  q4 := d.q3
  halpha2_eq := d.halpha2_eq
  halpha3_eq := d.halpha4_eq
  halpha4_eq := d.halpha3_eq
  halpha2_span := d.halpha2_span
  halpha3_span := d.halpha4_span
  halpha4_span := d.halpha3_span
  gamma2 := d.gamma2
  gamma3 := d.gamma4
  gamma4 := d.gamma3
  hgamma2_def := d.hgamma2_def
  hgamma3_def := d.hgamma4_def
  hgamma4_def := d.hgamma3_def
  r2 := d.r2
  r3 := d.r4
  r4 := d.r3
  n2 := d.n2
  n3 := d.n4
  n4 := d.n3
  hgamma2_eq := d.hgamma2_eq
  hgamma3_eq := d.hgamma4_eq
  hgamma4_eq := d.hgamma3_eq

private lemma mk_perm_goal {p : Rank2Pair} {d d' : Rank2Datum p} {σ : Equiv.Perm (Fin 3)}
    (hy1 : d'.y1 = d.y1) (hu1 : d'.u1 = d.u1) (hv1 : d'.v1 = d.v1)
    (hq : d'.q2 * d'.q3 * d'.q4 = d.q2 * d.q3 * d.q4)
    (hn : d'.n2 * d'.n3 * d'.n4 = d.n2 * d.n3 * d.n4)
    (hyF : ∀ i : Fin 3, d'.yF i = d.yF (σ i))
    (hwF : ∀ i : Fin 3, d'.wF i = d.wF (σ i))
    (hqF : ∀ i : Fin 3, d'.qF i = d.qF (σ i))
    (hrF : ∀ i : Fin 3, d'.rF i = d.rF (σ i))
    (hnF : ∀ i : Fin 3, d'.nF i = d.nF (σ i)) :
    d'.y1 = d.y1 ∧
    d'.u1 = d.u1 ∧
    d'.v1 = d.v1 ∧
    d'.M1 = d.M1 ∧
    (∀ i : Fin 3, d'.yF i = d.yF (σ i)) ∧
    (∀ i : Fin 3, d'.wF i = d.wF (σ i)) ∧
    (∀ i : Fin 3, d'.qF i = d.qF (σ i)) ∧
    (∀ i : Fin 3, d'.rF i = d.rF (σ i)) ∧
    (∀ i : Fin 3, d'.nF i = d.nF (σ i)) ∧
    (d'.IsNondeg ↔ d.IsNondeg) ∧
    (d'.v1 = 0 ↔ d.v1 = 0) ∧
    (d'.M1 = 0 ↔ d.M1 = 0) ∧
    (d'.n2 * d'.n3 * d'.n4 = 0 ↔ d.n2 * d.n3 * d.n4 = 0) := by
  have hM1 : d'.M1 = d.M1 := by simp only [Rank2Datum.M1, hq, hv1]
  refine ⟨hy1, hu1, hv1, hM1, hyF, hwF, hqF, hrF, hnF, ?_, ?_, ?_, ?_⟩
  · simp only [Rank2Datum.IsNondeg, hv1, hM1, hn]
  · rw [hv1]
  · rw [hM1]
  · rw [hn]

theorem datum_permute_s3 {p : Rank2Pair} (d : Rank2Datum p) (σ : Equiv.Perm (Fin 3)) :
    ∃ d' : Rank2Datum p,
      d'.y1 = d.y1 ∧
      d'.u1 = d.u1 ∧
      d'.v1 = d.v1 ∧
      d'.M1 = d.M1 ∧
      (∀ i : Fin 3, d'.yF i = d.yF (σ i)) ∧
      (∀ i : Fin 3, d'.wF i = d.wF (σ i)) ∧
      (∀ i : Fin 3, d'.qF i = d.qF (σ i)) ∧
      (∀ i : Fin 3, d'.rF i = d.rF (σ i)) ∧
      (∀ i : Fin 3, d'.nF i = d.nF (σ i)) ∧
      (d'.IsNondeg ↔ d.IsNondeg) ∧
      (d'.v1 = 0 ↔ d.v1 = 0) ∧
      (d'.M1 = 0 ↔ d.M1 = 0) ∧
      (d'.n2 * d'.n3 * d'.n4 = 0 ↔ d.n2 * d.n3 * d.n4 = 0) := by
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have hfin : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hfin (σ 0) with h0 | h0 | h0 <;>
    rcases hfin (σ 1) with h1 | h1 | h1 <;>
    rcases hfin (σ 2) with h2 | h2 | h2 <;>
    first
    | exact absurd (h0.trans h1.symm) h01
    | exact absurd (h0.trans h2.symm) h02
    | exact absurd (h1.trans h2.symm) h12
    | skip
  · refine ⟨d, mk_perm_goal rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_⟩ <;>
      (intro i; rcases hfin i with rfl | rfl | rfl <;> simp [h0, h1, h2])
  · refine ⟨datumSwap d, mk_perm_goal rfl rfl rfl
      (by dsimp [datumSwap]; ring) (by dsimp [datumSwap]; ring) ?_ ?_ ?_ ?_ ?_⟩ <;>
      (intro i; rcases hfin i with rfl | rfl | rfl <;> simp [datumSwap, h0, h1, h2])
  · refine ⟨datumSwap (datumCycle d), mk_perm_goal rfl rfl rfl
      (by dsimp [datumSwap, datumCycle]; ring) (by dsimp [datumSwap, datumCycle]; ring)
      ?_ ?_ ?_ ?_ ?_⟩ <;>
      (intro i; rcases hfin i with rfl | rfl | rfl <;> simp [datumSwap, datumCycle, h0, h1, h2])
  · refine ⟨datumCycle d, mk_perm_goal rfl rfl rfl
      (by dsimp [datumCycle]; ring) (by dsimp [datumCycle]; ring) ?_ ?_ ?_ ?_ ?_⟩ <;>
      (intro i; rcases hfin i with rfl | rfl | rfl <;> simp [datumCycle, h0, h1, h2])
  · refine ⟨datumCycle (datumCycle d), mk_perm_goal rfl rfl rfl
      (by dsimp [datumCycle]; ring) (by dsimp [datumCycle]; ring) ?_ ?_ ?_ ?_ ?_⟩ <;>
      (intro i; rcases hfin i with rfl | rfl | rfl <;> simp [datumCycle, h0, h1, h2])
  · refine ⟨datumSwap (datumCycle (datumCycle d)), mk_perm_goal rfl rfl rfl
      (by dsimp [datumSwap, datumCycle]; ring) (by dsimp [datumSwap, datumCycle]; ring)
      ?_ ?_ ?_ ?_ ?_⟩ <;>
      (intro i; rcases hfin i with rfl | rfl | rfl <;> simp [datumSwap, datumCycle, h0, h1, h2])

end Cl3SecondMoment
end
