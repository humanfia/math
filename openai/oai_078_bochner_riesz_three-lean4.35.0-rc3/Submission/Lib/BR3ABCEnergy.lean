/-
Adapted from: here:o119

Finite collision, rounding and scale-profile helpers developed by session x0428. The integer
shift bound reuses BR3PacketFinite's Schur estimate; the rounding errors reuse
BR3ScalarExpansion's real grid error lemma.
-/
import Mathlib
import Submission.Lib.BR3PacketFinite.Schur
import Submission.Lib.BR3ScalarExpansion

namespace Submission.Lib.BR3ABCEnergy


open scoped BigOperators

/-- Bounded integer shifts cost only their number in the quadratic collision sum.
This is the weighted estimate needed when rounded convolution sums differ by
one of finitely many integers. -/
theorem integer_shift_quadratic {I : Type*} [Fintype I]
    (q : I → ℤ) (hq : Function.Injective q) (w : I → ℝ) (M : ℕ) :
    (∑ i, ∑ j, if |q i-q j| ≤ (M : ℤ) then w i*w j else 0) ≤
      (2*(M : ℝ)+1) * ∑ i, (w i)^2 := by
  classical
  have hrow (i : I) : (∑ j, if |q i-q j| ≤ (M : ℤ) then (1 : ℝ) else 0) ≤
      2*(M : ℝ)+1 := by
    simp only [Finset.sum_boole]
    have hcount : (Finset.univ.filter (fun j => |q i-q j| ≤ (M : ℤ))).card ≤ 2*M+1 := by
      calc
        _ ≤ (Finset.Icc (q i-(M : ℤ)) (q i+(M : ℤ))).card := by
          apply Finset.card_le_card_of_injOn q
          · intro j hj
            have h := abs_le.mp (Finset.mem_filter.mp hj).2
            exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
          · exact hq.injOn
        _ = 2*M+1 := by rw [Int.card_Icc]; omega
    exact_mod_cast hcount
  have hcol (j : I) : (∑ i, if |q i-q j| ≤ (M : ℤ) then (1 : ℝ) else 0) ≤
      2*(M : ℝ)+1 := by
    simpa only [abs_sub_comm] using hrow j
  have h := Submission.Lib.BR3PacketFinite.schur_quadratic_le
    (fun i j => if |q i-q j| ≤ (M : ℤ) then (1 : ℝ) else 0) w
    (fun i j => by split_ifs <;> norm_num) hrow hcol
  simpa only [ite_mul, one_mul, zero_mul] using h

/-- Counting a relation between labels amounts to multiplying its fiber populations. -/
theorem pair_relation_card_eq_sum_fibers {X Y : Type*} [DecidableEq Y]
    (P : Finset X) (q : X → Y) (R : Y → Y → Prop) [DecidableRel R] :
    (((P.product P).filter (fun p => R (q p.1) (q p.2))).card : ℝ) =
      ∑ i ∈ P.image q, ∑ j ∈ P.image q,
        if R i j then ((P.filter (fun x => q x = i)).card : ℝ) *
          (P.filter (fun x => q x = j)).card else 0 := by
  classical
  let D := P.image q
  let E := (P.product P).filter (fun p => R (q p.1) (q p.2))
  have hnat : E.card = ∑ i ∈ D, ∑ j ∈ D,
      if R i j then (P.filter (fun x => q x = i)).card *
        (P.filter (fun x => q x = j)).card else 0 := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : X × X => (q p.1,q p.2)) (t := D.product D) (by
        intro p hp
        have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p.1,hp'.1,rfl⟩,
          Finset.mem_image.mpr ⟨p.2,hp'.2,rfl⟩⟩)]
    rw [Finset.product_eq_sprod, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : R i j
    · rw [ite_eq_left hij]
      have heq : E.filter (fun p : X × X => (q p.1,q p.2) = (i,j)) =
          (P.filter (fun x => q x = i)).product (P.filter (fun x => q x = j)) := by
        ext p
        simp only [E, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hp,hp'⟩,_⟩,hpi,hpj⟩
          exact ⟨⟨hp,hpi⟩,⟨hp',hpj⟩⟩
        · rintro ⟨⟨hp,hpi⟩,⟨hp',hpj⟩⟩
          exact ⟨⟨⟨hp,hp'⟩,by simpa only [hpi,hpj] using hij⟩,hpi,hpj⟩
      rw [heq, Finset.product_eq_sprod, Finset.card_product]
    · rw [ite_eq_right hij]
      have heq : E.filter (fun p : X × X => (q p.1,q p.2) = (i,j)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hpE,hpq⟩ := Finset.mem_filter.mp hp
        have hpR := (Finset.mem_filter.mp hpE).2
        have hcoords := Prod.mk.inj hpq
        exact hij (by simpa only [hcoords.1,hcoords.2] using hpR)
      rw [heq, Finset.card_empty]
  exact_mod_cast hnat

/-- Near coincidences of integer labels are controlled by exact coincidences. -/
theorem integer_near_collisions_le {X : Type*} (P : Finset X) (q : X → ℤ) (M : ℕ) :
    (((P.product P).filter (fun p => |q p.1-q p.2| ≤ (M : ℤ))).card : ℝ) ≤
      (2*(M : ℝ)+1) * (((P.product P).filter (fun p => q p.1=q p.2)).card : ℝ) := by
  classical
  let D := P.image q
  let w (i : D) : ℝ := (P.filter (fun x => q x=i.val)).card
  have h := integer_shift_quadratic (fun i : D => i.val) Subtype.val_injective w M
  have hnear := pair_relation_card_eq_sum_fibers P q (fun i j => |i-j| ≤ (M : ℤ))
  have hexact := pair_relation_card_eq_sum_fibers P q (fun i j => i=j)
  have hdiag : ∑ i ∈ D, ∑ j ∈ D,
      (if i=j then ((P.filter (fun x => q x=i)).card : ℝ) *
        (P.filter (fun x => q x=j)).card else 0) =
      ∑ i ∈ D, ((P.filter (fun x => q x=i)).card : ℝ)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.sum_ite_eq, hi, ite_true, pow_two]
  rw [hnear, hexact, hdiag]
  have hweights : (∑ i : D, (w i)^2) =
      ∑ i ∈ D, ((P.filter (fun x => q x=i)).card : ℝ)^2 := by
    exact Finset.sum_coe_sort D (fun i => ((P.filter (fun x => q x=i)).card : ℝ)^2)
  have hpairs : (∑ i : D, ∑ j : D,
      if |i.val-j.val| ≤ (M : ℤ) then w i*w j else 0) =
      ∑ i ∈ D, ∑ j ∈ D, if |i-j| ≤ (M : ℤ) then
        ((P.filter (fun x => q x=i)).card : ℝ) *
          (P.filter (fun x => q x=j)).card else 0 := by
    calc
      _ = ∑ i : D, ∑ j ∈ D, if |i.val-j| ≤ (M : ℤ) then
          ((P.filter (fun x => q x=i.val)).card : ℝ) *
            (P.filter (fun x => q x=j)).card else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_coe_sort D (fun j : ℤ =>
          if |i.val-j| ≤ (M : ℤ) then ((P.filter (fun x => q x=i.val)).card : ℝ) *
            (P.filter (fun x => q x=j)).card else 0)
      _ = _ := Finset.sum_coe_sort D (fun i : ℤ => ∑ j ∈ D,
        if |i-j| ≤ (M : ℤ) then ((P.filter (fun x => q x=i)).card : ℝ) *
          (P.filter (fun x => q x=j)).card else 0)
  rw [hpairs, hweights] at h
  exact h

/-- Rounding both `A` and `cB` is injective if the mesh is below `cδ`. -/
theorem floor_scaled_injective {ρ δ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hscale : ρ ≤ c*δ) (U : Finset ℝ)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|) :
    Set.InjOn (fun x => ⌊c*x/ρ⌋) (U : Set ℝ) := by
  intro x hx y hy hxy
  by_contra hne
  have h := Int.abs_sub_lt_one_of_floor_eq_floor hxy
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hρ, abs_of_pos hc] at h
  have hclose := (div_lt_one hρ).mp h
  have hsep' := mul_le_mul_of_nonneg_left (hsep x hx y hy hne) hc.le
  linarith

/-- Injective scaled rounding preserves the population exactly. -/
theorem floor_scaled_card {ρ δ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hscale : ρ ≤ c*δ) (U : Finset ℝ)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|) :
    (U.image (fun x => ⌊c*x/ρ⌋)).card = U.card := by
  classical
  exact Finset.card_image_iff.mpr (floor_scaled_injective hρ hc hscale U hsep)

/-- Two independently rounded summands have total error less than two mesh widths. -/
theorem rounded_projection_error {ρ : ℝ} (hρ : 0 < ρ) (a b c : ℝ) :
    0 ≤ a+c*b - ρ*((⌊a/ρ⌋ : ℤ) + (⌊c*b/ρ⌋ : ℤ)) ∧
      a+c*b - ρ*((⌊a/ρ⌋ : ℤ) + (⌊c*b/ρ⌋ : ℤ)) < 2*ρ := by
  have ha := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex_error hρ a
  have hb := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realGridIndex_error hρ (c*b)
  change 0 ≤ a - ρ*(⌊a/ρ⌋ : ℤ) ∧ a - ρ*(⌊a/ρ⌋ : ℤ) < ρ at ha
  change 0 ≤ c*b - ρ*(⌊c*b/ρ⌋ : ℤ) ∧ c*b - ρ*(⌊c*b/ρ⌋ : ℤ) < ρ at hb
  constructor <;> nlinarith

/-- Physical near-collisions become bounded shifts of integer convolution sums. -/
theorem rounded_collision_shift_bound {ρ δ : ℝ} (hρ : 0 < ρ)
    (a b a' b' c : ℝ) (hclose : |(a+c*b)-(a'+c*b')| ≤ δ) :
    |((((⌊a/ρ⌋ : ℤ) + ⌊c*b/ρ⌋) - ((⌊a'/ρ⌋ : ℤ) + ⌊c*b'/ρ⌋) : ℤ) : ℝ)| ≤ δ/ρ+2 := by
  have hp := rounded_projection_error hρ a b c
  have hq := rounded_projection_error hρ a' b' c
  have hden : (δ/ρ)*ρ = δ := div_mul_cancel₀ δ hρ.ne'
  have hphysical := abs_le.mp hclose
  push_cast
  rw [abs_le]
  constructor
  · apply (le_of_mul_le_mul_right ?_ hρ)
    nlinarith
  · apply (le_of_mul_le_mul_right ?_ hρ)
    nlinarith


/-- A physical collision count is controlled by the exact integer convolution
energy at a finer mesh, with an explicit bounded-shift factor. -/
theorem rounded_collision_energy_bound {ρ δ : ℝ} (hρ : 0 < ρ)
    (P : Finset (ℝ × ℝ)) (c : ℝ) (M : ℕ) (hM : δ/ρ+2 ≤ (M : ℝ)) :
    (((P.product P).filter (fun p => |(p.1.1+c*p.1.2)-(p.2.1+c*p.2.2)| ≤ δ)).card : ℝ) ≤
      (2*(M : ℝ)+1) * (((P.product P).filter (fun p =>
        (⌊p.1.1/ρ⌋ : ℤ)+⌊c*p.1.2/ρ⌋ = (⌊p.2.1/ρ⌋ : ℤ)+⌊c*p.2.2/ρ⌋)).card : ℝ) := by
  classical
  let q (p : ℝ × ℝ) : ℤ := ⌊p.1/ρ⌋+⌊c*p.2/ρ⌋
  calc
    _ ≤ (((P.product P).filter (fun p => |q p.1-q p.2| ≤ (M : ℤ))).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpP,hpclose⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨hpP,?_⟩
      have h := (rounded_collision_shift_bound hρ p.1.1 p.1.2 p.2.1 p.2.2 c hpclose).trans hM
      change |q p.1-q p.2| ≤ (M : ℤ)
      exact_mod_cast h
    _ ≤ _ := integer_near_collisions_le P q M

/-- Casting an integer interval shorter than the modulus is injective. -/
theorem intCast_injOn_short_interval (m : ℕ) (L : ℤ) :
    Set.InjOn (fun z : ℤ => (z : ZMod m)) (Set.Ico L (L+m)) := by
  intro a ha b hb hab
  obtain ⟨ha0,ham⟩ := ha
  obtain ⟨hb0,hbm⟩ := hb
  have hsub : ((a-L : ℤ) : ZMod m) = ((b-L : ℤ) : ZMod m) := by
    simpa only [Int.cast_sub] using congrArg (fun z : ZMod m => z-(L : ZMod m)) hab
  have hmods := (ZMod.intCast_eq_intCast_iff' (a-L) (b-L) m).mp hsub
  rw [Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at hmods
  omega

/-- No integer-label collisions are lost upon passing to a finite cyclic group. -/
theorem integer_collision_le_cyclic {X : Type*}
    (P : Finset X) (q : X → ℤ) (m : ℕ) :
    ((P.product P).filter (fun p => q p.1=q p.2)).card ≤
      ((P.product P).filter (fun p => (q p.1 : ZMod m)=(q p.2 : ZMod m))).card := by
  classical
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpP,hpq⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hpP,congrArg (fun z : ℤ => (z : ZMod m)) hpq⟩

/-- For labels in one short interval, cyclic and integer collision counts agree. -/
theorem integer_collision_eq_cyclic {X : Type*}
    (P : Finset X) (q : X → ℤ) (m : ℕ) (L : ℤ)
    (hq : ∀ p ∈ P, q p ∈ Set.Ico L (L+m)) :
    ((P.product P).filter (fun p => q p.1=q p.2)).card =
      ((P.product P).filter (fun p => (q p.1 : ZMod m)=(q p.2 : ZMod m))).card := by
  classical
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hp' := Finset.mem_product.mp hp
  exact ⟨fun h => congrArg (fun z : ℤ => (z : ZMod m)) h,
    fun h => intCast_injOn_short_interval m L (hq p.1 hp'.1) (hq p.2 hp'.2) h⟩

open scoped BigOperators

/-- Rounding each summand incurs at most one mesh width per summand. -/
theorem rounded_sum_error {I : Type*} (S : Finset I) {ρ : ℝ} (hρ : 0 < ρ)
    (f : I → ℝ) :
    0 ≤ (∑ i ∈ S, f i) - ρ*((∑ i ∈ S, (⌊f i/ρ⌋ : ℤ)) : ℤ) ∧
      (∑ i ∈ S, f i) - ρ*((∑ i ∈ S, (⌊f i/ρ⌋ : ℤ)) : ℤ) ≤ S.card*ρ := by
  classical
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    simpa only [mul_comm] using Int.sub_floor_div_mul_nonneg (f i) hρ
  · calc
      _ ≤ ∑ i ∈ S, ρ := by
        apply Finset.sum_le_sum
        intro i hi
        exact le_of_lt (by simpa only [mul_comm] using Int.sub_floor_div_mul_lt (f i) hρ)
      _ = _ := by simp

/-- Equal rounded sum labels imply nearby unrounded sums. -/
theorem rounded_sum_collision_bound {I : Type*} (S : Finset I) {ρ : ℝ}
    (hρ : 0 < ρ) (f g : I → ℝ)
    (hfg : (∑ i ∈ S, (⌊f i/ρ⌋ : ℤ)) = ∑ i ∈ S, (⌊g i/ρ⌋ : ℤ)) :
    |(∑ i ∈ S, f i)-(∑ i ∈ S, g i)| ≤ S.card*ρ := by
  have hf := rounded_sum_error S hρ f
  have hg := rounded_sum_error S hρ g
  rw [← hfg] at hg
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Bounded nonnegative summands have rounded sum labels inside a prescribed modulus. -/
theorem rounded_sum_mem_short_interval {I : Type*} (S : Finset I) {ρ : ℝ}
    (hρ : 0 < ρ) (f : I → ℝ) (m : ℕ)
    (hf : ∀ i ∈ S, f i ∈ Set.Icc (0 : ℝ) 1)
    (hm : (S.card : ℝ)/ρ < m) :
    (∑ i ∈ S, (⌊f i/ρ⌋ : ℤ)) ∈ Set.Ico (0 : ℤ) m := by
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    exact Int.floor_nonneg.mpr (div_nonneg (hf i hi).1 hρ.le)
  · have hsum : ∑ i ∈ S, f i ≤ (S.card : ℝ) := by
      calc
        _ ≤ ∑ i ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun i hi => (hf i hi).2)
        _ = _ := by simp
    have h := (rounded_sum_error S hρ f).1
    have hlabel : (((∑ i ∈ S, (⌊f i/ρ⌋ : ℤ)) : ℤ) : ℝ) ≤ (S.card : ℝ)/ρ :=
      (le_div_iff₀ hρ).mpr (by linarith)
    exact_mod_cast hlabel.trans_lt hm

/-- With no wrap around the modulus, a cyclic rounded collision is a physical near-collision. -/
theorem cyclic_rounded_sum_collision_bound {I : Type*} (S : Finset I) {ρ : ℝ}
    (hρ : 0 < ρ) (f g : I → ℝ) (m : ℕ)
    (hf : ∀ i ∈ S, f i ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ i ∈ S, g i ∈ Set.Icc (0 : ℝ) 1)
    (hm : (S.card : ℝ)/ρ < m)
    (hfg : (((∑ i ∈ S, (⌊f i/ρ⌋ : ℤ)) : ℤ) : ZMod m) =
      (((∑ i ∈ S, (⌊g i/ρ⌋ : ℤ)) : ℤ) : ZMod m)) :
    |(∑ i ∈ S, f i)-(∑ i ∈ S, g i)| ≤ S.card*ρ := by
  apply rounded_sum_collision_bound S hρ f g
  apply intCast_injOn_short_interval m 0
    (by simpa only [zero_add] using rounded_sum_mem_short_interval S hρ f m hf hm)
    (by simpa only [zero_add] using rounded_sum_mem_short_interval S hρ g m hg hm)
  exact hfg


/-- The positive part of a scale set up to a given depth. -/
def positivePrefix (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  S.filter (fun j => 0 < j ∧ j ≤ n)

theorem mem_positivePrefix {S : Finset ℕ} {n j : ℕ} :
    j ∈ positivePrefix S n ↔ j ∈ S ∧ 0 < j ∧ j ≤ n := by
  simp only [positivePrefix, Finset.mem_filter]

theorem positivePrefix_zero (S : Finset ℕ) : positivePrefix S 0 = ∅ := by
  ext j
  simp only [mem_positivePrefix, Finset.notMem_empty, iff_false, not_and]
  omega

/-- A prefix changes at an occupied endpoint by exactly that endpoint. -/
theorem positivePrefix_succ_of_mem (S : Finset ℕ) (n : ℕ) (hn : n+1 ∈ S) :
    positivePrefix S (n+1) = insert (n+1) (positivePrefix S n) := by
  ext j
  simp only [mem_positivePrefix, Finset.mem_insert]
  constructor
  · rintro ⟨hj,hj0,hjn⟩
    by_cases heq : j=n+1
    · exact Or.inl heq
    · exact Or.inr ⟨hj,hj0,by omega⟩
  · rintro (rfl | ⟨hj,hj0,hjn⟩)
    · exact ⟨hn,by omega,le_rfl⟩
    · exact ⟨hj,hj0,by omega⟩

/-- The new tail of a sumset contains a translate of every short initial segment. -/
theorem positivePrefix_add_tail (S T U : Finset ℕ)
    (hadd : ∀ s ∈ S, ∀ t ∈ T, s+t ∈ U) (m n : ℕ) (hm : m ∈ S) (hmn : m ≤ n) :
    (positivePrefix U m).card + (positivePrefix T (n-m)).card ≤
      (positivePrefix U n).card := by
  let D := (positivePrefix T (n-m)).image (fun t => m+t)
  have hDcard : D.card = (positivePrefix T (n-m)).card :=
    Finset.card_image_iff.mpr (fun a ha b hb hab => Nat.add_left_cancel hab)
  have hdis : Disjoint (positivePrefix U m) D := by
    apply Finset.disjoint_left.mpr
    intro j hj hjD
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hjD
    have ht0 := (mem_positivePrefix.mp ht).2.1
    have hjm := (mem_positivePrefix.mp hj).2.2
    omega
  have hsub : positivePrefix U m ∪ D ⊆ positivePrefix U n := by
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨hjU,hj0,hjm⟩ := mem_positivePrefix.mp hj
      exact mem_positivePrefix.mpr ⟨hjU,hj0,hjm.trans hmn⟩
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨htT,ht0,htn⟩ := mem_positivePrefix.mp ht
      exact mem_positivePrefix.mpr ⟨hadd m hm t htT,by omega,by omega⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,hDcard] at h
  exact h

/-- Finite Schnirelmann's elementary inequality, with the first population kept explicit.
Mann's stronger additive-density bound is not asserted here. -/
theorem schnirelmann_prefix_lower (S T U : Finset ℕ)
    (hS0 : 0 ∈ S) (hT0 : 0 ∈ T)
    (hadd : ∀ s ∈ S, ∀ t ∈ T, s+t ∈ U)
    (β : ℝ) (n : ℕ)
    (hT : ∀ k : ℕ, k ≤ n → β*k ≤ ((positivePrefix T k).card : ℝ)) :
    (1-β)*(positivePrefix S n).card + β*n ≤ (positivePrefix U n).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [positivePrefix_zero, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero, le_refl]
    | succ n =>
      by_cases hnS : n+1 ∈ S
      · have hnU : n+1 ∈ U := by simpa only [Nat.add_zero] using hadd (n+1) hnS 0 hT0
        have hi := ih n (by omega) (fun k hk => hT k (by omega))
        rw [positivePrefix_succ_of_mem S n hnS, positivePrefix_succ_of_mem U n hnU,
          Finset.card_insert_of_notMem (by simp only [mem_positivePrefix]; omega),
          Finset.card_insert_of_notMem (by simp only [mem_positivePrefix]; omega)]
        push_cast
        linarith
      · let V := S.filter (fun s => s ≤ n+1)
        have hV : V.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨hS0,by omega⟩⟩
        let m := V.max' hV
        have hmV : m ∈ V := Finset.max'_mem V hV
        have hmS : m ∈ S := (Finset.mem_filter.mp hmV).1
        have hmn : m ≤ n := by
          have hmn1 := (Finset.mem_filter.mp hmV).2
          have hmne : m ≠ n+1 := by intro h; exact hnS (h ▸ hmS)
          omega
        have hpre : positivePrefix S (n+1) = positivePrefix S m := by
          ext j
          simp only [mem_positivePrefix]
          constructor
          · rintro ⟨hjS,hj0,hjn⟩
            exact ⟨hjS,hj0,Finset.le_max' V j (Finset.mem_filter.mpr ⟨hjS,hjn⟩)⟩
          · rintro ⟨hjS,hj0,hjm⟩
            exact ⟨hjS,hj0,by omega⟩
        have hi := ih m (by omega) (fun k hk => hT k (by omega))
        have htail := positivePrefix_add_tail S T U hadd m (n+1) hmS (by omega)
        have hTtail := hT (n+1-m) (by omega)
        rw [hpre]
        have hcast : ((n+1-m : ℕ) : ℝ) = (n : ℝ)+1-m := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        have htailR : ((positivePrefix U m).card : ℝ) +
            (positivePrefix T (n+1-m)).card ≤ (positivePrefix U (n+1)).card := by
          exact_mod_cast htail
        rw [hcast] at hTtail
        push_cast
        nlinarith

/-- The elementary two-density lower bound for a finite truncated sumset. -/
theorem schnirelmann_density_lower (S T U : Finset ℕ)
    (hS0 : 0 ∈ S) (hT0 : 0 ∈ T)
    (hadd : ∀ s ∈ S, ∀ t ∈ T, s+t ∈ U)
    (α β : ℝ) (hβ : β ≤ 1) (n : ℕ)
    (hS : α*n ≤ ((positivePrefix S n).card : ℝ))
    (hT : ∀ k : ℕ, k ≤ n → β*k ≤ ((positivePrefix T k).card : ℝ)) :
    (α+β-α*β)*n ≤ (positivePrefix U n).card := by
  have hgrowth := schnirelmann_prefix_lower S T U hS0 hT0 hadd β n hT
  have hmono := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ 1-β)
  nlinarith

/-- Moving the origin to a minimum of the prefix deficit removes a global error.
The new origin is early whenever the requested slope is strictly smaller. -/
theorem exists_prefix_origin (f : ℕ → ℝ) (n : ℕ) (hf0 : f 0 = 0)
    (α β E : ℝ) (hf : ∀ k : ℕ, k ≤ n → α*k-E ≤ f k) :
    ∃ j : ℕ, j ≤ n ∧ (α-β)*j ≤ E ∧
      ∀ k : ℕ, j+k ≤ n → β*k ≤ f (j+k)-f j := by
  classical
  obtain ⟨j,hj,hmin⟩ := (Finset.range (n+1)).exists_min_image
    (fun k : ℕ => f k-β*k) (by simp)
  have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
  have hmin0 := hmin 0 (by simp)
  have hfj := hf j hjn
  simp only [hf0, Nat.cast_zero, mul_zero, sub_zero] at hmin0
  refine ⟨j,hjn,by nlinarith,?_⟩
  intro k hk
  have h := hmin (j+k) (Finset.mem_range.mpr (by omega))
  push_cast at h
  nlinarith

/-- An error `E` in prefix growth costs at most `E/tau` initial scales. -/
theorem exists_prefix_origin_with_loss (f : ℕ → ℝ) (n : ℕ) (hf0 : f 0 = 0)
    (α E τ : ℝ) (hτ : 0 < τ) (hf : ∀ k : ℕ, k ≤ n → α*k-E ≤ f k) :
    ∃ j : ℕ, j ≤ n ∧ (j : ℝ) ≤ E/τ ∧
      ∀ k : ℕ, j+k ≤ n → (α-τ)*k ≤ f (j+k)-f j := by
  obtain ⟨j,hjn,hj,hgrowth⟩ := exists_prefix_origin f n hf0 α (α-τ) E hf
  refine ⟨j,hjn,(le_div_iff₀ hτ).mpr ?_,hgrowth⟩
  nlinarith

/-- Translate the scales strictly after the chosen origin to positive scale labels. -/
def shiftAfter (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  (S.filter (fun s => j < s)).image (fun s => s-j)

/-- Translating a tail preserves its prefix populations exactly. -/
theorem positivePrefix_shiftAfter_card (S : Finset ℕ) (j k : ℕ) :
    (positivePrefix (shiftAfter S j) k).card + (positivePrefix S j).card =
      (positivePrefix S (j+k)).card := by
  let D := S.filter (fun s => j < s ∧ s ≤ j+k)
  have himage : D.image (fun s => s-j) = positivePrefix (shiftAfter S j) k := by
    ext x
    simp only [D, Finset.mem_image, Finset.mem_filter, mem_positivePrefix, shiftAfter]
    constructor
    · rintro ⟨s,⟨hsS,hjs,hsk⟩,rfl⟩
      exact ⟨⟨s,⟨hsS,hjs⟩,rfl⟩,by omega,by omega⟩
    · rintro ⟨⟨s,⟨hsS,hjs⟩,rfl⟩,hx0,hxk⟩
      exact ⟨s,⟨hsS,hjs,by omega⟩,rfl⟩
  have hDcard : (D.image (fun s => s-j)).card = D.card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb hab
    change a-j=b-j at hab
    have hja := (Finset.mem_filter.mp ha).2.1
    have hjb := (Finset.mem_filter.mp hb).2.1
    omega
  have hdis : Disjoint (positivePrefix S j) D := by
    apply Finset.disjoint_left.mpr
    intro s hs hsD
    have hsj := (mem_positivePrefix.mp hs).2.2
    have hjs := (Finset.mem_filter.mp hsD).2.1
    omega
  have hpartition : positivePrefix S (j+k) = positivePrefix S j ∪ D := by
    ext s
    simp only [mem_positivePrefix, Finset.mem_union, D, Finset.mem_filter]
    constructor
    · rintro ⟨hsS,hs0,hsk⟩
      by_cases hsj : s ≤ j
      · exact Or.inl ⟨hsS,hs0,hsj⟩
      · exact Or.inr ⟨hsS,by omega,hsk⟩
    · rintro (⟨hsS,hs0,hsj⟩ | ⟨hsS,hjs,hsk⟩)
      · exact ⟨hsS,hs0,by omega⟩
      · exact ⟨hsS,by omega,hsk⟩
  rw [hpartition, Finset.card_union_of_disjoint hdis, ← himage, hDcard]
  omega

/-- Prefix count errors can be removed after discarding a short initial segment. -/
theorem exists_shifted_prefix_density (S : Finset ℕ) (n : ℕ)
    (α E τ : ℝ) (hτ : 0 < τ)
    (hS : ∀ k : ℕ, k ≤ n → α*k-E ≤ ((positivePrefix S k).card : ℝ)) :
    ∃ j : ℕ, j ≤ n ∧ (j : ℝ) ≤ E/τ ∧
      ∀ k : ℕ, j+k ≤ n → (α-τ)*k ≤ ((positivePrefix (shiftAfter S j) k).card : ℝ) := by
  obtain ⟨j,hjn,hj,hgrowth⟩ := exists_prefix_origin_with_loss
    (fun k => (positivePrefix S k).card) n (by simp only [positivePrefix_zero, Finset.card_empty, Nat.cast_zero]) α E τ hτ hS
  refine ⟨j,hjn,hj,?_⟩
  intro k hk
  have h := hgrowth k hk
  have hcard : ((positivePrefix (shiftAfter S j) k).card : ℝ) +
      (positivePrefix S j).card = (positivePrefix S (j+k)).card := by
    exact_mod_cast positivePrefix_shiftAfter_card S j k
  linarith


/-- Two prefix populations whose sum is at least the depth force that depth
into their sumset. Both zero anchors are needed at the endpoint. -/
theorem mem_sumset_of_prefix_cards (S T U : Finset ℕ)
    (hS0 : 0 ∈ S) (hT0 : 0 ∈ T)
    (hadd : ∀ s ∈ S, ∀ t ∈ T, s+t ∈ U)
    (k : ℕ) (hk : 0 < k)
    (hcards : k ≤ (positivePrefix S k).card+(positivePrefix T k).card) : k ∈ U := by
  by_contra hkU
  have hkS : k ∉ S := by
    intro h
    exact hkU (by simpa only [Nat.add_zero] using hadd k h 0 hT0)
  let A := insert 0 (positivePrefix S k)
  let B := (positivePrefix T k).image (fun t => k-t)
  have hAcard : A.card = (positivePrefix S k).card+1 := by
    apply Finset.card_insert_of_notMem
    simp only [mem_positivePrefix]
    omega
  have hBcard : B.card = (positivePrefix T k).card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb hab
    change k-a=k-b at hab
    have hak := (mem_positivePrefix.mp ha).2.2
    have hbk := (mem_positivePrefix.mp hb).2.2
    omega
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro s hs hsB
    have hsS : s ∈ S := by
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hS0
      · exact (mem_positivePrefix.mp hs).1
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hsB
    obtain ⟨htT,ht0,htk⟩ := mem_positivePrefix.mp ht
    have h := hadd (k-t) hsS t htT
    exact hkU (by simpa only [Nat.sub_add_cancel htk] using h)
  have hsub : A ∪ B ⊆ Finset.range k := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · exact Finset.mem_range.mpr hk
      · obtain ⟨hsS,hs0,hsk⟩ := mem_positivePrefix.mp hs
        have hsne : s ≠ k := by intro h; exact hkS (h ▸ hsS)
        exact Finset.mem_range.mpr (by omega)
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
      have ht0 := (mem_positivePrefix.mp ht).2.1
      exact Finset.mem_range.mpr (by omega)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,hAcard,hBcard,Finset.card_range] at h
  omega

/-- The saturated case of Mann's density bound follows directly by pigeonhole. -/
theorem positivePrefix_full_of_density_sum (S T U : Finset ℕ)
    (hS0 : 0 ∈ S) (hT0 : 0 ∈ T)
    (hadd : ∀ s ∈ S, ∀ t ∈ T, s+t ∈ U)
    (α β : ℝ) (hαβ : 1 ≤ α+β) (n : ℕ)
    (hS : ∀ k : ℕ, k ≤ n → α*k ≤ ((positivePrefix S k).card : ℝ))
    (hT : ∀ k : ℕ, k ≤ n → β*k ≤ ((positivePrefix T k).card : ℝ)) :
    positivePrefix U n = Finset.Ioc 0 n := by
  ext k
  constructor
  · intro hk
    exact Finset.mem_Ioc.mpr (mem_positivePrefix.mp hk).2
  · intro hk
    obtain ⟨hk0,hkn⟩ := Finset.mem_Ioc.mp hk
    refine mem_positivePrefix.mpr ⟨?_,hk0,hkn⟩
    apply mem_sumset_of_prefix_cards S T U hS0 hT0 hadd k hk0
    have hS' := hS k hkn
    have hT' := hT k hkn
    have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hc : (k : ℝ) ≤ (positivePrefix S k).card+(positivePrefix T k).card := by
      nlinarith
    exact_mod_cast hc


open scoped BigOperators Pointwise

/-- Expand a set of block labels into all their bit positions. -/
def blockBits (D : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun k => Finset.Ico (D*k) (D*(k+1)))

/-- Full blocks have exactly their expected total length. -/
theorem blockBits_card (D : ℕ) (S : Finset ℕ) : (blockBits D S).card = D*S.card := by
  have hdis : (S : Set ℕ).PairwiseDisjoint
      (fun k => Finset.Ico (D*k) (D*(k+1))) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    obtain ⟨hax,hxa⟩ := Finset.mem_Ico.mp hxa
    obtain ⟨hbx,hxb⟩ := Finset.mem_Ico.mp hxb
    rcases lt_or_gt_of_ne hab with hab | hba
    · have h : D*(a+1) ≤ D*b := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hab)
      exact (not_lt_of_ge (h.trans hbx)) hxa
    · have h : D*(b+1) ≤ D*a := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hba)
      exact (not_lt_of_ge (h.trans hax)) hxb
  rw [blockBits, Finset.card_biUnion hdis]
  calc
    _ = ∑ _k ∈ S, D := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.card_Ico, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]
    _ = _ := by simp [Nat.mul_comm]

/-- Extending every block by L bit positions costs at most L per block. -/
theorem blockBits_thickening_card (D L : ℕ) (S : Finset ℕ) :
    ((blockBits D S)+Finset.range (L+1)).card ≤ (blockBits D S).card+L*S.card := by
  let T := S.biUnion (fun k => Finset.Ico (D*k) (D*(k+1)+L))
  have hsub : (blockBits D S)+Finset.range (L+1) ⊆ T := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨k,hk,ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hka,hak⟩ := Finset.mem_Ico.mp ha
    have hbL := Finset.mem_range.mp hb
    exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩
  calc
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ S, (Finset.Ico (D*k) (D*(k+1)+L)).card := Finset.card_biUnion_le
    _ = (D+L)*S.card := by
      calc
        _ = ∑ _k ∈ S, (D+L) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Nat.card_Ico, Nat.mul_add, Nat.mul_one]
          omega
        _ = _ := by simp [Nat.mul_comm]
    _ = _ := by rw [blockBits_card]; ring

/-- Fixed-width thickening has an arbitrarily small normalized cost for long blocks. -/
theorem blockBits_thickening_budget (D L n : ℕ) (S : Finset ℕ) (hSn : S ⊆ Finset.range n)
    {a ε : ℝ} (hcard : ((blockBits D S).card : ℝ) ≤ a*D*n)
    (hL : (L : ℝ) ≤ ε*D) :
    (((blockBits D S)+Finset.range (L+1)).card : ℝ) ≤ (a+ε)*D*n := by
  have hSncard : S.card ≤ n := (Finset.card_le_card hSn).trans_eq (Finset.card_range n)
  have hthick : (((blockBits D S)+Finset.range (L+1)).card : ℝ) ≤
      (blockBits D S).card+(L : ℝ)*S.card := by
    exact_mod_cast blockBits_thickening_card D L S
  have hsmall : (L : ℝ)*S.card ≤ (L : ℝ)*n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hSncard) (Nat.cast_nonneg _)
  have hbudget := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  nlinarith


end Submission.Lib.BR3ABCEnergy
