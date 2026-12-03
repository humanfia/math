import Mathlib

open Set Nat

noncomputable section

private def putnam_2007_a5_fixedVectorGenerator (G : Type*) [Group G] {p : ℕ}
    (v : {v : Equiv.Perm.vectorsProdEqOne G p //
      Equiv.Perm.VectorsProdEqOne.rotate v 1 = v}) : G :=
  Classical.choose <| List.rotate_one_eq_self_iff_eq_replicate.mp <| by
    exact Subtype.ext_iff.mp (Subtype.ext_iff.mp v.2)

private lemma putnam_2007_a5_fixedVector_eq_replicate_generator (G : Type*) [Group G]
    {p : ℕ}
    (v : {v : Equiv.Perm.vectorsProdEqOne G p //
      Equiv.Perm.VectorsProdEqOne.rotate v 1 = v}) :
    v.1.1.1 = List.replicate p (putnam_2007_a5_fixedVectorGenerator G v) := by
  have h := Classical.choose_spec <| List.rotate_one_eq_self_iff_eq_replicate.mp <| by
    exact Subtype.ext_iff.mp (Subtype.ext_iff.mp v.2)
  simpa [putnam_2007_a5_fixedVectorGenerator, v.1.1.2] using h

private def putnam_2007_a5_rootToFixedVector (G : Type*) [Group G] {p : ℕ}
    (x : {x : G // x ^ p = 1}) :
    {v : Equiv.Perm.vectorsProdEqOne G p // Equiv.Perm.VectorsProdEqOne.rotate v 1 = v} := by
  let v : Equiv.Perm.vectorsProdEqOne G p :=
    ⟨List.Vector.replicate p x.1, by
      rw [Equiv.Perm.VectorsProdEqOne.mem_iff]
      change (List.replicate p x.1).prod = (1 : G)
      simpa [List.prod_replicate] using x.2⟩
  refine ⟨v, ?_⟩
  exact Subtype.ext (Subtype.ext (List.rotate_replicate x.1 p 1))

private def putnam_2007_a5_fixedVectorToRoot (G : Type*) [Group G] {p : ℕ}
    (v : {v : Equiv.Perm.vectorsProdEqOne G p //
      Equiv.Perm.VectorsProdEqOne.rotate v 1 = v}) : {x : G // x ^ p = 1} := by
  refine ⟨putnam_2007_a5_fixedVectorGenerator G v, ?_⟩
  have hprod : (List.replicate p (putnam_2007_a5_fixedVectorGenerator G v)).prod = (1 : G) := by
    rw [← putnam_2007_a5_fixedVector_eq_replicate_generator G v]
    exact v.1.2
  simpa [List.prod_replicate] using hprod

private def putnam_2007_a5_fixedVectorsEquivRoots (G : Type*) [Group G] {p : ℕ}
    (hp : Nat.Prime p) :
    {v : Equiv.Perm.vectorsProdEqOne G p // Equiv.Perm.VectorsProdEqOne.rotate v 1 = v} ≃
      {x : G // x ^ p = 1} where
  toFun := putnam_2007_a5_fixedVectorToRoot G
  invFun := putnam_2007_a5_rootToFixedVector G
  left_inv := by
    intro v
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact (putnam_2007_a5_fixedVector_eq_replicate_generator G v).symm
  right_inv := by
    intro x
    apply Subtype.ext
    have hspec := putnam_2007_a5_fixedVector_eq_replicate_generator G
      (putnam_2007_a5_rootToFixedVector G x)
    have hrep : List.replicate p x.1 =
        List.replicate p (putnam_2007_a5_fixedVectorGenerator G
          (putnam_2007_a5_rootToFixedVector G x)) := hspec
    exact (List.replicate_right_injective hp.ne_zero hrep).symm

private lemma putnam_2007_a5_roots_card_dvd_prime_of_dvd_card
    (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ Fintype.card G) :
    p ∣ (Finset.univ.filter (fun x : G => x ^ p = 1)).card := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_pred_ne : p - 1 ≠ 0 := mt tsub_eq_zero_iff_le.mp (not_le_of_gt hp.one_lt)
  have Scard : p ∣ Fintype.card (Equiv.Perm.vectorsProdEqOne G p) := by
    calc
      p ∣ Fintype.card G ^ (p - 1) := hdvd.trans (dvd_pow (dvd_refl _) hp_pred_ne)
      _ = Fintype.card (Equiv.Perm.vectorsProdEqOne G p) :=
        (Equiv.Perm.VectorsProdEqOne.card G p).symm
  let f : ℕ → Equiv.Perm.vectorsProdEqOne G p → Equiv.Perm.vectorsProdEqOne G p := fun k v =>
    Equiv.Perm.VectorsProdEqOne.rotate v k
  have hf1 : ∀ v, f 0 v = v := Equiv.Perm.VectorsProdEqOne.rotate_zero
  have hf2 : ∀ j k v, f k (f j v) = f (j + k) v := fun j k v =>
    Equiv.Perm.VectorsProdEqOne.rotate_rotate v j k
  have hf3 : ∀ v, f p v = v := Equiv.Perm.VectorsProdEqOne.rotate_length
  let σ : Equiv.Perm (Equiv.Perm.vectorsProdEqOne G p) :=
    Equiv.mk (f 1) (f (p - 1))
      (fun _ => by rw [hf2, add_tsub_cancel_of_le hp.one_lt.le, hf3])
      (fun _ => by rw [hf2, tsub_add_cancel_of_le hp.one_lt.le, hf3])
  have hσpowPerm : σ ^ p ^ 1 = 1 := by
    have hσ : ∀ k v, (σ ^ k) v = f k v := fun k =>
      Nat.rec (fun v => (hf1 v).symm) (fun k hk v => by
        rw [pow_succ, Equiv.Perm.mul_apply, hk (σ v), Nat.succ_eq_one_add, ← hf2 1 k]
        simp only [σ, Equiv.coe_fn_mk]) k
    exact Equiv.Perm.ext fun v => by rw [pow_one, hσ, hf3, Equiv.Perm.one_apply]
  have hcompl_mod := Equiv.Perm.card_compl_support_modEq
    (σ := σ) (p := p) (n := 1) hσpowPerm
  have hcompl_dvd : p ∣ σ.supportᶜ.card := by
    exact Nat.modEq_zero_iff_dvd.mp (hcompl_mod.trans (Nat.modEq_zero_iff_dvd.mpr Scard))
  let RotFixed := {v : Equiv.Perm.vectorsProdEqOne G p // Equiv.Perm.VectorsProdEqOne.rotate v 1 = v}
  have hsupport_card_eq_rot : σ.supportᶜ.card = Fintype.card RotFixed := by
    rw [← Fintype.card_coe (σ.supportᶜ)]
    apply Fintype.card_congr
    refine
      { toFun := fun v => ⟨v.1, ?_⟩
        invFun := fun v => ⟨v.1, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · have hvnot : v.1 ∉ σ.support := Finset.mem_compl.mp v.2
      have hvfix : σ v.1 = v.1 := not_not.mp (by simpa [Equiv.Perm.mem_support] using hvnot)
      simpa [σ, f] using hvfix
    · rw [Finset.mem_compl, Equiv.Perm.mem_support]
      exact fun hne => hne (by simpa [σ, f] using v.2)
    · intro v
      rfl
    · intro v
      rfl
  have hrot_card_eq_roots :
      Fintype.card RotFixed = Fintype.card {x : G // x ^ p = 1} :=
    Fintype.card_congr (putnam_2007_a5_fixedVectorsEquivRoots G hp)
  have hsubtype_card :
      Fintype.card {x : G // x ^ p = 1} =
        (Finset.univ.filter (fun x : G => x ^ p = 1)).card := by
    simpa using (Fintype.card_subtype (fun x : G => x ^ p = 1))
  rw [hsupport_card_eq_rot, hrot_card_eq_roots, hsubtype_card] at hcompl_dvd
  exact hcompl_dvd

private lemma putnam_2007_a5_roots_card_eq_order_card_add_one
    (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : Nat.Prime p) :
    (Finset.univ.filter (fun x : G => x ^ p = 1)).card =
      (Finset.univ.filter (fun x : G => orderOf x = p)).card + 1 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let R : Finset G := Finset.univ.filter (fun x : G => x ^ p = 1)
  let S : Finset G := Finset.univ.filter (fun x : G => orderOf x = p)
  have hR : R = insert 1 S := by
    ext x
    by_cases hx1 : x = 1
    · subst hx1
      simp [R, S, Ne.symm hp.ne_one]
    · have hxiff : x ^ p = 1 ↔ orderOf x = p := by
        constructor
        · intro hx
          exact orderOf_eq_prime hx hx1
        · intro hx
          rw [← orderOf_dvd_iff_pow_eq_one, hx]
      simp [R, S, hxiff, hx1]
  have hnot : (1 : G) ∉ S := by
    simp [S, Ne.symm hp.ne_one]
  change R.card = S.card + 1
  rw [hR, Finset.card_insert_of_notMem hnot]

private lemma putnam_2007_a5_encard_order_eq_filter_card
    (G : Type*) [Group G] [Fintype G] (p n : ℕ)
    (hn : n = ({g : G | orderOf g = p} : Set G).encard) :
    n = (Finset.univ.filter (fun g : G => orderOf g = p)).card := by
  classical
  have henc : (n : ENat) = ({g : G | orderOf g = p} : Set G).encard := hn
  rw [Set.encard_eq_coe_toFinset_card] at henc
  rw [Set.toFinset_setOf] at henc
  exact ENat.coe_inj.mp henc

/--
Suppose that a finite group has exactly $n$ elements of order $p$, where $p$ is a prime. Prove that either $n = 0$ or $p$ divides $n+1$.
-/
theorem putnam_2007_a5
(G : Type*) [Group G] [Fintype G]
(p n : ℕ)
(hp : Nat.Prime p)
(hn : n = {g : G | orderOf g = p}.encard)
: n = 0 ∨ p ∣ (n + 1) :=
by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hncard := putnam_2007_a5_encard_order_eq_filter_card G p n hn
  by_cases hzero : (Finset.univ.filter (fun g : G => orderOf g = p)).card = 0
  · left
    exact hncard.trans hzero
  · right
    have hnonempty : (Finset.univ.filter (fun g : G => orderOf g = p)).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
    rcases hnonempty with ⟨g, hgmem⟩
    have hg_order : orderOf g = p := by simpa using hgmem
    have hdvd_card : p ∣ Fintype.card G := by
      rw [← hg_order]
      exact orderOf_dvd_card (x := g)
    have hroot_dvd := putnam_2007_a5_roots_card_dvd_prime_of_dvd_card G hp hdvd_card
    have hroot_card := putnam_2007_a5_roots_card_eq_order_card_add_one G hp
    have htarget : p ∣ (Finset.univ.filter (fun g : G => orderOf g = p)).card + 1 := by
      rw [← hroot_card]
      exact hroot_dvd
    rwa [← hncard] at htarget
