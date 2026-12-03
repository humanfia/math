/- Adapted from: here:o161

Promoted from this tree's accepted o011, `Submission/Obl/br3_rw_regularize/Combinatorics.lean`,
for the retained two-sided regularization used by o161 and o168.
-/

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace Submission.Lib.BR3TwoSided.Tree

open Finset

variable {α β : Type*}
variable [DecidableEq α] [DecidableEq β]

/-- A largest nonempty fiber retains at least the reciprocal of the number of fibers. -/
theorem large_fiber (s : Finset α) (f : α → β) (hs : s.Nonempty) :
    ∃ a ∈ s, s.card ≤ (s.image f).card * (s.filter (fun x => f x = f a)).card := by
  classical
  obtain ⟨y, hy, hmax⟩ := (s.image f).exists_max_image
    (fun y => (s.filter (fun x => f x = y)).card) (hs.image f)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  refine ⟨a, ha, ?_⟩
  calc
    s.card = ∑ y ∈ s.image f, (s.filter (fun x => f x = y)).card :=
      card_eq_sum_card_image f s
    _ ≤ ∑ _y ∈ s.image f, (s.filter (fun x => f x = f a)).card :=
      sum_le_sum hmax
    _ = _ := by simp

/-- Truncate all nonempty fibers to one specified positive size. -/
theorem equal_fiber_subset (s : Finset α) (f : α → β) (r : ℕ)
    (hs : s.Nonempty) (hr : 0 < r)
    (hsize : ∀ y ∈ s.image f,
      r ≤ (s.filter (fun x => f x = y)).card ∧
        (s.filter (fun x => f x = y)).card ≤ 2 * r) :
    ∃ t : Finset α, t ⊆ s ∧ t.Nonempty ∧ s.card ≤ 2 * t.card ∧
      ∀ x ∈ t, (t.filter (fun z => f z = f x)).card = r := by
  classical
  have hex : ∀ y ∈ s.image f, ∃ u ⊆ s.filter (fun x => f x = y), u.card = r :=
    fun y hy => exists_subset_card_eq (hsize y hy).1
  choose u hu hcard using hex
  let v : β → Finset α := fun y => if hy : y ∈ s.image f then u y hy else ∅
  have hv (y : β) (hy : y ∈ s.image f) :
      v y ⊆ s.filter (fun x => f x = y) ∧ (v y).card = r := by
    simp only [v, dite_eq_left hy]
    exact ⟨hu y hy, hcard y hy⟩
  let t := (s.image f).biUnion v
  have hsub : t ⊆ s := by
    intro x hx
    obtain ⟨y, hy, hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp ((hv y hy).1 hx)).1
  have hfiber (y : β) (hy : y ∈ s.image f) :
      t.filter (fun x => f x = y) = v y := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxt, hxy⟩ := mem_filter.mp hx
      obtain ⟨z, hz, hxz⟩ := mem_biUnion.mp hxt
      have hxz' := (mem_filter.mp ((hv z hz).1 hxz)).2
      have : z = y := hxz'.symm.trans hxy
      simpa only [this] using hxz
    · intro hx
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y, hy, hx⟩,
        (mem_filter.mp ((hv y hy).1 hx)).2⟩
  have htcard : t.card = (s.image f).card * r := by
    rw [card_eq_sum_card_fiberwise (t := s.image f)
      (fun x hx => mem_image_of_mem f (hsub hx))]
    calc
      _ = ∑ _y ∈ s.image f, r := sum_congr rfl (fun y hy => by rw [hfiber y hy, (hv y hy).2])
      _ = _ := by simp
  have hnon : t.Nonempty := by
    apply card_pos.mp
    rw [htcard]
    exact Nat.mul_pos (card_pos.mpr (hs.image f)) hr
  refine ⟨t, hsub, hnon, ?_, ?_⟩
  · calc
      s.card = ∑ y ∈ s.image f, (s.filter (fun x => f x = y)).card :=
        card_eq_sum_card_image f s
      _ ≤ ∑ _y ∈ s.image f, 2 * r := sum_le_sum (fun y hy => (hsize y hy).2)
      _ = 2 * t.card := by simp only [sum_const, smul_eq_mul, htcard]; ac_rfl
  · intro x hx
    rw [hfiber (f x) (mem_image_of_mem f (hsub hx))]
    exact (hv (f x) (mem_image_of_mem f (hsub hx))).2

/-- Dyadic pigeonholing followed by exact truncation of the fibers. -/
theorem prune_fibers (s : Finset α) (f : α → β) (D : ℕ) (hs : s.Nonempty)
    (hbound : ∀ x ∈ s, (s.filter (fun z => f z = f x)).card ≤ 2 ^ D) :
    ∃ (t : Finset α) (j : Fin (D + 1)), t ⊆ s ∧ t.Nonempty ∧
      s.card ≤ (2 * (D + 1)) * t.card ∧
      ∀ x ∈ t, (t.filter (fun z => f z = f x)).card = 2 ^ j.val := by
  classical
  let bucket : α → ℕ := fun x => Nat.log 2 (s.filter (fun z => f z = f x)).card
  have hb (x : α) (hx : x ∈ s) : bucket x ≤ D := by
    calc
      bucket x ≤ Nat.log 2 (2 ^ D) := Nat.log_mono_right (hbound x hx)
      _ = D := Nat.log_pow (by decide) D
  obtain ⟨a, ha, hlarge⟩ := large_fiber s bucket hs
  let j : Fin (D + 1) := ⟨bucket a, Nat.lt_succ_of_le (hb a ha)⟩
  let v := s.filter (fun x => bucket x = bucket a)
  have hvsub : v ⊆ s := filter_subset _ _
  have hvnon : v.Nonempty := ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hbcard : (s.image bucket).card ≤ D + 1 := by
    calc
      (s.image bucket).card ≤ (range (D + 1)).card := card_le_card (by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact mem_range.mpr (Nat.lt_succ_of_le (hb x hx)))
      _ = D + 1 := card_range _
  have hlarge' : s.card ≤ (D + 1) * v.card :=
    hlarge.trans (Nat.mul_le_mul_right _ hbcard)
  have hfiber (x : α) (hx : x ∈ v) :
      v.filter (fun z => f z = f x) = s.filter (fun z => f z = f x) := by
    ext z
    simp only [v, mem_filter, and_assoc]
    constructor
    · tauto
    · rintro ⟨hz, hzx⟩
      refine ⟨hz, ?_, hzx⟩
      have heq : bucket z = bucket x := by simp only [bucket, hzx]
      exact heq.trans (mem_filter.mp hx).2
  have hsize : ∀ y ∈ v.image f,
      2 ^ j.val ≤ (v.filter (fun x => f x = y)).card ∧
        (v.filter (fun x => f x = y)).card ≤ 2 * 2 ^ j.val := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [hfiber x hx]
    have hpos : (s.filter (fun z => f z = f x)).card ≠ 0 :=
      Nat.ne_of_gt (card_pos.mpr ⟨x, mem_filter.mpr ⟨hvsub hx, rfl⟩⟩)
    have hj : j.val = Nat.log 2 (s.filter (fun z => f z = f x)).card :=
      (mem_filter.mp hx).2.symm
    rw [hj]
    refine ⟨Nat.pow_log_le_self 2 hpos, ?_⟩
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2)
      (s.filter (fun z => f z = f x)).card
    rw [pow_succ] at hlt
    omega
  obtain ⟨t, htv, htnon, hret, hreg⟩ := equal_fiber_subset v f
    (2 ^ j.val) hvnon (pow_pos (by decide) _) hsize
  refine ⟨t, j, htv.trans hvsub, htnon, ?_, hreg⟩
  calc
    s.card ≤ (D + 1) * v.card := hlarge'
    _ ≤ (D + 1) * (2 * t.card) := Nat.mul_le_mul_left _ hret
    _ = _ := by ac_rfl

/-- Count a union of equally sized fibers. -/
theorem card_filter_mem (s : Finset α) (f : α → β) (r : Finset β) (m : ℕ)
    (hmass : ∀ y ∈ r, (s.filter (fun x => f x = y)).card = m) :
    (s.filter (fun x => f x ∈ r)).card = r.card * m := by
  rw [← sum_card_fiberwise_eq_card_filter s r f]
  calc
    _ = ∑ _y ∈ r, m := sum_congr rfl hmass
    _ = _ := by simp

/-- Lift dyadic pruning of child labels to pruning of a set with equal child masses. -/
theorem lift_prune (s : Finset α) (f g : α → β) (D m : ℕ)
    (hs : s.Nonempty) (hm : 0 < m)
    (href : ∀ x ∈ s, ∀ y ∈ s, g x = g y → f x = f y)
    (hmass : ∀ x ∈ s, (s.filter (fun z => g z = g x)).card = m)
    (hbranch : ∀ x ∈ s,
      ((s.filter (fun z => f z = f x)).image g).card ≤ 2 ^ D) :
    ∃ (t : Finset α) (j : Fin (D + 1)), t ⊆ s ∧ t.Nonempty ∧
      s.card ≤ (2 * (D + 1)) * t.card ∧
      (∀ x ∈ t, (t.filter (fun z => f z = f x)).card = 2 ^ j.val * m) ∧
      (∀ x ∈ t, ∀ z ∈ s, g z = g x → z ∈ t) := by
  classical
  let p : α → β × β := fun x => (f x, g x)
  let C := s.image p
  have hp (x : α) (hx : x ∈ s) :
      s.filter (fun z => p z = p x) = s.filter (fun z => g z = g x) := by
    apply filter_congr
    intro z hz
    constructor
    · exact congrArg Prod.snd
    · intro h
      exact Prod.ext (href z hz x hx h) h
  have hCmass (c : β × β) (hc : c ∈ C) :
      (s.filter (fun z => p z = c)).card = m := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    rw [hp x hx]
    exact hmass x hx
  have hCbranch (c : β × β) (hc : c ∈ C) :
      (C.filter (fun z => z.1 = c.1)).card ≤ 2 ^ D := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    apply le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) (hbranch x hx)
    · intro c hc
      obtain ⟨hcC, hcf⟩ := mem_filter.mp hc
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hcC
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, hcf⟩, rfl⟩
    · intro c hc d hd h
      exact Prod.ext ((mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm) h
  obtain ⟨C', j, hCsub, hCnon, hCret, hCreg⟩ :=
    prune_fibers C Prod.fst D (hs.image p) hCbranch
  let t := s.filter (fun x => p x ∈ C')
  have ht : t ⊆ s := filter_subset _ _
  have htnon : t.Nonempty := by
    obtain ⟨c, hc⟩ := hCnon
    obtain ⟨x, hx, hpx⟩ := mem_image.mp (hCsub hc)
    exact ⟨x, mem_filter.mpr ⟨hx, hpx.symm ▸ hc⟩⟩
  have htcard : t.card = C'.card * m :=
    card_filter_mem s p C' m (fun c hc => hCmass c (hCsub hc))
  have hscard : s.card = C.card * m := by
    rw [card_eq_sum_card_image p s]
    calc
      _ = ∑ _c ∈ C, m := sum_congr rfl hCmass
      _ = _ := by simp
  refine ⟨t, j, ht, htnon, ?_, ?_, ?_⟩
  · calc
      s.card = C.card * m := hscard
      _ ≤ ((2 * (D + 1)) * C'.card) * m := Nat.mul_le_mul_right _ hCret
      _ = (2 * (D + 1)) * t.card := by rw [htcard]; ac_rfl
  · intro x hx
    have heq : t.filter (fun z => f z = f x) =
        s.filter (fun z => p z ∈ C'.filter (fun c => c.1 = f x)) := by
      ext z
      simp only [t, mem_filter, p, Prod.fst]
      tauto
    rw [heq, card_filter_mem s p _ m
      (fun c hc => hCmass c (hCsub (mem_filter.mp hc).1))]
    have hcount := hCreg (p x) (mem_filter.mp hx).2
    exact congrArg (fun a => a * m) hcount
  · intro x hx z hz h
    have heq : p z = p x := Prod.ext (href z hz x (ht hx) h) h
    apply mem_filter.mpr
    exact ⟨hz, heq.symm ▸ (mem_filter.mp hx).2⟩

/-- The population of an occupied cell in a branching profile. -/
def population {D n : ℕ} (b : Fin n → Fin (D + 1)) (k : ℕ) : ℕ :=
  ∏ i : Fin n, if k ≤ i.val then 2 ^ (b i).val else 1

theorem population_pos {D n : ℕ} (b : Fin n → Fin (D + 1)) (k : ℕ) :
    0 < population b k := by
  apply prod_pos
  intro i _
  split_ifs <;> positivity

theorem population_empty (D k : ℕ) (b : Fin 0 → Fin (D + 1)) :
    population b k = 1 := by simp [population]

theorem population_cons_zero {D n : ℕ} (j : Fin (D + 1))
    (b : Fin n → Fin (D + 1)) :
    population (Fin.cons j b) 0 = 2 ^ j.val * population b 0 := by
  simp [population, Fin.prod_univ_succ]

theorem population_cons_succ {D n : ℕ} (j : Fin (D + 1))
    (b : Fin n → Fin (D + 1)) (k : ℕ) :
    population (Fin.cons j b) (k + 1) = population b k := by
  simp [population, Fin.prod_univ_succ, Nat.succ_le_succ_iff]

/-- Regularize every level, retaining all surviving roots. -/
theorem regularize_levels (D n : ℕ) (s : Finset α) (q : ℕ → α → β)
    (hs : s.Nonempty)
    (hmono : ∀ k l : ℕ, k ≤ l → ∀ x ∈ s, ∀ y ∈ s,
      q l x = q l y → q k x = q k y)
    (hbranch : ∀ k : ℕ, k < n → ∀ x ∈ s,
      ((s.filter (fun z => q k z = q k x)).image (q (k + 1))).card ≤ 2 ^ D)
    (hinj : Set.InjOn (q n) (s : Set α)) :
    ∃ (t : Finset α) (b : Fin n → Fin (D + 1)), t ⊆ s ∧ t.Nonempty ∧
      s.card ≤ (2 * (D + 1)) ^ n * t.card ∧
      ∀ k : ℕ, k ≤ n → ∀ x ∈ t,
        (t.filter (fun z => q k z = q k x)).card = population b k := by
  classical
  induction n generalizing q with
  | zero =>
    refine ⟨s, Fin.elim0, Subset.rfl, hs, by simp, ?_⟩
    intro k hk x hx
    have hk0 : k = 0 := by omega
    subst k
    have heq : s.filter (fun z => q 0 z = q 0 x) = {x} := by
      ext z
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hz, hq⟩
        exact hinj hz hx hq
      · rintro rfl
        exact ⟨hx, rfl⟩
    simp [heq, population]
  | succ n ih =>
    obtain ⟨t, b, hts, htnon, htret, htreg⟩ :=
      ih (fun k => q (k + 1))
        (fun k l hkl x hx y hy h => hmono (k + 1) (l + 1) (by omega) x hx y hy h)
        (fun k hk x hx => hbranch (k + 1) (by omega) x hx) hinj
    have hbranch' (x : α) (hx : x ∈ t) :
        ((t.filter (fun z => q 0 z = q 0 x)).image (q 1)).card ≤ 2 ^ D := by
      apply le_trans (card_le_card ?_) (hbranch 0 (by omega) x (hts hx))
      intro c hc
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
      obtain ⟨hz, hq⟩ := mem_filter.mp hz
      exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hts hz, hq⟩, rfl⟩
    obtain ⟨u, j, hut, hunon, huret, hureg, husat⟩ :=
      lift_prune t (q 0) (q 1) D (population b 0) htnon (population_pos b 0)
        (fun x hx y hy h => hmono 0 1 (by omega) x (hts hx) y (hts hy) h)
        (htreg 0 (by omega)) hbranch'
    refine ⟨u, Fin.cons j b, hut.trans hts, hunon, ?_, ?_⟩
    · calc
        s.card ≤ (2 * (D + 1)) ^ n * t.card := htret
        _ ≤ (2 * (D + 1)) ^ n * ((2 * (D + 1)) * u.card) :=
          Nat.mul_le_mul_left _ huret
        _ = (2 * (D + 1)) ^ (n + 1) * u.card := by rw [pow_succ]; ac_rfl
    · intro k hk x hx
      cases k with
      | zero => simpa only [population_cons_zero] using hureg x hx
      | succ k =>
        have heq : u.filter (fun z => q (k + 1) z = q (k + 1) x) =
            t.filter (fun z => q (k + 1) z = q (k + 1) x) := by
          ext z
          simp only [mem_filter]
          constructor
          · rintro ⟨hz, hq⟩
            exact ⟨hut hz, hq⟩
          · rintro ⟨hz, hq⟩
            refine ⟨husat x hx z hz ?_, hq⟩
            exact hmono 1 (k + 1) (by omega) z (hts hz) x (hts (hut hx)) hq
        rw [heq, population_cons_succ]
        exact htreg k (by omega) x (hut hx)

/-- Extract one root of a regular tree. Its total cardinality is determined by its profile. -/
theorem regularize_tree (D n R : ℕ) (s : Finset α) (q : ℕ → α → β)
    (hs : s.Nonempty)
    (hmono : ∀ k l : ℕ, k ≤ l → ∀ x ∈ s, ∀ y ∈ s,
      q l x = q l y → q k x = q k y)
    (hbranch : ∀ k : ℕ, k < n → ∀ x ∈ s,
      ((s.filter (fun z => q k z = q k x)).image (q (k + 1))).card ≤ 2 ^ D)
    (hinj : Set.InjOn (q n) (s : Set α))
    (hroot : (s.image (q 0)).card ≤ R) :
    ∃ (t : Finset α) (b : Fin n → Fin (D + 1)), t ⊆ s ∧ t.Nonempty ∧
      s.card ≤ (R * (2 * (D + 1)) ^ n) * t.card ∧
      t.card = population b 0 ∧
      ∀ k : ℕ, k ≤ n → ∀ x ∈ t,
        (t.filter (fun z => q k z = q k x)).card = population b k := by
  classical
  obtain ⟨t, b, hts, htnon, htret, htreg⟩ :=
    regularize_levels D n s q hs hmono hbranch hinj
  obtain ⟨a, ha, hlarge⟩ := large_fiber t (q 0) htnon
  let u := t.filter (fun z => q 0 z = q 0 a)
  have hut : u ⊆ t := filter_subset _ _
  have hunon : u.Nonempty := ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hucard : u.card = population b 0 := htreg 0 (by omega) a ha
  have hroots : (t.image (q 0)).card ≤ R :=
    (card_le_card (image_subset_image hts)).trans hroot
  have hlarge' : t.card ≤ R * u.card :=
    hlarge.trans (Nat.mul_le_mul_right _ hroots)
  refine ⟨u, b, hut.trans hts, hunon, ?_, hucard, ?_⟩
  · calc
      s.card ≤ (2 * (D + 1)) ^ n * t.card := htret
      _ ≤ (2 * (D + 1)) ^ n * (R * u.card) := Nat.mul_le_mul_left _ hlarge'
      _ = _ := by ac_rfl
  · intro k hk x hx
    have heq : u.filter (fun z => q k z = q k x) =
        t.filter (fun z => q k z = q k x) := by
      ext z
      simp only [mem_filter]
      constructor
      · rintro ⟨hz, hq⟩
        exact ⟨hut hz, hq⟩
      · rintro ⟨hz, hq⟩
        refine ⟨mem_filter.mpr ⟨hz, ?_⟩, hq⟩
        exact (hmono 0 k (by omega) z (hts hz) x (hts (hut hx)) hq).trans
          (mem_filter.mp hx).2
    rw [heq]
    exact htreg k hk x (hut hx)

/-- The finite, bounded-branching hypotheses used by the extraction. -/
structure TreeConditions (D n R : ℕ) (q : ℕ → α → β) (s : Finset α) : Prop where
  nesting : ∀ k l : ℕ, k ≤ l → ∀ x ∈ s, ∀ y ∈ s,
    q l x = q l y → q k x = q k y
  branching : ∀ k : ℕ, k < n → ∀ x ∈ s,
    ((s.filter (fun z => q k z = q k x)).image (q (k + 1))).card ≤ 2 ^ D
  injective : Set.InjOn (q n) (s : Set α)
  roots : (s.image (q 0)).card ≤ R

theorem TreeConditions.mono {D n R : ℕ} {q : ℕ → α → β} {s t : Finset α}
    (h : TreeConditions D n R q s) (hts : t ⊆ s) : TreeConditions D n R q t := by
  refine ⟨fun k l hkl x hx y hy hq => h.nesting k l hkl x (hts hx) y (hts hy) hq,
    ?_, h.injective.mono hts, (card_le_card (image_subset_image hts)).trans h.roots⟩
  intro k hk x hx
  apply le_trans (card_le_card ?_) (h.branching k hk x (hts hx))
  intro c hc
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
  obtain ⟨hz, hq⟩ := mem_filter.mp hz
  exact mem_image.mpr ⟨z, mem_filter.mpr ⟨hts hz, hq⟩, rfl⟩

theorem TreeConditions.extract {D n R : ℕ} {q : ℕ → α → β} {s : Finset α}
    (h : TreeConditions D n R q s) (hs : s.Nonempty) :
    ∃ (t : Finset α) (b : Fin n → Fin (D + 1)), t ⊆ s ∧ t.Nonempty ∧
      s.card ≤ (R * (2 * (D + 1)) ^ n) * t.card ∧
      t.card = population b 0 ∧
      ∀ k : ℕ, k ≤ n → ∀ x ∈ t,
        (t.filter (fun z => q k z = q k x)).card = population b k :=
  regularize_tree D n R s q hs h.nesting h.branching h.injective h.roots

/-- Simultaneous extraction, with a common branching profile for the attached families. -/
theorem simultaneous_tree (D n R : ℕ) (q : ℕ → α → β)
    (P : Finset α) (T : α → Finset α) (hPnon : P.Nonempty)
    (hP : TreeConditions D n R q P)
    (hTnon : ∀ x ∈ P, (T x).Nonempty)
    (hT : ∀ x ∈ P, TreeConditions D n R q (T x)) :
    ∃ (Q : Finset α) (U : α → Finset α) (m : ℕ), Q ⊆ P ∧ Q.Nonempty ∧
      P.card ≤ (R * (2 * (D + 1) ^ 2) ^ n) * Q.card ∧ 0 < m ∧
      (∀ x ∈ Q, U x ⊆ T x ∧ (U x).card = m ∧
        (T x).card ≤ (R * (2 * (D + 1) ^ 2) ^ n) * m) ∧
      (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
        (Q.filter (fun z => q k z = q k x)).card =
          (Q.filter (fun z => q k z = q k y)).card) ∧
      (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ U x, ∀ l' ∈ U y,
        ((U x).filter (fun z => q k z = q k l)).card =
          ((U y).filter (fun z => q k z = q k l')).card) := by
  classical
  let A := R * (2 * (D + 1)) ^ n
  let L := (D + 1) ^ n
  let K := R * (2 * (D + 1) ^ 2) ^ n
  have hex : ∀ x : α, ∃ (u : Finset α) (b : Fin n → Fin (D + 1)), x ∈ P →
      u ⊆ T x ∧ u.Nonempty ∧ (T x).card ≤ A * u.card ∧
      u.card = population b 0 ∧ ∀ k : ℕ, k ≤ n → ∀ l ∈ u,
        (u.filter (fun z => q k z = q k l)).card = population b k := by
    intro x
    by_cases hx : x ∈ P
    · obtain ⟨u, b, hsub, hnon, hret, hcard, hreg⟩ := (hT x hx).extract (hTnon x hx)
      exact ⟨u, b, fun _ => ⟨hsub, hnon, hret, hcard, hreg⟩⟩
    · exact ⟨∅, fun _ => ⟨0, Nat.succ_pos D⟩, fun h => (hx h).elim⟩
  choose U b hU using hex
  obtain ⟨a, ha, hlarge⟩ := large_fiber P b hPnon
  let P' := P.filter (fun x => b x = b a)
  have hP'sub : P' ⊆ P := filter_subset _ _
  have hP'non : P'.Nonempty := ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  have hprofiles : (P.image b).card ≤ L := by
    simpa [L] using (card_le_univ (s := P.image b))
  have hP'ret : P.card ≤ L * P'.card :=
    hlarge.trans (Nat.mul_le_mul_right _ hprofiles)
  obtain ⟨Q, bQ, hQsub, hQnon, hQret, hQcard, hQreg⟩ :=
    (hP.mono hP'sub).extract hP'non
  have hQP : Q ⊆ P := hQsub.trans hP'sub
  have hprofile (x : α) (hx : x ∈ Q) : b x = b a := (mem_filter.mp (hQsub hx)).2
  have hcoeff : L * A = K := by
    dsimp [L, A, K]
    simp only [pow_two, mul_pow]
    ring
  have hAK : A ≤ K := by
    rw [← hcoeff]
    have hL : 0 < L := pow_pos (Nat.succ_pos D) n
    simpa using Nat.mul_le_mul_right A (Nat.succ_le_of_lt hL)
  let m := population (b a) 0
  have hUcard (x : α) (hx : x ∈ Q) : (U x).card = m := by
    rw [(hU x (hQP hx)).2.2.2.1, hprofile x hx]
  refine ⟨Q, U, m, hQP, hQnon, ?_, population_pos (b a) 0, ?_, ?_, ?_⟩
  · calc
      P.card ≤ L * P'.card := hP'ret
      _ ≤ L * (A * Q.card) := Nat.mul_le_mul_left _ hQret
      _ = K * Q.card := by rw [← hcoeff]; ac_rfl
  · intro x hx
    refine ⟨(hU x (hQP hx)).1, hUcard x hx, ?_⟩
    calc
      (T x).card ≤ A * (U x).card := (hU x (hQP hx)).2.2.1
      _ = A * m := by rw [hUcard x hx]
      _ ≤ K * m := Nat.mul_le_mul_right _ hAK
  · intro k hk x hx y hy
    exact (hQreg k hk x hx).trans (hQreg k hk y hy).symm
  · intro k hk x hx y hy l hl l' hl'
    rw [(hU x (hQP hx)).2.2.2.2 k hk l hl,
      (hU y (hQP hy)).2.2.2.2 k hk l' hl', hprofile x hx, hprofile y hy]

end Submission.Lib.BR3TwoSided.Tree
