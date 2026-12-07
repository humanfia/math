-- Adapted from: here:o011
import Submission.Lib.LeeSaddles.Surgery

namespace Submission.Lib.BraidBands

open Equiv Equiv.Perm

variable {α β : Type*} [Finite α] [DecidableEq α]

abbrev Orbits (p : Perm α) := Quotient (SameCycle.setoid p)

def orbit (p : Perm α) : α → Orbits p := Quotient.mk _

omit [DecidableEq α] in
private theorem orbit_le_iff (p : Perm α) (r : Setoid α) :
    SameCycle.setoid p ≤ r ↔ ∀ u, r u (p u) := by
  constructor
  · exact fun h u => h (SameCycle.rfl.apply_right : p.SameCycle u (p u))
  · intro h u v huv
    obtain ⟨k, rfl⟩ := huv.exists_nat_pow_eq
    clear huv
    induction k with
    | zero => exact r.refl u
    | succ k ih => rw [pow_succ', mul_apply]; exact r.trans ih (h _)

omit [Finite α] in
private theorem rel_swap (r : Setoid α) {x y : α} (h : r x y) (u : α) : r u (swap x y u) := by
  by_cases hx : u = x
  · simpa [hx] using h
  by_cases hy : u = y
  · simpa [hy] using r.symm h
  rw [swap_apply_of_ne_of_ne hx hy]

/-- If the cut points belong to distinct cycles, swapping their successors
generates precisely the old orbit relation together with one identification. -/
theorem merged_orbit_le (p : Perm α) {x y : α} (h : ¬p.SameCycle x y) (r : Setoid α) :
    SameCycle.setoid (p * swap x y) ≤ r ↔ SameCycle.setoid p ≤ r ∧ r x y := by
  have hm := (Lib.LeeSaddles.sameCycle_mul_swap p (fun e => h (e.sameCycle p))).mpr h
  constructor
  · intro hr
    have hxy := hr hm
    refine ⟨(orbit_le_iff p r).mpr (fun u => ?_), hxy⟩
    have step := (orbit_le_iff _ _).mp hr (swap x y u)
    simpa only [mul_apply, swap_apply_self] using r.trans (rel_swap r hxy u) step
  · rintro ⟨hp, hxy⟩
    exact (orbit_le_iff _ _).mpr (fun u =>
      r.trans (rel_swap r hxy u) ((orbit_le_iff p r).mp hp _))

/-- A merging band removes exactly one orbit, counting fixed strands as
one-element orbits. -/
theorem card_merged_orbits (p : Perm α) {x y : α} (h : ¬p.SameCycle x y) :
    Nat.card (Orbits (p * swap x y)) + 1 = Nat.card (Orbits p) := by
  classical
  let q := p * swap x y
  let a := orbit p x
  let b := orbit p y
  have hab : a ≠ b := fun e => h (Quotient.exact e)
  let fold (c : Orbits p) : {d : Orbits p // d ≠ b} :=
    if hc : c = b then ⟨a, hab⟩ else ⟨c, hc⟩
  let f := fold ∘ orbit p
  have hsurj : Function.Surjective f := by
    rintro ⟨c, hcb⟩
    obtain ⟨u, rfl⟩ := Quotient.mk_surjective c
    exact ⟨u, by simp [f, fold, orbit, hcb]⟩
  have he : SameCycle.setoid q = Setoid.ker f := by
    have hq := (merged_orbit_le p h (SameCycle.setoid q)).mp le_rfl
    let proj : Orbits p → Orbits q := Quotient.map id hq.1
    have heq : proj a = proj b := Quotient.sound hq.2
    have hf (c : Orbits p) : proj (fold c).val = proj c := by
      by_cases hc : c = b <;> simp [fold, hc, heq]
    apply le_antisymm
    · refine (merged_orbit_le p h _).mpr ⟨fun u v huv => congrArg fold (Quotient.sound huv), ?_⟩
      change fold a = fold b
      simp [fold, hab]
    · intro u v huv
      change f u = f v at huv
      apply Quotient.exact
      exact (hf _).symm.trans ((congrArg (fun z => proj z.val) huv).trans (hf _))
  change Nat.card (Quotient (SameCycle.setoid q)) + 1 = _
  rw [he, Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hsurj)]
  let := Fintype.ofFinite (Orbits p)
  have hpos : 0 < Fintype.card (Orbits p) := Fintype.card_pos_iff.mpr ⟨a⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = b), Fintype.card_subtype_eq]
  omega

/-- The graph of bands on the cycles of p is connected. This setoid formulation
allows repeated bands, loops, and fixed points of the braid permutation. -/
def BandsConnected (p : Perm α) (edge : β → α × α) (L : List β) : Prop :=
  ∀ r : Setoid α, SameCycle.setoid p ≤ r → (∀ B ∈ L, r (edge B).1 (edge B).2) →
    ∀ x y : α, r x y

def afterBands (p : Perm α) (edge : β → α × α) (L : List β) : Perm α :=
  L.foldl (fun f B => f * swap (edge B).1 (edge B).2) p

/-- Greedy spanning-tree selection. Keeping a band merges two current orbits
and skipping it preserves connectedness for the remaining bands. -/
theorem select_bands [Nonempty α] (p : Perm α) (edge : β → α × α) (L : List β)
    (hc : BandsConnected p edge L) :
    ∃ S : List β, S.Sublist L ∧ S.length + 1 = Nat.card (Orbits p) ∧
      ∀ x y, (afterBands p edge S).SameCycle x y := by
  induction L generalizing p with
  | nil =>
    have hp (x y : α) : p.SameCycle x y := hc _ le_rfl (by simp) x y
    refine ⟨[], .slnil, ?_, hp⟩
    symm
    apply Nat.card_eq_one_iff_exists.mpr
    exact ⟨orbit p (Classical.arbitrary α), fun c =>
      Quotient.inductionOn c (fun x => Quotient.sound (hp x _))⟩
  | cons B L ih =>
    by_cases hs : p.SameCycle (edge B).1 (edge B).2
    · have hc' : BandsConnected p edge L := by
        intro r hr hL
        exact hc r hr (by simpa using And.intro (hr hs) hL)
      obtain ⟨S, sub, len, conn⟩ := ih p hc'
      exact ⟨S, sub.cons B, len, conn⟩
    · let q := p * swap (edge B).1 (edge B).2
      have hc' : BandsConnected q edge L := by
        intro r hr hL
        obtain ⟨hp, hB⟩ := (merged_orbit_le p hs r).mp hr
        exact hc r hp (by simpa using And.intro hB hL)
      obtain ⟨S, sub, len, conn⟩ := ih q hc'
      have hcard := card_merged_orbits p hs
      exact ⟨B :: S, sub.cons_cons B, (congrArg (· + 1) len).trans hcard,
        conn⟩

end Submission.Lib.BraidBands
