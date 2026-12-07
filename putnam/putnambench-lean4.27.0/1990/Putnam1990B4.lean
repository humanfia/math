import Mathlib

open Filter Topology Nat

-- Note: uses (ℕ → G) instead of (Fin (2 * n) → G)
abbrev putnam_1990_b4_solution : Prop := True
-- True

namespace Putnam1990B4

def edgeStep {G : Type*} [Group G] (a b : G) (e : G × Bool) : G :=
  e.1 * if e.2 then a else b

def IsWalk {G : Type*} [Group G] (a b : G) : G → List (G × Bool) → G → Prop
  | s, [], t => t = s
  | s, e :: es, t => e.1 = s ∧ IsWalk a b (edgeStep a b e) es t

lemma IsWalk.count_balance {G : Type*} [Group G] [DecidableEq G] {a b s t : G}
    {l : List (G × Bool)} (hw : IsWalk a b s l t) (v : G) :
    (l.filter fun e => e.1 = v).length + (if t = v then 1 else 0) =
      (l.filter fun e => edgeStep a b e = v).length + (if s = v then 1 else 0) := by
  induction l generalizing s t v with
  | nil =>
      simp [IsWalk] at hw ⊢
      subst hw
      simp
  | cons e es ih =>
      rcases hw with ⟨hs, hw⟩
      subst hs
      have ih' := ih hw v
      by_cases ht : t = v <;> by_cases hstep : edgeStep a b e = v <;>
        by_cases hsrc : e.1 = v <;>
        simp [hstep, hsrc, ht] at ih' ⊢ <;> omega

lemma IsWalk_append {G : Type*} [Group G] {a b s u : G} {l₁ l₂ : List (G × Bool)} :
    IsWalk a b s (l₁ ++ l₂) u ↔ ∃ t, IsWalk a b s l₁ t ∧ IsWalk a b t l₂ u := by
  induction l₁ generalizing s with
  | nil =>
      simp [IsWalk]
  | cons e es ih =>
      constructor
      · intro h
        rcases h with ⟨hsrc, htail⟩
        rcases (ih.mp htail) with ⟨t, hw1, hw2⟩
        exact ⟨t, ⟨hsrc, hw1⟩, hw2⟩
      · rintro ⟨t, ⟨hsrc, hw1⟩, hw2⟩
        exact ⟨hsrc, ih.mpr ⟨t, hw1, hw2⟩⟩

lemma IsWalk_append_of {G : Type*} [Group G] {a b s t u : G} {l₁ l₂ : List (G × Bool)}
    (h₁ : IsWalk a b s l₁ t) (h₂ : IsWalk a b t l₂ u) :
    IsWalk a b s (l₁ ++ l₂) u :=
  IsWalk_append.mpr ⟨t, h₁, h₂⟩

lemma IsWalk_concat {G : Type*} [Group G] {a b s t : G} {l : List (G × Bool)}
    {e : G × Bool} (hw : IsWalk a b s l t) (he : e.1 = t) :
    IsWalk a b s (l ++ [e]) (edgeStep a b e) :=
  IsWalk_append_of hw (by simp [IsWalk, he])

lemma nodup_concat {α : Type*} [DecidableEq α] {l : List α} {e : α} (hn : l.Nodup)
    (he : e ∉ l) : (l ++ [e]).Nodup := by
  rw [List.nodup_append']
  refine ⟨hn, by simp, ?_⟩
  simpa [List.disjoint_left] using he

lemma nodup_length_le_card {G : Type*} [Fintype G] [DecidableEq G] {l : List (G × Bool)}
    (hl : l.Nodup) : l.length ≤ 2 * Fintype.card G := by
  calc
    l.length = l.toFinset.card := (List.toFinset_card_of_nodup hl).symm
    _ ≤ Fintype.card (G × Bool) := Finset.card_le_univ _
    _ = Fintype.card G * Fintype.card Bool := Fintype.card_prod G Bool
    _ = Fintype.card G * 2 := by rw [Fintype.card_bool]
    _ = 2 * Fintype.card G := by omega

lemma exists_maximal_trail {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a b : G) :
    ∃ s t l, IsWalk a b s l t ∧ l.Nodup ∧
      ∀ s' t' l', IsWalk a b s' l' t' → l'.Nodup → l'.length ≤ l.length := by
  let lengths : Set ℕ := {m | ∃ s t l, IsWalk a b s l t ∧ l.Nodup ∧ l.length = m}
  have hfin : lengths.Finite := by
    refine Set.Finite.subset (Set.finite_le_nat (2 * Fintype.card G)) ?_
    intro m hm
    rcases hm with ⟨s, t, l, _hw, hn, rfl⟩
    exact nodup_length_le_card hn
  have hne : lengths.Nonempty := by
    exact ⟨0, 1, 1, [], by simp [IsWalk], by simp, rfl⟩
  rcases hfin.exists_maximal hne with ⟨m, hm, hmax⟩
  rcases hm with ⟨s, t, l, hw, hn, hlen⟩
  refine ⟨s, t, l, hw, hn, ?_⟩
  intro s' t' l' hw' hn'
  have hm' : l'.length ∈ lengths := ⟨s', t', l', hw', hn', rfl⟩
  rw [hlen]
  cases le_total l'.length m with
  | inl h => exact h
  | inr h => exact hmax hm' h

lemma endpoint_edges_mem {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b s t : G}
    {l : List (G × Bool)} (hw : IsWalk a b s l t) (hn : l.Nodup)
    (hmax : ∀ s' t' l', IsWalk a b s' l' t' → l'.Nodup → l'.length ≤ l.length)
    (c : Bool) : (t, c) ∈ l := by
  by_contra hnot
  let e : G × Bool := (t, c)
  have hw' : IsWalk a b s (l ++ [e]) (edgeStep a b e) := IsWalk_concat hw rfl
  have hn' : (l ++ [e]).Nodup := nodup_concat hn (by simpa [e] using hnot)
  have hle := hmax s (edgeStep a b e) (l ++ [e]) hw' hn'
  simp [e] at hle

lemma source_count_eq_two {G : Type*} [DecidableEq G] {l : List (G × Bool)} (hn : l.Nodup)
    (v : G) (hf : (v, false) ∈ l) (ht : (v, true) ∈ l) :
    (l.filter fun e => e.1 = v).length = 2 := by
  classical
  let s : Finset (G × Bool) := (l.filter fun e => e.1 = v).toFinset
  have hlen : (l.filter fun e => e.1 = v).length = s.card :=
    (List.toFinset_card_of_nodup (hn.filter _)).symm
  have hsubset₁ : ({(v, false), (v, true)} : Finset (G × Bool)) ⊆ s := by
    intro e he
    simp [s] at he ⊢
    aesop
  have hsubset₂ : s ⊆ ({(v, false), (v, true)} : Finset (G × Bool)) := by
    intro e he
    simp [s] at he ⊢
    rcases e with ⟨x, c⟩
    cases c <;> simp_all
  have hcard : s.card = ({(v, false), (v, true)} : Finset (G × Bool)).card :=
    le_antisymm (Finset.card_le_card hsubset₂) (Finset.card_le_card hsubset₁)
  rw [hlen, hcard]
  simp

lemma target_count_le_two {G : Type*} [Group G] [DecidableEq G] {l : List (G × Bool)}
    (hn : l.Nodup) (a b v : G) :
    (l.filter fun e => edgeStep a b e = v).length ≤ 2 := by
  classical
  let s : Finset (G × Bool) := (l.filter fun e => edgeStep a b e = v).toFinset
  have hlen : (l.filter fun e => edgeStep a b e = v).length = s.card :=
    (List.toFinset_card_of_nodup (hn.filter _)).symm
  have hsubset : s ⊆ ({(v * a⁻¹, true), (v * b⁻¹, false)} : Finset (G × Bool)) := by
    intro e he
    simp [s, edgeStep] at he ⊢
    rcases e with ⟨x, c⟩
    cases c <;> simp_all [eq_mul_inv_iff_mul_eq]
  calc
    (l.filter fun e => edgeStep a b e = v).length = s.card := hlen
    _ ≤ ({(v * a⁻¹, true), (v * b⁻¹, false)} : Finset (G × Bool)).card :=
      Finset.card_le_card hsubset
    _ ≤ 2 := by simp

lemma maximal_trail_closed {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b s t : G}
    {l : List (G × Bool)} (hw : IsWalk a b s l t) (hn : l.Nodup)
    (hmax : ∀ s' t' l', IsWalk a b s' l' t' → l'.Nodup → l'.length ≤ l.length) :
    t = s := by
  by_contra hne
  have hf : (t, false) ∈ l := endpoint_edges_mem hw hn hmax false
  have ht : (t, true) ∈ l := endpoint_edges_mem hw hn hmax true
  have hout : (l.filter fun e => e.1 = t).length = 2 := source_count_eq_two hn t hf ht
  have hin : (l.filter fun e => edgeStep a b e = t).length ≤ 2 := target_count_le_two hn a b t
  have hb := IsWalk.count_balance hw t
  have hb' : 3 = (l.filter fun e => edgeStep a b e = t).length := by
    simpa [hout, hne, Ne.symm hne] using hb
  omega

lemma IsWalk_rotate_split {G : Type*} [Group G] {a b s : G} {p q : List (G × Bool)}
    {e : G × Bool} (hw : IsWalk a b s (p ++ e :: q) s) :
    IsWalk a b e.1 ((e :: q) ++ p) e.1 := by
  rcases IsWalk_append.mp hw with ⟨v, hp, heq⟩
  rcases heq with ⟨hsrc, hq⟩
  have hewalk : IsWalk a b e.1 (e :: q) s := ⟨rfl, hq⟩
  have hp' : IsWalk a b s p e.1 := by simpa [hsrc] using hp
  exact IsWalk_append_of hewalk hp'

lemma visited_edges_mem {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b s v : G}
    {l : List (G × Bool)} (hw : IsWalk a b s l s) (hn : l.Nodup)
    (hmax : ∀ s' t' l', IsWalk a b s' l' t' → l'.Nodup → l'.length ≤ l.length)
    {e0 : G × Bool} (he0 : e0 ∈ l) (hsrc : e0.1 = v) (c : Bool) :
    (v, c) ∈ l := by
  by_contra hnot
  rcases List.mem_iff_append.mp he0 with ⟨p, q, hl⟩
  have hw_split : IsWalk a b s (p ++ e0 :: q) s := by simpa [hl] using hw
  have hrot0 : IsWalk a b e0.1 ((e0 :: q) ++ p) e0.1 :=
    IsWalk_rotate_split hw_split
  have hrot : IsWalk a b v ((e0 :: q) ++ p) v := by simpa [hsrc] using hrot0
  have hn_split : (p ++ e0 :: q).Nodup := by simpa [hl] using hn
  have hnrot : ((e0 :: q) ++ p).Nodup := by
    rwa [List.nodup_append_comm] at hn_split
  have hnotrot : (v, c) ∉ (e0 :: q) ++ p := by
    intro hm
    apply hnot
    rw [hl]
    rcases List.mem_append.mp hm with hq | hp
    · exact List.mem_append.mpr (Or.inr hq)
    · exact List.mem_append.mpr (Or.inl hp)
  let e : G × Bool := (v, c)
  have hw' : IsWalk a b v (((e0 :: q) ++ p) ++ [e]) (edgeStep a b e) :=
    IsWalk_concat hrot rfl
  have hn' : (((e0 :: q) ++ p) ++ [e]).Nodup :=
    nodup_concat hnrot (by simpa [e] using hnotrot)
  have hle := hmax v (edgeStep a b e) (((e0 :: q) ++ p) ++ [e]) hw' hn'
  simp [e, hl, Nat.add_comm] at hle
  omega

lemma target_visited_of_mem {G : Type*} [Group G] {a b s : G} {l : List (G × Bool)}
    (hw : IsWalk a b s l s) (hstart : ∃ e ∈ l, e.1 = s) {e : G × Bool}
    (he : e ∈ l) : ∃ e' ∈ l, e'.1 = edgeStep a b e := by
  rcases List.mem_iff_append.mp he with ⟨p, q, hl⟩
  have hw_split : IsWalk a b s (p ++ e :: q) s := by simpa [hl] using hw
  rcases IsWalk_append.mp hw_split with ⟨v, _hp, heq⟩
  rcases heq with ⟨_hsrc, hq⟩
  cases q with
  | nil =>
      simp [IsWalk] at hq
      rcases hstart with ⟨e', he'l, he'⟩
      exact ⟨e', he'l, by simpa [hq] using he'⟩
  | cons e' q' =>
      rcases hq with ⟨hsrc', _htail⟩
      refine ⟨e', ?_, hsrc'⟩
      rw [hl]
      simp [List.mem_append]

lemma all_edges_mem_of_maximal {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b s : G}
    {l : List (G × Bool)} (htop : Subgroup.closure ({a, b} : Set G) = ⊤)
    (hw : IsWalk a b s l s) (hn : l.Nodup)
    (hmax : ∀ s' t' l', IsWalk a b s' l' t' → l'.Nodup → l'.length ≤ l.length) :
    ∀ e : G × Bool, e ∈ l := by
  classical
  let Visited : G → Prop := fun x => ∃ e ∈ l, e.1 = x
  have hsedge : (s, false) ∈ l := endpoint_edges_mem hw hn hmax false
  have hstart : Visited s := ⟨(s, false), hsedge, rfl⟩
  have htarget : ∀ {e : G × Bool}, e ∈ l → Visited (edgeStep a b e) := by
    intro e he
    exact target_visited_of_mem hw hstart he
  have hstepa : ∀ x, Visited x → Visited (x * a) := by
    intro x hx
    rcases hx with ⟨e0, he0, hsrc⟩
    have he : (x, true) ∈ l := visited_edges_mem hw hn hmax he0 hsrc true
    simpa [Visited, edgeStep] using htarget he
  have hstepb : ∀ x, Visited x → Visited (x * b) := by
    intro x hx
    rcases hx with ⟨e0, he0, hsrc⟩
    have he : (x, false) ∈ l := visited_edges_mem hw hn hmax he0 hsrc false
    simpa [Visited, edgeStep] using htarget he
  have hmono : Submonoid.closure ({a, b} : Set G) = ⊤ := by
    calc
      Submonoid.closure ({a, b} : Set G) =
          (Subgroup.closure ({a, b} : Set G)).toSubmonoid :=
        (Subgroup.closure_toSubmonoid_of_finite (s := ({a, b} : Set G))).symm
      _ = (⊤ : Subgroup G).toSubmonoid := by rw [htop]
      _ = ⊤ := Subgroup.top_toSubmonoid
  have hall_vertices : ∀ y : G, Visited y := by
    intro y
    have hy : Visited (s * (s⁻¹ * y)) := by
      refine Submonoid.induction_of_closure_eq_top_right (s := ({a, b} : Set G)) hmono
        (s⁻¹ * y) ?_ ?_
      · simpa [Visited] using hstart
      · intro x z hz hx
        simp at hz
        rcases hz with rfl | rfl
        · simpa [mul_assoc] using hstepa (s * x) hx
        · simpa [mul_assoc] using hstepb (s * x) hx
    simpa [mul_assoc] using hy
  intro e
  rcases e with ⟨x, c⟩
  rcases hall_vertices x with ⟨e0, he0, hsrc⟩
  simpa using visited_edges_mem hw hn hmax he0 hsrc c

lemma IsWalk_get_succ {G : Type*} [Group G] {a b s t : G} {l : List (G × Bool)}
    (hw : IsWalk a b s l t) {i : ℕ} (hi : i + 1 < l.length) :
    (l[i + 1]).1 = edgeStep a b l[i] := by
  induction l generalizing s i with
  | nil =>
      simp at hi
  | cons e es ih =>
      rcases hw with ⟨_hsrc, htail⟩
      cases i with
      | zero =>
          cases es with
          | nil =>
              simp at hi
          | cons e2 es2 =>
              rcases htail with ⟨hsrc2, _⟩
              simpa [List.getElem_cons_zero, List.getElem_cons_succ] using hsrc2
      | succ i =>
          have hi' : i + 1 < es.length := by simpa using hi
          have := ih htail hi'
          simpa [List.getElem_cons_succ] using this

lemma IsWalk_last_target {G : Type*} [Group G] {a b s t : G} {l : List (G × Bool)}
    (hw : IsWalk a b s l t) (hpos : 0 < l.length) :
    edgeStep a b l[l.length - 1] = t := by
  induction l generalizing s t with
  | nil =>
      simp at hpos
  | cons e es ih =>
      rcases hw with ⟨_hsrc, htail⟩
      cases es with
      | nil =>
          simp [IsWalk] at htail ⊢
          exact htail.symm
      | cons e2 es2 =>
          have hpos' : 0 < (e2 :: es2).length := by simp
          have := ih htail hpos'
          simpa using this

lemma IsWalk_first_source {G : Type*} [Group G] {a b s t : G} {l : List (G × Bool)}
    (hw : IsWalk a b s l t) (hpos : 0 < l.length) : l[0].1 = s := by
  cases l with
  | nil =>
      simp at hpos
  | cons e es =>
      exact hw.1

def sourceBoolEquiv {G : Type*} [DecidableEq G] (x : G) : {e : G × Bool // e.1 = x} ≃ Bool where
  toFun e := e.1.2
  invFun c := ⟨(x, c), rfl⟩
  left_inv := by
    rintro ⟨⟨y, c⟩, hy⟩
    simp at hy
    subst hy
    rfl
  right_inv := by
    intro c
    rfl

lemma sequence_count_of_edge_list {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ}
    {l : List (G × Bool)} (hnod : l.Nodup) (hall : ∀ e : G × Bool, e ∈ l)
    (hlen : l.length = 2 * n) (hpos : 0 < l.length) (g : ℕ → G)
    (hg : ∀ k, g k = (l.get ⟨k % l.length, Nat.mod_lt _ hpos⟩).1) (x : G) :
    {i : Fin (2 * n) | g i = x}.encard = 2 := by
  classical
  let efin : Fin (2 * n) ≃ Fin l.length := (finCongr hlen).symm
  let elist : Fin l.length ≃ G × Bool := List.Nodup.getEquivOfForallMemList l hnod hall
  have hg_eq : ∀ i : Fin (2 * n), g i = (elist (efin i)).1 := by
    intro i
    have hi : (i : ℕ) < l.length := by
      rw [hlen]
      exact i.isLt
    rw [hg]
    simp [efin, elist, Nat.mod_eq_of_lt hi]
  let equivSet : {i : Fin (2 * n) // g i = x} ≃ {e : G × Bool // e.1 = x} :=
    { toFun := fun i => ⟨elist (efin i.1), by simpa [hg_eq i.1] using i.2⟩
      invFun := fun e => ⟨efin.symm (elist.symm e.1), by simpa [hg_eq] using e.2⟩
      left_inv := by
        intro i
        apply Subtype.ext
        change efin.symm (elist.symm (elist (efin i.1))) = i.1
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      right_inv := by
        intro e
        apply Subtype.ext
        change elist (efin (efin.symm (elist.symm e.1))) = e.1
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have hcard : Fintype.card {i : Fin (2 * n) // g i = x} = 2 := by
    calc
      Fintype.card {i : Fin (2 * n) // g i = x} =
          Fintype.card {e : G × Bool // e.1 = x} :=
        Fintype.card_congr equivSet
      _ = Fintype.card Bool := Fintype.card_congr (sourceBoolEquiv x)
      _ = 2 := Fintype.card_bool
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  exact_mod_cast hcard

lemma sequence_step_of_walk {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ}
    {a b s : G} {l : List (G × Bool)} (hw : IsWalk a b s l s)
    (hlen : l.length = 2 * n) (hpos : 0 < l.length) (g : ℕ → G)
    (hg : ∀ k, g k = (l.get ⟨k % l.length, Nat.mod_lt _ hpos⟩).1) :
    ∀ i : Fin (2 * n),
      (g ((i + 1) % (2 * n)) = g i * a) ∨
        (g ((i + 1) % (2 * n)) = g i * b) := by
  intro i
  let k : ℕ := i
  have hk_lt : k < l.length := by
    rw [hlen]
    exact i.isLt
  have gi : g i = (l[k]).1 := by
    rw [hg]
    simp [k, Nat.mod_eq_of_lt hk_lt]
  by_cases hsucc : k + 1 < l.length
  · have hsucc2 : k + 1 < 2 * n := by simpa [hlen] using hsucc
    have harg : ((i : ℕ) + 1) % (2 * n) = k + 1 := by
      simpa [k] using Nat.mod_eq_of_lt hsucc2
    have gnext : g ((i + 1) % (2 * n)) = (l[k + 1]).1 := by
      rw [hg]
      simp [k, harg, Nat.mod_eq_of_lt hsucc]
    have hadj : (l[k + 1]).1 = edgeStep a b l[k] := IsWalk_get_succ hw hsucc
    by_cases hc : (l[k]).2 = true
    · left
      change g (((i : ℕ) + 1) % (2 * n)) = g (i : ℕ) * a
      rw [gnext, gi, hadj]
      simp [edgeStep, hc]
    · right
      change g (((i : ℕ) + 1) % (2 * n)) = g (i : ℕ) * b
      rw [gnext, gi, hadj]
      have hcfalse : (l[k]).2 = false := Bool.eq_false_iff.mpr hc
      simp [edgeStep, hcfalse]
  · have hk_last : k = l.length - 1 := by omega
    have harg : ((i : ℕ) + 1) % (2 * n) = 0 := by
      have hklen : k + 1 = l.length := by omega
      have hk2 : k + 1 = 2 * n := by rw [hklen, hlen]
      rw [show (i : ℕ) + 1 = k + 1 by simp [k], hk2, Nat.mod_self]
    have gnext : g ((i + 1) % (2 * n)) = (l[0]).1 := by
      rw [hg]
      simp [harg]
    have hfirst : (l[0]).1 = s := IsWalk_first_source hw hpos
    have hlast : edgeStep a b l[k] = s := by
      simpa [hk_last] using IsWalk_last_target hw hpos
    by_cases hc : (l[k]).2 = true
    · left
      change g (((i : ℕ) + 1) % (2 * n)) = g (i : ℕ) * a
      rw [gnext, gi, hfirst, ← hlast]
      simp [edgeStep, hc]
    · right
      change g (((i : ℕ) + 1) % (2 * n)) = g (i : ℕ) * b
      rw [gnext, gi, hfirst, ← hlast]
      have hcfalse : (l[k]).2 = false := Bool.eq_false_iff.mpr hc
      simp [edgeStep, hcfalse]

lemma exists_sequence {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : ℕ} {a b : G}
    (hnG : n = Fintype.card G) (htop : Subgroup.closure ({a, b} : Set G) = ⊤) :
    ∃ g : ℕ → G, (∀ x : G, {i : Fin (2 * n) | g i = x}.encard = 2) ∧
      (∀ i : Fin (2 * n),
        (g ((i + 1) % (2 * n)) = g i * a) ∨
          (g ((i + 1) % (2 * n)) = g i * b)) := by
  classical
  rcases exists_maximal_trail a b with ⟨s, t, l, hw, hn, hmax⟩
  have hclosed : t = s := maximal_trail_closed hw hn hmax
  have hwclosed : IsWalk a b s l s := by simpa [hclosed] using hw
  have hall : ∀ e : G × Bool, e ∈ l := all_edges_mem_of_maximal htop hwclosed hn hmax
  have htoFinset : l.toFinset = Finset.univ := by
    ext e
    simp [hall e]
  have hlen_card : l.length = Fintype.card (G × Bool) := by
    rw [← List.toFinset_card_of_nodup hn, htoFinset, Finset.card_univ]
  have hlen : l.length = 2 * n := by
    rw [hlen_card, Fintype.card_prod, Fintype.card_bool, ← hnG]
    omega
  have hpos : 0 < l.length := by
    exact List.length_pos_of_mem (hall (Classical.arbitrary (G × Bool)))
  let g : ℕ → G := fun k => (l.get ⟨k % l.length, Nat.mod_lt _ hpos⟩).1
  refine ⟨g, ?_, ?_⟩
  · intro x
    exact sequence_count_of_edge_list hn hall hlen hpos g (fun _ => rfl) x
  · exact sequence_step_of_walk hwclosed hlen hpos g (fun _ => rfl)

end Putnam1990B4

/--
Let $G$ be a finite group of order $n$ generated by $a$ and $b$. Prove or disprove: there is a sequence $g_1,g_2,g_3,\dots,g_{2n}$ such that
\begin{itemize}
\item[(1)] every element of $G$ occurs exactly twice, and
\item[(2)] $g_{i+1}$ equals $g_ia$ or $g_ib$ for $i=1,2,\dots,2n$. (Interpret $g_{2n+1}$ as $g_1$.)
\end{itemize}
-/
theorem putnam_1990_b4
: (∀ (G : Type*) (_ : Fintype G) (_ : Group G) (n : ℕ) (a b : G), (n = Fintype.card G ∧ G = Subgroup.closure {a, b} ∧ G ≠ Subgroup.closure {a} ∧ G ≠ Subgroup.closure {b}) → (∃ g : ℕ → G, (∀ x : G, {i : Fin (2 * n) | g i = x}.encard = 2)
  ∧ (∀ i : Fin (2 * n), (g ((i + 1) % (2 * n)) = g i * a) ∨ (g ((i + 1) % (2 * n)) = g i * b))) ↔ putnam_1990_b4_solution) :=
by
  rw [putnam_1990_b4_solution]
  intro G fintypeG groupG n a b
  constructor
  · intro _
    trivial
  · intro _ h
    classical
    letI : Fintype G := fintypeG
    letI : Group G := groupG
    rcases h with ⟨hnG, hgen, _ha, _hb⟩
    have htop : Subgroup.closure ({a, b} : Set G) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      exact (Nat.card_congr (Equiv.cast hgen)).symm
    exact Putnam1990B4.exists_sequence hnG htop
