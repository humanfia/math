import Mathlib

open Filter Topology Set

open scoped BigOperators

noncomputable section

namespace Putnam2008A6

private def reachable {G : Type*} [Group G] [DecidableEq G] (s : List G) : Finset G :=
  (s.sublists.map List.prod).toFinset

private lemma mem_reachable {G : Type*} [Group G] [DecidableEq G] {s : List G} {g : G} :
    g ∈ reachable s ↔ ∃ t : List G, t.Sublist s ∧ t.prod = g := by
  simp [reachable, List.mem_sublists]

private lemma reachable_mono {G : Type*} [Group G] [DecidableEq G] {s t : List G}
    (hst : s.Sublist t) : reachable s ⊆ reachable t := by
  intro g hg
  rw [mem_reachable] at hg ⊢
  rcases hg with ⟨u, hu, hprod⟩
  exact ⟨u, hu.trans hst, hprod⟩

private lemma reachable_cons {G : Type*} [Group G] [DecidableEq G] (x : G) (s : List G) :
    reachable (x :: s) = reachable s ∪ (reachable s).image (fun a => x * a) := by
  ext g
  simp [reachable, List.sublists_cons, List.mem_sublists]
  constructor
  · rintro ⟨u, hu, hprod⟩
    rcases hu with ⟨t, ht, htu | htu⟩
    · subst u
      exact Or.inl ⟨t, ht, hprod⟩
    · subst u
      right
      refine ⟨t, ht, ?_⟩
      rw [List.prod_cons] at hprod
      rw [← hprod]
      group
  · rintro h
    rcases h with ⟨t, ht, hprod⟩ | ⟨t, ht, hprod⟩
    · refine ⟨t, ?_, hprod⟩
      exact ⟨t, ht, Or.inl rfl⟩
    · refine ⟨x :: t, ?_, ?_⟩
      · exact ⟨t, ht, Or.inr rfl⟩
      · rw [List.prod_cons, hprod]
        group

private lemma reachable_card_le_univ {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (s : List G) : (reachable s).card ≤ Fintype.card G := by
  simpa only [Finset.card_univ] using Finset.card_le_univ (s := reachable s)

private lemma exists_small_inter {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : 2 * A.card ≤ Fintype.card G) :
    ∃ x : G, (A ∩ A.image (fun a => x * a)).card ≤ (A.card + 1) / 2 := by
  classical
  let P : Finset (G × G) := A.product A
  let f : G × G → G := fun p => p.2 * p.1⁻¹
  have hceil : A.card ≤ 2 * ((A.card + 1) / 2) := by omega
  have hPcard : P.card ≤ (Finset.univ : Finset G).card * ((A.card + 1) / 2) := by
    calc
      P.card = A.card * A.card := by simp [P]
      _ ≤ (2 * ((A.card + 1) / 2)) * A.card := Nat.mul_le_mul_right A.card hceil
      _ = (2 * A.card) * ((A.card + 1) / 2) := by ring
      _ ≤ (Finset.univ : Finset G).card * ((A.card + 1) / 2) := by
        rw [Finset.card_univ]
        exact Nat.mul_le_mul_right ((A.card + 1) / 2) hA
  obtain ⟨x, _hx, hx⟩ := Finset.exists_card_fiber_le_of_card_le_mul
      (f := f) (s := P) (t := (Finset.univ : Finset G))
      (by exact Finset.univ_nonempty) hPcard
  refine ⟨x, ?_⟩
  let phi : {y // y ∈ A ∩ A.image (fun a => x * a)} → {p // p ∈ {p ∈ P | f p = x}} := fun y => by
    refine ⟨((x⁻¹ * y.1, y.1) : G × G), ?_⟩
    simp only [Finset.mem_filter]
    have hyA : y.1 ∈ A := (Finset.mem_inter.mp y.2).1
    have hyimg : y.1 ∈ A.image (fun a => x * a) := (Finset.mem_inter.mp y.2).2
    rcases Finset.mem_image.mp hyimg with ⟨a, haA, hxa⟩
    constructor
    · have hp : x⁻¹ * y.1 ∈ A ∧ y.1 ∈ A := by
        constructor
        · rw [← hxa]
          simpa using haA
        · exact hyA
      simpa [P] using hp
    · rw [← hxa]
      simp [f]
  have hinj : Function.Injective phi := by
    intro y z h
    apply Subtype.ext
    exact congrArg (fun p : {p // p ∈ {p ∈ P | f p = x}} => p.1.2) h
  have hcard_le_fiber : (A ∩ A.image (fun a => x * a)).card ≤ {p ∈ P | f p = x}.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective phi hinj
  exact hcard_le_fiber.trans hx

private lemma exists_expand {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : 2 * A.card ≤ Fintype.card G) :
    ∃ x : G, 2 * A.card - (A.card + 1) / 2 ≤ (A ∪ A.image (fun a => x * a)).card := by
  obtain ⟨x, hx⟩ := exists_small_inter (G := G) A hA
  refine ⟨x, ?_⟩
  have himage : (A.image (fun a => x * a)).card = A.card := by
    exact Finset.card_image_of_injective A (fun a b h => by simpa using mul_left_cancel h)
  have hcard := Finset.card_union_add_card_inter A (A.image (fun a => x * a))
  rw [himage] at hcard
  omega

private lemma exists_expand_cons {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (s : List G) (hsmall : 2 * (reachable s).card ≤ Fintype.card G) :
    ∃ x : G, 2 * (reachable s).card - ((reachable s).card + 1) / 2 ≤
      (reachable (x :: s)).card := by
  obtain ⟨x, hx⟩ := exists_expand (G := G) (reachable s) hsmall
  refine ⟨x, ?_⟩
  rwa [reachable_cons]

private lemma two_step_growth {a b c : ℕ} (ha : 2 ≤ a)
    (hb : 2 * a - (a + 1) / 2 ≤ b)
    (hc : 2 * b - (b + 1) / 2 ≤ c) : 2 * a ≤ c := by
  omega

private lemma exists_pair_step {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (s : List G) (hcard : 2 ≤ (reachable s).card)
    (hsmall : 2 * (reachable s).card ≤ Fintype.card G) :
    ∃ s' : List G, s'.length = s.length + 2 ∧
      (2 * (reachable s').card > Fintype.card G ∨
        2 * (reachable s).card ≤ (reachable s').card) := by
  classical
  obtain ⟨x, hx⟩ := exists_expand_cons (G := G) s hsmall
  let s₁ : List G := x :: s
  have hx₁ : 2 * (reachable s).card - ((reachable s).card + 1) / 2 ≤ (reachable s₁).card := by
    simpa [s₁] using hx
  by_cases hlarge₁ : 2 * (reachable s₁).card > Fintype.card G
  · refine ⟨(1 : G) :: s₁, ?_, Or.inl ?_⟩
    · simp [s₁]
    · have hmono : (reachable s₁).card ≤ (reachable ((1 : G) :: s₁)).card :=
        Finset.card_le_card (reachable_mono (List.sublist_cons_self (1 : G) s₁))
      omega
  · have hsmall₁ : 2 * (reachable s₁).card ≤ Fintype.card G := by omega
    obtain ⟨y, hy⟩ := exists_expand_cons (G := G) s₁ hsmall₁
    refine ⟨y :: s₁, ?_, Or.inr ?_⟩
    · simp [s₁]
    · exact two_step_growth hcard hx₁ hy

private lemma sublist_singleton {α : Type*} (g : α) (t : List α) (h : t.Sublist [g]) :
    t = [] ∨ t = [g] := by
  have hlen := h.length_le
  cases t with
  | nil => exact Or.inl rfl
  | cons a t =>
      cases t with
      | nil =>
          have hmem : a ∈ [g] := h.subset (by simp)
          simp at hmem
          subst hmem
          exact Or.inr rfl
      | cons b t =>
          simp at hlen

private lemma reachable_singleton_card {G : Type*} [Group G] [DecidableEq G]
    {g : G} (hg : g ≠ 1) : (reachable ([g] : List G)).card = 2 := by
  have hset : reachable ([g] : List G) = ({1, g} : Finset G) := by
    ext x
    rw [mem_reachable]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, ht, hprod⟩
      rcases sublist_singleton g t ht with rfl | rfl
      · left
        simpa using hprod.symm
      · right
        simpa using hprod.symm
    · intro hx
      rcases hx with hx | hx
      · subst x
        exact ⟨[], List.nil_sublist [g], by simp⟩
      · subst x
        exact ⟨[g], List.Sublist.refl [g], by simp⟩
  rw [hset]
  simp [hg, eq_comm]

private lemma exists_large_reachable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {g : G} (hg : g ≠ 1) :
    ∃ s : List G, s.length = 1 + 2 * Nat.log2 (Fintype.card G) ∧
      2 * (reachable s).card > Fintype.card G := by
  classical
  let N := Fintype.card G
  have hbase_card : (reachable ([g] : List G)).card = 2 := reachable_singleton_card hg
  have aux : ∀ m : ℕ, ∃ s : List G, s.length = 1 + 2 * m ∧
      (2 * (reachable s).card > N ∨ 2 ^ (m + 1) ≤ (reachable s).card) := by
    intro m
    induction m with
    | zero =>
        refine ⟨[g], by simp, Or.inr ?_⟩
        simp [hbase_card]
    | succ m ih =>
        rcases ih with ⟨s, hlen, hgood⟩
        rcases hgood with hlarge | hlower
        · refine ⟨(1 : G) :: (1 : G) :: s, ?_, Or.inl ?_⟩
          · simp [hlen]
            ring
          · have hsub : s.Sublist ((1 : G) :: (1 : G) :: s) := by
              exact (List.sublist_cons_self (1 : G) s).trans (List.sublist_cons_self (1 : G) ((1 : G) :: s))
            have hmono : (reachable s).card ≤ (reachable ((1 : G) :: (1 : G) :: s)).card :=
              Finset.card_le_card (reachable_mono hsub)
            omega
        · by_cases hlarge : 2 * (reachable s).card > N
          · refine ⟨(1 : G) :: (1 : G) :: s, ?_, Or.inl ?_⟩
            · simp [hlen]
              ring
            · have hsub : s.Sublist ((1 : G) :: (1 : G) :: s) := by
                exact (List.sublist_cons_self (1 : G) s).trans (List.sublist_cons_self (1 : G) ((1 : G) :: s))
              have hmono : (reachable s).card ≤ (reachable ((1 : G) :: (1 : G) :: s)).card :=
                Finset.card_le_card (reachable_mono hsub)
              omega
          · have hsmall : 2 * (reachable s).card ≤ N := by omega
            have hcard : 2 ≤ (reachable s).card := by
              have hpow : 2 ≤ 2 ^ (m + 1) := Nat.le_pow (a := 2) (by omega : 0 < m + 1)
              exact hpow.trans hlower
            obtain ⟨s', hlen', hstep⟩ := exists_pair_step (G := G) s hcard hsmall
            refine ⟨s', ?_, ?_⟩
            · rw [hlen', hlen]
              ring
            · rcases hstep with hlarge' | hdouble
              · exact Or.inl hlarge'
              · right
                calc
                  2 ^ (Nat.succ m + 1) = 2 * 2 ^ (m + 1) := by
                    rw [Nat.succ_eq_add_one]
                    ring_nf
                  _ ≤ 2 * (reachable s).card := Nat.mul_le_mul_left 2 hlower
                  _ ≤ (reachable s').card := hdouble
  rcases aux (Nat.log2 N) with ⟨s, hlen, hgood⟩
  refine ⟨s, hlen, ?_⟩
  rcases hgood with hlarge | hlower
  · exact hlarge
  · have hlt : N < 2 ^ (Nat.log2 N + 1) := by
      have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
      rwa [← Nat.log2_eq_log_two, Nat.succ_eq_add_one] at h
    have hleN : (reachable s).card ≤ N := reachable_card_le_univ (G := G) s
    omega

private lemma exists_covering_sequence {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : 1 < Fintype.card G) :
    ∃ s : List G, s.length = 2 * (1 + 2 * Nat.log2 (Fintype.card G)) ∧
      ∀ g : G, ∃ t : List G, t.Sublist s ∧ t.prod = g := by
  classical
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, g₀ ≠ 1 := by
    by_contra h
    have hsub : (Finset.univ : Finset G) ⊆ ({1} : Finset G) := by
      intro x hx
      simp only [Finset.mem_singleton]
      by_contra hx1
      exact h ⟨x, hx1⟩
    have hcard_le : Fintype.card G ≤ 1 := by
      simpa only [Finset.card_univ, Finset.card_singleton] using Finset.card_le_card hsub
    omega
  obtain ⟨s, hlen, hlarge⟩ := exists_large_reachable (G := G) hg₀
  let final : List G := (s.map Inv.inv).reverse ++ s
  refine ⟨final, ?_, ?_⟩
  · simp only [final, List.length_append, List.length_reverse, List.length_map]
    rw [hlen]
    ring
  intro g
  let A := reachable s
  have hAcard : A.card = (reachable s).card := rfl
  have hright_card : (A.image (fun a => a * g)).card = A.card := by
    exact Finset.card_image_of_injective A (fun a b h => by simpa using mul_right_cancel h)
  have hinter_pos : 0 < (A ∩ A.image (fun a => a * g)).card := by
    have hcard_union := Finset.card_union_add_card_inter A (A.image (fun a => a * g))
    have hunion_le : (A ∪ A.image (fun a => a * g)).card ≤ Fintype.card G := by
      simpa only [Finset.card_univ] using Finset.card_le_univ (s := A ∪ A.image (fun a => a * g))
    rw [hright_card] at hcard_union
    rw [hAcard] at hcard_union
    omega
  rcases Finset.card_pos.mp hinter_pos with ⟨y, hy⟩
  have hyA : y ∈ A := (Finset.mem_inter.mp hy).1
  have hyimg : y ∈ A.image (fun a => a * g) := (Finset.mem_inter.mp hy).2
  rcases Finset.mem_image.mp hyimg with ⟨a, haA, hay⟩
  rw [mem_reachable] at haA hyA
  rcases haA with ⟨ta, hta, hprodta⟩
  rcases hyA with ⟨tb, htb, hprodtb⟩
  refine ⟨(ta.map Inv.inv).reverse ++ tb, ?_, ?_⟩
  · apply List.Sublist.append
    · exact (hta.map Inv.inv).reverse
    · exact htb
  · rw [List.prod_append]
    have hinvprod : (ta.map Inv.inv).reverse.prod = a⁻¹ := by
      rw [← hprodta]
      exact (List.prod_inv_reverse ta).symm
    rw [hinvprod, hprodtb]
    rw [← hay]
    group

end Putnam2008A6

/--
Prove that there exists a constant $c>0$ such that in every nontrivial finite group $G$ there exists a sequence of length at most $c \log |G|$ with the property that each element of $G$ equals the product of some subsequence. (The elements of $G$ in the sequence are not required to be distinct. A \emph{subsequence} of a sequence is obtained by selecting some of the terms, not necessarily consecutive, without reordering them; for example, $4, 4, 2$ is a subsequence of $2, 4, 6, 4, 2$, but $2, 2, 4$ is not.)
-/
theorem putnam_2008_a6
: ∃ c : ℝ, c > 0 ∧ ∀ G [Group G] (fing : Fintype G), fing.card > 1 → ∃ s : List G, s.length ≤ c * Real.log (fing.card : ℝ) ∧ ∀ g : G, ∃ t : List G, t.Sublist s ∧ t.prod = g :=
by
  classical
  refine ⟨8 / Real.log 2, ?_, ?_⟩
  · positivity
  intro G _ fing hcard
  letI : Fintype G := fing
  letI : DecidableEq G := Classical.decEq G
  have hcard' : 1 < Fintype.card G := by
    change 1 < fing.card
    exact hcard
  obtain ⟨s, hlen, hcover⟩ := Putnam2008A6.exists_covering_sequence (G := G) hcard'
  refine ⟨s, ?_, hcover⟩
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let N := Fintype.card G
  have hN_eq : N = fing.card := by rfl
  have hN_two_nat : 2 ≤ N := by omega
  have hN_two_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_two_nat
  have hlogb_ge_one : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    have hmono := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by norm_num : (0 : ℝ) < 2) hN_two_real
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hmono
  have hlog2_le : (Nat.log2 N : ℝ) ≤ Real.logb 2 (N : ℝ) := Real.log2_le_logb N
  have hlen_bound_logb : (s.length : ℝ) ≤ 8 * Real.logb 2 (N : ℝ) := by
    rw [hlen]
    norm_num
    nlinarith
  have hconvert : 8 * Real.logb 2 (N : ℝ) = (8 / Real.log 2) * Real.log (N : ℝ) := by
    rw [← Real.log_div_log]
    field_simp [ne_of_gt hlog2_pos]
  calc
    (s.length : ℝ) ≤ 8 * Real.logb 2 (N : ℝ) := hlen_bound_logb
    _ = (8 / Real.log 2) * Real.log (N : ℝ) := hconvert
    _ = (8 / Real.log 2) * Real.log (fing.card : ℝ) := by rw [hN_eq]
