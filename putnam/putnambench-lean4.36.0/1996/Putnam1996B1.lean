import Mathlib

private def putnam_1996_b1_good (n : ℕ) (s : Finset ℕ) : Prop :=
  (s : Set ℕ) ⊆ Set.Icc 1 n ∧ s.card ∈ s ∧ ∀ m ∈ s, s.card ≤ m

private def putnam_1996_b1_goodFinset (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 n).powerset).filter fun s => s.card ∈ s ∧ ∀ m ∈ s, s.card ≤ m

private lemma putnam_1996_b1_mem_goodFinset {n : ℕ} {s : Finset ℕ} :
    s ∈ putnam_1996_b1_goodFinset n ↔ putnam_1996_b1_good n s := by
  constructor
  · intro hs
    rcases (Finset.mem_filter.mp hs) with ⟨hp, hcard, hleast⟩
    refine ⟨?_, hcard, hleast⟩
    intro x hx
    exact Finset.mem_Icc.mp ((Finset.mem_powerset.mp hp) hx)
  · intro hs
    rcases hs with ⟨hsub, hcard, hleast⟩
    rw [putnam_1996_b1_goodFinset, Finset.mem_filter]
    refine ⟨?_, hcard, hleast⟩
    rw [Finset.mem_powerset]
    intro x hx
    exact Finset.mem_Icc.mpr (hsub hx)

private lemma putnam_1996_b1_minimal_iff
    (selfish : Finset ℕ → Prop)
    (hselfish : ∀ s : Finset ℕ, selfish s = (s.card ∈ s))
    {n : ℕ} {s : Finset ℕ}
    (hsn : (s : Set ℕ) ⊆ Set.Icc 1 n) :
    selfish s ∧ (∀ ss : Finset ℕ, ss ⊂ s → ¬ selfish ss) ↔
      s.card ∈ s ∧ ∀ m ∈ s, s.card ≤ m := by
  classical
  constructor
  · rintro ⟨hs_selfish, hs_min⟩
    have hcard : s.card ∈ s := by
      simpa [hselfish s] using hs_selfish
    refine ⟨hcard, ?_⟩
    intro m hm
    by_contra hle
    have hlt : m < s.card := Nat.lt_of_not_ge hle
    have hmpos : 1 ≤ m := (Set.mem_Icc.mp (hsn hm)).1
    have hm_pred_le : m - 1 ≤ (s.erase m).card := by
      rw [Finset.card_erase_of_mem hm]
      omega
    obtain ⟨u, hu_sub, hu_card⟩ := Finset.exists_subset_card_eq hm_pred_le
    have hmu : m ∉ u := by
      intro hmu
      exact (Finset.mem_erase.mp (hu_sub hmu)).1 rfl
    have hss_card : (insert m u).card = m := by
      rw [Finset.card_insert_of_notMem hmu, hu_card]
      omega
    have hss_subset : insert m u ⊆ s := by
      rw [Finset.insert_subset_iff]
      exact ⟨hm, fun x hx => Finset.erase_subset m s (hu_sub hx)⟩
    have hss_ssub : insert m u ⊂ s := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hss_subset, ?_⟩
      intro heq
      have : (insert m u).card = s.card := by rw [heq]
      omega
    have hss_selfish : selfish (insert m u) := by
      have : (insert m u).card ∈ insert m u := by
        rw [hss_card]
        exact Finset.mem_insert_self m u
      simpa [hselfish (insert m u)] using this
    exact hs_min (insert m u) hss_ssub hss_selfish
  · rintro ⟨hcard, hleast⟩
    refine ⟨?_, ?_⟩
    · simpa [hselfish s] using hcard
    · intro ss hss hss_selfish
      have hss_card : ss.card ∈ ss := by
        simpa [hselfish ss] using hss_selfish
      have hss_sub : ss ⊆ s := (Finset.ssubset_iff_subset_ne.mp hss).1
      have hle : s.card ≤ ss.card := hleast ss.card (hss_sub hss_card)
      have hlt : ss.card < s.card := Finset.card_lt_card hss
      omega

private def putnam_1996_b1_blocks (n : ℕ) (p : ℕ × ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc (p.2 + 2) n).powersetCard p.2).image fun t => insert (p.2 + 1) t

private lemma putnam_1996_b1_mem_blocks {n : ℕ} {p : ℕ × ℕ} {s : Finset ℕ} :
    s ∈ putnam_1996_b1_blocks n p ↔
      ∃ t : Finset ℕ, t ⊆ Finset.Icc (p.2 + 2) n ∧ t.card = p.2 ∧
        s = insert (p.2 + 1) t := by
  constructor
  · intro hs
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    rcases Finset.mem_powersetCard.mp ht with ⟨hsub, hcard⟩
    exact ⟨t, hsub, hcard, rfl⟩
  · rintro ⟨t, hsub, hcard, rfl⟩
    rw [putnam_1996_b1_blocks, Finset.mem_image]
    exact ⟨t, Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, rfl⟩

private lemma putnam_1996_b1_card_mem_blocks {n : ℕ} {p : ℕ × ℕ} {s : Finset ℕ}
    (hs : s ∈ putnam_1996_b1_blocks n p) : s.card = p.2 + 1 := by
  rcases putnam_1996_b1_mem_blocks.mp hs with ⟨t, hsub, hcard, rfl⟩
  have hnot : p.2 + 1 ∉ t := by
    intro ht
    have htI := hsub ht
    have : p.2 + 2 ≤ p.2 + 1 := (Finset.mem_Icc.mp htI).1
    omega
  rw [Finset.card_insert_of_notMem hnot, hcard]

private lemma putnam_1996_b1_blocks_pairwiseDisjoint (n : ℕ) :
    (↑(Finset.HasAntidiagonal.antidiagonal (n - 1)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (putnam_1996_b1_blocks n) := by
  intro p hp q hq hpq
  change Disjoint (putnam_1996_b1_blocks n p) (putnam_1996_b1_blocks n q)
  rw [Finset.disjoint_left]
  intro s hsp hsq
  have hpcard := putnam_1996_b1_card_mem_blocks hsp
  have hqcard := putnam_1996_b1_card_mem_blocks hsq
  have hp_sum : p.1 + p.2 = n - 1 := by
    have hp' : p ∈ Finset.HasAntidiagonal.antidiagonal (n - 1) := by simpa using hp
    simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hp'
  have hq_sum : q.1 + q.2 = n - 1 := by
    have hq' : q ∈ Finset.HasAntidiagonal.antidiagonal (n - 1) := by simpa using hq
    simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hq'
  have h2 : p.2 = q.2 := by omega
  have h1 : p.1 = q.1 := by omega
  exact hpq (Prod.ext h1 h2)

private lemma putnam_1996_b1_block_card {n : ℕ} (hn : 1 ≤ n) {p : ℕ × ℕ}
    (hp : p ∈ Finset.HasAntidiagonal.antidiagonal (n - 1)) :
    (putnam_1996_b1_blocks n p).card = p.1.choose p.2 := by
  have hinj : Set.InjOn (fun t : Finset ℕ => insert (p.2 + 1) t)
      ↑((Finset.Icc (p.2 + 2) n).powersetCard p.2) := by
    refine ((Finset.insert_erase_invOn (a := p.2 + 1)).2.injOn).mono ?_
    intro t ht hmem
    have ht' : t ∈ (Finset.Icc (p.2 + 2) n).powersetCard p.2 := by simpa using ht
    have hsub : t ⊆ Finset.Icc (p.2 + 2) n := (Finset.mem_powersetCard.mp ht').1
    have htI := hsub hmem
    have : p.2 + 2 ≤ p.2 + 1 := (Finset.mem_Icc.mp htI).1
    omega
  rw [putnam_1996_b1_blocks, Finset.card_image_of_injOn hinj, Finset.card_powersetCard]
  have hsum : p.1 + p.2 = n - 1 := by
    simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hp
  have hcard : (Finset.Icc (p.2 + 2) n).card = p.1 := by
    rw [Nat.card_Icc]
    omega
  rw [hcard]

private lemma putnam_1996_b1_goodFinset_eq_biUnion (n : ℕ) (hn : 1 ≤ n) :
    putnam_1996_b1_goodFinset n =
      (Finset.HasAntidiagonal.antidiagonal (n - 1)).biUnion (putnam_1996_b1_blocks n) := by
  ext s
  constructor
  · intro hs
    rcases putnam_1996_b1_mem_goodFinset.mp hs with ⟨hsub, hcard, hleast⟩
    let k := s.card
    have hk_mem : k ∈ s := hcard
    have hk_bounds : 1 ≤ k ∧ k ≤ n := Set.mem_Icc.mp (hsub hk_mem)
    let p : ℕ × ℕ := (n - k, k - 1)
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]
      dsimp [p]
      omega
    · rw [putnam_1996_b1_mem_blocks]
      refine ⟨s.erase k, ?_, ?_, ?_⟩
      · intro x hx
        have hx' := Finset.mem_erase.mp hx
        rcases hx' with ⟨hx_ne, hx_s⟩
        have hx_lower : k ≤ x := hleast x hx_s
        have hx_upper : x ≤ n := (Set.mem_Icc.mp (hsub hx_s)).2
        rw [Finset.mem_Icc]
        dsimp [p]
        constructor <;> omega
      · dsimp [p, k]
        rw [Finset.card_erase_of_mem hcard]
      · dsimp [p]
        have hkpred : k - 1 + 1 = k := Nat.sub_add_cancel hk_bounds.1
        rw [hkpred]
        exact (Finset.insert_erase hk_mem).symm
  · intro hs
    rw [Finset.mem_biUnion] at hs
    rcases hs with ⟨p, hp, hsp⟩
    rcases putnam_1996_b1_mem_blocks.mp hsp with ⟨t, hsub, hcard, rfl⟩
    rw [putnam_1996_b1_mem_goodFinset]
    have hsum : p.1 + p.2 = n - 1 := by
      simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hp
    have hk_upper : p.2 + 1 ≤ n := by omega
    have hnot : p.2 + 1 ∉ t := by
      intro ht
      have htI := hsub ht
      have : p.2 + 2 ≤ p.2 + 1 := (Finset.mem_Icc.mp htI).1
      omega
    have hcard_insert : (insert (p.2 + 1) t).card = p.2 + 1 := by
      rw [Finset.card_insert_of_notMem hnot, hcard]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hxfin : x ∈ insert (p.2 + 1) t := by simpa using hx
      rw [Set.mem_Icc]
      rw [Finset.mem_insert] at hxfin
      rcases hxfin with rfl | ht
      · exact ⟨by omega, hk_upper⟩
      · have htI := Finset.mem_Icc.mp (hsub ht)
        exact ⟨by omega, htI.2⟩
    · rw [hcard_insert]
      exact Finset.mem_insert_self (p.2 + 1) t
    · intro m hm
      rw [hcard_insert]
      rw [Finset.mem_insert] at hm
      rcases hm with rfl | ht
      · omega
      · have htI := Finset.mem_Icc.mp (hsub ht)
        omega

private lemma putnam_1996_b1_goodFinset_card (n : ℕ) (hn : 1 ≤ n) :
    (putnam_1996_b1_goodFinset n).card = Nat.fib n := by
  calc
    (putnam_1996_b1_goodFinset n).card
        = ((Finset.HasAntidiagonal.antidiagonal (n - 1)).biUnion (putnam_1996_b1_blocks n)).card := by
            rw [putnam_1996_b1_goodFinset_eq_biUnion n hn]
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n - 1), (putnam_1996_b1_blocks n p).card := by
            rw [Finset.card_biUnion (putnam_1996_b1_blocks_pairwiseDisjoint n)]
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n - 1), p.1.choose p.2 := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            exact putnam_1996_b1_block_card hn hp
    _ = Nat.fib n := by
            rw [← Nat.fib_succ_eq_sum_choose (n - 1)]
            congr
            omega

abbrev putnam_1996_b1_solution : ℕ → ℕ := Nat.fib
-- Nat.fib
/--
Define a \emph{selfish} set to be a set which has its own cardinality (number of elements) as an element. Find, with proof, the number of subsets of $\{1,2,\ldots,n\}$ which are \emph{minimal} selfish sets, that is, selfish sets none of whose proper subsets is selfish.
-/
theorem putnam_1996_b1
(selfish : Finset ℕ → Prop)
(n : ℕ)
(hselfish : ∀ s : Finset ℕ, selfish s = (s.card ∈ s))
(npos : n ≥ 1)
: {s : Finset ℕ | (s : Set ℕ) ⊆ Set.Icc 1 n ∧ selfish s ∧ (∀ ss : Finset ℕ, ss ⊂ s → ¬selfish ss)}.encard = putnam_1996_b1_solution n :=
by
  classical
  have htarget :
      {s : Finset ℕ |
          (s : Set ℕ) ⊆ Set.Icc 1 n ∧ selfish s ∧
            (∀ ss : Finset ℕ, ss ⊂ s → ¬selfish ss)} =
        (putnam_1996_b1_goodFinset n : Set (Finset ℕ)) := by
    ext s
    rw [Set.mem_setOf_eq]
    change ((s : Set ℕ) ⊆ Set.Icc 1 n ∧ selfish s ∧
        (∀ ss : Finset ℕ, ss ⊂ s → ¬selfish ss)) ↔
      s ∈ putnam_1996_b1_goodFinset n
    rw [putnam_1996_b1_mem_goodFinset]
    constructor
    · rintro ⟨hsub, hs_selfish, hs_min⟩
      exact ⟨hsub,
        (putnam_1996_b1_minimal_iff selfish hselfish hsub).mp ⟨hs_selfish, hs_min⟩⟩
    · rintro ⟨hsub, hcard, hleast⟩
      have hmin := (putnam_1996_b1_minimal_iff selfish hselfish hsub).mpr
        ⟨hcard, hleast⟩
      exact ⟨hsub, hmin.1, hmin.2⟩
  rw [htarget, putnam_1996_b1_solution, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast putnam_1996_b1_goodFinset_card n npos
