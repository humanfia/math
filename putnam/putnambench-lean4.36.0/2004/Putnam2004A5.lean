import Mathlib

open Nat Topology Filter
open SimpleGraph

private abbrev GridSide (m n : ℕ) :=
  (Fin m × Fin (n - 1)) ⊕ (Fin (m - 1) × Fin n)

private abbrev GridBlock (m n : ℕ) :=
  Fin (m - 1) × Fin (n - 1)

private def sideA {m n : ℕ} : GridSide m n → Fin m × Fin n
  | Sum.inl e => (e.1, ⟨e.2.1, by omega⟩)
  | Sum.inr e => (⟨e.1.1, by omega⟩, e.2)

private def sideB {m n : ℕ} : GridSide m n → Fin m × Fin n
  | Sum.inl e => (e.1, ⟨e.2.1 + 1, by omega⟩)
  | Sum.inr e => (⟨e.1.1 + 1, by omega⟩, e.2)

private def sideRel {m n : ℕ} (e : GridSide m n) (P Q : Fin m × Fin n) : Prop :=
  (P = sideA e ∧ Q = sideB e) ∨ (P = sideB e ∧ Q = sideA e)

private def gridAdj {m n : ℕ} (P Q : Fin m × Fin n) : Prop :=
  P.1.1 = Q.1.1 ∧ Nat.dist P.2.1 Q.2.1 = 1 ∨
    P.2.1 = Q.2.1 ∧ Nat.dist P.1.1 Q.1.1 = 1

private def blockUL {m n : ℕ} (b : GridBlock m n) : Fin m × Fin n :=
  (⟨b.1.1, by omega⟩, ⟨b.2.1, by omega⟩)

private def blockUR {m n : ℕ} (b : GridBlock m n) : Fin m × Fin n :=
  (⟨b.1.1, by omega⟩, ⟨b.2.1 + 1, by omega⟩)

private def blockLL {m n : ℕ} (b : GridBlock m n) : Fin m × Fin n :=
  (⟨b.1.1 + 1, by omega⟩, ⟨b.2.1, by omega⟩)

private def blockLR {m n : ℕ} (b : GridBlock m n) : Fin m × Fin n :=
  (⟨b.1.1 + 1, by omega⟩, ⟨b.2.1 + 1, by omega⟩)

private def blockTopSide {m n : ℕ} (b : GridBlock m n) : GridSide m n :=
  Sum.inl (⟨⟨b.1.1, by omega⟩, b.2⟩)

private def blockLowerSide {m n : ℕ} (b : GridBlock m n) : GridSide m n :=
  Sum.inl (⟨⟨b.1.1 + 1, by omega⟩, b.2⟩)

private def blockLeftSide {m n : ℕ} (b : GridBlock m n) : GridSide m n :=
  Sum.inr (⟨b.1, ⟨b.2.1, by omega⟩⟩)

private def blockRightSide {m n : ℕ} (b : GridBlock m n) : GridSide m n :=
  Sum.inr (⟨b.1, ⟨b.2.1 + 1, by omega⟩⟩)

private def sameSide {m n : ℕ} (C : Fin m × Fin n → Prop) (e : GridSide m n) : Prop :=
  C (sideA e) = C (sideB e)

private def blockMono {m n : ℕ} (C : Fin m × Fin n → Prop) (b : GridBlock m n) : Prop :=
  C (blockUL b) = C (blockUR b) ∧
    C (blockUL b) = C (blockLL b) ∧
    C (blockUL b) = C (blockLR b)

private def deletedSide {m n : ℕ} (C : Fin m × Fin n → Prop) (e : GridSide m n) : Prop :=
  ∃ b : GridBlock m n, blockMono C b ∧ e = blockLowerSide b

private def retainedSide {m n : ℕ} (C : Fin m × Fin n → Prop) (e : GridSide m n) : Prop :=
  sameSide C e ∧ ¬ deletedSide C e

private lemma side_ne {m n : ℕ} (e : GridSide m n) : sideA e ≠ sideB e := by
  cases e with
  | inl e =>
      intro h
      have hcol : e.2.1 = e.2.1 + 1 := congrArg (fun P : Fin m × Fin n => P.2.1) h
      omega
  | inr e =>
      intro h
      have hrow : e.1.1 = e.1.1 + 1 := congrArg (fun P : Fin m × Fin n => P.1.1) h
      omega

private lemma sideRel_symm {m n : ℕ} {e : GridSide m n} {P Q : Fin m × Fin n} :
    sideRel e P Q → sideRel e Q P := by
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

private lemma gridAdj_iff_exists_side {m n : ℕ} (P Q : Fin m × Fin n) :
    gridAdj P Q ↔ ∃ e : GridSide m n, sideRel e P Q := by
  constructor
  · intro h
    rcases P with ⟨i, j⟩
    rcases Q with ⟨k, l⟩
    rcases h with ⟨hrow, hdist⟩ | ⟨hcol, hdist⟩
    · have hrow' : i.1 = k.1 := by simpa using hrow
      by_cases hjl : j.1 ≤ l.1
      · have hsub : l.1 - j.1 = 1 := by
          simpa [Nat.dist_eq_sub_of_le hjl] using hdist
        have hl : l.1 = j.1 + 1 := by omega
        refine ⟨Sum.inl (⟨i, ⟨j.1, by omega⟩⟩), Or.inl ?_⟩
        constructor
        · simp [sideA]
        · ext
          · simp [sideB]
            omega
          · simp [sideB, hl]
      · have hlj : l.1 ≤ j.1 := by omega
        have hsub : j.1 - l.1 = 1 := by
          simpa [Nat.dist_comm j.1 l.1, Nat.dist_eq_sub_of_le hlj] using hdist
        have hj : j.1 = l.1 + 1 := by omega
        refine ⟨Sum.inl (⟨k, ⟨l.1, by omega⟩⟩), Or.inr ?_⟩
        constructor
        · ext
          · simp [sideB]
            omega
          · simp [sideB, hj]
        · simp [sideA]
    · have hcol' : j.1 = l.1 := by simpa using hcol
      by_cases hik : i.1 ≤ k.1
      · have hsub : k.1 - i.1 = 1 := by
          simpa [Nat.dist_eq_sub_of_le hik] using hdist
        have hk : k.1 = i.1 + 1 := by omega
        refine ⟨Sum.inr (⟨⟨i.1, by omega⟩, j⟩), Or.inl ?_⟩
        constructor
        · simp [sideA]
        · ext
          · simp [sideB, hk]
          · simp [sideB]
            omega
      · have hki : k.1 ≤ i.1 := by omega
        have hsub : i.1 - k.1 = 1 := by
          simpa [Nat.dist_comm i.1 k.1, Nat.dist_eq_sub_of_le hki] using hdist
        have hi : i.1 = k.1 + 1 := by omega
        refine ⟨Sum.inr (⟨⟨k.1, by omega⟩, l⟩), Or.inr ?_⟩
        constructor
        · ext
          · simp [sideB, hi]
          · simp [sideB]
            omega
        · simp [sideA]
  · rintro ⟨e, he⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases e with
      | inl e =>
          left
          simp [sideA, sideB, Nat.dist_eq_sub_of_le]
      | inr e =>
          right
          simp [sideA, sideB, Nat.dist_eq_sub_of_le]
    · cases e with
      | inl e =>
          left
          simp [sideA, sideB, Nat.dist_comm, Nat.dist_eq_sub_of_le]
      | inr e =>
          right
          simp [sideA, sideB, Nat.dist_comm, Nat.dist_eq_sub_of_le]

private def reducedGraph {m n : ℕ} (C : Fin m × Fin n → Prop) :
    SimpleGraph (Fin m × Fin n) where
  Adj P Q := ∃ e : GridSide m n, retainedSide C e ∧ sideRel e P Q
  symm := ⟨by
    rintro P Q ⟨e, he, hPQ⟩
    exact ⟨e, he, sideRel_symm hPQ⟩⟩
  loopless := ⟨by
    rintro P ⟨e, he, hPP⟩
    rcases hPP with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact side_ne e (hA.symm.trans hB)
    · exact side_ne e (hB.symm.trans hA)⟩

private lemma reduced_adj_of_retained {m n : ℕ} {C : Fin m × Fin n → Prop}
    {e : GridSide m n} (he : retainedSide C e) :
    (reducedGraph C).Adj (sideA e) (sideB e) :=
  ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

private lemma reduced_adj_same {m n : ℕ} {C : Fin m × Fin n → Prop}
    {P Q : Fin m × Fin n} (h : (reducedGraph C).Adj P Q) : C P = C Q := by
  rcases h with ⟨e, he, hPQ⟩
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact he.1
  · exact he.1.symm

private lemma reduced_adj_gridAdj {m n : ℕ} {C : Fin m × Fin n → Prop}
    {P Q : Fin m × Fin n} (h : (reducedGraph C).Adj P Q) : gridAdj P Q := by
  rcases h with ⟨e, he, hPQ⟩
  exact (gridAdj_iff_exists_side P Q).2 ⟨e, hPQ⟩

private lemma blockLowerSide_injective {m n : ℕ} :
    Function.Injective (blockLowerSide (m := m) (n := n)) := by
  intro b₁ b₂ h
  rcases b₁ with ⟨r₁, c₁⟩
  rcases b₂ with ⟨r₂, c₂⟩
  simp [blockLowerSide] at h
  rcases h with ⟨hr, hc⟩
  ext <;> simp at hr hc ⊢
  · omega
  · simpa using congrArg Fin.val hc

private lemma block_left_retained {m n : ℕ} {C : Fin m × Fin n → Prop}
    {b : GridBlock m n} (hb : blockMono C b) :
    retainedSide C (blockLeftSide b) := by
  constructor
  · simpa [retainedSide, sameSide, blockLeftSide, sideA, sideB, blockUL, blockLL]
      using hb.2.1
  · rintro ⟨b', _hb', hside⟩
    cases hside

private lemma block_right_retained {m n : ℕ} {C : Fin m × Fin n → Prop}
    {b : GridBlock m n} (hb : blockMono C b) :
    retainedSide C (blockRightSide b) := by
  constructor
  · have hsame : C (blockUR b) = C (blockLR b) := hb.1.symm.trans hb.2.2
    simpa [retainedSide, sameSide, blockRightSide, sideA, sideB, blockUR, blockLR]
      using hsame
  · rintro ⟨b', _hb', hside⟩
    cases hside

private lemma block_top_retained_of_not_deleted {m n : ℕ} {C : Fin m × Fin n → Prop}
    {b : GridBlock m n} (hb : blockMono C b) (hdel : ¬ deletedSide C (blockTopSide b)) :
    retainedSide C (blockTopSide b) := by
  constructor
  · simpa [retainedSide, sameSide, blockTopSide, sideA, sideB, blockUL, blockUR]
      using hb.1
  · exact hdel

private lemma block_lower_sameSide {m n : ℕ} {C : Fin m × Fin n → Prop}
    {b : GridBlock m n} (hb : blockMono C b) :
    sameSide C (blockLowerSide b) := by
  have hsame : C (blockLL b) = C (blockLR b) := hb.2.1.symm.trans hb.2.2
  simpa [sameSide, blockLowerSide, sideA, sideB, blockLL, blockLR] using hsame

private lemma lowerSide_reachable_of_blockMono {m n : ℕ} {C : Fin m × Fin n → Prop}
    (b : GridBlock m n) (hb : blockMono C b) :
    (reducedGraph C).Reachable (blockLL b) (blockLR b) := by
  classical
  refine Nat.strong_induction_on b.1.1
    (motive := fun r =>
      ∀ b : GridBlock m n, b.1.1 = r → blockMono C b →
        (reducedGraph C).Reachable (blockLL b) (blockLR b)) ?_ b rfl hb
  intro r ih b hr hb
  have hleft : (reducedGraph C).Reachable (blockLL b) (blockUL b) :=
    (Adj.reachable (reduced_adj_of_retained (block_left_retained hb))).symm
  have hright : (reducedGraph C).Reachable (blockUR b) (blockLR b) :=
    Adj.reachable (reduced_adj_of_retained (block_right_retained hb))
  have htop : (reducedGraph C).Reachable (blockUL b) (blockUR b) := by
    by_cases hdel : deletedSide C (blockTopSide b)
    · rcases hdel with ⟨b', hb', hside⟩
      have hroweq : b.1.1 = b'.1.1 + 1 := by
        have h := congrArg (fun e : GridSide m n => (sideA e).1.1) hside
        simpa [blockTopSide, blockLowerSide, sideA] using h
      have hlt : b'.1.1 < r := by omega
      have hreach := ih b'.1.1 hlt b' rfl hb'
      have hA : blockUL b = blockLL b' := by
        have h := congrArg sideA hside
        simpa [blockTopSide, blockLowerSide, sideA, blockUL, blockLL] using h
      have hB : blockUR b = blockLR b' := by
        have h := congrArg sideB hside
        simpa [blockTopSide, blockLowerSide, sideB, blockUR, blockLR] using h
      simpa [hA, hB] using hreach
    · exact Adj.reachable (reduced_adj_of_retained (block_top_retained_of_not_deleted hb hdel))
  exact (hleft.trans htop).trans hright

private lemma reduced_reachable_of_same_side {m n : ℕ} {C : Fin m × Fin n → Prop}
    (e : GridSide m n) (heq : sameSide C e) :
    (reducedGraph C).Reachable (sideA e) (sideB e) := by
  by_cases hdel : deletedSide C e
  · rcases hdel with ⟨b, hb, hside⟩
    have hreach := lowerSide_reachable_of_blockMono b hb
    have hA : sideA e = blockLL b := by
      have h := congrArg sideA hside
      simpa [blockLowerSide, sideA, blockLL] using h
    have hB : sideB e = blockLR b := by
      have h := congrArg sideB hside
      simpa [blockLowerSide, sideB, blockLR] using h
    simpa [hA, hB] using hreach
  · exact Adj.reachable (reduced_adj_of_retained ⟨heq, hdel⟩)

private noncomputable def retainedOrBlockEmbedding {m n : ℕ} (C : Fin m × Fin n → Prop) :
    ({e : GridSide m n // retainedSide C e} ⊕ {b : GridBlock m n // blockMono C b}) ↪
      {e : GridSide m n // sameSide C e} where
  toFun x :=
    match x with
    | Sum.inl e => ⟨e.1, e.2.1⟩
    | Sum.inr b => ⟨blockLowerSide b.1, block_lower_sameSide b.2⟩
  inj' := by
    intro x y h
    cases x with
    | inl e =>
        cases y with
        | inl f =>
            rcases e with ⟨e, he⟩
            rcases f with ⟨f, hf⟩
            simp at h ⊢
            exact h
        | inr b =>
            simp at h
            exfalso
            exact e.2.2 ⟨b.1, b.2, h⟩
    | inr b =>
        cases y with
        | inl e =>
            simp at h
            exfalso
            exact e.2.2 ⟨b.1, b.2, h.symm⟩
        | inr c =>
            simp at h
            have hbc : b.1 = c.1 := blockLowerSide_injective h
            rcases b with ⟨b, hb⟩
            rcases c with ⟨c, hc⟩
            simp at hbc ⊢
            exact hbc

private lemma retained_add_blocks_le_same {m n : ℕ} (C : Fin m × Fin n → Prop) :
    Nat.card {e : GridSide m n // retainedSide C e} +
      Nat.card {b : GridBlock m n // blockMono C b} ≤
        Nat.card {e : GridSide m n // sameSide C e} := by
  classical
  have h := Nat.card_le_card_of_injective (retainedOrBlockEmbedding C) (retainedOrBlockEmbedding C).injective
  simpa [Nat.card_sum] using h

private noncomputable def retainedSideEdgeMap {m n : ℕ} (C : Fin m × Fin n → Prop) :
    {e : GridSide m n // retainedSide C e} → (reducedGraph C).edgeSet :=
  fun e => ⟨s(sideA e.1, sideB e.1),
    (SimpleGraph.mem_edgeSet (reducedGraph C)).2 (reduced_adj_of_retained e.2)⟩

private lemma retainedSideEdgeMap_surjective {m n : ℕ} (C : Fin m × Fin n → Prop) :
    Function.Surjective (retainedSideEdgeMap C) := by
  rintro ⟨E, hE⟩
  induction E using Sym2.inductionOn with
  | hf P Q =>
      have hAdj : (reducedGraph C).Adj P Q := (SimpleGraph.mem_edgeSet (reducedGraph C)).1 hE
      rcases hAdj with ⟨e, he, hrel⟩
      refine ⟨⟨e, he⟩, Subtype.ext ?_⟩
      rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap

private lemma edge_card_le_retained {m n : ℕ} (C : Fin m × Fin n → Prop) :
    Nat.card (reducedGraph C).edgeSet ≤ Nat.card {e : GridSide m n // retainedSide C e} := by
  classical
  exact Nat.card_le_card_of_surjective (retainedSideEdgeMap C) (retainedSideEdgeMap_surjective C)

private def benchConnected {m n : ℕ} [Inhabited (Fin m × Fin n)] (C : Fin m × Fin n → Prop)
    (P Q : Fin m × Fin n) : Prop :=
  ∃ (S : List (Fin m × Fin n)) (hS : S ≠ []),
    S.head hS = P ∧ S.getLast hS = Q ∧
      (∃ p : Prop, ∀ i ∈ Finset.range S.length, C S[i]! = p) ∧
      (∀ i ∈ Finset.range (S.length - 1), gridAdj S[i]! S[i+1]!)

private lemma reachable_of_isChain_reachable {V : Type*} {G : SimpleGraph V}
    {l : List V} (hchain : l.IsChain G.Reachable) (hne : l ≠ []) :
    G.Reachable (l.head hne) (l.getLast hne) := by
  cases l with
  | nil => contradiction
  | cons x xs =>
      induction xs generalizing x with
      | nil =>
          simp
      | cons y ys ih =>
          rw [List.isChain_cons] at hchain
          have hxy : G.Reachable x y := hchain.1 y (by simp)
          have htail : (y :: ys).IsChain G.Reachable := hchain.2
          have hrest : G.Reachable ((y :: ys).head (by simp)) ((y :: ys).getLast (by simp)) :=
            ih y htail (by simp)
          simpa using hxy.trans hrest

private lemma colors_eq_head_of_chain {m n : ℕ} {C : Fin m × Fin n → Prop} :
    ∀ {x : Fin m × Fin n} {xs : List (Fin m × Fin n)},
      (x :: xs).IsChain (reducedGraph C).Adj →
      ∀ y ∈ x :: xs, C y = C x
  | x, [], _hchain, y, hy => by
      simp at hy
      subst y
      rfl
  | x, y :: ys, hchain, z, hz => by
      rw [List.isChain_cons] at hchain
      have hxy : (reducedGraph C).Adj x y := by
        exact hchain.1 y (by simp)
      have htail : (y :: ys).IsChain (reducedGraph C).Adj := hchain.2
      simp at hz
      rcases hz with rfl | rfl | hz
      · rfl
      · exact (reduced_adj_same hxy).symm
      · have hzmem : z ∈ y :: ys := by simp [hz]
        have hzcolor := colors_eq_head_of_chain htail z hzmem
        exact hzcolor.trans (reduced_adj_same hxy).symm

private lemma colors_eq_head_of_chain_list {m n : ℕ} {C : Fin m × Fin n → Prop}
    {l : List (Fin m × Fin n)} (hchain : l.IsChain (reducedGraph C).Adj) (hne : l ≠ []) :
    ∀ y ∈ l, C y = C (l.head hne) := by
  cases l with
  | nil => contradiction
  | cons x xs =>
      intro y hy
      exact colors_eq_head_of_chain hchain y hy

private lemma benchConnected_of_reduced_reachable {m n : ℕ} [Inhabited (Fin m × Fin n)]
    {C : Fin m × Fin n → Prop}
    {P Q : Fin m × Fin n} (h : (reducedGraph C).Reachable P Q) :
    benchConnected C P Q := by
  rcases h with ⟨p⟩
  refine ⟨p.support, p.support_ne_nil, p.head_support, p.getLast_support, ?_, ?_⟩
  · refine ⟨C P, ?_⟩
    intro i hi
    have hi' : i < p.support.length := Finset.mem_range.mp hi
    have hget : p.support[i]! = p.support[i] := by
      simp [getElem!_def, List.getElem?_eq_getElem hi']
    have hmem : p.support[i]! ∈ p.support := by
      rw [hget]
      exact List.getElem_mem hi'
    have hcolors := colors_eq_head_of_chain_list p.isChain_adj_support p.support_ne_nil p.support[i]! hmem
    simpa [hget] using hcolors
  · intro i hi
    have hi' : i + 1 < p.support.length := by
      have : i < p.support.length - 1 := Finset.mem_range.mp hi
      omega
    have hi0 : i < p.support.length := by omega
    have hchain := (List.isChain_iff_getElem.mp p.isChain_adj_support) i hi'
    have hgrid := reduced_adj_gridAdj hchain
    simpa [getElem!_def, List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi'] using hgrid

private lemma reduced_reachable_of_benchConnected {m n : ℕ} [Inhabited (Fin m × Fin n)]
    {C : Fin m × Fin n → Prop}
    {P Q : Fin m × Fin n} (h : benchConnected C P Q) :
    (reducedGraph C).Reachable P Q := by
  rcases h with ⟨S, hS, hhead, hlast, ⟨p, hp⟩, hadj⟩
  have hchain : S.IsChain (reducedGraph C).Reachable := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi0 : i < S.length := by omega
    have hi1 : i + 1 < S.length := hi
    have hirange : i ∈ Finset.range (S.length - 1) := by
      rw [Finset.mem_range]
      omega
    have hgrid : gridAdj S[i] S[i + 1] := by
      have hraw := hadj i hirange
      simpa [getElem!_def, List.getElem?_eq_getElem hi0, List.getElem?_eq_getElem hi1] using hraw
    rcases (gridAdj_iff_exists_side S[i] S[i + 1]).1 hgrid with ⟨e, hside⟩
    have hc0 : C S[i] = p := by
      have hraw := hp i (Finset.mem_range.mpr hi0)
      simpa [getElem!_def, List.getElem?_eq_getElem hi0] using hraw
    have hc1 : C S[i + 1] = p := by
      have hraw := hp (i + 1) (Finset.mem_range.mpr hi1)
      simpa [getElem!_def, List.getElem?_eq_getElem hi1] using hraw
    have hsame : sameSide C e := by
      rcases hside with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · rw [sameSide, ← hA, ← hB]
        exact hc0.trans hc1.symm
      · rw [sameSide, ← hB, ← hA]
        exact hc1.trans hc0.symm
    have hreach := reduced_reachable_of_same_side e hsame
    rcases hside with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · simpa [hA, hB] using hreach
    · simpa [hA, hB] using hreach.symm
  have hreach := reachable_of_isChain_reachable hchain hS
  simpa [hhead, hlast] using hreach

private lemma benchConnected_iff_reduced_reachable {m n : ℕ} [Inhabited (Fin m × Fin n)]
    {C : Fin m × Fin n → Prop}
    {P Q : Fin m × Fin n} :
    benchConnected C P Q ↔ (reducedGraph C).Reachable P Q :=
  ⟨reduced_reachable_of_benchConnected, benchConnected_of_reduced_reachable⟩

private noncomputable def componentSigmaEquiv {V : Type*} (G : SimpleGraph V) :
    (Sigma fun C : G.ConnectedComponent => C) ≃ V where
  toFun x := x.2.1
  invFun v := ⟨G.connectedComponentMk v, ⟨v, ConnectedComponent.connectedComponentMk_mem⟩⟩
  left_inv x := by
    rcases x with ⟨C, v, hv⟩
    have hC : G.connectedComponentMk v = C := (ConnectedComponent.mem_supp_iff C v).mp hv
    subst C
    simp
  right_inv _ := rfl

private lemma sum_component_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C] :
    (∑ C : G.ConnectedComponent, Fintype.card C) = Fintype.card V := by
  classical
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (componentSigmaEquiv G)

private def componentEmbedding {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    C.toSimpleGraph ↪g G where
  toFun x := x.1
  inj' := by intro x y h; exact Subtype.ext h
  map_rel_iff' := by
    intro x y
    exact ConnectedComponent.toSimpleGraph_adj C x.2 y.2

private noncomputable def componentEdgeSigmaEmbedding {V : Type*} (G : SimpleGraph V) :
    (Sigma fun C : G.ConnectedComponent => C.toSimpleGraph.edgeSet) ↪ G.edgeSet where
  toFun x := (componentEmbedding G x.1).mapEdgeSet x.2
  inj' := by
    rintro ⟨C, e⟩ ⟨D, f⟩ h
    have hSym : Sym2.map (fun x : C => (x : V)) e.1 =
        Sym2.map (fun x : D => (x : V)) f.1 := by
      exact congrArg Subtype.val h
    let v : V := (e.1.out.1 : C)
    have hvC : v ∈ C.supp := (e.1.out.1 : C).2
    have hvD : v ∈ D.supp := by
      have hvmap : v ∈ Sym2.map (fun x : D => (x : V)) f.1 := by
        rw [← hSym]
        exact Sym2.mem_map.mpr ⟨e.1.out.1, Sym2.out_fst_mem e.1, rfl⟩
      rcases Sym2.mem_map.mp hvmap with ⟨d, _hd, hdv⟩
      rw [← hdv]
      exact d.2
    have hCD : C = D := ConnectedComponent.eq_of_common_vertex hvC hvD
    cases hCD
    have hef : e = f := (componentEmbedding G C).mapEdgeSet.injective h
    cases hef
    rfl

private lemma component_count_add_edges_ge_vertices {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] :
    Fintype.card V ≤ Fintype.card G.ConnectedComponent + Fintype.card G.edgeSet := by
  classical
  have hcomp : ∀ C : G.ConnectedComponent,
      Fintype.card C ≤ Fintype.card C.toSimpleGraph.edgeSet + 1 := by
    intro C
    have h := (ConnectedComponent.connected_toSimpleGraph (G := G) C).card_vert_le_card_edgeSet_add_one
    simpa [Nat.card_eq_fintype_card] using h
  have hsum : (∑ C : G.ConnectedComponent, Fintype.card C) ≤
      ∑ C : G.ConnectedComponent, (Fintype.card C.toSimpleGraph.edgeSet + 1) := by
    exact Finset.sum_le_sum (by intro C _; exact hcomp C)
  have hedge : (∑ C : G.ConnectedComponent, Fintype.card C.toSimpleGraph.edgeSet) ≤
      Fintype.card G.edgeSet := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_le_of_embedding (componentEdgeSigmaEmbedding G)
  calc
    Fintype.card V = ∑ C : G.ConnectedComponent, Fintype.card C := by
      exact (sum_component_card G).symm
    _ ≤ ∑ C : G.ConnectedComponent, (Fintype.card C.toSimpleGraph.edgeSet + 1) := hsum
    _ = (∑ C : G.ConnectedComponent, Fintype.card C.toSimpleGraph.edgeSet) +
          Fintype.card G.ConnectedComponent := by
      simp [Finset.sum_add_distrib]
    _ ≤ Fintype.card G.edgeSet + Fintype.card G.ConnectedComponent := by
      exact Nat.add_le_add_right hedge _
    _ = Fintype.card G.ConnectedComponent + Fintype.card G.edgeSet := by omega

private lemma component_count_add_edges_ge_vertices_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] :
    Nat.card V ≤ Nat.card G.ConnectedComponent + Nat.card G.edgeSet := by
  have h := component_count_add_edges_ge_vertices G
  simpa [Nat.card_eq_fintype_card] using h

private noncomputable def reachableRegionsEquivComponents {V : Type*} (G : SimpleGraph V) :
    {R : Set V | ∃ P ∈ R, ∀ Q, Q ∈ R ↔ G.Reachable P Q} ≃ G.ConnectedComponent where
  toFun R := G.connectedComponentMk (Classical.choose R.2)
  invFun C := ⟨C.supp, by
    refine ⟨C.out, C.out_eq, ?_⟩
    intro Q
    constructor
    · intro hQ
      exact ConnectedComponent.reachable_of_mem_supp C C.out_eq hQ
    · intro hQ
      rw [ConnectedComponent.mem_supp_iff]
      rw [← C.out_eq]
      exact ConnectedComponent.sound hQ.symm
  ⟩
  left_inv R := by
    rcases R with ⟨R, hR⟩
    dsimp only
    have hspec := Classical.choose_spec hR
    rcases hspec with ⟨_hPR, hRiff⟩
    apply Subtype.ext
    ext Q
    constructor
    · intro hQ
      rw [ConnectedComponent.mem_supp_iff] at hQ
      rw [hRiff Q]
      exact (ConnectedComponent.exact hQ).symm
    · intro hQ
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.sound ((hRiff Q).mp hQ)).symm
  right_inv C := by
    dsimp only
    let hreg : ∃ P ∈ C.supp, ∀ Q, Q ∈ C.supp ↔ G.Reachable P Q := by
      refine ⟨C.out, C.out_eq, ?_⟩
      intro Q
      constructor
      · intro hQ
        exact ConnectedComponent.reachable_of_mem_supp C C.out_eq hQ
      · intro hQ
        rw [ConnectedComponent.mem_supp_iff]
        rw [← C.out_eq]
        exact ConnectedComponent.sound hQ.symm
    have hspec := Classical.choose_spec hreg
    exact (ConnectedComponent.mem_supp_iff C (Classical.choose hreg)).mp hspec.1

private lemma reachable_regions_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    {R : Set V | ∃ P ∈ R, ∀ Q, Q ∈ R ↔ G.Reachable P Q}.ncard =
      Fintype.card G.ConnectedComponent := by
  classical
  rw [← Nat.card_coe_set_eq]
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr (reachableRegionsEquivComponents G)

private lemma reachable_regions_ncard_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    {R : Set V | ∃ P ∈ R, ∀ Q, Q ∈ R ↔ G.Reachable P Q}.ncard =
      Nat.card G.ConnectedComponent := by
  rw [reachable_regions_ncard G, Nat.card_eq_fintype_card]

private lemma region_count_lower {m n : ℕ} [Inhabited (Fin m × Fin n)]
    (C : Fin m × Fin n → Prop) :
    (({R : Set (Fin m × Fin n) | ∃ P ∈ R, ∀ Q, Q ∈ R ↔ benchConnected C P Q}.ncard : ℚ)
      ≥ (Nat.card (Fin m × Fin n) : ℚ)
        - Nat.card {e : GridSide m n // sameSide C e}
        + Nat.card {b : GridBlock m n // blockMono C b}) := by
  classical
  let G := reducedGraph C
  have hset :
      {R : Set (Fin m × Fin n) | ∃ P ∈ R, ∀ Q, Q ∈ R ↔ benchConnected C P Q} =
        {R : Set (Fin m × Fin n) | ∃ P ∈ R, ∀ Q, Q ∈ R ↔ G.Reachable P Q} := by
    ext R
    constructor
    · rintro ⟨P, hPR, hR⟩
      refine ⟨P, hPR, ?_⟩
      intro Q
      rw [hR Q, benchConnected_iff_reduced_reachable]
    · rintro ⟨P, hPR, hR⟩
      refine ⟨P, hPR, ?_⟩
      intro Q
      rw [hR Q, benchConnected_iff_reduced_reachable]
  have hregions :
      {R : Set (Fin m × Fin n) | ∃ P ∈ R, ∀ Q, Q ∈ R ↔ benchConnected C P Q}.ncard =
        Nat.card G.ConnectedComponent := by
    rw [hset]
    exact reachable_regions_ncard_nat G
  have hcomp := component_count_add_edges_ge_vertices_nat G
  have hedge := edge_card_le_retained C
  have hcr : Nat.card (Fin m × Fin n) ≤
      Nat.card G.ConnectedComponent + Nat.card {e : GridSide m n // retainedSide C e} := by
    exact hcomp.trans (Nat.add_le_add_left hedge _)
  have hret := retained_add_blocks_le_same C
  rw [hregions]
  have hcrQ : (Nat.card (Fin m × Fin n) : ℚ) ≤
      Nat.card G.ConnectedComponent + Nat.card {e : GridSide m n // retainedSide C e} := by
    exact_mod_cast hcr
  have hretQ : (Nat.card {e : GridSide m n // retainedSide C e} : ℚ) +
      Nat.card {b : GridBlock m n // blockMono C b} ≤
        Nat.card {e : GridSide m n // sameSide C e} := by
    exact_mod_cast hret
  linarith

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (b : α) :
    Fintype.card {x : α // x ≠ b} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl (fun x : α => x = b)]
  simp

private noncomputable def pairEqEquiv {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    {C : α → Prop // C a = C b} ≃ ({x : α // x ≠ b} → Prop) where
  toFun C x := C.1 x.1
  invFun F := ⟨fun x => if h : x = b then F ⟨a, hab⟩ else F ⟨x, h⟩, by simp⟩
  left_inv C := by
    ext x
    by_cases h : x = b
    · subst x
      simp [C.2]
    · simp [h]
  right_inv F := by
    ext x
    simp [x.2]

open Classical in
private lemma card_colorings_pair_eq {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) :
    Fintype.card {C : α → Prop // C a = C b} = 2 ^ (Fintype.card α - 1) := by
  classical
  rw [Fintype.card_congr (pairEqEquiv (α := α) hab)]
  rw [Fintype.card_fun, Fintype.card_prop, card_subtype_ne]

open Classical in
private lemma sum_card_pair_events {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (a b : β → α) (hab : ∀ e, a e ≠ b e) :
    (∑ C : α → Prop, Fintype.card {e : β // C (a e) = C (b e)}) =
      Fintype.card β * 2 ^ (Fintype.card α - 1) := by
  classical
  calc
    (∑ C : α → Prop, Fintype.card {e : β // C (a e) = C (b e)})
        = ∑ C : α → Prop, ∑ e : β, (if C (a e) = C (b e) then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro C _
          simp [Fintype.card_subtype, Finset.sum_boole]
    _ = ∑ e : β, ∑ C : α → Prop, (if C (a e) = C (b e) then 1 else 0) := by
          exact Finset.sum_comm
    _ = ∑ e : β, Fintype.card {C : α → Prop // C (a e) = C (b e)} := by
          refine Finset.sum_congr rfl ?_
          intro e _
          simp [Fintype.card_subtype, Finset.sum_boole]
    _ = ∑ e : β, 2 ^ (Fintype.card α - 1) := by
          refine Finset.sum_congr rfl ?_
          intro e _
          exact card_colorings_pair_eq (hab e)
    _ = Fintype.card β * 2 ^ (Fintype.card α - 1) := by
          simp [Finset.sum_const]

private lemma sum_nat_card_pair_events {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (a b : β → α) (hab : ∀ e, a e ≠ b e) :
    (∑ C : α → Prop, Nat.card {e : β // (C (a e) ↔ C (b e))}) =
      Fintype.card β * 2 ^ (Fintype.card α - 1) := by
  classical
  have hsame :
      (∑ C : α → Prop, Nat.card {e : β // (C (a e) ↔ C (b e))}) =
        ∑ C : α → Prop, Nat.card {e : β // C (a e) = C (b e)} := by
    refine Finset.sum_congr rfl ?_
    intro C _
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun e => propext_iff.symm))
  rw [hsame]
  simpa [Nat.card_eq_fintype_card] using sum_card_pair_events a b hab

private lemma card_subtype_notMem_three {α : Type*} [Fintype α] [DecidableEq α]
    {b c d : α} (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Fintype.card {x : α // x ∉ ({b, c, d} : Finset α)} = Fintype.card α - 3 := by
  rw [Fintype.card_subtype_compl (fun x : α => x ∈ ({b, c, d} : Finset α))]
  have hcard : Fintype.card {x : α // x ∈ ({b, c, d} : Finset α)} = 3 := by
    rw [Fintype.card_subtype]
    have hset : ({x | x ∈ ({b, c, d} : Finset α)} : Finset α) = ({b, c, d} : Finset α) := by
      ext x
      simp
    rw [hset]
    simp [hbc, hbd, hcd]
  rw [hcard]

private noncomputable def fourEqEquiv {α : Type*} [DecidableEq α]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    {C : α → Prop // C a = C b ∧ C a = C c ∧ C a = C d} ≃
      ({x : α // x ∉ ({b, c, d} : Finset α)} → Prop) where
  toFun C x := C.1 x.1
  invFun F := ⟨fun x =>
      if hb : x = b then F ⟨a, by simp [hab, hac, had]⟩
      else if hc : x = c then F ⟨a, by simp [hab, hac, had]⟩
      else if hd : x = d then F ⟨a, by simp [hab, hac, had]⟩
      else F ⟨x, by simp [hb, hc, hd]⟩, by simp⟩
  left_inv C := by
    ext x
    by_cases hb : x = b
    · subst x
      simp [C.2.1]
    · by_cases hc : x = c
      · subst x
        simp [hb, C.2.2.1]
      · by_cases hd : x = d
        · subst x
          simp [hb, hc, C.2.2.2]
        · simp [hb, hc, hd]
  right_inv F := by
    ext x
    have hb : (x : α) ≠ b := by
      intro h
      exact x.2 (by simp [h])
    have hc : (x : α) ≠ c := by
      intro h
      exact x.2 (by simp [h])
    have hd : (x : α) ≠ d := by
      intro h
      exact x.2 (by simp [h])
    simp [hb, hc, hd]

open Classical in
private lemma card_colorings_four_eq {α : Type*} [Fintype α] [DecidableEq α]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Fintype.card {C : α → Prop // C a = C b ∧ C a = C c ∧ C a = C d} =
      2 ^ (Fintype.card α - 3) := by
  classical
  rw [Fintype.card_congr (fourEqEquiv (α := α) hab hac had)]
  rw [Fintype.card_fun, Fintype.card_prop, card_subtype_notMem_three hbc hbd hcd]

open Classical in
private lemma sum_card_four_events {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (a b c d : β → α)
    (hab : ∀ e, a e ≠ b e) (hac : ∀ e, a e ≠ c e) (had : ∀ e, a e ≠ d e)
    (hbc : ∀ e, b e ≠ c e) (hbd : ∀ e, b e ≠ d e) (hcd : ∀ e, c e ≠ d e) :
    (∑ C : α → Prop,
      Fintype.card {e : β // C (a e) = C (b e) ∧ C (a e) = C (c e) ∧ C (a e) = C (d e)}) =
      Fintype.card β * 2 ^ (Fintype.card α - 3) := by
  classical
  calc
    (∑ C : α → Prop,
      Fintype.card {e : β // C (a e) = C (b e) ∧ C (a e) = C (c e) ∧ C (a e) = C (d e)})
        = ∑ C : α → Prop, ∑ e : β,
            (if C (a e) = C (b e) ∧ C (a e) = C (c e) ∧ C (a e) = C (d e) then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro C _
          simp [Fintype.card_subtype, Finset.sum_boole]
    _ = ∑ e : β, ∑ C : α → Prop,
            (if C (a e) = C (b e) ∧ C (a e) = C (c e) ∧ C (a e) = C (d e) then 1 else 0) := by
          exact Finset.sum_comm
    _ = ∑ e : β,
          Fintype.card {C : α → Prop // C (a e) = C (b e) ∧ C (a e) = C (c e) ∧ C (a e) = C (d e)} := by
          refine Finset.sum_congr rfl ?_
          intro e _
          simp [Fintype.card_subtype, Finset.sum_boole]
    _ = ∑ e : β, 2 ^ (Fintype.card α - 3) := by
          refine Finset.sum_congr rfl ?_
          intro e _
          exact card_colorings_four_eq (hab e) (hac e) (had e) (hbc e) (hbd e) (hcd e)
    _ = Fintype.card β * 2 ^ (Fintype.card α - 3) := by
          simp [Finset.sum_const]

private lemma sum_nat_card_four_events {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (a b c d : β → α)
    (hab : ∀ e, a e ≠ b e) (hac : ∀ e, a e ≠ c e) (had : ∀ e, a e ≠ d e)
    (hbc : ∀ e, b e ≠ c e) (hbd : ∀ e, b e ≠ d e) (hcd : ∀ e, c e ≠ d e) :
    (∑ C : α → Prop,
      Nat.card {e : β //
        (C (a e) ↔ C (b e)) ∧ (C (a e) ↔ C (c e)) ∧ (C (a e) ↔ C (d e))}) =
      Fintype.card β * 2 ^ (Fintype.card α - 3) := by
  classical
  have hsame :
      (∑ C : α → Prop,
        Nat.card {e : β //
          (C (a e) ↔ C (b e)) ∧ (C (a e) ↔ C (c e)) ∧ (C (a e) ↔ C (d e))}) =
          ∑ C : α → Prop,
            Nat.card {e : β // C (a e) = C (b e) ∧ C (a e) = C (c e) ∧ C (a e) = C (d e)} := by
    refine Finset.sum_congr rfl ?_
    intro C _
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun e => by simp))
  rw [hsame]
  simpa [Nat.card_eq_fintype_card] using
    sum_card_four_events a b c d hab hac had hbc hbd hcd

private lemma final_grid_arith (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ((2 : ℚ) ^ (m * n) * (m * n : ℚ)
      - (((m * (n - 1) + (m - 1) * n) * 2 ^ (m * n - 1) : ℕ) : ℚ)
      + ((((m - 1) * (n - 1)) * 2 ^ (m * n - 3) : ℕ) : ℚ))
      > (2 : ℚ) ^ (m * n) * (((m * n : ℕ) : ℚ) / 8) := by
  by_cases h3 : 3 ≤ m * n
  · have hNpos : 0 < m * n := Nat.mul_pos hm hn
    have hpow1 : (2 : ℚ) * 2 ^ (m * n - 1) = 2 ^ (m * n) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hNpos]
    have hpow13 : ((2 : ℚ) ^ (m * n - 1)) = 4 * (2 : ℚ) ^ (m * n - 3) := by
      rw [show m * n - 1 = (m * n - 3) + 2 by omega, pow_add]
      norm_num
      ring_nf
    have hpowpos : 0 < (2 : ℚ) ^ (m * n - 3) := by positivity
    norm_num [Nat.cast_add, Nat.cast_mul]
    rw [← hpow1, hpow13]
    have hm1 : (((m - 1 : ℕ) : ℚ)) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      norm_num
    have hn1 : (((n - 1 : ℕ) : ℚ)) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    rw [hm1, hn1]
    ring_nf
    have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
    have hn0 : (0 : ℚ) < n := by exact_mod_cast hn
    nlinarith [hpowpos, hm0, hn0]
  · have hNle : m * n ≤ 2 := by omega
    have hmle : m ≤ 2 := by
      by_contra hgt
      have hm3 : 3 ≤ m := by omega
      have hn1 : 1 ≤ n := by omega
      nlinarith [Nat.mul_le_mul hm3 hn1, hNle]
    have hnle : n ≤ 2 := by
      by_contra hgt
      have hn3 : 3 ≤ n := by omega
      have hm1 : 1 ≤ m := by omega
      nlinarith [Nat.mul_le_mul hm1 hn3, hNle]
    interval_cases m <;> interval_cases n <;> norm_num

/--
An $m \times n$ checkerboard is colored randomly: each square is independently assigned red or black with probability $1/2$. We say that two squares, $p$ and $q$, are in the same connected monochromatic region if there is a sequence of squares, all of the same color, starting at $p$ and ending at $q$, in which successive squares in the sequence share a common side. Show that the expected number of connected monochromatic regions is greater than $m n / 8$.
-/
theorem putnam_2004_a5
(m n : ℕ)
(mnpos : Inhabited (Fin m × Fin n))
(adj : (Fin m × Fin n) → (Fin m × Fin n) → Prop)
(connected : (Fin m × Fin n → Prop) → (Fin m × Fin n) → (Fin m × Fin n) → Prop)
(cmr : (Fin m × Fin n → Prop) → ℕ)
(hadj : adj = fun (⟨a, _⟩, ⟨b, _⟩) (⟨c, _⟩, ⟨d, _⟩) ↦ a = c ∧ Nat.dist b d = 1 ∨ b = d ∧ Nat.dist a c = 1)
(hconnected : connected = fun C P Q ↦ ∃ (S : List (Fin m × Fin n)) (hS : S ≠ []),
      S.head hS = P ∧ S.getLast hS = Q ∧ (∃ p : Prop, ∀ i ∈ Finset.range S.length, C S[i]! = p) ∧ (∀ i ∈ Finset.range (S.length - 1), adj S[i]! S[i+1]!))
(hcmr : cmr = fun C ↦ {R : Set (Fin m × Fin n) | ∃ P ∈ R, ∀ Q, Q ∈ R ↔ connected C P Q}.ncard)
: (∑ C : Fin m × Fin n → Prop, cmr C > 2 ^ (m * n) * (m * n / (8 : ℚ))) :=
by
  classical
  rcases mnpos with ⟨⟨i0, j0⟩⟩
  letI : Inhabited (Fin m × Fin n) := ⟨(i0, j0)⟩
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i0.1) i0.2
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j0.1) j0.2
  have hdefault : (default : Fin m × Fin n) = (i0, j0) := rfl
  have hconn : ∀ C P Q, connected C P Q ↔ benchConnected C P Q := by
    intro C P Q
    rw [hconnected, hadj]
    simp [benchConnected, gridAdj, hdefault]
  let region : (Fin m × Fin n → Prop) → ℕ :=
    fun C => {R : Set (Fin m × Fin n) | ∃ P ∈ R, ∀ Q, Q ∈ R ↔ benchConnected C P Q}.ncard
  have hcmr_region : ∀ C, cmr C = region C := by
    intro C
    rw [hcmr]
    have hset :
        {R : Set (Fin m × Fin n) | ∃ P ∈ R, ∀ Q, Q ∈ R ↔ connected C P Q} =
          {R : Set (Fin m × Fin n) | ∃ P ∈ R, ∀ Q, Q ∈ R ↔ benchConnected C P Q} := by
      ext R
      constructor
      · rintro ⟨P, hPR, hP⟩
        exact ⟨P, hPR, fun Q => by rw [hP Q, hconn C P Q]⟩
      · rintro ⟨P, hPR, hP⟩
        exact ⟨P, hPR, fun Q => by rw [hP Q, ← hconn C P Q]⟩
    simpa [region] using congrArg Set.ncard hset
  change ((∑ C : Fin m × Fin n → Prop, cmr C : ℕ) : ℚ) >
    (2 : ℚ) ^ (m * n) * ((m : ℚ) * (n : ℚ) / 8)
  have hsum_region :
      (∑ C : Fin m × Fin n → Prop, cmr C) =
        ∑ C : Fin m × Fin n → Prop, region C := by
    refine Finset.sum_congr rfl ?_
    intro C _
    exact hcmr_region C
  rw [hsum_region]
  have hcast :
      ((∑ C : Fin m × Fin n → Prop, region C : ℕ) : ℚ) =
        ∑ C : Fin m × Fin n → Prop, (region C : ℚ) := by
    norm_cast
  rw [hcast]
  have hlower :
      (∑ C : Fin m × Fin n → Prop, (region C : ℚ)) ≥
        ∑ C : Fin m × Fin n → Prop,
          ((Nat.card (Fin m × Fin n) : ℚ)
            - Nat.card {e : GridSide m n // sameSide C e}
            + Nat.card {b : GridBlock m n // blockMono C b}) := by
    refine Finset.sum_le_sum ?_
    intro C _
    exact region_count_lower C
  have hsameSum :
      (∑ C : Fin m × Fin n → Prop, Nat.card {e : GridSide m n // sameSide C e}) =
        (m * (n - 1) + (m - 1) * n) * 2 ^ (m * n - 1) := by
    simpa [sameSide, GridSide, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prop] using
      (sum_nat_card_pair_events
        (α := Fin m × Fin n) (β := GridSide m n)
        (sideA (m := m) (n := n)) (sideB (m := m) (n := n))
        (side_ne (m := m) (n := n)))
  have hblockSum :
      (∑ C : Fin m × Fin n → Prop, Nat.card {b : GridBlock m n // blockMono C b}) =
        ((m - 1) * (n - 1)) * 2 ^ (m * n - 3) := by
    simpa [blockMono, GridBlock, Fintype.card_prod, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prop] using
      (sum_nat_card_four_events
        (α := Fin m × Fin n) (β := GridBlock m n)
        (blockUL (m := m) (n := n)) (blockUR (m := m) (n := n))
        (blockLL (m := m) (n := n)) (blockLR (m := m) (n := n))
        (by
          intro b h
          have hc := congrArg (fun P : Fin m × Fin n => P.2.1) h
          simp [blockUL, blockUR] at hc)
        (by
          intro b h
          have hr := congrArg (fun P : Fin m × Fin n => P.1.1) h
          simp [blockUL, blockLL] at hr)
        (by
          intro b h
          have hr := congrArg (fun P : Fin m × Fin n => P.1.1) h
          simp [blockUL, blockLR] at hr)
        (by
          intro b h
          have hr := congrArg (fun P : Fin m × Fin n => P.1.1) h
          simp [blockUR, blockLL] at hr)
        (by
          intro b h
          have hr := congrArg (fun P : Fin m × Fin n => P.1.1) h
          simp [blockUR, blockLR] at hr)
        (by
          intro b h
          have hc := congrArg (fun P : Fin m × Fin n => P.2.1) h
          simp [blockLL, blockLR] at hc))
  have hsumEval :
      (∑ C : Fin m × Fin n → Prop,
          ((Nat.card (Fin m × Fin n) : ℚ)
            - Nat.card {e : GridSide m n // sameSide C e}
            + Nat.card {b : GridBlock m n // blockMono C b}))
        =
      ((2 : ℚ) ^ (m * n) * (m * n : ℚ)
        - (((m * (n - 1) + (m - 1) * n) * 2 ^ (m * n - 1) : ℕ) : ℚ)
        + ((((m - 1) * (n - 1)) * 2 ^ (m * n - 3) : ℕ) : ℚ)) := by
    have hsameSumQ :
        (∑ C : Fin m × Fin n → Prop,
            (Nat.card {e : GridSide m n // sameSide C e} : ℚ)) =
          (((m * (n - 1) + (m - 1) * n) * 2 ^ (m * n - 1) : ℕ) : ℚ) := by
      exact_mod_cast hsameSum
    have hblockSumQ :
        (∑ C : Fin m × Fin n → Prop,
            (Nat.card {b : GridBlock m n // blockMono C b} : ℚ)) =
          ((((m - 1) * (n - 1)) * 2 ^ (m * n - 3) : ℕ) : ℚ) := by
      exact_mod_cast hblockSum
    have hconst :
        (∑ _C : Fin m × Fin n → Prop, (Nat.card (Fin m × Fin n) : ℚ)) =
          (2 : ℚ) ^ (m * n) * (m * n : ℚ) := by
      simp [Nat.card_eq_fintype_card, Fintype.card_prop, Fintype.card_prod,
        Fintype.card_fin]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hconst, hsameSumQ, hblockSumQ]
  have hLBle :
      ((2 : ℚ) ^ (m * n) * (m * n : ℚ)
        - (((m * (n - 1) + (m - 1) * n) * 2 ^ (m * n - 1) : ℕ) : ℚ)
        + ((((m - 1) * (n - 1)) * 2 ^ (m * n - 3) : ℕ) : ℚ))
        ≤ ∑ C : Fin m × Fin n → Prop, (region C : ℚ) := by
    rw [hsumEval] at hlower
    exact hlower
  simpa [Nat.cast_mul] using lt_of_lt_of_le (final_grid_arith m n hm hn) hLBle
