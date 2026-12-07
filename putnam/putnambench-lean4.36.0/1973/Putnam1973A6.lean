import Mathlib

open Nat Set MeasureTheory Topology Filter

-- Note: Uses the slope/intercept formulation of line in the plane
/--
Prove that it is impossible for seven distinct straight lines to be situated in the Euclidean plane so as to have at least six points where exactly three of these lines intersect and at least four points where exactly two of these lines interest.
-/
theorem putnam_1973_a6
(nint : ℕ → (Fin 7 → (ℝ × ℝ)) → ℕ)
(h_nint : nint = fun n lines => {p : ℝ × ℝ | ∃! S : Set (Fin 7), S.ncard = n ∧ p ∈ ⋂ i ∈ S, {pts | pts.2 = (lines i).1 * pts.1 + (lines i).2}}.ncard)
: ¬ ∃ lines : Fin 7 → (ℝ × ℝ), (∀ i j : Fin 7, i ≠ j → lines i ≠ lines j) ∧ nint 3 lines ≥ 6 ∧ nint 2 lines ≥ 4 := by
  classical
  rintro ⟨lines, hdistinct, h3, h2⟩
  let lineSet (i : Fin 7) : Set (ℝ × ℝ) :=
    {pts | pts.2 = (lines i).1 * pts.1 + (lines i).2}
  let counted (n : ℕ) : Set (ℝ × ℝ) :=
    {p | ∃! S : Set (Fin 7), S.ncard = n ∧ p ∈ ⋂ i ∈ S, lineSet i}
  have h3count : 6 ≤ (counted 3).ncard := by
    simpa [counted, lineSet, h_nint] using h3
  have h2count : 4 ≤ (counted 2).ncard := by
    simpa [counted, lineSet, h_nint] using h2

  have h3finite : (counted 3).Finite :=
    Set.finite_of_ncard_pos (by omega)
  have h2finite : (counted 2).Finite :=
    Set.finite_of_ncard_pos (by omega)
  have h3fin_card : h3finite.toFinset.card = (counted 3).ncard :=
    (Set.ncard_eq_toFinset_card (counted 3) h3finite).symm
  have h2fin_card : h2finite.toFinset.card = (counted 2).ncard :=
    (Set.ncard_eq_toFinset_card (counted 2) h2finite).symm
  obtain ⟨T3, hT3sub, hT3card⟩ :=
    Finset.exists_subset_card_eq (s := h3finite.toFinset) (n := 6) (by omega)
  obtain ⟨T2, hT2sub, hT2card⟩ :=
    Finset.exists_subset_card_eq (s := h2finite.toFinset) (n := 4) (by omega)

  let chosen (n : ℕ) (p : ℝ × ℝ) : Set (Fin 7) :=
    if hp : p ∈ counted n then Classical.choose (ExistsUnique.exists hp) else ∅
  have chosen_spec {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ counted n) :
      (chosen n p).ncard = n ∧ p ∈ ⋂ i ∈ chosen n p, lineSet i := by
    simpa [chosen, hp, Set.mem_iInter₂] using
      (Classical.choose_spec (ExistsUnique.exists hp))
  let chosenFin (n : ℕ) (p : ℝ × ℝ) : Finset (Fin 7) :=
    (Set.toFinite (chosen n p)).toFinset
  have mem_chosenFin {n : ℕ} {p : ℝ × ℝ} {i : Fin 7} :
      i ∈ chosenFin n p ↔ i ∈ chosen n p := by
    simpa [chosenFin] using
      (Set.Finite.mem_toFinset (Set.toFinite (chosen n p)) : i ∈ (Set.toFinite (chosen n p)).toFinset ↔ i ∈ chosen n p)
  have chosenFin_card {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ counted n) :
      (chosenFin n p).card = n := by
    have hcard := (chosen_spec hp).1
    have hncard :
        (chosen n p).ncard = (chosenFin n p).card := by
      simpa [chosenFin] using
        (Set.ncard_eq_toFinset_card (chosen n p) (Set.toFinite (chosen n p)))
    omega
  let linePairs (n : ℕ) (p : ℝ × ℝ) : Finset (Finset (Fin 7)) :=
    Finset.powersetCard 2 (chosenFin n p)
  have linePairs_card_three {p : ℝ × ℝ} (hp : p ∈ counted 3) :
      (linePairs 3 p).card = 3 := by
    change (Finset.powersetCard 2 (chosenFin 3 p)).card = 3
    rw [Finset.card_powersetCard, chosenFin_card hp]
    norm_num [Nat.choose]
  have linePairs_card_two {p : ℝ × ℝ} (hp : p ∈ counted 2) :
      (linePairs 2 p).card = 1 := by
    change (Finset.powersetCard 2 (chosenFin 2 p)).card = 1
    rw [Finset.card_powersetCard, chosenFin_card hp]
    norm_num [Nat.choose]
  have mem_T3_count {p : ℝ × ℝ} (hp : p ∈ T3) : p ∈ counted 3 := by
    exact (Set.Finite.mem_toFinset h3finite).mp (hT3sub hp)
  have mem_T2_count {p : ℝ × ℝ} (hp : p ∈ T2) : p ∈ counted 2 := by
    exact (Set.Finite.mem_toFinset h2finite).mp (hT2sub hp)

  have same_of_two_lines {i j : Fin 7} (hij : i ≠ j) {p q : ℝ × ℝ}
      (hpi : p.2 = (lines i).1 * p.1 + (lines i).2)
      (hpj : p.2 = (lines j).1 * p.1 + (lines j).2)
      (hqi : q.2 = (lines i).1 * q.1 + (lines i).2)
      (hqj : q.2 = (lines j).1 * q.1 + (lines j).2) : p = q := by
    by_cases hx : p.1 = q.1
    · have hy : p.2 = q.2 := by
        calc
          p.2 = (lines i).1 * p.1 + (lines i).2 := hpi
          _ = (lines i).1 * q.1 + (lines i).2 := by rw [hx]
          _ = q.2 := hqi.symm
      exact Prod.ext hx hy
    · have hp_eq : (lines i).1 * p.1 + (lines i).2 =
          (lines j).1 * p.1 + (lines j).2 := by
        linarith
      have hq_eq : (lines i).1 * q.1 + (lines i).2 =
          (lines j).1 * q.1 + (lines j).2 := by
        linarith
      have hmul : ((lines i).1 - (lines j).1) * (p.1 - q.1) = 0 := by
        nlinarith
      have hxsub : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hx
      have hslope : (lines i).1 = (lines j).1 := by
        have hzero : (lines i).1 - (lines j).1 = 0 := by
          exact (mul_eq_zero.mp hmul).resolve_right hxsub
        linarith
      have hinter : (lines i).2 = (lines j).2 := by
        rw [hslope] at hp_eq
        nlinarith [hp_eq]
      exact False.elim (hdistinct i j hij (Prod.ext hslope hinter))

  have points_eq_of_common_pair {n m : ℕ} {p q : ℝ × ℝ} {pair : Finset (Fin 7)}
      (hp : p ∈ counted n) (hq : q ∈ counted m)
      (hpairp : pair ∈ linePairs n p) (hpairq : pair ∈ linePairs m q) : p = q := by
    have hpinfo := Finset.mem_powersetCard.mp hpairp
    have hqinfo := Finset.mem_powersetCard.mp hpairq
    rcases (Finset.card_eq_two.mp hpinfo.2) with ⟨i, j, hij, hpairij⟩
    have hi_pair : i ∈ pair := by
      rw [hpairij]
      simp
    have hj_pair : j ∈ pair := by
      rw [hpairij]
      simp
    have hi_p : i ∈ chosen n p := mem_chosenFin.mp (hpinfo.1 hi_pair)
    have hj_p : j ∈ chosen n p := mem_chosenFin.mp (hpinfo.1 hj_pair)
    have hi_q : i ∈ chosen m q := mem_chosenFin.mp (hqinfo.1 hi_pair)
    have hj_q : j ∈ chosen m q := mem_chosenFin.mp (hqinfo.1 hj_pair)
    have hpi : p.2 = (lines i).1 * p.1 + (lines i).2 := by
      simpa [lineSet] using Set.mem_iInter₂.mp (chosen_spec hp).2 i hi_p
    have hpj : p.2 = (lines j).1 * p.1 + (lines j).2 := by
      simpa [lineSet] using Set.mem_iInter₂.mp (chosen_spec hp).2 j hj_p
    have hqi : q.2 = (lines i).1 * q.1 + (lines i).2 := by
      simpa [lineSet] using Set.mem_iInter₂.mp (chosen_spec hq).2 i hi_q
    have hqj : q.2 = (lines j).1 * q.1 + (lines j).2 := by
      simpa [lineSet] using Set.mem_iInter₂.mp (chosen_spec hq).2 j hj_q
    exact same_of_two_lines hij hpi hpj hqi hqj

  have not_counted_three_and_two {p : ℝ × ℝ} (hp3 : p ∈ counted 3)
      (hp2 : p ∈ counted 2) : False := by
    rcases ExistsUnique.exists hp3 with ⟨S3, hS3card, hS3mem⟩
    let S3fin : Finset (Fin 7) := (Set.toFinite S3).toFinset
    have hS3fin_card : S3fin.card = 3 := by
      have hncard : S3.ncard = S3fin.card := by
        simpa [S3fin] using Set.ncard_eq_toFinset_card S3 (Set.toFinite S3)
      omega
    rcases (Finset.card_eq_three.mp hS3fin_card) with ⟨i, j, k, hij, hik, hjk, hS3fin_eq⟩
    have hiS3 : i ∈ S3 := by
      have : i ∈ S3fin := by
        rw [hS3fin_eq]
        simp
      exact (Set.Finite.mem_toFinset (Set.toFinite S3)).mp this
    have hjS3 : j ∈ S3 := by
      have : j ∈ S3fin := by
        rw [hS3fin_eq]
        simp
      exact (Set.Finite.mem_toFinset (Set.toFinite S3)).mp this
    have hkS3 : k ∈ S3 := by
      have : k ∈ S3fin := by
        rw [hS3fin_eq]
        simp
      exact (Set.Finite.mem_toFinset (Set.toFinite S3)).mp this
    let A : Set (Fin 7) := (({i, j} : Finset (Fin 7)) : Set (Fin 7))
    let B : Set (Fin 7) := (({i, k} : Finset (Fin 7)) : Set (Fin 7))
    have hAprop : A.ncard = 2 ∧ p ∈ ⋂ x ∈ A, lineSet x := by
      constructor
      · have hcard : (({i, j} : Finset (Fin 7)) : Set (Fin 7)).ncard = 2 := by
          let C : Set (Fin 7) := (({i, j} : Finset (Fin 7)) : Set (Fin 7))
          have hfin_eq : (Set.toFinite C).toFinset = ({i, j} : Finset (Fin 7)) := by
            ext x
            simpa [C] using
              (Set.Finite.mem_toFinset (Set.toFinite C) :
                x ∈ (Set.toFinite C).toFinset ↔ x ∈ C)
          calc
            ((({i, j} : Finset (Fin 7)) : Set (Fin 7))).ncard = C.ncard := by rfl
            _ = (Set.toFinite C).toFinset.card := Set.ncard_eq_toFinset_card C (Set.toFinite C)
            _ = ({i, j} : Finset (Fin 7)).card := by rw [hfin_eq]
            _ = 2 := by simp [hij]
        simpa [A] using hcard
      · rw [Set.mem_iInter₂]
        intro x hxA
        have hxS3 : x ∈ S3 := by
          simp [A] at hxA
          rcases hxA with rfl | rfl
          · exact hiS3
          · exact hjS3
        exact Set.mem_iInter₂.mp hS3mem x hxS3
    have hBprop : B.ncard = 2 ∧ p ∈ ⋂ x ∈ B, lineSet x := by
      constructor
      · have hcard : (({i, k} : Finset (Fin 7)) : Set (Fin 7)).ncard = 2 := by
          let C : Set (Fin 7) := (({i, k} : Finset (Fin 7)) : Set (Fin 7))
          have hfin_eq : (Set.toFinite C).toFinset = ({i, k} : Finset (Fin 7)) := by
            ext x
            simpa [C] using
              (Set.Finite.mem_toFinset (Set.toFinite C) :
                x ∈ (Set.toFinite C).toFinset ↔ x ∈ C)
          calc
            ((({i, k} : Finset (Fin 7)) : Set (Fin 7))).ncard = C.ncard := by rfl
            _ = (Set.toFinite C).toFinset.card := Set.ncard_eq_toFinset_card C (Set.toFinite C)
            _ = ({i, k} : Finset (Fin 7)).card := by rw [hfin_eq]
            _ = 2 := by simp [hik]
        simpa [B] using hcard
      · rw [Set.mem_iInter₂]
        intro x hxB
        have hxS3 : x ∈ S3 := by
          simp [B] at hxB
          rcases hxB with rfl | rfl
          · exact hiS3
          · exact hkS3
        exact Set.mem_iInter₂.mp hS3mem x hxS3
    have hAB : A = B := ExistsUnique.unique hp2 hAprop hBprop
    have hAB_ne : A ≠ B := by
      intro hAB'
      have : j ∈ B := by
        have hjA : j ∈ A := by simp [A]
        simpa [hAB'] using hjA
      simp [B, hij.symm, hjk] at this
    exact hAB_ne hAB

  let idx : Finset ((ℝ × ℝ) ⊕ (ℝ × ℝ)) := T3.disjSum T2
  let pairset : (ℝ × ℝ) ⊕ (ℝ × ℝ) → Finset (Finset (Fin 7))
    | Sum.inl p => linePairs 3 p
    | Sum.inr p => linePairs 2 p
  have hpairwise : (↑idx : Set ((ℝ × ℝ) ⊕ (ℝ × ℝ))).PairwiseDisjoint pairset := by
    rw [Finset.pairwiseDisjoint_iff]
    intro a ha b hb hnonempty
    rcases hnonempty with ⟨pair, hpairmem⟩
    have hpaira : pair ∈ pairset a := (Finset.mem_inter.mp hpairmem).1
    have hpairb : pair ∈ pairset b := (Finset.mem_inter.mp hpairmem).2
    rcases a with p | p <;> rcases b with q | q
    · have hpT3 : p ∈ T3 := by simpa [idx] using ha
      have hqT3 : q ∈ T3 := by simpa [idx] using hb
      have hpq : p = q :=
        points_eq_of_common_pair (mem_T3_count hpT3) (mem_T3_count hqT3)
          (by simpa [pairset] using hpaira) (by simpa [pairset] using hpairb)
      simp [hpq]
    · have hpT3 : p ∈ T3 := by simpa [idx] using ha
      have hqT2 : q ∈ T2 := by simpa [idx] using hb
      have hpq : p = q :=
        points_eq_of_common_pair (mem_T3_count hpT3) (mem_T2_count hqT2)
          (by simpa [pairset] using hpaira) (by simpa [pairset] using hpairb)
      exfalso
      exact not_counted_three_and_two (mem_T3_count hpT3) (by simpa [hpq] using mem_T2_count hqT2)
    · have hpT2 : p ∈ T2 := by simpa [idx] using ha
      have hqT3 : q ∈ T3 := by simpa [idx] using hb
      have hpq : p = q :=
        points_eq_of_common_pair (mem_T2_count hpT2) (mem_T3_count hqT3)
          (by simpa [pairset] using hpaira) (by simpa [pairset] using hpairb)
      exfalso
      exact not_counted_three_and_two (by simpa [hpq] using mem_T3_count hqT3) (mem_T2_count hpT2)
    · have hpT2 : p ∈ T2 := by simpa [idx] using ha
      have hqT2 : q ∈ T2 := by simpa [idx] using hb
      have hpq : p = q :=
        points_eq_of_common_pair (mem_T2_count hpT2) (mem_T2_count hqT2)
          (by simpa [pairset] using hpaira) (by simpa [pairset] using hpairb)
      simp [hpq]

  let used : Finset (Finset (Fin 7)) := idx.biUnion pairset
  let allPairs : Finset (Finset (Fin 7)) :=
    Finset.powersetCard 2 (Finset.univ : Finset (Fin 7))
  have hused_sub : used ⊆ allPairs := by
    intro pair hpair
    rcases Finset.mem_biUnion.mp hpair with ⟨x, hx, hxpair⟩
    rcases x with p | p
    · change pair ∈ linePairs 3 p at hxpair
      change pair ∈ Finset.powersetCard 2 (chosenFin 3 p) at hxpair
      have hinfo := Finset.mem_powersetCard.mp hxpair
      change pair ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 7))
      exact Finset.mem_powersetCard.mpr ⟨by intro i hi; simp, hinfo.2⟩
    · change pair ∈ linePairs 2 p at hxpair
      change pair ∈ Finset.powersetCard 2 (chosenFin 2 p) at hxpair
      have hinfo := Finset.mem_powersetCard.mp hxpair
      change pair ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 7))
      exact Finset.mem_powersetCard.mpr ⟨by intro i hi; simp, hinfo.2⟩
  have hallPairs_card : allPairs.card = 21 := by
    change (Finset.powersetCard 2 (Finset.univ : Finset (Fin 7))).card = 21
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    norm_num [Nat.choose]
  have hleft :
      (∑ p ∈ T3, (pairset (Sum.inl p)).card) = T3.card * 3 :=
    Finset.sum_const_nat (s := T3) (m := 3)
      (f := fun p => (pairset (Sum.inl p)).card)
      (by
        intro p hp
        exact linePairs_card_three (mem_T3_count hp))
  have hright :
      (∑ p ∈ T2, (pairset (Sum.inr p)).card) = T2.card * 1 :=
    Finset.sum_const_nat (s := T2) (m := 1)
      (f := fun p => (pairset (Sum.inr p)).card)
      (by
        intro p hp
        exact linePairs_card_two (mem_T2_count hp))
  have hsum : (∑ x ∈ idx, (pairset x).card) = 22 := by
    dsimp [idx]
    rw [Finset.sum_disjSum, hleft, hright, hT3card, hT2card]
  have hused_card : used.card = 22 := by
    calc
      used.card = ∑ x ∈ idx, (pairset x).card := by
        simpa [used] using Finset.card_biUnion hpairwise
      _ = 22 := hsum
  have hused_le : used.card ≤ 21 := by
    have hle := Finset.card_le_card hused_sub
    simpa [hallPairs_card] using hle
  omega
