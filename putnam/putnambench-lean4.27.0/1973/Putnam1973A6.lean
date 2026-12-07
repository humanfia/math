import Mathlib

open Nat Set

private def onLine (line : ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  p.2 = line.1 * p.1 + line.2

private def pointSet (lines : Fin 7 → ℝ × ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃! S : Set (Fin 7),
    S.ncard = n ∧ p ∈ ⋂ i ∈ S, {pts | onLine (lines i) pts}}

private def incidentSet (lines : Fin 7 → ℝ × ℝ) (p : ℝ × ℝ) :
    Set (Fin 7) :=
  {i | onLine (lines i) p}

private noncomputable def chosenLines (lines : Fin 7 → ℝ × ℝ) (n : ℕ)
    (p : ℝ × ℝ) (hp : p ∈ pointSet lines n) : Set (Fin 7) :=
  Classical.choose hp

private lemma chosenLines_spec (lines : Fin 7 → ℝ × ℝ) (n : ℕ)
    (p : ℝ × ℝ) (hp : p ∈ pointSet lines n) :
    (chosenLines lines n p hp).ncard = n ∧
      p ∈ ⋂ i ∈ chosenLines lines n p hp, {pts | onLine (lines i) pts} :=
  (Classical.choose_spec hp).1

private lemma ncard_of_existsUnique_ncard_subset {α : Type*} [Fintype α]
    {A : Set α} {n : ℕ} (hn : 0 < n)
    (h : ∃! S : Set α, S.ncard = n ∧ S ⊆ A) : A.ncard = n := by
  classical
  rcases h with ⟨S, hS, huniq⟩
  have hSA : S ⊆ A := hS.2
  have hAS : A ⊆ S := by
    intro a ha
    by_contra haS
    have hSpos : 0 < S.ncard := by simpa [hS.1] using hn
    obtain ⟨b, hbS⟩ : S.Nonempty := (Set.ncard_pos (s := S)).1 hSpos
    let T : Set α := insert a (S \ {b})
    have ha_not_diff : a ∉ S \ {b} := by
      intro hmem
      exact haS hmem.1
    have hsingleton_subset : ({b} : Set α) ⊆ S := by
      intro x hx
      simpa using hx ▸ hbS
    have hdiff_card : (S \ {b}).ncard = n - 1 := by
      calc
        (S \ {b}).ncard = S.ncard - ({b} : Set α).ncard := by
          simpa using
            (Set.ncard_diff (s := ({b} : Set α)) (t := S) hsingleton_subset)
        _ = n - 1 := by simp [hS.1]
    have hTcard : T.ncard = n := by
      calc
        T.ncard = (S \ {b}).ncard + 1 := by
          simpa [T] using
            (Set.ncard_insert_of_notMem (s := S \ {b}) (a := a) ha_not_diff)
        _ = n := by omega
    have hTsub : T ⊆ A := by
      intro x hx
      rcases hx with rfl | hx
      · exact ha
      · exact hSA hx.1
    have hTeq : T = S := huniq T ⟨hTcard, hTsub⟩
    have : a ∈ S := by
      rw [← hTeq]
      exact Set.mem_insert a (S \ {b})
    exact haS this
  have hEq : A = S := le_antisymm hAS hSA
  rw [hEq, hS.1]

private lemma incident_ncard_of_mem_pointSet (lines : Fin 7 → ℝ × ℝ)
    {n : ℕ} {p : ℝ × ℝ} (hn : 0 < n) (hp : p ∈ pointSet lines n) :
    (incidentSet lines p).ncard = n := by
  apply ncard_of_existsUnique_ncard_subset hn
  simpa [pointSet, incidentSet, Set.subset_def] using hp

private lemma eq_point_of_on_two_distinct_lines
    {lines : Fin 7 → ℝ × ℝ}
    (hlin : ∀ i j : Fin 7, i ≠ j → lines i ≠ lines j)
    {i j : Fin 7} (hij : i ≠ j) {p q : ℝ × ℝ}
    (hpi : onLine (lines i) p) (hpj : onLine (lines j) p)
    (hqi : onLine (lines i) q) (hqj : onLine (lines j) q) : p = q := by
  by_cases hx : p.1 = q.1
  · apply Prod.ext
    · exact hx
    · dsimp [onLine] at hpi hqi
      calc
        p.2 = (lines i).1 * p.1 + (lines i).2 := hpi
        _ = (lines i).1 * q.1 + (lines i).2 := by rw [hx]
        _ = q.2 := hqi.symm
  · have hdx : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hx
    dsimp [onLine] at hpi hpj hqi hqj
    have hi : p.2 - q.2 = (lines i).1 * (p.1 - q.1) := by nlinarith
    have hj : p.2 - q.2 = (lines j).1 * (p.1 - q.1) := by nlinarith
    have hmul : ((lines i).1 - (lines j).1) * (p.1 - q.1) = 0 := by nlinarith
    have hm0 : (lines i).1 - (lines j).1 = 0 := by
      exact (mul_eq_zero.mp hmul).resolve_right hdx
    have hm : (lines i).1 = (lines j).1 := sub_eq_zero.mp hm0
    have hb : (lines i).2 = (lines j).2 := by
      calc
        (lines i).2 = p.2 - (lines i).1 * p.1 := by nlinarith
        _ = p.2 - (lines j).1 * p.1 := by rw [hm]
        _ = (lines j).2 := by nlinarith
    have hlines : lines i = lines j := by
      apply Prod.ext
      · exact hm
      · exact hb
    exact False.elim (hlin i j hij hlines)

private lemma eq_point_of_common_pair
    {lines : Fin 7 → ℝ × ℝ}
    (hlin : ∀ i j : Fin 7, i ≠ j → lines i ≠ lines j)
    {p q : ℝ × ℝ} {t : Finset (Fin 7)} (ht : t.card = 2)
    (hp : ∀ i ∈ t, onLine (lines i) p)
    (hq : ∀ i ∈ t, onLine (lines i) q) : p = q := by
  classical
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp ht
  exact eq_point_of_on_two_distinct_lines hlin hij
    (hp i (by simp)) (hp j (by simp)) (hq i (by simp)) (hq j (by simp))

private abbrev LinePair := {t : Finset (Fin 7) // t.card = 2}

-- Note: Uses the slope/intercept formulation of line in the plane
/--
Prove that it is impossible for seven distinct straight lines to be situated in the Euclidean plane so as to have at least six points where exactly three of these lines intersect and at least four points where exactly two of these lines interest.
-/
theorem putnam_1973_a6
(nint : ℕ → (Fin 7 → (ℝ × ℝ)) → ℕ)
(h_nint : nint = fun n lines => {p : ℝ × ℝ | ∃! S : Set (Fin 7), S.ncard = n ∧ p ∈ ⋂ i ∈ S, {pts | pts.2 = (lines i).1 * pts.1 + (lines i).2}}.ncard)
: ¬ ∃ lines : Fin 7 → (ℝ × ℝ), (∀ i j : Fin 7, i ≠ j → lines i ≠ lines j) ∧ nint 3 lines ≥ 6 ∧ nint 2 lines ≥ 4 :=
by
  classical
  rintro ⟨lines, hdistinct, h3, h2⟩
  have hP3ge : 6 ≤ (pointSet lines 3).ncard := by
    simpa [pointSet, onLine, h_nint] using h3
  have hP2ge : 4 ≤ (pointSet lines 2).ncard := by
    simpa [pointSet, onLine, h_nint] using h2
  have hP3fin : (pointSet lines 3).Finite :=
    Set.finite_of_ncard_ne_zero (by omega)
  have hP2fin : (pointSet lines 2).Finite :=
    Set.finite_of_ncard_ne_zero (by omega)
  letI : Fintype {p : ℝ × ℝ // p ∈ pointSet lines 3} := hP3fin.fintype
  letI : Fintype {p : ℝ × ℝ // p ∈ pointSet lines 2} := hP2fin.fintype
  let S3 : {p : ℝ × ℝ // p ∈ pointSet lines 3} → Finset (Fin 7) :=
    fun p => (chosenLines lines 3 p.1 p.2).toFinset
  let S2 : {p : ℝ × ℝ // p ∈ pointSet lines 2} → Finset (Fin 7) :=
    fun p => (chosenLines lines 2 p.1 p.2).toFinset
  have hS3card : ∀ p : {p : ℝ × ℝ // p ∈ pointSet lines 3}, (S3 p).card = 3 := by
    intro p
    have hs := (chosenLines_spec lines 3 p.1 p.2).1
    change ((chosenLines lines 3 p.1 p.2).toFinset).card = 3
    rw [← Set.ncard_eq_toFinset_card']
    exact hs
  have hS2card : ∀ p : {p : ℝ × ℝ // p ∈ pointSet lines 2}, (S2 p).card = 2 := by
    intro p
    have hs := (chosenLines_spec lines 2 p.1 p.2).1
    change ((chosenLines lines 2 p.1 p.2).toFinset).card = 2
    rw [← Set.ncard_eq_toFinset_card']
    exact hs
  have hS3_on : ∀ p : {p : ℝ × ℝ // p ∈ pointSet lines 3},
      ∀ i ∈ S3 p, onLine (lines i) p.1 := by
    intro p i hi
    have hspec := (chosenLines_spec lines 3 p.1 p.2).2
    have hiSet : i ∈ chosenLines lines 3 p.1 p.2 := by
      simpa [S3] using hi
    exact (Set.mem_iInter.mp (Set.mem_iInter.mp hspec i) hiSet)
  have hS2_on : ∀ p : {p : ℝ × ℝ // p ∈ pointSet lines 2},
      ∀ i ∈ S2 p, onLine (lines i) p.1 := by
    intro p i hi
    have hspec := (chosenLines_spec lines 2 p.1 p.2).2
    have hiSet : i ∈ chosenLines lines 2 p.1 p.2 := by
      simpa [S2] using hi
    exact (Set.mem_iInter.mp (Set.mem_iInter.mp hspec i) hiSet)
  have hcardP3 :
      Nat.card {p : ℝ × ℝ // p ∈ pointSet lines 3} = (pointSet lines 3).ncard := by
    rw [Nat.card_eq_card_toFinset (pointSet lines 3),
      ← Set.ncard_eq_toFinset_card' (pointSet lines 3)]
  have hcardP2 :
      Nat.card {p : ℝ × ℝ // p ∈ pointSet lines 2} = (pointSet lines 2).ncard := by
    rw [Nat.card_eq_card_toFinset (pointSet lines 2),
      ← Set.ncard_eq_toFinset_card' (pointSet lines 2)]
  let TripleToken : Type :=
    Sigma fun p : {p : ℝ × ℝ // p ∈ pointSet lines 3} =>
      {t : Finset (Fin 7) // t ∈ (S3 p).powersetCard 2}
  let Token : Type := TripleToken ⊕ {p : ℝ × ℝ // p ∈ pointSet lines 2}
  have hTripleToken_card :
      Nat.card TripleToken = 3 * (pointSet lines 3).ncard := by
    change Nat.card
        (Sigma fun p : {p : ℝ × ℝ // p ∈ pointSet lines 3} =>
          {t : Finset (Fin 7) // t ∈ (S3 p).powersetCard 2}) =
        3 * (pointSet lines 3).ncard
    have hfiber : ∀ p : {p : ℝ × ℝ // p ∈ pointSet lines 3},
        Nat.card {t : Finset (Fin 7) // t ∈ (S3 p).powersetCard 2} = 3 := by
      intro p
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
        hS3card p]
      norm_num
    rw [Nat.card_sigma]
    calc
      (∑ p : {p : ℝ × ℝ // p ∈ pointSet lines 3},
          Nat.card {t : Finset (Fin 7) // t ∈ (S3 p).powersetCard 2})
          = ∑ _p : {p : ℝ × ℝ // p ∈ pointSet lines 3}, 3 := by
            apply Finset.sum_congr rfl
            intro p _hp
            exact hfiber p
      _ = 3 * Nat.card {p : ℝ × ℝ // p ∈ pointSet lines 3} := by
            simp [Nat.card_eq_fintype_card, mul_comm]
      _ = 3 * (pointSet lines 3).ncard := by rw [hcardP3]
  have hToken_card :
      Nat.card Token = 3 * (pointSet lines 3).ncard + (pointSet lines 2).ncard := by
    change Nat.card (TripleToken ⊕ {p : ℝ × ℝ // p ∈ pointSet lines 2}) =
      3 * (pointSet lines 3).ncard + (pointSet lines 2).ncard
    rw [Nat.card_sum, hTripleToken_card, hcardP2]
  let pairMap : Token → LinePair := fun z =>
    match z with
    | Sum.inl x => ⟨x.2.1, (Finset.mem_powersetCard.mp x.2.2).2⟩
    | Sum.inr p => ⟨S2 p, hS2card p⟩
  have hpairMap_inj : Function.Injective pairMap := by
    intro a b hab
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        have htxy : x.2.1 = y.2.1 := by
          simpa [pairMap] using congrArg Subtype.val hab
        have hxcard : x.2.1.card = 2 := (Finset.mem_powersetCard.mp x.2.2).2
        have hxsub : x.2.1 ⊆ S3 x.1 := (Finset.mem_powersetCard.mp x.2.2).1
        have hysub : y.2.1 ⊆ S3 y.1 := (Finset.mem_powersetCard.mp y.2.2).1
        have hx_on : ∀ i ∈ x.2.1, onLine (lines i) x.1.1 := by
          intro i hi
          exact hS3_on x.1 i (hxsub hi)
        have hy_on : ∀ i ∈ x.2.1, onLine (lines i) y.1.1 := by
          intro i hi
          have hiy : i ∈ y.2.1 := by simpa [htxy] using hi
          exact hS3_on y.1 i (hysub hiy)
        have hpoint : x.1.1 = y.1.1 :=
          eq_point_of_common_pair hdistinct hxcard hx_on hy_on
        have hp_sub : x.1 = y.1 := Subtype.ext hpoint
        have hxy : x = y := by
          apply Sigma.ext hp_sub
          cases x with
          | mk px tx =>
            cases y with
            | mk py ty =>
              dsimp at hp_sub htxy ⊢
              cases hp_sub
              apply heq_of_eq
              apply Subtype.ext
              exact htxy
        exact congrArg Sum.inl hxy
      | inr y =>
        have htxy : x.2.1 = S2 y := by
          simpa [pairMap] using congrArg Subtype.val hab
        have hxcard : x.2.1.card = 2 := (Finset.mem_powersetCard.mp x.2.2).2
        have hxsub : x.2.1 ⊆ S3 x.1 := (Finset.mem_powersetCard.mp x.2.2).1
        have hx_on : ∀ i ∈ x.2.1, onLine (lines i) x.1.1 := by
          intro i hi
          exact hS3_on x.1 i (hxsub hi)
        have hy_on : ∀ i ∈ x.2.1, onLine (lines i) y.1 := by
          intro i hi
          have hiy : i ∈ S2 y := by simpa [htxy] using hi
          exact hS2_on y i hiy
        have hpoint : x.1.1 = y.1 :=
          eq_point_of_common_pair hdistinct hxcard hx_on hy_on
        have hinc3 := incident_ncard_of_mem_pointSet lines (by norm_num) x.1.2
        have hinc2 := incident_ncard_of_mem_pointSet lines (by norm_num) y.2
        have hbad : (3 : ℕ) = 2 := by
          rw [← hinc3, hpoint]
          exact hinc2
        omega
    | inr x =>
      cases b with
      | inl y =>
        have htxy : S2 x = y.2.1 := by
          simpa [pairMap] using congrArg Subtype.val hab
        have hycard : y.2.1.card = 2 := (Finset.mem_powersetCard.mp y.2.2).2
        have hysub : y.2.1 ⊆ S3 y.1 := (Finset.mem_powersetCard.mp y.2.2).1
        have hx_on : ∀ i ∈ y.2.1, onLine (lines i) x.1 := by
          intro i hi
          have hix : i ∈ S2 x := by simpa [htxy] using hi
          exact hS2_on x i hix
        have hy_on : ∀ i ∈ y.2.1, onLine (lines i) y.1.1 := by
          intro i hi
          exact hS3_on y.1 i (hysub hi)
        have hpoint : x.1 = y.1.1 :=
          eq_point_of_common_pair hdistinct hycard hx_on hy_on
        have hinc2 := incident_ncard_of_mem_pointSet lines (by norm_num) x.2
        have hinc3 := incident_ncard_of_mem_pointSet lines (by norm_num) y.1.2
        have hbad : (2 : ℕ) = 3 := by
          rw [← hinc2, hpoint]
          exact hinc3
        omega
      | inr y =>
        have htxy : S2 x = S2 y := by
          simpa [pairMap] using congrArg Subtype.val hab
        have hx_on : ∀ i ∈ S2 x, onLine (lines i) x.1 := hS2_on x
        have hy_on : ∀ i ∈ S2 x, onLine (lines i) y.1 := by
          intro i hi
          have hiy : i ∈ S2 y := by simpa [htxy] using hi
          exact hS2_on y i hiy
        have hpoint : x.1 = y.1 :=
          eq_point_of_common_pair hdistinct (hS2card x) hx_on hy_on
        exact congrArg Sum.inr (Subtype.ext hpoint)
  have hPairCard : Nat.card LinePair = 21 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]
    native_decide
  have hToken_le_pair : Nat.card Token ≤ Nat.card LinePair :=
    Nat.card_le_card_of_injective pairMap hpairMap_inj
  have hmain : 3 * (pointSet lines 3).ncard + (pointSet lines 2).ncard ≤ 21 := by
    rw [← hToken_card, ← hPairCard]
    exact hToken_le_pair
  have hlower : 22 ≤ 3 * (pointSet lines 3).ncard + (pointSet lines 2).ncard := by
    nlinarith
  omega
