import Submission.FiniteIntervals

open scoped BigOperators

namespace Submission.Helpers

def finRowToInt {N n : ℕ} (row : Fin n → Fin N) : Fin n → ℤ :=
  fun i => (row i).1

lemma strictMono_finTail {N n : ℕ} {row : Fin (n + 1) → Fin N}
    (hrow : StrictMono row) :
    StrictMono (Fin.tail row) := by
  intro i j hij
  exact hrow (Fin.succ_lt_succ_iff.mpr hij)

abbrev InterlacingRowSplitCandidate {N n : ℕ}
    (bottom : Fin (n + 3) → Fin N) :=
  FinInterval (bottom 0) (bottom 1) ×
    FinInterlacingRow (Fin.tail bottom)

def IsFirstCollision {N n : ℕ} {bottom : Fin (n + 3) → Fin N}
    (data : InterlacingRowSplitCandidate bottom) : Prop :=
  data.1.1 = bottom 1 ∧ data.2.1.1 0 = bottom 1

def splitCandidateOfInterlacingRow {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N}
    (row : FinInterlacingRow bottom) :
    InterlacingRowSplitCandidate bottom :=
  ⟨⟨row.1.1 0, by
      simpa using row.property (0 : Fin (n + 2))⟩,
    ⟨⟨Fin.tail row.1.1, strictMono_finTail row.1.property⟩, by
      intro i
      simpa [Fin.tail] using row.property i.succ⟩⟩

lemma splitCandidate_not_collision {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N}
    (row : FinInterlacingRow bottom) :
    ¬IsFirstCollision (splitCandidateOfInterlacingRow row) := by
  intro hcollision
  have hlt :=
    (Fin.strictMono_iff_lt_succ.mp row.1.property) (0 : Fin (n + 1))
  dsimp [IsFirstCollision, splitCandidateOfInterlacingRow] at hcollision
  change row.1.1 0 < row.1.1 1 at hlt
  change row.1.1 0 = bottom 1 ∧ row.1.1 1 = bottom 1 at hcollision
  rw [hcollision.1, hcollision.2] at hlt
  exact (lt_irrefl _ hlt)

def interlacingRowOfSplitCandidate {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N}
    (data : { data : InterlacingRowSplitCandidate bottom //
      ¬IsFirstCollision data }) :
    FinInterlacingRow bottom :=
  ⟨⟨Fin.cons data.1.1.1 data.1.2.1.1, by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      ·
        have hx : data.1.1.1 ≤ bottom 1 := data.1.1.property.2
        have hy : bottom 1 ≤ data.1.2.1.1 0 :=
          (data.1.2.property 0).1
        have hne : data.1.1.1 ≠ data.1.2.1.1 0 := by
          intro hxy
          apply data.property
          have hxb : data.1.1.1 = bottom 1 := by
            apply le_antisymm hx
            rw [hxy]
            exact hy
          exact ⟨hxb, hxy.symm.trans hxb⟩
        simpa using lt_of_le_of_ne (hx.trans hy) hne
      ·
        simpa using
          (Fin.strictMono_iff_lt_succ.mp data.1.2.1.property) j⟩, by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using data.1.1.property
    · simpa [Fin.tail] using data.1.2.property j⟩

def interlacingRowSplitEquiv {N n : ℕ}
    (bottom : Fin (n + 3) → Fin N) :
    FinInterlacingRow bottom ≃
      { data : InterlacingRowSplitCandidate bottom //
        ¬IsFirstCollision data } where
  toFun row :=
    ⟨splitCandidateOfInterlacingRow row,
      splitCandidate_not_collision row⟩
  invFun := interlacingRowOfSplitCandidate
  left_inv row := by
    apply Subtype.ext
    apply Subtype.ext
    exact Fin.cons_self_tail row.1.1
  right_inv data := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      apply Subtype.ext
      exact Fin.tail_cons (n := n + 1) (α := fun _ => Fin N)
        data.1.1.1 data.1.2.1.1

def collisionCandidateOfTailRow {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N} (hbottom : StrictMono bottom)
    (row : FinInterlacingRow (Fin.tail (Fin.tail bottom))) :
    InterlacingRowSplitCandidate bottom := by
  have h01 : bottom 0 < bottom 1 :=
    hbottom (show (0 : Fin (n + 3)) < 1 from Nat.zero_lt_one)
  have h12 : bottom 1 < bottom 2 :=
    hbottom (show (1 : Fin (n + 3)) < 2 from Nat.one_lt_two)
  exact
    ⟨⟨bottom 1, by
      constructor
      · exact h01.le
      · exact le_rfl⟩,
    ⟨⟨Fin.cons (bottom 1) row.1.1, by
        cases n with
        | zero =>
            apply Fin.strictMono_iff_lt_succ.mpr
            intro i
            exact Fin.elim0 i
        | succ n =>
            apply Fin.strictMono_iff_lt_succ.mpr
            intro i
            refine Fin.cases ?_ (fun j => ?_) i
            ·
              have hr : bottom 2 ≤ row.1.1 0 := (row.property 0).1
              simpa using h12.trans_le hr
            ·
              simpa using
                (Fin.strictMono_iff_lt_succ.mp row.1.property) j⟩, by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      ·
        constructor
        · exact le_rfl
        · exact h12.le
      · simpa [Fin.tail] using row.property j⟩⟩

lemma collisionCandidate_is_collision {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N} (hbottom : StrictMono bottom)
    (row : FinInterlacingRow (Fin.tail (Fin.tail bottom))) :
    IsFirstCollision (collisionCandidateOfTailRow hbottom row) := by
  simp [IsFirstCollision, collisionCandidateOfTailRow]

def tailRowOfCollisionCandidate {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N}
    (data : { data : InterlacingRowSplitCandidate bottom //
      IsFirstCollision data }) :
    FinInterlacingRow (Fin.tail (Fin.tail bottom)) :=
  ⟨⟨Fin.tail data.1.2.1.1, strictMono_finTail data.1.2.1.property⟩, by
    intro i
    simpa [Fin.tail] using data.1.2.property i.succ⟩

def collisionCandidateEquiv {N n : ℕ}
    (bottom : Fin (n + 3) → Fin N) (hbottom : StrictMono bottom) :
    FinInterlacingRow (Fin.tail (Fin.tail bottom)) ≃
      { data : InterlacingRowSplitCandidate bottom //
        IsFirstCollision data } where
  toFun row :=
    ⟨collisionCandidateOfTailRow hbottom row,
      collisionCandidate_is_collision hbottom row⟩
  invFun := tailRowOfCollisionCandidate
  left_inv row := by
    apply Subtype.ext
    apply Subtype.ext
    exact Fin.tail_cons (n := n) (α := fun _ => Fin N)
      (bottom 1) row.1.1
  right_inv data := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact data.property.1.symm
    · apply Subtype.ext
      apply Subtype.ext
      change Fin.cons (bottom 1) (Fin.tail data.1.2.1.1) =
        data.1.2.1.1
      calc
        Fin.cons (bottom 1) (Fin.tail data.1.2.1.1) =
            Fin.cons (data.1.2.1.1 0) (Fin.tail data.1.2.1.1) := by
              congr 1
              exact data.property.2.symm
        _ = data.1.2.1.1 := Fin.cons_self_tail _

def interlacingRowOneEquiv {N : ℕ} (bottom : Fin 2 → Fin N) :
    FinInterlacingRow bottom ≃ FinInterval (bottom 0) (bottom 1) where
  toFun row :=
    ⟨row.1.1 0, by simpa using row.property 0⟩
  invFun x :=
    ⟨⟨fun _ => x.1, by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro i
        exact Fin.elim0 i⟩, by
      intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simpa using x.property⟩
  left_inv row := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl

def splitCandidateIntRow {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N}
    (data : InterlacingRowSplitCandidate bottom) :
    Fin (n + 2) → ℤ :=
  Fin.cons (data.1.1.1 : ℤ) (finRowToInt data.2.1.1)

@[simp]
lemma splitCandidateIntRow_of_interlacingRow {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N}
    (row : FinInterlacingRow bottom) :
    splitCandidateIntRow (splitCandidateOfInterlacingRow row) =
      finRowToInt row.1.1 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

@[simp]
lemma splitCandidateIntRow_of_collision {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N} (hbottom : StrictMono bottom)
    (row : FinInterlacingRow (Fin.tail (Fin.tail bottom))) :
    splitCandidateIntRow (collisionCandidateOfTailRow hbottom row) =
      Fin.cons ((bottom 1).1 : ℤ)
        (Fin.cons ((bottom 1).1 : ℤ) (finRowToInt row.1.1)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun q => ?_) j <;> rfl

lemma sum_interlacingRows_add_sum_collisions {N n : ℕ}
    (bottom : Fin (n + 3) → Fin N) (hbottom : StrictMono bottom)
    (f : (Fin (n + 2) → ℤ) → ℤ) :
    (∑ row : FinInterlacingRow bottom, f (finRowToInt row.1.1)) +
        ∑ row : FinInterlacingRow (Fin.tail (Fin.tail bottom)),
          f (Fin.cons ((bottom 1).1 : ℤ)
            (Fin.cons ((bottom 1).1 : ℤ) (finRowToInt row.1.1))) =
      ∑ data : InterlacingRowSplitCandidate bottom,
        f (splitCandidateIntRow data) := by
  classical
  calc
    (∑ row : FinInterlacingRow bottom, f (finRowToInt row.1.1)) +
          ∑ row : FinInterlacingRow (Fin.tail (Fin.tail bottom)),
            f (Fin.cons ((bottom 1).1 : ℤ)
              (Fin.cons ((bottom 1).1 : ℤ) (finRowToInt row.1.1))) =
        (∑ data : { data : InterlacingRowSplitCandidate bottom //
            ¬IsFirstCollision data }, f (splitCandidateIntRow data.1)) +
          ∑ data : { data : InterlacingRowSplitCandidate bottom //
            IsFirstCollision data }, f (splitCandidateIntRow data.1) := by
      congr 1
      · exact Fintype.sum_equiv (interlacingRowSplitEquiv bottom)
          (fun row => f (finRowToInt row.1.1))
          (fun data => f (splitCandidateIntRow data.1))
          (fun row => by
            change f (finRowToInt row.1.1) =
              f (splitCandidateIntRow
                (splitCandidateOfInterlacingRow row))
            exact congrArg f
              (splitCandidateIntRow_of_interlacingRow row).symm)
      · exact Fintype.sum_equiv (collisionCandidateEquiv bottom hbottom)
          (fun row => f (Fin.cons ((bottom 1).1 : ℤ)
            (Fin.cons ((bottom 1).1 : ℤ) (finRowToInt row.1.1))))
          (fun data => f (splitCandidateIntRow data.1))
          (fun row => by
            change f (Fin.cons ((bottom 1).1 : ℤ)
                (Fin.cons ((bottom 1).1 : ℤ)
                  (finRowToInt row.1.1))) =
              f (splitCandidateIntRow
                (collisionCandidateOfTailRow hbottom row))
            exact congrArg f
              (splitCandidateIntRow_of_collision hbottom row).symm)
    _ = ∑ data : InterlacingRowSplitCandidate bottom,
          f (splitCandidateIntRow data) := by
      rw [add_comm]
      exact Fintype.sum_subtype_add_sum_subtype
        (IsFirstCollision (bottom := bottom))
        (fun data => f (splitCandidateIntRow data))

lemma sum_splitCandidates {N n : ℕ}
    (bottom : Fin (n + 3) → Fin N)
    (f : (Fin (n + 2) → ℤ) → ℤ) :
    (∑ data : InterlacingRowSplitCandidate bottom,
        f (splitCandidateIntRow data)) =
      ∑ tail : FinInterlacingRow (Fin.tail bottom),
        ∑ x : FinInterval (bottom 0) (bottom 1),
          f (Fin.cons (x.1.1 : ℤ) (finRowToInt tail.1.1)) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

lemma generalizedInterlacingSum_eq_sum_finInterlacingRows :
    ∀ (n : ℕ) {N : ℕ} (bottom : Fin (n + 1) → Fin N),
      StrictMono bottom →
      ∀ f : (Fin n → ℤ) → ℤ,
        generalizedInterlacingSum n (finRowToInt bottom) f =
          ∑ row : FinInterlacingRow bottom, f (finRowToInt row.1.1) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
      intro N bottom hbottom f
      classical
      let empty : FinInterlacingRow bottom :=
        ⟨⟨Fin.elim0, by
            intro i
            exact Fin.elim0 i⟩, by
          intro i
          exact Fin.elim0 i⟩
      have hunique (row : FinInterlacingRow bottom) : row = empty := by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        exact Fin.elim0 i
      rw [generalizedInterlacingSum_zero]
      calc
        f Fin.elim0 = f (finRowToInt empty.1.1) := by
          congr 1
          funext i
          exact Fin.elim0 i
        _ = ∑ row : FinInterlacingRow bottom,
              f (finRowToInt row.1.1) := by
          symm
          rw [Fintype.sum_eq_single empty]
          intro row hrow
          exact (hrow (hunique row)).elim
  | one =>
      intro N bottom hbottom f
      have h01 : bottom 0 ≤ bottom 1 :=
        (hbottom (show (0 : Fin 2) < 1 from Nat.zero_lt_one)).le
      rw [generalizedInterlacingSum_one_formula]
      change extendedSum ((bottom 0).1 : ℤ) ((bottom 1).1 : ℤ)
          (fun x => f (fun _ => x)) =
        ∑ row : FinInterlacingRow bottom,
          f (finRowToInt row.1.1)
      rw [extendedSum_finInterval (bottom 0) (bottom 1) h01]
      exact Fintype.sum_equiv (interlacingRowOneEquiv bottom).symm
        (fun x : FinInterval (bottom 0) (bottom 1) =>
          f (fun _ => (x.1.1 : ℤ)))
        (fun row : FinInterlacingRow bottom =>
          f (finRowToInt row.1.1))
        (fun x => rfl)
  | more n ih ih_succ =>
      intro N bottom hbottom f
      have htail : StrictMono (Fin.tail bottom) :=
        strictMono_finTail hbottom
      have htailtail : StrictMono (Fin.tail (Fin.tail bottom)) :=
        strictMono_finTail htail
      have h01 : bottom 0 ≤ bottom 1 :=
        (hbottom
          (show (0 : Fin (n + 3)) < 1 from Nat.zero_lt_one)).le
      rw [generalizedInterlacingSum_left_matching]
      change
        generalizedInterlacingSum (n + 1)
              (finRowToInt (Fin.tail bottom))
              (fun row => extendedSum ((bottom 0).1 : ℤ)
                ((bottom 1).1 : ℤ) (fun x => f (Fin.cons x row))) -
            generalizedInterlacingSum n
              (finRowToInt (Fin.tail (Fin.tail bottom)))
              (fun row => f (Fin.cons ((bottom 1).1 : ℤ)
                (Fin.cons ((bottom 1).1 : ℤ) row))) =
          ∑ row : FinInterlacingRow bottom,
            f (finRowToInt row.1.1)
      rw [ih_succ (Fin.tail bottom) htail,
        ih (Fin.tail (Fin.tail bottom)) htailtail]
      simp_rw [extendedSum_finInterval (bottom 0) (bottom 1) h01]
      rw [← sum_splitCandidates bottom f]
      have hpartition :=
        sum_interlacingRows_add_sum_collisions bottom hbottom f
      omega

def subsetChainZero {N : ℕ} (bottom : SizedSubset N 0) :
    SubsetChain N 0 bottom :=
  ⟨Fin.cases bottom (fun i => Fin.elim0 i), by
    constructor
    · rfl
    · intro i
      exact Fin.elim0 i⟩

lemma subsetChain_zero_unique {N : ℕ} (bottom : SizedSubset N 0)
    (chain : SubsetChain N 0 bottom) :
    chain = subsetChainZero bottom := by
  apply Subtype.ext
  funext r
  have hr : r = 0 := Fin.eq_zero r
  subst r
  simpa [subsetChainZero] using chain.property.1

lemma generalizedTriangleCount_sortedPositions_eq_card_subsetChain :
    ∀ (m : ℕ) {N : ℕ} (bottom : SizedSubset N m),
      generalizedTriangleCount m (finRowToInt (sortedPositions bottom)) =
        (Fintype.card (SubsetChain N m bottom) : ℤ) := by
  intro m
  induction m with
  | zero =>
      intro N bottom
      rw [generalizedTriangleCount_zero]
      have hcard : Fintype.card (SubsetChain N 0 bottom) = 1 :=
        Fintype.card_eq_one_iff.mpr
          ⟨subsetChainZero bottom, subsetChain_zero_unique bottom⟩
      exact_mod_cast hcard.symm
  | succ m ih =>
      intro N bottom
      change generalizedInterlacingSum m
          (finRowToInt (sortedPositions bottom))
          (generalizedTriangleCount m) =
        (Fintype.card (SubsetChain N (m + 1) bottom) : ℤ)
      rw [generalizedInterlacingSum_eq_sum_finInterlacingRows m
        (sortedPositions bottom) (sortedPositions_strictMono bottom)]
      calc
        (∑ row : FinInterlacingRow (sortedPositions bottom),
            generalizedTriangleCount m (finRowToInt row.1.1)) =
            ∑ upper : InterlacingSubset bottom,
              (Fintype.card (SubsetChain N m upper.1) : ℤ) := by
          exact Fintype.sum_equiv (interlacingSubsetRowEquiv bottom).symm
            (fun row => generalizedTriangleCount m (finRowToInt row.1.1))
            (fun upper => (Fintype.card
              (SubsetChain N m upper.1) : ℤ))
            (fun row => by
              change generalizedTriangleCount m
                  (finRowToInt row.1.1) =
                (Fintype.card
                  (SubsetChain N m (strictRowToSubset row.1)) : ℤ)
              simpa only [sortedPositions_strictRowToSubset] using
                (ih (strictRowToSubset row.1)))
        _ = (Fintype.card (SubsetChain N (m + 1) bottom) : ℤ) := by
          exact_mod_cast (card_subsetChain_succ bottom).symm

lemma topRefinedCount_eq_generalizedTriangleCount
    (n : ℕ) (k : Fin (n + 1)) :
    (topRefinedCount n k : ℤ) =
      generalizedTriangleCount n (finRowToInt (Fin.succAbove k)) := by
  calc
    (topRefinedCount n k : ℤ) =
        (Fintype.card
          (SubsetChain (n + 1) n (omittedSubset n k)) : ℤ) := by
      exact_mod_cast topRefinedCount_eq_subsetChainCard n k
    _ = generalizedTriangleCount n
        (finRowToInt (sortedPositions (omittedSubset n k))) :=
      (generalizedTriangleCount_sortedPositions_eq_card_subsetChain n
        (omittedSubset n k)).symm
    _ = generalizedTriangleCount n (finRowToInt (Fin.succAbove k)) := by
      rw [sortedPositions_omittedSubset]

end Submission.Helpers
