import Submission.CyclicVanishing

namespace Submission.Helpers

/-- A function vanishes whenever three consecutive arguments coincide. -/
def IsTripleVanishing :
    (m : ℕ) → (((Fin m → ℤ) → ℤ) → Prop)
  | 0, _ => True
  | 1, _ => True
  | 2, _ => True
  | m + 3, f =>
      (∀ a : ℤ, ∀ tail : Fin m → ℤ,
        f (Fin.cons a (Fin.cons a (Fin.cons a tail))) = 0) ∧
      ∀ a : ℤ,
        IsTripleVanishing (m + 2) (fun row => f (Fin.cons a row))

lemma tripleVanishing_smul :
    ∀ (m : ℕ) (c : ℤ) (f : (Fin m → ℤ) → ℤ),
      IsTripleVanishing m f →
      IsTripleVanishing m (fun row => c * f row)
  | 0, _, _, _ => trivial
  | 1, _, _, _ => trivial
  | 2, _, _, _ => trivial
  | m + 3, c, f, hf => by
      constructor
      · intro a tail
        change c * f (Fin.cons a (Fin.cons a (Fin.cons a tail))) = 0
        rw [hf.1 a tail, mul_zero]
      · intro a
        exact tripleVanishing_smul (m + 2) c
          (fun row => f (Fin.cons a row)) (hf.2 a)

lemma tripleVanishing_extendedSum :
    ∀ (m : ℕ) (f : ℤ → (Fin m → ℤ) → ℤ),
      (∀ z, IsTripleVanishing m (f z)) →
      ∀ a b : ℤ,
        IsTripleVanishing m
          (fun row => extendedSum a b (fun z => f z row))
  | 0, _, _, _, _ => trivial
  | 1, _, _, _, _ => trivial
  | 2, _, _, _, _ => trivial
  | m + 3, f, hf, a, b => by
      constructor
      · intro x tail
        change extendedSum a b (fun z =>
          f z (Fin.cons x (Fin.cons x (Fin.cons x tail)))) = 0
        by_cases hab : a ≤ b
        · rw [extendedSum_of_le hab]
          apply Finset.sum_eq_zero
          intro z hz
          exact (hf z).1 x tail
        · rw [extendedSum_of_gt (lt_of_not_ge hab)]
          apply neg_eq_zero.mpr
          apply Finset.sum_eq_zero
          intro z hz
          exact (hf z).1 x tail
      · intro x
        exact tripleVanishing_extendedSum (m + 2)
          (fun z row => f z (Fin.cons x row))
          (fun z => (hf z).2 x) a b

lemma tripleVanishing_cons :
    ∀ (m : ℕ) (f : (Fin (m + 1) → ℤ) → ℤ),
      IsTripleVanishing (m + 1) f →
      ∀ a : ℤ,
        IsTripleVanishing m (fun row => f (Fin.cons a row))
  | 0, _, _, _ => trivial
  | 1, _, _, _ => trivial
  | _m + 2, _, hf, a => hf.2 a

lemma generalizedInterlacingSum_duplicate_left_all
    (n : ℕ) (f : (Fin (n + 1) → ℤ) → ℤ)
    (tail : Fin n → ℤ) (x : ℤ) :
    generalizedInterlacingSum (n + 1)
        (Fin.cons x (Fin.cons x tail)) f =
      generalizedInterlacingSum n (Fin.cons (x + 1) tail)
        (fun row => f (Fin.cons x row)) := by
  cases n with
  | zero =>
      rw [generalizedInterlacingSum_one_formula,
        generalizedInterlacingSum_zero]
      have hzero :
          (Fin.cons x (Fin.cons x tail) : Fin 2 → ℤ) 0 = x := rfl
      have hone :
          (Fin.cons x (Fin.cons x tail) : Fin 2 → ℤ) 1 = x := rfl
      rw [hzero, hone, extendedSum_self]
      apply congrArg f
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      rfl
  | succ n =>
      rw [generalizedInterlacingSum_left_matching]
      have hzero :
          (Fin.cons x (Fin.cons x tail) : Fin (n + 3) → ℤ) 0 = x := rfl
      have hone :
          (Fin.cons x (Fin.cons x tail) : Fin (n + 3) → ℤ) 1 = x := rfl
      have htail :
          Fin.tail
              (Fin.cons x (Fin.cons x tail) : Fin (n + 3) → ℤ) =
            (Fin.cons x tail : Fin (n + 2) → ℤ) := by rfl
      have htailRest :
          Fin.tail (Fin.cons x tail : Fin (n + 2) → ℤ) =
            tail := by rfl
      rw [hzero, hone, htail, htailRest]
      simp_rw [extendedSum_self]
      have hstep :=
        generalizedInterlacingSum_cons_step n tail x
          (fun row => f (Fin.cons x row))
      linarith

lemma generalizedTriangleCount_front_triple_zero :
    ∀ (m : ℕ) (a : ℤ) (tail : Fin m → ℤ),
      generalizedTriangleCount (m + 3)
          (Fin.cons a (Fin.cons a (Fin.cons a tail))) = 0
  | 0, a, tail => by
      have htail : tail = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      subst tail
      change generalizedInterlacingSum 2
        (Fin.cons a (Fin.cons a (Fin.cons a Fin.elim0)))
        (generalizedTriangleCount 2) = 0
      rw [generalizedInterlacingSum_duplicate_left_all (n := 1)]
      rw [generalizedInterlacingSum_one_formula]
      have hzero :
          (Fin.cons (a + 1) (Fin.cons a Fin.elim0) : Fin 2 → ℤ) 0 =
            a + 1 := rfl
      have hone :
          (Fin.cons (a + 1) (Fin.cons a Fin.elim0) : Fin 2 → ℤ) 1 =
            a := rfl
      rw [hzero, hone, extendedSum_adjacent]
  | m + 1, a, tail => by
      change generalizedInterlacingSum (m + 3)
        (Fin.cons a (Fin.cons a (Fin.cons a tail)))
        (generalizedTriangleCount (m + 3)) = 0
      rw [generalizedInterlacingSum_left_matching]
      have hzero :
          (Fin.cons a (Fin.cons a (Fin.cons a tail)) :
            Fin (m + 4) → ℤ) 0 = a := rfl
      have hone :
          (Fin.cons a (Fin.cons a (Fin.cons a tail)) :
            Fin (m + 4) → ℤ) 1 = a := rfl
      have htail :
          Fin.tail
              (Fin.cons a (Fin.cons a (Fin.cons a tail)) :
                Fin (m + 4) → ℤ) =
            (Fin.cons a (Fin.cons a tail) : Fin (m + 3) → ℤ) := by rfl
      have htailRest :
          Fin.tail
              (Fin.cons a (Fin.cons a tail) : Fin (m + 3) → ℤ) =
            (Fin.cons a tail : Fin (m + 2) → ℤ) := by rfl
      rw [hzero, hone, htail, htailRest]
      simp_rw [extendedSum_self]
      rw [generalizedInterlacingSum_duplicate_left_all (n := m + 1)]
      have hstep :=
        generalizedInterlacingSum_cons_step m tail a
          (fun row =>
            generalizedTriangleCount (m + 3)
              (Fin.cons a (Fin.cons a row)))
      rw [hstep]
      rw [show
          (fun row =>
            generalizedTriangleCount (m + 3)
              (Fin.cons a (Fin.cons a (Fin.cons a row)))) =
            fun _ => 0 by
        funext row
        exact generalizedTriangleCount_front_triple_zero
          m a row]
      have hzeroSum := generalizedInterlacingSum_zero_fun m tail
      linarith

def HasTripleAt {m : ℕ} (row : Fin (m + 3) → ℤ)
    (i : Fin (m + 1)) : Prop :=
  row ⟨i.1, by omega⟩ = row ⟨i.1 + 1, by omega⟩ ∧
    row ⟨i.1 + 1, by omega⟩ = row ⟨i.1 + 2, by omega⟩

lemma hasTripleAt_zero_decompose
    {m : ℕ} (row : Fin (m + 3) → ℤ)
    (htriple : HasTripleAt row 0) :
    row =
      Fin.cons (row 0)
        (Fin.cons (row 0)
          (Fin.cons (row 0) (Fin.tail (Fin.tail (Fin.tail row))))) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact htriple.1.symm
    · refine Fin.cases ?_ (fun l => ?_) k
      · exact htriple.2.symm.trans htriple.1.symm
      · rfl

lemma hasTripleAt_rotate_of_succ
    {m : ℕ} (row : Fin (m + 3) → ℤ) (i : Fin m)
    (htriple : HasTripleAt row i.succ) :
    HasTripleAt (rotateBottom row) i.castSucc := by
  simp only [HasTripleAt] at htriple ⊢
  constructor
  · change
      rotateBottom row ⟨i.1, by omega⟩ =
        rotateBottom row ⟨i.1 + 1, by omega⟩
    rw [show
        (⟨i.1, by omega⟩ : Fin (m + 3)) =
          (⟨i.1, by omega⟩ : Fin (m + 2)).castSucc by rfl,
      show
        (⟨i.1 + 1, by omega⟩ : Fin (m + 3)) =
          (⟨i.1 + 1, by omega⟩ : Fin (m + 2)).castSucc by rfl,
      rotateBottom_castSucc, rotateBottom_castSucc]
    exact htriple.1
  · change
      rotateBottom row ⟨i.1 + 1, by omega⟩ =
        rotateBottom row ⟨i.1 + 2, by omega⟩
    rw [show
        (⟨i.1 + 1, by omega⟩ : Fin (m + 3)) =
          (⟨i.1 + 1, by omega⟩ : Fin (m + 2)).castSucc by rfl,
      show
        (⟨i.1 + 2, by omega⟩ : Fin (m + 3)) =
          (⟨i.1 + 2, by omega⟩ : Fin (m + 2)).castSucc by rfl,
      rotateBottom_castSucc, rotateBottom_castSucc]
    exact htriple.2

lemma generalizedTriangleCount_all_triple_zero
    (m : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (m + 3) → ℤ,
      generalizedTriangleCount (m + 3) bottom =
        s * generalizedTriangleCount (m + 3) (rotateBottom bottom))
    (row : Fin (m + 3) → ℤ) (i : Fin (m + 1))
    (htriple : HasTripleAt row i) :
    generalizedTriangleCount (m + 3) row = 0 := by
  induction i using Fin.induction generalizing row with
  | zero =>
      rw [hasTripleAt_zero_decompose row htriple]
      exact generalizedTriangleCount_front_triple_zero m (row 0) _
  | succ i ih =>
      rw [hcyclic row]
      rw [ih (rotateBottom row)
        (hasTripleAt_rotate_of_succ row i htriple)]
      exact mul_zero s

def AllTripleVanishing :
    (m : ℕ) → (((Fin m → ℤ) → ℤ) → Prop)
  | 0, _ => True
  | 1, _ => True
  | 2, _ => True
  | m + 3, f =>
      ∀ row : Fin (m + 3) → ℤ, ∀ i : Fin (m + 1),
        HasTripleAt row i → f row = 0

lemma hasTripleAt_cons_succ
    {m : ℕ} (a : ℤ) (row : Fin (m + 3) → ℤ)
    (i : Fin (m + 1)) (htriple : HasTripleAt row i) :
    HasTripleAt (Fin.cons a row) i.succ := by
  simp only [HasTripleAt] at htriple ⊢
  constructor
  · change
      (Fin.cons a row : Fin (m + 4) → ℤ)
          (⟨i.1 + 1, by omega⟩ : Fin (m + 4)) =
        (Fin.cons a row : Fin (m + 4) → ℤ)
          (⟨i.1 + 2, by omega⟩ : Fin (m + 4))
    rw [show
        (⟨i.1 + 1, by omega⟩ : Fin (m + 4)) =
          (⟨i.1, by omega⟩ : Fin (m + 3)).succ by rfl,
      show
        (⟨i.1 + 2, by omega⟩ : Fin (m + 4)) =
          (⟨i.1 + 1, by omega⟩ : Fin (m + 3)).succ by rfl,
      Fin.cons_succ, Fin.cons_succ]
    exact htriple.1
  · change
      (Fin.cons a row : Fin (m + 4) → ℤ)
          (⟨i.1 + 2, by omega⟩ : Fin (m + 4)) =
        (Fin.cons a row : Fin (m + 4) → ℤ)
          (⟨i.1 + 3, by omega⟩ : Fin (m + 4))
    rw [show
        (⟨i.1 + 2, by omega⟩ : Fin (m + 4)) =
          (⟨i.1 + 1, by omega⟩ : Fin (m + 3)).succ by rfl,
      show
        (⟨i.1 + 3, by omega⟩ : Fin (m + 4)) =
          (⟨i.1 + 2, by omega⟩ : Fin (m + 3)).succ by rfl,
      Fin.cons_succ, Fin.cons_succ]
    exact htriple.2

lemma tripleVanishing_of_allTripleVanishing :
    ∀ (m : ℕ) (f : (Fin m → ℤ) → ℤ),
      AllTripleVanishing m f →
      IsTripleVanishing m f
  | 0, _, _ => trivial
  | 1, _, _ => trivial
  | 2, _, _ => trivial
  | m + 3, f, hf => by
      constructor
      · intro a tail
        apply hf (Fin.cons a (Fin.cons a (Fin.cons a tail))) 0
        change a = a ∧ a = a
        exact ⟨rfl, rfl⟩
      · intro a
        cases m with
        | zero => trivial
        | succ m =>
            apply tripleVanishing_of_allTripleVanishing (m + 3)
            intro row i htriple
            exact hf (Fin.cons a row) i.succ
              (hasTripleAt_cons_succ a row i htriple)

lemma generalizedTriangleCount_isTripleVanishing
    (m : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (m + 3) → ℤ,
      generalizedTriangleCount (m + 3) bottom =
        s * generalizedTriangleCount (m + 3) (rotateBottom bottom)) :
    IsTripleVanishing (m + 3)
      (generalizedTriangleCount (m + 3)) := by
  apply tripleVanishing_of_allTripleVanishing (m + 3)
  intro row i htriple
  exact generalizedTriangleCount_all_triple_zero
    m s hcyclic row i htriple

def IsAdmissibleCollisionTail {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N}
    (row : FinInterlacingRow (Fin.tail (Fin.tail bottom))) : Prop :=
  ∀ i : Fin n, bottom 1 < row.1.1 i

def collisionCandidateOfAdmissibleTail {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N} (hbottom : Monotone bottom)
    (row : { row : FinInterlacingRow (Fin.tail (Fin.tail bottom)) //
      IsAdmissibleCollisionTail row }) :
    InterlacingRowSplitCandidate bottom :=
  ⟨⟨bottom 1, by
      constructor
      ·
        have h01 : (0 : Fin (n + 3)) ≤ (1 : Fin (n + 3)) :=
          Fin.le_iff_val_le_val.2 (by norm_num)
        exact hbottom h01
      · exact le_rfl⟩,
    ⟨⟨Fin.cons (bottom 1) row.1.1.1, by
        cases n with
        | zero =>
            apply Fin.strictMono_iff_lt_succ.mpr
            intro i
            exact Fin.elim0 i
        | succ n =>
            apply Fin.strictMono_iff_lt_succ.mpr
            intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · exact row.property 0
            · simpa using
                (Fin.strictMono_iff_lt_succ.mp row.1.1.property) j⟩, by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      ·
        constructor
        · exact le_rfl
        ·
          apply hbottom
          apply Fin.le_iff_val_le_val.2
          change 1 ≤ 2
          omega
      · simpa [Fin.tail] using row.1.property j⟩⟩

lemma collisionCandidateOfAdmissibleTail_is_collision {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N} (hbottom : Monotone bottom)
    (row : { row : FinInterlacingRow (Fin.tail (Fin.tail bottom)) //
      IsAdmissibleCollisionTail row }) :
    IsFirstCollision (collisionCandidateOfAdmissibleTail hbottom row) := by
  simp [IsFirstCollision, collisionCandidateOfAdmissibleTail]

def admissibleTailOfCollisionCandidate {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N}
    (data : { data : InterlacingRowSplitCandidate bottom //
      IsFirstCollision data }) :
    { row : FinInterlacingRow (Fin.tail (Fin.tail bottom)) //
      IsAdmissibleCollisionTail row } :=
  ⟨tailRowOfCollisionCandidate data, by
    intro i
    have hlt :=
      data.1.2.1.property
        (Fin.succ_pos i)
    change data.1.2.1.1 0 < data.1.2.1.1 i.succ at hlt
    rw [data.property.2] at hlt
    exact hlt⟩

def admissibleCollisionEquiv {N n : ℕ}
    (bottom : Fin (n + 3) → Fin N) (hbottom : Monotone bottom) :
    { row : FinInterlacingRow (Fin.tail (Fin.tail bottom)) //
        IsAdmissibleCollisionTail row } ≃
      { data : InterlacingRowSplitCandidate bottom //
        IsFirstCollision data } where
  toFun row :=
    ⟨collisionCandidateOfAdmissibleTail hbottom row,
      collisionCandidateOfAdmissibleTail_is_collision hbottom row⟩
  invFun := admissibleTailOfCollisionCandidate
  left_inv row := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact Fin.tail_cons (n := n) (α := fun _ => Fin N)
      (bottom 1) row.1.1.1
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

@[simp]
lemma splitCandidateIntRow_of_admissibleTail {N n : ℕ}
    {bottom : Fin (n + 3) → Fin N} (hbottom : Monotone bottom)
    (row : { row : FinInterlacingRow (Fin.tail (Fin.tail bottom)) //
      IsAdmissibleCollisionTail row }) :
    splitCandidateIntRow (collisionCandidateOfAdmissibleTail hbottom row) =
      Fin.cons ((bottom 1).1 : ℤ)
        (Fin.cons ((bottom 1).1 : ℤ) (finRowToInt row.1.1.1)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun k => ?_) j <;> rfl

lemma Fintype.sum_subtype_eq_sum_ite
    {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (g : ι → ℤ) :
    (∑ x : { x : ι // p x }, g x.1) =
      ∑ x : ι, if p x then g x else 0 := by
  let h : ι → ℤ := fun x => if p x then g x else 0
  have hpartition :=
    Fintype.sum_subtype_add_sum_subtype p h
  have hyes :
      (∑ x : { x : ι // p x }, h x.1) =
        ∑ x : { x : ι // p x }, g x.1 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [h, x.property]
  have hno :
      (∑ x : { x : ι // ¬p x }, h x.1) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp [h, x.property]
  rw [hno, add_zero, hyes] at hpartition
  exact hpartition

lemma correction_sum_eq_collision_sum {N n : ℕ}
    (bottom : Fin (n + 3) → Fin N) (hbottom : Monotone bottom)
    (f : (Fin (n + 2) → ℤ) → ℤ)
    (hf : IsTripleVanishing (n + 2) f) :
    (∑ row : FinInterlacingRow (Fin.tail (Fin.tail bottom)),
        f (Fin.cons ((bottom 1).1 : ℤ)
          (Fin.cons ((bottom 1).1 : ℤ) (finRowToInt row.1.1)))) =
      ∑ data : InterlacingRowSplitCandidate bottom,
        @ite ℤ (IsFirstCollision data) (Classical.propDecidable _)
          (f (splitCandidateIntRow data)) 0 := by
  classical
  let w :
      FinInterlacingRow (Fin.tail (Fin.tail bottom)) → ℤ :=
    fun row =>
      f (Fin.cons ((bottom 1).1 : ℤ)
        (Fin.cons ((bottom 1).1 : ℤ) (finRowToInt row.1.1)))
  have hbad (row : FinInterlacingRow (Fin.tail (Fin.tail bottom)))
      (hnot : ¬IsAdmissibleCollisionTail row) :
      w row = 0 := by
    cases n with
    | zero =>
        exfalso
        apply hnot
        intro i
        exact Fin.elim0 i
    | succ n =>
        have hnot0 : ¬bottom 1 < row.1.1 0 := by
          intro hlt
          apply hnot
          intro i
          exact hlt.trans_le
            (row.1.property.monotone (Fin.zero_le i))
        have h12 : bottom 1 ≤ bottom 2 := by
          apply hbottom
          apply Fin.le_iff_val_le_val.2
          change 1 ≤ 2
          omega
        have h2row : bottom 2 ≤ row.1.1 0 :=
          (row.property 0).1
        have hrow0 : row.1.1 0 = bottom 1 :=
          le_antisymm (le_of_not_gt hnot0) (h12.trans h2row)
        have hint0 :
            finRowToInt row.1.1 0 = ((bottom 1).1 : ℤ) := by
          exact congrArg (fun z : Fin N => (z.1 : ℤ)) hrow0
        have hint :
            finRowToInt row.1.1 =
              Fin.cons ((bottom 1).1 : ℤ)
                (Fin.tail (finRowToInt row.1.1)) := by
          rw [← hint0]
          exact (Fin.cons_self_tail (finRowToInt row.1.1)).symm
        dsimp only [w]
        rw [hint]
        exact hf.1 ((bottom 1).1 : ℤ) _
  have hbadSum :
      (∑ row : { row :
          FinInterlacingRow (Fin.tail (Fin.tail bottom)) //
            ¬IsAdmissibleCollisionTail row }, w row.1) = 0 := by
    apply Finset.sum_eq_zero
    intro row hrow
    exact hbad row.1 row.property
  have hpartition :=
    Fintype.sum_subtype_add_sum_subtype
      (IsAdmissibleCollisionTail
        (bottom := bottom))
      w
  change (∑ row, w row) = _
  calc
    (∑ row, w row) =
        ∑ row : { row :
            FinInterlacingRow (Fin.tail (Fin.tail bottom)) //
              IsAdmissibleCollisionTail row }, w row.1 := by
      rw [← hpartition, hbadSum, add_zero]
    _ = ∑ data : { data : InterlacingRowSplitCandidate bottom //
          IsFirstCollision data },
        f (splitCandidateIntRow data.1) := by
      exact Fintype.sum_equiv
        (admissibleCollisionEquiv bottom hbottom)
        (fun row => w row.1)
        (fun data => f (splitCandidateIntRow data.1))
        (fun row => by
          change w row.1 =
            f (splitCandidateIntRow
              (collisionCandidateOfAdmissibleTail hbottom row))
          rw [splitCandidateIntRow_of_admissibleTail])
    _ = ∑ data : InterlacingRowSplitCandidate bottom,
          if IsFirstCollision data then
            f (splitCandidateIntRow data)
          else 0 := by
      let g : InterlacingRowSplitCandidate bottom → ℤ :=
        fun data =>
          if IsFirstCollision data then
            f (splitCandidateIntRow data)
          else 0
      have hpartition :=
        Fintype.sum_subtype_add_sum_subtype
          (IsFirstCollision (bottom := bottom)) g
      have hcollision :
          (∑ data : { data : InterlacingRowSplitCandidate bottom //
              IsFirstCollision data }, g data.1) =
            ∑ data : { data : InterlacingRowSplitCandidate bottom //
                IsFirstCollision data },
              f (splitCandidateIntRow data.1) := by
        apply Finset.sum_congr rfl
        intro data hdata
        simp [g, data.property]
      have hnoncollision :
          (∑ data : { data : InterlacingRowSplitCandidate bottom //
              ¬IsFirstCollision data }, g data.1) = 0 := by
        apply Finset.sum_eq_zero
        intro data hdata
        simp [g, data.property]
      rw [hnoncollision, add_zero] at hpartition
      rw [← hcollision]
      exact hpartition

lemma monotone_finTail {N n : ℕ} {row : Fin (n + 1) → Fin N}
    (hrow : Monotone row) :
    Monotone (Fin.tail row) := by
  intro i j hij
  exact hrow (Fin.succ_le_succ_iff.mpr hij)

lemma generalizedInterlacingSum_eq_sum_finInterlacingRows_monotone :
    ∀ (n : ℕ) {N : ℕ} (bottom : Fin (n + 1) → Fin N),
      Monotone bottom →
      ∀ f : (Fin n → ℤ) → ℤ,
        IsTripleVanishing n f →
        generalizedInterlacingSum n (finRowToInt bottom) f =
          ∑ row : FinInterlacingRow bottom,
            f (finRowToInt row.1.1) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
      intro N bottom hbottom f hf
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
      intro N bottom hbottom f hf
      have h01 : bottom 0 ≤ bottom 1 :=
        hbottom (Fin.zero_le 1)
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
      intro N bottom hbottom f hf
      classical
      have htail : Monotone (Fin.tail bottom) :=
        monotone_finTail hbottom
      have htailtail : Monotone (Fin.tail (Fin.tail bottom)) :=
        monotone_finTail htail
      have h01 : bottom 0 ≤ bottom 1 :=
        hbottom (Fin.zero_le 1)
      have hmainTriple :
          IsTripleVanishing (n + 1)
            (fun row => extendedSum ((bottom 0).1 : ℤ)
              ((bottom 1).1 : ℤ)
              (fun x => f (Fin.cons x row))) := by
        exact tripleVanishing_extendedSum (n + 1)
          (fun x row => f (Fin.cons x row))
          (fun x => tripleVanishing_cons (n + 1) f hf x)
          ((bottom 0).1 : ℤ) ((bottom 1).1 : ℤ)
      have hcorrectionTriple :
          IsTripleVanishing n
            (fun row => f
              (Fin.cons ((bottom 1).1 : ℤ)
                (Fin.cons ((bottom 1).1 : ℤ) row))) := by
        exact tripleVanishing_cons n
          (fun row => f (Fin.cons ((bottom 1).1 : ℤ) row))
          (tripleVanishing_cons (n + 1) f hf
            ((bottom 1).1 : ℤ))
          ((bottom 1).1 : ℤ)
      rw [generalizedInterlacingSum_left_matching]
      change
        generalizedInterlacingSum (n + 1)
              (finRowToInt (Fin.tail bottom))
              (fun row => extendedSum ((bottom 0).1 : ℤ)
                ((bottom 1).1 : ℤ)
                (fun x => f (Fin.cons x row))) -
            generalizedInterlacingSum n
              (finRowToInt (Fin.tail (Fin.tail bottom)))
              (fun row => f (Fin.cons ((bottom 1).1 : ℤ)
                (Fin.cons ((bottom 1).1 : ℤ) row))) =
          ∑ row : FinInterlacingRow bottom,
            f (finRowToInt row.1.1)
      rw [ih_succ (Fin.tail bottom) htail _ hmainTriple,
        ih (Fin.tail (Fin.tail bottom)) htailtail _ hcorrectionTriple]
      simp_rw [extendedSum_finInterval (bottom 0) (bottom 1) h01]
      rw [← sum_splitCandidates bottom f]
      rw [correction_sum_eq_collision_sum bottom hbottom f hf]
      let collisionSum : ℤ :=
        ∑ data : InterlacingRowSplitCandidate bottom,
          if IsFirstCollision data then
            f (splitCandidateIntRow data)
          else 0
      let noncollisionSum : ℤ :=
        ∑ data : InterlacingRowSplitCandidate bottom,
          if ¬IsFirstCollision data then
            f (splitCandidateIntRow data)
          else 0
      let allCandidateSum : ℤ :=
        ∑ data : InterlacingRowSplitCandidate bottom,
          f (splitCandidateIntRow data)
      have hpartition' :
          collisionSum + noncollisionSum = allCandidateSum := by
        dsimp only [collisionSum, noncollisionSum, allCandidateSum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro data hdata
        by_cases hcollision : IsFirstCollision data
        · simp [hcollision]
        · simp [hcollision]
      have hnoncollisionSubtype :
          (∑ row : FinInterlacingRow bottom,
              f (finRowToInt row.1.1)) =
            ∑ data : { data : InterlacingRowSplitCandidate bottom //
                ¬IsFirstCollision data },
              f (splitCandidateIntRow data.1) := by
        exact Fintype.sum_equiv (interlacingRowSplitEquiv bottom)
          (fun row => f (finRowToInt row.1.1))
          (fun data => f (splitCandidateIntRow data.1))
          (fun row => by
            change f (finRowToInt row.1.1) =
              f (splitCandidateIntRow
                (splitCandidateOfInterlacingRow row))
            exact congrArg f
              (splitCandidateIntRow_of_interlacingRow row).symm)
      have hnoncollision :
          (∑ row : FinInterlacingRow bottom,
              f (finRowToInt row.1.1)) = noncollisionSum := by
        calc
          (∑ row : FinInterlacingRow bottom,
              f (finRowToInt row.1.1)) =
              ∑ data : { data : InterlacingRowSplitCandidate bottom //
                  ¬IsFirstCollision data },
                f (splitCandidateIntRow data.1) :=
            hnoncollisionSubtype
          _ = ∑ data : InterlacingRowSplitCandidate bottom,
                if ¬IsFirstCollision data then
                  f (splitCandidateIntRow data)
                else 0 :=
            Fintype.sum_subtype_eq_sum_ite
              (fun data : InterlacingRowSplitCandidate bottom =>
                ¬IsFirstCollision data)
              (fun data => f (splitCandidateIntRow data))
          _ = noncollisionSum := rfl
      rw [hnoncollision]
      change allCandidateSum - collisionSum = noncollisionSum
      rw [← hpartition']
      ring

end Submission.Helpers
