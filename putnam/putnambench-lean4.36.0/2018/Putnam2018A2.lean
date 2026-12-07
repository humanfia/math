import Mathlib

abbrev putnam_2018_a2_solution : ℕ → ℝ := fun n : ℕ => if n = 1 then 1 else -1
-- (fun n : ℕ => if n = 1 then 1 else -1)

private inductive PutnamIdx : ℕ → Type
  | here {n : ℕ} : PutnamIdx (n + 1)
  | old {n : ℕ} : PutnamIdx n → PutnamIdx (n + 1)
  | withTop {n : ℕ} : PutnamIdx n → PutnamIdx (n + 1)

deriving instance DecidableEq for PutnamIdx

private instance PutnamIdx.isEmpty_zero : IsEmpty (PutnamIdx 0) :=
  ⟨by intro x; cases x⟩

private def PutnamIdx.succEquiv (n : ℕ) :
    PutnamIdx (n + 1) ≃ PutnamIdx n ⊕ (Unit ⊕ PutnamIdx n) where
  toFun
    | PutnamIdx.here => Sum.inr (Sum.inl ())
    | PutnamIdx.old a => Sum.inl a
    | PutnamIdx.withTop a => Sum.inr (Sum.inr a)
  invFun
    | Sum.inl a => PutnamIdx.old a
    | Sum.inr (Sum.inl _) => PutnamIdx.here
    | Sum.inr (Sum.inr a) => PutnamIdx.withTop a
  left_inv := by
    intro x
    cases x <;> rfl
  right_inv := by
    intro x
    rcases x with a | (_ | a) <;> rfl

private def PutnamIdx.fintype : (n : ℕ) → Fintype (PutnamIdx n)
  | 0 => Fintype.ofIsEmpty
  | n + 1 =>
      letI := PutnamIdx.fintype n
      Fintype.ofEquiv (PutnamIdx n ⊕ (Unit ⊕ PutnamIdx n)) (PutnamIdx.succEquiv n).symm

attribute [local instance] PutnamIdx.fintype

private lemma PutnamIdx.card (n : ℕ) : Fintype.card (PutnamIdx n) = 2 ^ n - 1 := by
  induction n with
  | zero => simp [PutnamIdx.fintype]
  | succ n ih =>
      rw [show Fintype.card (PutnamIdx (n + 1)) =
          Fintype.card (PutnamIdx n ⊕ (Unit ⊕ PutnamIdx n)) from
        Fintype.card_congr (PutnamIdx.succEquiv n)]
      simp [ih]
      rw [pow_succ]
      have hk : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      omega

private def PutnamIdx.toSet : {n : ℕ} → PutnamIdx n → Set ℕ
  | n + 1, PutnamIdx.here => {n + 1}
  | _ + 1, PutnamIdx.old a => PutnamIdx.toSet a
  | n + 1, PutnamIdx.withTop a => PutnamIdx.toSet a ∪ {n + 1}

private lemma PutnamIdx.toSet_subset_Icc {n : ℕ} (a : PutnamIdx n) :
    PutnamIdx.toSet a ⊆ Set.Icc 1 n := by
  induction a with
  | here =>
      intro x hx
      simp [PutnamIdx.toSet] at hx ⊢
      omega
  | old a ih =>
      intro x hx
      have h := ih hx
      simp at h ⊢
      omega
  | withTop a ih =>
      intro x hx
      simp [PutnamIdx.toSet] at hx
      rcases hx with rfl | hx
      · simp
      · have h := ih hx
        simp at h ⊢
        omega

private lemma PutnamIdx.notMem_top {n : ℕ} (a : PutnamIdx n) :
    n + 1 ∉ PutnamIdx.toSet a := by
  intro h
  have hs := PutnamIdx.toSet_subset_Icc a h
  simp at hs

private lemma PutnamIdx.toSet_nonempty : {n : ℕ} → (a : PutnamIdx n) →
    (PutnamIdx.toSet a).Nonempty
  | n + 1, PutnamIdx.here => ⟨n + 1, by simp [PutnamIdx.toSet]⟩
  | _ + 1, PutnamIdx.old a => PutnamIdx.toSet_nonempty a
  | n + 1, PutnamIdx.withTop _ => ⟨n + 1, by simp [PutnamIdx.toSet]⟩

private lemma PutnamIdx.toSet_injective :
    {n : ℕ} → Function.Injective (fun a : PutnamIdx n => PutnamIdx.toSet a)
  | 0 => by intro a; cases a
  | n + 1 => by
      intro a b h
      cases a with
      | here =>
          cases b with
          | here => rfl
          | old b =>
              exfalso
              have htrue : n + 1 ∈
                  (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) PutnamIdx.here := by
                simp [PutnamIdx.toSet]
              have hmem : n + 1 ∈
                  (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) (PutnamIdx.old b) :=
                h ▸ htrue
              exact PutnamIdx.notMem_top b (by simpa [PutnamIdx.toSet] using hmem)
          | withTop b =>
              exfalso
              rcases PutnamIdx.toSet_nonempty b with ⟨x, hx⟩
              have hxmem : x ∈
                  (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) (PutnamIdx.withTop b) := by
                simp [PutnamIdx.toSet, hx]
              have hxsing : x ∈
                  (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) PutnamIdx.here :=
                h.symm ▸ hxmem
              have hxtop : x = n + 1 := by simpa [PutnamIdx.toSet] using hxsing
              exact PutnamIdx.notMem_top b (hxtop ▸ hx)
      | old a =>
          cases b with
          | here =>
              exfalso
              have htrue : n + 1 ∈
                  (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) PutnamIdx.here := by
                simp [PutnamIdx.toSet]
              have hmem : n + 1 ∈
                  (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) (PutnamIdx.old a) :=
                h.symm ▸ htrue
              exact PutnamIdx.notMem_top a (by simpa [PutnamIdx.toSet] using hmem)
          | old b =>
              exact congrArg PutnamIdx.old (PutnamIdx.toSet_injective h)
          | withTop b =>
              exfalso
              have htopmem : n + 1 ∈
                  (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) (PutnamIdx.withTop b) := by
                simp [PutnamIdx.toSet]
              have hmem : n + 1 ∈
                  (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) (PutnamIdx.old a) :=
                h.symm ▸ htopmem
              exact PutnamIdx.notMem_top a (by simpa [PutnamIdx.toSet] using hmem)
      | withTop a =>
          cases b with
          | here =>
              exfalso
              rcases PutnamIdx.toSet_nonempty a with ⟨x, hx⟩
              have hxmem : x ∈
                  (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) (PutnamIdx.withTop a) := by
                simp [PutnamIdx.toSet, hx]
              have hxsing : x ∈
                  (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) PutnamIdx.here :=
                h ▸ hxmem
              have hxtop : x = n + 1 := by simpa [PutnamIdx.toSet] using hxsing
              exact PutnamIdx.notMem_top a (hxtop ▸ hx)
          | old b =>
              exfalso
              have htopmem : n + 1 ∈
                  (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) (PutnamIdx.withTop a) := by
                simp [PutnamIdx.toSet]
              have hmem : n + 1 ∈
                  (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) (PutnamIdx.old b) :=
                h ▸ htopmem
              exact PutnamIdx.notMem_top b (by simpa [PutnamIdx.toSet] using hmem)
          | withTop b =>
              apply congrArg PutnamIdx.withTop
              apply PutnamIdx.toSet_injective
              ext x
              constructor
              · intro hx
                have hxmem : x ∈
                    (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) (PutnamIdx.withTop a) := by
                  simp [PutnamIdx.toSet, hx]
                have hx' : x ∈
                    (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) (PutnamIdx.withTop b) :=
                  h ▸ hxmem
                simp [PutnamIdx.toSet] at hx'
                rcases hx' with hxtop | hxb
                · have : x = n + 1 := by simpa using hxtop
                  exact False.elim (PutnamIdx.notMem_top a (this ▸ hx))
                · exact hxb
              · intro hx
                have hxmem : x ∈
                    (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) (PutnamIdx.withTop b) := by
                  simp [PutnamIdx.toSet, hx]
                have hx' : x ∈
                    (fun a : PutnamIdx (n + 1) => PutnamIdx.toSet a) (PutnamIdx.withTop a) :=
                  h.symm ▸ hxmem
                simp [PutnamIdx.toSet] at hx'
                rcases hx' with hxtop | hxa
                · have : x = n + 1 := by simpa using hxtop
                  exact False.elim (PutnamIdx.notMem_top b (this ▸ hx))
                · exact hxa

private abbrev SuccIdx (α : Type*) := α ⊕ (Unit ⊕ α)

private def succBlock {α : Type*} (A : Matrix α α ℝ) :
    Matrix (SuccIdx α) (SuccIdx α) ℝ
  | Sum.inl a, Sum.inl b => A a b
  | Sum.inl _a, Sum.inr (Sum.inl ()) => 0
  | Sum.inl a, Sum.inr (Sum.inr b) => A a b
  | Sum.inr (Sum.inl ()), Sum.inl _b => 0
  | Sum.inr (Sum.inl ()), Sum.inr _ => 1
  | Sum.inr (Sum.inr a), Sum.inl b => A a b
  | Sum.inr (Sum.inr _a), Sum.inr _ => 1

private def succRowBot {α : Type*} [DecidableEq α] :
    Matrix (Unit ⊕ α) (Unit ⊕ α) ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.of fun _ _ => -1) (1 : Matrix α α ℝ)

private def succRowOp {α : Type*} [DecidableEq α] :
    Matrix (SuccIdx α) (SuccIdx α) ℝ :=
  Matrix.fromBlocks (1 : Matrix α α ℝ) 0
    (Matrix.of fun r a => match r with | Sum.inl () => 0 | Sum.inr b => if b = a then -1 else 0)
    (succRowBot : Matrix (Unit ⊕ α) (Unit ⊕ α) ℝ)

private def succColBot {α : Type*} [DecidableEq α] :
    Matrix (Unit ⊕ α) (Unit ⊕ α) ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ => -1) 0 (1 : Matrix α α ℝ)

private def succColOp {α : Type*} [DecidableEq α] :
    Matrix (SuccIdx α) (SuccIdx α) ℝ :=
  Matrix.fromBlocks (1 : Matrix α α ℝ)
    (Matrix.of fun a r => match r with | Sum.inl () => 0 | Sum.inr b => if a = b then -1 else 0)
    0 (succColBot : Matrix (Unit ⊕ α) (Unit ⊕ α) ℝ)

private def succFinal {α : Type*} (A : Matrix α α ℝ) :
    Matrix (SuccIdx α) (SuccIdx α) ℝ :=
  Matrix.fromBlocks A 0 0 (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (-A))

private lemma succRowBot_det {α : Type*} [Fintype α] [DecidableEq α] :
    (succRowBot : Matrix (Unit ⊕ α) (Unit ⊕ α) ℝ).det = 1 := by
  rw [succRowBot, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

private lemma succColBot_det {α : Type*} [Fintype α] [DecidableEq α] :
    (succColBot : Matrix (Unit ⊕ α) (Unit ⊕ α) ℝ).det = 1 := by
  rw [succColBot, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

private lemma succRowOp_det {α : Type*} [Fintype α] [DecidableEq α] :
    (succRowOp : Matrix (SuccIdx α) (SuccIdx α) ℝ).det = 1 := by
  rw [succRowOp, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, succRowBot_det, mul_one]

private lemma succColOp_det {α : Type*} [Fintype α] [DecidableEq α] :
    (succColOp : Matrix (SuccIdx α) (SuccIdx α) ℝ).det = 1 := by
  rw [succColOp, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, succColBot_det, mul_one]

private lemma succ_transform {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) :
    (succRowOp : Matrix (SuccIdx α) (SuccIdx α) ℝ) * succBlock A * succColOp =
      succFinal A := by
  ext i j
  all_goals rcases i with a | (_ | a)
  all_goals rcases j with b | (_ | b)
  all_goals simp [succRowOp, succColOp, succRowBot, succColBot, succBlock, succFinal,
    Matrix.mul_apply, Matrix.one_apply]

private lemma succFinal_det {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) :
    (succFinal A).det = A.det * ((-1 : ℝ) ^ Fintype.card α * A.det) := by
  rw [succFinal, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    Matrix.det_neg, one_mul]

private lemma succBlock_det {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) :
    (succBlock A).det = (-1 : ℝ) ^ Fintype.card α * A.det ^ 2 := by
  have hdet :
      ((succRowOp : Matrix (SuccIdx α) (SuccIdx α) ℝ) * succBlock A * succColOp).det =
        (succBlock A).det := by
    rw [Matrix.det_mul, Matrix.det_mul, succRowOp_det, succColOp_det, one_mul, mul_one]
  rw [succ_transform A, succFinal_det] at hdet
  rw [← hdet]
  ring

private noncomputable def idxMatrix (n : ℕ) : Matrix (PutnamIdx n) (PutnamIdx n) ℝ := by
  classical
  exact fun a b => if PutnamIdx.toSet a ∩ PutnamIdx.toSet b = ∅ then 0 else 1

private lemma inter_empty_insert_top_left {n : ℕ} (a b : PutnamIdx n) :
    (PutnamIdx.toSet a ∩ insert (n + 1) (PutnamIdx.toSet b) = ∅) ↔
      (PutnamIdx.toSet a ∩ PutnamIdx.toSet b = ∅) := by
  constructor
  · intro h
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      Set.eq_empty_iff_forall_notMem.mp h x ⟨hx.1, by simp [hx.2]⟩
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxins := hx.2
    simp at hxins
    rcases hxins with rfl | hb
    · exact PutnamIdx.notMem_top a hx.1
    · exact Set.eq_empty_iff_forall_notMem.mp h x ⟨hx.1, hb⟩

private lemma inter_empty_insert_top_right {n : ℕ} (a b : PutnamIdx n) :
    (insert (n + 1) (PutnamIdx.toSet a) ∩ PutnamIdx.toSet b = ∅) ↔
      (PutnamIdx.toSet a ∩ PutnamIdx.toSet b = ∅) := by
  rw [Set.inter_comm, inter_empty_insert_top_left b a, Set.inter_comm]

private lemma insert_top_inter_insert_top_not_empty {n : ℕ} (a b : PutnamIdx n) :
    ¬ (insert (n + 1) (PutnamIdx.toSet a) ∩
        insert (n + 1) (PutnamIdx.toSet b) : Set ℕ) = ∅ := by
  intro h
  have : n + 1 ∈ (insert (n + 1) (PutnamIdx.toSet a) ∩
      insert (n + 1) (PutnamIdx.toSet b) : Set ℕ) := by simp
  exact Set.eq_empty_iff_forall_notMem.mp h _ this

private lemma idxMatrix_succ_reindex (n : ℕ) :
    Matrix.reindex (PutnamIdx.succEquiv n) (PutnamIdx.succEquiv n) (idxMatrix (n + 1)) =
      succBlock (idxMatrix n) := by
  classical
  ext i j
  all_goals rcases i with a | (_ | a)
  all_goals rcases j with b | (_ | b)
  all_goals simp [Matrix.reindex_apply, PutnamIdx.succEquiv, idxMatrix, succBlock, PutnamIdx.toSet,
    inter_empty_insert_top_left, inter_empty_insert_top_right,
    insert_top_inter_insert_top_not_empty, PutnamIdx.notMem_top]

private lemma idxMatrix_det_succ (n : ℕ) :
    (idxMatrix (n + 1)).det =
      (-1 : ℝ) ^ Fintype.card (PutnamIdx n) * (idxMatrix n).det ^ 2 := by
  calc
    (idxMatrix (n + 1)).det =
        (Matrix.reindex (PutnamIdx.succEquiv n) (PutnamIdx.succEquiv n)
          (idxMatrix (n + 1))).det := by
      rw [Matrix.det_reindex_self]
    _ = (succBlock (idxMatrix n)).det := by rw [idxMatrix_succ_reindex]
    _ = (-1 : ℝ) ^ Fintype.card (PutnamIdx n) * (idxMatrix n).det ^ 2 :=
      succBlock_det _

private lemma neg_one_pow_idx_card {n : ℕ} (hn : 1 ≤ n) :
    ((-1 : ℝ) ^ Fintype.card (PutnamIdx n)) = -1 := by
  rw [PutnamIdx.card]
  exact Odd.neg_one_pow (show Odd (2 ^ n - 1) by
    rw [Nat.odd_sub (Nat.one_le_pow n 2 (by norm_num))]
    constructor
    · intro ho
      have he : Even (2 ^ n) := by
        rw [Nat.even_pow]
        exact ⟨even_two, by omega⟩
      exact False.elim ((Nat.not_even_iff_odd.mpr ho) he)
    · intro h1
      exfalso
      exact (by norm_num : ¬Even (1 : ℕ)) h1)

private lemma idxMatrix_det_zero : (idxMatrix 0).det = 1 := by
  simp

private lemma idxMatrix_det_one : (idxMatrix 1).det = 1 := by
  rw [idxMatrix_det_succ 0, PutnamIdx.card, idxMatrix_det_zero]
  norm_num

private lemma idxMatrix_det_aux : ∀ n : ℕ,
    (idxMatrix (n + 1)).det = if n = 0 then 1 else -1
  | 0 => by simpa using idxMatrix_det_one
  | n + 1 => by
      rw [idxMatrix_det_succ (n + 1),
        neg_one_pow_idx_card (n := n + 1) (by omega), idxMatrix_det_aux n]
      by_cases hn : n = 0 <;> simp [hn]

private lemma idxMatrix_det (n : ℕ) (hn : 1 ≤ n) :
    (idxMatrix n).det = if n = 1 then 1 else -1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using idxMatrix_det_aux k

private lemma idxSet_mem_target {n : ℕ} (a : PutnamIdx n) :
    PutnamIdx.toSet a ∈ (Set.Icc 1 n).powerset \ ({∅} : Set (Set ℕ)) := by
  refine ⟨PutnamIdx.toSet_subset_Icc a, ?_⟩
  intro h
  exact (PutnamIdx.toSet_nonempty a).ne_empty (by simpa using h)

/--
Let \( S_1, S_2, \ldots, S_{2^n-1} \) be the nonempty subsets of \( \{1, 2, \ldots, n\} \) in some order, and let \( M \) be the \( (2^n - 1) \times (2^n - 1) \) matrix whose \((i, j)\) entry is $m_{ij} = \begin{cases} 0 & \text{if } S_i \cap S_j = \emptyset; \\ 1 & \text{otherwise}. \end{cases} $ Calculate the determinant of \( M \).
-/
theorem putnam_2018_a2
(n : ℕ)
(S : Fin (2 ^ n - 1) → Set ℕ)
(M : Matrix (Fin (2 ^ n - 1)) (Fin (2 ^ n - 1)) ℝ)
(npos : n ≥ 1)
(hS : Set.range S = (Set.Icc 1 n).powerset \ {∅})
(hM : ∀ i j, M i j = if (S i ∩ S j = ∅) = True then 0 else 1) :
M.det = putnam_2018_a2_solution n := by
  classical
  have hex : ∀ a : PutnamIdx n, ∃ i : Fin (2 ^ n - 1), S i = PutnamIdx.toSet a := by
    intro a
    have hmem : PutnamIdx.toSet a ∈ Set.range S := by
      rw [hS]
      exact idxSet_mem_target a
    simpa [Set.mem_range] using hmem
  let phi : PutnamIdx n → Fin (2 ^ n - 1) := fun a => Classical.choose (hex a)
  have hphi : ∀ a : PutnamIdx n, S (phi a) = PutnamIdx.toSet a := fun a =>
    Classical.choose_spec (hex a)
  have hphi_inj : Function.Injective phi := by
    intro a b hab
    apply PutnamIdx.toSet_injective
    change PutnamIdx.toSet a = PutnamIdx.toSet b
    rw [← hphi a, ← hphi b, hab]
  have hcard : Fintype.card (PutnamIdx n) = Fintype.card (Fin (2 ^ n - 1)) := by
    rw [PutnamIdx.card, Fintype.card_fin]
  have hphi_bij : Function.Bijective phi :=
    (Fintype.bijective_iff_injective_and_card phi).2 ⟨hphi_inj, hcard⟩
  let e : PutnamIdx n ≃ Fin (2 ^ n - 1) := Equiv.ofBijective phi hphi_bij
  have hreindex : Matrix.reindex e.symm e.symm M = idxMatrix n := by
    ext a b
    change M (phi a) (phi b) = idxMatrix n a b
    rw [idxMatrix, hM, hphi a, hphi b]
    by_cases hp : PutnamIdx.toSet a ∩ PutnamIdx.toSet b = ∅ <;> simp [hp]
  rw [← Matrix.det_reindex_self e.symm M, hreindex, idxMatrix_det n npos]
