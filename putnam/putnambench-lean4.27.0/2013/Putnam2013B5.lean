import Mathlib

open Function Set

namespace Putnam2013B5

abbrev Root {X : Type*} (root : X → Prop) := {x : X // root x}

abbrev NonRoot {X : Type*} (root : X → Prop) := {x : X // ¬ root x}

def Hits {X : Type*} (root : X → Prop) (f : X → X) : Prop :=
  ∀ x : X, ∃ j : ℕ, root (f^[j] x)

def orbitMatrix {X : Type*} [DecidableEq X] (root : X → Prop) [DecidablePred root]
    (f : X → X) : Matrix (NonRoot root) (NonRoot root) ℤ :=
  fun i j => (if i = j then (1 : ℤ) else 0) - if f i.1 = j.1 then 1 else 0

def parentMatrix {X : Type*} [DecidableEq X] (root : X → Prop)
    (p : NonRoot root → X) : Matrix (NonRoot root) (NonRoot root) ℤ :=
  fun i j => (if i = j then (1 : ℤ) else 0) - if p i = j.1 then 1 else 0

def splitEnd {X : Type*} (root : X → Prop) [DecidablePred root] :
    (X → X) ≃ (Root root → X) × (NonRoot root → X) where
  toFun f := (fun x => f x.1, fun x => f x.1)
  invFun gp := fun x => if h : root x then gp.1 ⟨x, h⟩ else gp.2 ⟨x, h⟩
  left_inv f := by
    funext x
    by_cases h : root x <;> simp [h]
  right_inv gp := by
    ext x <;> dsimp <;> simp [x.2]

lemma det_apply_row_int {ι : Type*} [DecidableEq ι] [Fintype ι]
    (M : Matrix ι ι ℤ) :
    M.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℤ) * ∏ i, M i (σ i) := by
  rw [Matrix.det_apply']
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm ι))]
  refine Finset.sum_congr rfl ?_
  intro σ _
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  exact Fintype.prod_equiv σ.symm (fun x => M (σ.symm x) x) (fun i => M i (σ i))
    (by intro i; simp)

lemma orbitMatrix_det_one_of_hits {X : Type*} [DecidableEq X] [Fintype X]
    (root : X → Prop) [DecidablePred root] (f : X → X) (hhit : Hits root f) :
    (orbitMatrix root f).det = 1 := by
  classical
  rw [det_apply_row_int]
  refine (Finset.sum_eq_single (1 : Equiv.Perm (NonRoot root)) ?_ ?_).trans ?_
  · intro σ _ hσne
    have hprod : (∏ i : NonRoot root, orbitMatrix root f i (σ i)) = 0 := by
      by_contra hne
      have hfac := Finset.prod_ne_zero_iff.mp hne
      have hnotfixed : ∃ i : NonRoot root, σ i ≠ i := by
        by_contra h
        push_neg at h
        exact hσne (Equiv.ext h)
      obtain ⟨i0, hi0⟩ := hnotfixed
      have hstep : ∀ t : ℕ, f ((σ ^ t) i0).1 = ((σ ^ (t + 1)) i0).1 := by
        intro t
        have hy : σ ((σ ^ t) i0) ≠ (σ ^ t) i0 := by
          intro hy
          have hleft : (σ ^ t) (σ i0) = (σ ^ (t + 1)) i0 := by
            simp [pow_succ]
          have hright : σ ((σ ^ t) i0) = (σ ^ (t + 1)) i0 := by
            rw [show σ ^ (t + 1) = σ * σ ^ t by rw [pow_succ']]
            rfl
          have hsame : (σ ^ t) (σ i0) = (σ ^ t) i0 := by
            rw [hleft, ← hright]
            exact hy
          exact hi0 ((σ ^ t).injective hsame)
        have hfne := hfac ((σ ^ t) i0) (Finset.mem_univ _)
        have hfy : f (((σ ^ t) i0).1) = (σ ((σ ^ t) i0)).1 := by
          by_cases h : f (((σ ^ t) i0).1) = (σ ((σ ^ t) i0)).1
          · exact h
          · have hy' : (σ ^ t) i0 ≠ σ ((σ ^ t) i0) := Ne.symm hy
            have hz : ((0 : ℤ) - 0) ≠ 0 := by
              simp [orbitMatrix, if_neg hy', if_neg h] at hfne
            exact False.elim (hz rfl)
        simpa [show σ ^ (t + 1) = σ * σ ^ t by rw [pow_succ']] using hfy
      have hiter : ∀ t : ℕ, f^[t] i0.1 = ((σ ^ t) i0).1 := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
            rw [Function.iterate_succ_apply', ih]
            simpa [Nat.succ_eq_add_one] using hstep t
      obtain ⟨j, hj⟩ := hhit i0.1
      have hjnon : ¬ root (((σ ^ j) i0).1) := ((σ ^ j) i0).2
      exact hjnon (by simpa [hiter j] using hj)
    simp [hprod]
  · intro hnone
    simp at hnone
  · simp [orbitMatrix]
    have hdiag : ∀ i : NonRoot root, f i.1 ≠ i.1 := by
      intro i hfi
      obtain ⟨j, hj⟩ := hhit i.1
      have hfix : f^[j] i.1 = i.1 := Function.iterate_fixed hfi j
      exact i.2 (by simpa [hfix] using hj)
    simp [hdiag]

lemma det_zero_of_row_sum_cycle {ι : Type*} [DecidableEq ι] [Fintype ι]
    (M : Matrix ι ι ℤ) (s : ℕ → ι) (a b : ℕ) (hab : a < b)
    (hrowsum : (∑ t ∈ Finset.Ico a b, M (s t)) = 0) : M.det = 0 := by
  let c : ι → ℤ := fun u => ∑ t ∈ Finset.Ico a b, if s t = u then (1 : ℤ) else 0
  have hgroup : (∑ u : ι, c u • M u) = ∑ t ∈ Finset.Ico a b, M (s t) := by
    funext j
    simp only [c, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro t _
    simp [eq_comm]
  have hcomb : (∑ u : ι, c u • M u) = 0 := by rw [hgroup, hrowsum]
  have hca_pos : 0 < c (s a) := by
    unfold c
    refine Finset.sum_pos' ?_ ?_
    · intro t _
      by_cases h : s t = s a <;> simp [h]
    · refine ⟨a, ?_, ?_⟩
      · simp [hab]
      · simp
  have hca : c (s a) ≠ 0 := ne_of_gt hca_pos
  have hmul : c (s a) * M.det = 0 := by
    calc
      c (s a) * M.det = (M.updateRow (s a) (∑ u : ι, c u • M u)).det := by
        simpa [smul_eq_mul] using (Matrix.det_updateRow_sum M (s a) c).symm
      _ = 0 := by
        rw [hcomb]
        exact Matrix.det_eq_zero_of_row_eq_zero (s a) (by intro j; simp)
  exact (mul_eq_zero.mp hmul).resolve_left hca

lemma orbitMatrix_rowsum_cycle {X : Type*} [DecidableEq X] (root : X → Prop)
    [DecidablePred root] (f : X → X) (s : ℕ → NonRoot root) (a b : ℕ) (hab : a < b)
    (hstep : ∀ t ∈ Finset.Ico a b, f (s t).1 = (s (t + 1)).1)
    (hcycle : s a = s b) :
    (∑ t ∈ Finset.Ico a b, orbitMatrix root f (s t)) = 0 := by
  funext j
  simp only [Finset.sum_apply, Pi.zero_apply]
  calc
    (∑ t ∈ Finset.Ico a b, orbitMatrix root f (s t) j)
        = ∑ t ∈ Finset.Ico a b,
            ((if s t = j then (1 : ℤ) else 0) - if s (t + 1) = j then 1 else 0) := by
          refine Finset.sum_congr rfl ?_
          intro t ht
          have hs := hstep t ht
          by_cases h : s (t + 1) = j
          · subst h
            simp [orbitMatrix, hs]
          · have hx : f (s t).1 ≠ j.1 := by
              intro hf
              apply h
              exact Subtype.ext (hs.symm.trans hf)
            simp [orbitMatrix, h, hx]
    _ = 0 := by
      rw [Finset.sum_sub_distrib]
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      set d := b - a
      have hshift :
          (∑ x ∈ Finset.range d, (if s (a + x + 1) = j then (1 : ℤ) else 0)) =
            ∑ x ∈ Finset.range d, (if s (a + (x + 1)) = j then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        congr 2
      rw [hshift]
      have htel := Finset.sum_range_sub
        (fun r => if s (a + r) = j then (1 : ℤ) else 0) d
      have hend : (if s (a + d) = j then (1 : ℤ) else 0) =
          (if s a = j then 1 else 0) := by
        have hab' : a + d = b := by omega
        rw [hab', hcycle]
      have htel0 :
          (∑ x ∈ Finset.range d,
              ((if s (a + (x + 1)) = j then (1 : ℤ) else 0) -
                if s (a + x) = j then 1 else 0)) = 0 := by
        simpa [hend] using htel
      have htel0' :
          (∑ x ∈ Finset.range d, (if s (a + (x + 1)) = j then (1 : ℤ) else 0)) -
              (∑ x ∈ Finset.range d, (if s (a + x) = j then 1 else 0)) = 0 := by
        simpa [Finset.sum_sub_distrib] using htel0
      linear_combination -htel0'

lemma orbitMatrix_det_zero_of_not_hits {X : Type*} [DecidableEq X] [Fintype X]
    (root : X → Prop) [DecidablePred root] (f : X → X) (hbad : ¬ Hits root f) :
    (orbitMatrix root f).det = 0 := by
  classical
  unfold Hits at hbad
  push_neg at hbad
  obtain ⟨x, hx⟩ := hbad
  let s : ℕ → NonRoot root := fun t => ⟨f^[t] x, hx t⟩
  obtain ⟨a, b, hab, hsab⟩ :=
    Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := s) (fun _ => by simp)
  have hstep : ∀ t ∈ Finset.Ico a b, f (s t).1 = (s (t + 1)).1 := by
    intro t _
    simp [s, Function.iterate_succ_apply']
  have hrowsum : (∑ t ∈ Finset.Ico a b, orbitMatrix root f (s t)) = 0 :=
    orbitMatrix_rowsum_cycle root f s a b hab hstep hsab
  exact det_zero_of_row_sum_cycle (orbitMatrix root f) s a b hab hrowsum

lemma det_sum_rows_int {ι : Type*} [DecidableEq ι] [Fintype ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] (row : ∀ i, β i → ι → ℤ) :
    (∑ f : ∀ i, β i, Matrix.det (fun i j => row i (f i) j)) =
      Matrix.det (fun i j => ∑ b : β i, row i b j) := by
  conv_lhs =>
    arg 2
    intro f
    rw [det_apply_row_int]
  rw [det_apply_row_int]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [← Finset.mul_sum]
  congr 1
  symm
  rw [Finset.prod_univ_sum (fun i => (Finset.univ : Finset (β i)))
    (fun i b => row i b (σ i))]
  simp [Fintype.piFinset_univ]

lemma sum_parent_det {X : Type*} [DecidableEq X] [Fintype X]
    (root : X → Prop) [DecidablePred root] :
    (∑ p : NonRoot root → X, (parentMatrix root p).det) =
      Matrix.det (fun i j : NonRoot root =>
        (if i = j then (Fintype.card X : ℤ) else 0) - 1) := by
  change (∑ p : NonRoot root → X,
      Matrix.det (fun i j : NonRoot root =>
        (if i = j then (1 : ℤ) else 0) - if p i = j.1 then 1 else 0)) = _
  rw [det_sum_rows_int (ι := NonRoot root) (β := fun _ => X)
    (row := fun i x j => (if i = j then (1 : ℤ) else 0) - if x = j.1 then 1 else 0)]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

lemma sum_orbit_det_split {X : Type*} [DecidableEq X] [Fintype X]
    (root : X → Prop) [DecidablePred root] :
    (∑ f : X → X, (orbitMatrix root f).det) =
      (Fintype.card (Root root → X) : ℤ) *
        (∑ p : NonRoot root → X, (parentMatrix root p).det) := by
  classical
  have hsum := Fintype.sum_equiv (splitEnd root)
    (fun f : X → X => (orbitMatrix root f).det)
    (fun gp : (Root root → X) × (NonRoot root → X) => (parentMatrix root gp.2).det)
    (by intro f; rfl)
  rw [hsum]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const]

lemma det_nsmul_one_sub_allOnes_rat {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) :
    Matrix.det (fun i j : ι => (if i = j then (n : ℚ) else 0) - 1) =
      ((n : ℚ) - Fintype.card ι) * (n : ℚ) ^ (Fintype.card ι - 1) := by
  let A : Matrix ι ι ℚ := fun i j => (if i = j then (n : ℚ) else 0) - 1
  let B : Matrix ι ι ℚ :=
    1 + Matrix.replicateCol (Fin 1) (fun _ : ι => -((n : ℚ)⁻¹)) *
      Matrix.replicateRow (Fin 1) (fun _ : ι => (1 : ℚ))
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hA : A = (n : ℚ) • B := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [A, B, Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow]
      field_simp [hnq]
      ring
    · simp [A, B, Matrix.mul_apply, Matrix.replicateCol, Matrix.replicateRow, hij]
      field_simp [hnq]
  calc
    Matrix.det (fun i j : ι => (if i = j then (n : ℚ) else 0) - 1) = A.det := rfl
    _ = ((n : ℚ) ^ Fintype.card ι) * B.det := by rw [hA, Matrix.det_smul]
    _ = ((n : ℚ) ^ Fintype.card ι) *
        (1 + (fun _ : ι => (1 : ℚ)) ⬝ᵥ (fun _ : ι => -((n : ℚ)⁻¹))) := by
      rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
    _ = ((n : ℚ) - Fintype.card ι) * (n : ℚ) ^ (Fintype.card ι - 1) := by
      rw [dotProduct]
      simp [Finset.sum_const, nsmul_eq_mul]
      have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr inferInstance
      have hp : (n : ℚ) ^ Fintype.card ι =
          (n : ℚ) ^ (Fintype.card ι - 1) * (n : ℚ) := by
        have hs : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
        calc
          (n : ℚ) ^ Fintype.card ι =
              (n : ℚ) ^ ((Fintype.card ι - 1) + 1) := by
            conv_lhs => rw [hs]
          _ = (n : ℚ) ^ (Fintype.card ι - 1) * (n : ℚ) := by rw [pow_succ]
      rw [hp]
      field_simp [hnq]
      ring

lemma det_nsmul_one_sub_allOnes_int {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (n : ℕ) (hn : n ≠ 0) :
    Matrix.det (fun i j : ι => (if i = j then (n : ℤ) else 0) - 1) =
      ((n : ℤ) - Fintype.card ι) * (n : ℤ) ^ (Fintype.card ι - 1) := by
  apply (Int.cast_injective : Function.Injective fun z : ℤ => (z : ℚ))
  rw [Int.cast_det]
  have hmap :
      Matrix.map (fun i j : ι => (if i = j then (n : ℤ) else 0) - 1)
          (fun x : ℤ => (x : ℚ)) =
        (fun i j : ι => (if i = j then (n : ℚ) else 0) - 1) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.map_apply, hij]
  rw [hmap]
  simpa [Int.cast_sub, Int.cast_natCast] using det_nsmul_one_sub_allOnes_rat (ι := ι) n hn

lemma card_hits {X : Type*} [DecidableEq X] [Fintype X] (root : X → Prop)
    [DecidablePred root] [DecidablePred (fun f : X → X => Hits root f)]
    (n k : ℕ) (hn : 0 < n)
    (hX : Fintype.card X = n) (hR : Fintype.card (Root root) = k) :
    Fintype.card {f : X → X // Hits root f} = k * n ^ (n - 1) := by
  classical
  have hN : Fintype.card (NonRoot root) = n - k := by
    have hcomp : Fintype.card (NonRoot root) = Fintype.card X - Fintype.card (Root root) := by
      exact Fintype.card_subtype_compl (p := root)
    omega
  by_cases hNzero : Fintype.card (NonRoot root) = 0
  · have hroot_all : ∀ x : X, root x := by
      intro x
      by_contra hx
      have : 0 < Fintype.card (NonRoot root) := Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
      omega
    let e : {f : X → X // Hits root f} ≃ (X → X) :=
    {
      toFun f := f.1
      invFun f := ⟨f, by intro x; exact ⟨0, by simpa using hroot_all x⟩⟩
      left_inv f := by ext x; rfl
      right_inv f := by rfl }
    have hRootCard : Fintype.card (Root root) = Fintype.card X := by
      refine Fintype.card_congr ?_
      exact
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, hroot_all x⟩
        left_inv := by intro x; ext; rfl
        right_inv := by intro x; rfl }
    have hk_eq_n : k = n := by omega
    calc
      Fintype.card {f : X → X // Hits root f} = Fintype.card (X → X) :=
        Fintype.card_congr e
      _ = n ^ n := by rw [Fintype.card_fun, hX]
      _ = k * n ^ (n - 1) := by
        rw [hk_eq_n]
        have hs : n = (n - 1) + 1 := by omega
        calc
          n ^ n = n ^ ((n - 1) + 1) := by nth_rw 2 [hs]
          _ = n ^ (n - 1) * n := by rw [pow_succ]
          _ = n * n ^ (n - 1) := by rw [mul_comm]
  · haveI : Nonempty (NonRoot root) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hNzero)
    have hcountInt :
        (Fintype.card {f : X → X // Hits root f} : ℤ) =
          ∑ f : X → X, (orbitMatrix root f).det := by
      calc
        (Fintype.card {f : X → X // Hits root f} : ℤ) =
            ∑ f : X → X, (if Hits root f then (1 : ℤ) else 0) := by
          rw [Fintype.card_subtype]
          simp
        _ = ∑ f : X → X, (orbitMatrix root f).det := by
          refine Finset.sum_congr rfl ?_
          intro f _
          by_cases hf : Hits root f
          · simp [hf, orbitMatrix_det_one_of_hits root f hf]
          · simp [hf, orbitMatrix_det_zero_of_not_hits root f hf]
    have hrootFun : Fintype.card (Root root → X) = n ^ k := by
      rw [Fintype.card_fun, hX, hR]
    have hsumParent :
        (∑ p : NonRoot root → X, (parentMatrix root p).det) =
          (k : ℤ) * (n : ℤ) ^ (n - k - 1) := by
      have hdet := det_nsmul_one_sub_allOnes_int (ι := NonRoot root) n (ne_of_gt hn)
      have hsum := sum_parent_det root
      have hdet' :
          Matrix.det (fun i j : NonRoot root =>
            (if i = j then (Fintype.card X : ℤ) else 0) - 1) =
            (k : ℤ) * (n : ℤ) ^ (n - k - 1) := by
        rw [hX]
        rw [hdet]
        have hsub : ((n : ℤ) - Fintype.card (NonRoot root)) = (k : ℤ) := by
          omega
        have hexp : Fintype.card (NonRoot root) - 1 = n - k - 1 := by omega
        rw [hsub, hexp]
      exact hsum.trans hdet'
    have hkn : k < n := by
      have hnN : 0 < n - k := by omega
      omega
    have hcountInt' : (Fintype.card {f : X → X // Hits root f} : ℤ) =
        (k : ℤ) * (n : ℤ) ^ (n - 1) := by
      calc
        (Fintype.card {f : X → X // Hits root f} : ℤ)
            = (Fintype.card (Root root → X) : ℤ) *
                (∑ p : NonRoot root → X, (parentMatrix root p).det) := by
          rw [hcountInt, sum_orbit_det_split root]
        _ = (n : ℤ) ^ k * ((k : ℤ) * (n : ℤ) ^ (n - k - 1)) := by
          rw [hrootFun, hsumParent]
          norm_num
        _ = (k : ℤ) * (n : ℤ) ^ (n - 1) := by
          calc
            (n : ℤ) ^ k * ((k : ℤ) * (n : ℤ) ^ (n - k - 1))
                = (k : ℤ) * ((n : ℤ) ^ k * (n : ℤ) ^ (n - k - 1)) := by ring
            _ = (k : ℤ) * (n : ℤ) ^ (k + (n - k - 1)) := by rw [← pow_add]
            _ = (k : ℤ) * (n : ℤ) ^ (n - 1) := by
              have : k + (n - k - 1) = n - 1 := by omega
              rw [this]
    exact_mod_cast hcountInt'

lemma interval_card (n : ℕ) (hn : 1 ≤ n) : Fintype.card (Set.Icc 1 n) = n := by
  rw [Fintype.card_Icc, Nat.card_Icc]
  omega

lemma interval_root_card (n : ℕ) (k : Set.Icc 1 n) :
    Fintype.card {x : Set.Icc 1 n // (x : ℕ) ≤ (k : ℕ)} = (k : ℕ) := by
  let e : {x : Set.Icc 1 n // (x : ℕ) ≤ (k : ℕ)} ≃ Set.Icc 1 (k : ℕ) :=
  { toFun := fun x => ⟨(x.1 : ℕ), x.1.2.1, x.2⟩
    invFun := fun y => ⟨⟨(y : ℕ), y.2.1, le_trans y.2.2 k.2.2⟩, y.2.2⟩
    left_inv := by intro x; ext; rfl
    right_inv := by intro y; ext; rfl }
  calc
    Fintype.card {x : Set.Icc 1 n // (x : ℕ) ≤ (k : ℕ)} =
        Fintype.card (Set.Icc 1 (k : ℕ)) := Fintype.card_congr e
    _ = (k : ℕ) := by
      rw [Fintype.card_Icc, Nat.card_Icc]
      omega

end Putnam2013B5

/--
Let $X=\{1,2,\dots,n\}$, and let $k \in X$. Show that there are exactly $k \cdot n^{n-1}$ functions $f:X \to X$ such that for every $x \in X$ there is a $j \geq 0$ such that $f^{(j)}(x) \leq k$. [Here $f^{(j)}$ denotes the $j$\textsuperscript{th} iterate of $f$, so that $f^{(0)}(x)=x$ and $f^{(j+1)}(x)=f(f^{(j)}(x))$.]
-/
theorem putnam_2013_b5
  (n : ℕ) (hn : n ≥ 1)
  (k : Set.Icc 1 n)
  (fiter : (Set.Icc 1 n → Set.Icc 1 n) → Prop)
  (hfiter : ∀ f, fiter f ↔ ∀ x : Set.Icc 1 n, ∃ j : ℕ, f^[j] x ≤ k) :
  {f | fiter f}.encard = k * n ^ (n - 1) :=
by
  classical
  let root : Set.Icc 1 n → Prop := fun x => (x : ℕ) ≤ (k : ℕ)
  have hcard :
      Fintype.card {f : Set.Icc 1 n → Set.Icc 1 n // Putnam2013B5.Hits root f} =
        (k : ℕ) * n ^ (n - 1) := by
    refine Putnam2013B5.card_hits root n (k : ℕ) (by omega)
      (Putnam2013B5.interval_card n hn) ?_
    exact Putnam2013B5.interval_root_card n k
  let e : {f : Set.Icc 1 n → Set.Icc 1 n // fiter f} ≃
      {f : Set.Icc 1 n → Set.Icc 1 n // Putnam2013B5.Hits root f} :=
  {
    toFun f := ⟨f.1, by
      change ∀ x : Set.Icc 1 n, ∃ j : ℕ, (f.1^[j] x : ℕ) ≤ (k : ℕ)
      exact (hfiter f.1).mp f.2⟩
    invFun f := ⟨f.1, by
      refine (hfiter f.1).mpr ?_
      simpa [Putnam2013B5.Hits, root] using f.2⟩
    left_inv f := by ext x; rfl
    right_inv f := by ext x; rfl }
  calc
    {f | fiter f}.encard = (Fintype.card {f : Set.Icc 1 n → Set.Icc 1 n // fiter f} : ℕ∞) := by
      rw [Set.encard_eq_coe_toFinset_card]
      norm_cast
      simpa [Set.toFinite_toFinset] using
        Set.Finite.card_toFinset
          (Set.toFinite ({f : Set.Icc 1 n → Set.Icc 1 n | fiter f} : Set _))
    _ = (Fintype.card {f : Set.Icc 1 n → Set.Icc 1 n // Putnam2013B5.Hits root f} : ℕ∞) := by
      exact_mod_cast Fintype.card_congr e
    _ = (((k : ℕ) * n ^ (n - 1) : ℕ) : ℕ∞) := by
      exact_mod_cast hcard
    _ = k * n ^ (n - 1) := by
      norm_cast
