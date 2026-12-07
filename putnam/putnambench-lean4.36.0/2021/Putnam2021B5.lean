import Mathlib

private abbrev Key (n : ℕ) := Lex (Fin (n + 1) × Fin n)

private noncomputable def predSet {n : ℕ} (E : Fin n → Fin n → Prop)
    (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => Relation.ReflTransGen E x i

private lemma mem_predSet {n : ℕ} (E : Fin n → Fin n → Prop)
    {i x : Fin n} : x ∈ predSet E i ↔ Relation.ReflTransGen E x i := by
  classical
  simp [predSet]

private noncomputable def dagKey {n : ℕ} (E : Fin n → Fin n → Prop)
    (i : Fin n) : Key n := by
  classical
  refine toLex (⟨(predSet E i).card, ?_⟩, i)
  have hle : (predSet E i).card ≤ n := by
    simpa [Fintype.card_fin] using
      (Finset.card_le_univ (s := predSet E i))
  omega

private lemma dagKey_injective {n : ℕ} (E : Fin n → Fin n → Prop) :
    Function.Injective (dagKey E) := by
  classical
  intro i j hij
  have hpair : ofLex (dagKey E i) = ofLex (dagKey E j) := congr_arg ofLex hij
  simpa [dagKey] using congr_arg Prod.snd hpair

private lemma dagKey_lt_of_rel {n : ℕ} (E : Fin n → Fin n → Prop)
    (hacyc : ∀ i, ¬ Relation.TransGen E i i)
    {i j : Fin n} (hij : E i j) :
    dagKey E i < dagKey E j := by
  classical
  have hsubset : predSet E i ⊆ predSet E j := by
    intro x hx
    rw [mem_predSet] at hx ⊢
    exact Relation.ReflTransGen.tail hx hij
  have hjmem : j ∈ predSet E j := by
    rw [mem_predSet]
  have hjnot : j ∉ predSet E i := by
    intro hj
    have hpath : Relation.ReflTransGen E j i := by
      simpa [mem_predSet] using hj
    exact hacyc i (Relation.TransGen.head' hij hpath)
  have hssub : predSet E i ⊂ predSet E j := by
    rw [Finset.ssubset_def]
    exact ⟨hsubset, fun hrev => hjnot (hrev hjmem)⟩
  have hcard : (predSet E i).card < (predSet E j).card :=
    Finset.card_lt_card hssub
  rw [dagKey, dagKey, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hcard

private lemma zmod_pow_order
    {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (key : Fin n → Key n)
    (hdiag : ∀ i, B i i = 1)
    (hupper : ∀ ⦃i j⦄, i ≠ j → B i j ≠ 0 → key i < key j) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ i, (B ^ k) i i = 1) ∧
      (∀ ⦃i j⦄, i ≠ j → (B ^ k) i j ≠ 0 → key i < key j) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      rcases k with _ | k
      · constructor
        · simpa using hdiag
        · simpa using hupper
      · have ih' := ih (by omega)
        constructor
        · intro i
          rw [pow_succ, Matrix.mul_apply]
          rw [Finset.sum_eq_single i]
          · simp [ih'.1 i, hdiag i]
          · intro j _ hji
            by_cases hleft : (B ^ (k + 1)) i j = 0
            · simp [hleft]
            · have hij_key : key i < key j := ih'.2 (Ne.symm hji) hleft
              by_cases hright : B j i = 0
              · simp [hright]
              · have hji_key : key j < key i := hupper hji hright
                exact False.elim ((lt_asymm hij_key) hji_key)
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
        · intro i j hij hneq
          rw [pow_succ, Matrix.mul_apply] at hneq
          have hex :
              ∃ l, (B ^ (k + 1)) i l * B l j ≠ 0 := by
            by_contra hnone
            push_neg at hnone
            have hsum : (∑ l, (B ^ (k + 1)) i l * B l j) = 0 := by
              exact Finset.sum_eq_zero fun l _ => hnone l
            exact hneq hsum
          rcases hex with ⟨l, hl⟩
          have hleft : (B ^ (k + 1)) i l ≠ 0 := by
            intro h
            simp [h] at hl
          have hright : B l j ≠ 0 := by
            intro h
            simp [h] at hl
          by_cases hli : l = i
          · subst l
            exact hupper hij hright
          · have hil : key i < key l := ih'.2 (Ne.symm hli) hleft
            by_cases hlj : l = j
            · subst l
              exact hil
            · have hlj' : key l < key j := hupper hlj hright
              exact lt_trans hil hlj'

private lemma zmod_det_order
    {n m k : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (key : Fin n → Key n)
    (hkey : Function.Injective key)
    (reind : Fin m → Fin n)
    (hreind : Function.Injective reind)
    (hdiag : ∀ i, (B ^ k) i i = 1)
    (hupper : ∀ ⦃i j⦄, i ≠ j → (B ^ k) i j ≠ 0 → key i < key j) :
    ((B ^ k).submatrix reind reind).det = 1 := by
  classical
  letI inst : LinearOrder (Fin m) :=
    LinearOrder.lift' (fun i : Fin m => key (reind i)) (by
      intro i j hij
      exact hreind (hkey hij))
  have htri : @Matrix.BlockTriangular (Fin m) (Fin m) (ZMod 2) inst.toLT _
      ((B ^ k).submatrix reind reind) id := by
    intro i j hji
    change key (reind j) < key (reind i) at hji
    by_cases heq : reind i = reind j
    · have hij : i = j := hreind heq
      subst j
      exact False.elim (lt_irrefl _ hji)
    · by_contra hne
      have hij_key : key (reind i) < key (reind j) := hupper heq hne
      exact (lt_asymm hij_key) hji
  rw [@Matrix.det_of_upperTriangular (Fin m) (ZMod 2)
    ((B ^ k).submatrix reind reind) _ _ _ inst htri]
  simp [hdiag]

private lemma zmod_principal_powers_of_acyclic
    {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (hdiag : ∀ i, B i i = 1)
    (hacyc :
      ∀ i, ¬ Relation.TransGen (fun x y : Fin n => x ≠ y ∧ B x y ≠ 0) i i) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ m : ℕ, ∀ reind : Fin m → Fin n, Function.Injective reind →
        ((B ^ k).submatrix reind reind).det = 1 := by
  classical
  intro k hk m reind hreind
  let E : Fin n → Fin n → Prop := fun x y => x ≠ y ∧ B x y ≠ 0
  have hupper : ∀ ⦃i j : Fin n⦄, i ≠ j → B i j ≠ 0 → dagKey E i < dagKey E j := by
    intro i j hij hbij
    exact dagKey_lt_of_rel E hacyc ⟨hij, hbij⟩
  have hpow := zmod_pow_order B (dagKey E) hdiag hupper k hk
  exact zmod_det_order B (dagKey E) (dagKey_injective E) reind hreind hpow.1 hpow.2

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  have hval : x.val = 1 := by
    have hval_ne : x.val ≠ 0 := (ZMod.val_ne_zero x).mpr hx
    have hval_lt : x.val < 2 := ZMod.val_lt x
    omega
  exact (ZMod.val_eq_one (by decide) x).mp hval

private def cycleSucc (m : ℕ) [NeZero m] (i : Fin m) : Fin m :=
  if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else 0

private lemma cycleSucc_ne_self {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) :
    cycleSucc m i ≠ i := by
  unfold cycleSucc
  split_ifs with h
  · intro heq
    have hval := congr_arg Fin.val heq
    simp at hval
  · intro heq
    have hval := congr_arg Fin.val heq
    simp at hval
    omega

private lemma det_eq_zero_of_cycle_rows
    {m n : ℕ} [NeZero m] (hm : 2 ≤ m)
    (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (c : Fin m → Fin n)
    (hdiag : ∀ i : Fin m, B (c i) (c i) = 1)
    (hedge : ∀ i : Fin m, B (c i) (c (cycleSucc m i)) ≠ 0)
    (honly : ∀ i j : Fin m, i ≠ j → B (c i) (c j) ≠ 0 → j = cycleSucc m i) :
    (B.submatrix c c).det = 0 := by
  classical
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨(1 : Fin m → ZMod 2), ?_, ?_⟩
  · intro hone
    have h0 := congr_fun hone (0 : Fin m)
    norm_num at h0
  · funext i
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.submatrix_apply, Pi.one_apply, mul_one]
    let s : Finset (Fin m) := {i, cycleSucc m i}
    have hsum :
        (∑ j, B (c i) (c j)) = s.sum (fun j => B (c i) (c j)) := by
      exact (Finset.sum_subset (by intro x hx; simp)
        (by
          intro x _ hxnot
          by_cases hxi : x = i
          · exact False.elim (hxnot (by simp [s, hxi]))
          · by_cases hx : B (c i) (c x) = 0
            · exact hx
            · have hxsucc : x = cycleSucc m i := honly i x (Ne.symm hxi) hx
              exact False.elim (hxnot (by simp [s, hxsucc])))).symm
    rw [hsum]
    have hne : cycleSucc m i ≠ i := cycleSucc_ne_self hm i
    have hedge_one : B (c i) (c (cycleSucc m i)) = 1 :=
      zmod2_eq_one_of_ne_zero (hedge i)
    simpa [s, hdiag i, hedge_one, Ne.symm hne, one_add_one_eq_two] using
      (CharTwo.two_eq_zero (R := ZMod 2))

private abbrev edgeRel {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    SetRel (Fin n) (Fin n) :=
  {p : Fin n × Fin n | p.1 ≠ p.2 ∧ B p.1 p.2 ≠ 0}

private lemma exists_relSeries_of_transGen
    {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    ∃ p : RelSeries ({p : α × α | r p.1 p.2} : SetRel α α),
      p.head = a ∧ p.last = b ∧ p.length ≠ 0 := by
  refine Relation.TransGen.trans_induction_on
    (motive := fun {a b} _ =>
      ∃ p : RelSeries ({p : α × α | r p.1 p.2} : SetRel α α),
        p.head = a ∧ p.last = b ∧ p.length ≠ 0)
    h ?_ ?_
  · exact fun {a b} h => by
      refine ⟨(RelSeries.singleton _ a).snoc b (by simpa using h), ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
  · exact fun {a b c} h₁ h₂ ih₁ ih₂ => by
      rcases ih₁ with ⟨p, hphead, hplast, hplen⟩
      rcases ih₂ with ⟨q, hqhead, hqlast, hqlen⟩
      refine ⟨p.smash q (by simp [hplast, hqhead]), ?_, ?_, ?_⟩
      · simp [hphead]
      · simp [hqlast]
      · simp [hplen]

private lemma closed_edgeRel_length_two_le
    {n : ℕ} {B : Matrix (Fin n) (Fin n) (ZMod 2)}
    {p : RelSeries (edgeRel B)}
    (hclosed : p.head = p.last) (hne : p.length ≠ 0) :
    2 ≤ p.length := by
  have hpos : 0 < p.length := Nat.pos_of_ne_zero hne
  by_contra hlt
  have hlen : p.length = 1 := by omega
  let i : Fin p.length := ⟨0, by omega⟩
  have hstep := p.step i
  have hisucc : i.succ = Fin.last p.length := by
    ext
    simp [i, hlen]
  have heq : p (Fin.castSucc i) = p i.succ := by
    simpa [i, RelSeries.head, RelSeries.last, hisucc] using hclosed
  exact hstep.1 heq

private lemma minimal_closed_edgeRel_injective
    {n : ℕ} {B : Matrix (Fin n) (Fin n) (ZMod 2)}
    {p : RelSeries (edgeRel B)}
    (hpmin : ∀ q : RelSeries (edgeRel B), q.head = q.last → q.length ≠ 0 →
      p.length ≤ q.length) :
    Function.Injective (fun i : Fin p.length => p i.castSucc) := by
  intro i j hij
  by_contra hneij
  have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hneij
  rcases hlt_or with hlt | hlt
  · let q0 := p.take j.castSucc
    let ii : Fin (q0.length + 1) := ⟨i.val, by
      simp [q0]
      omega⟩
    let q := q0.drop ii
    have qclosed : q.head = q.last := by
      convert hij using 1
      · simp [q, q0, ii]
        change p.toFun ⟨i.val, by omega⟩ = p.toFun i.castSucc
        congr
      · simp [q, q0, ii]
    have qne : q.length ≠ 0 := by
      simp [q, q0, ii]
      omega
    have qlt : q.length < p.length := by
      simp [q, q0, ii]
      omega
    have hle := hpmin q qclosed qne
    omega
  · let q0 := p.take i.castSucc
    let jj : Fin (q0.length + 1) := ⟨j.val, by
      simp [q0]
      omega⟩
    let q := q0.drop jj
    have qclosed : q.head = q.last := by
      convert hij.symm using 1
      · simp [q, q0, jj]
        change p.toFun ⟨j.val, by omega⟩ = p.toFun j.castSucc
        congr
      · simp [q, q0, jj]
    have qne : q.length ≠ 0 := by
      simp [q, q0, jj]
      omega
    have qlt : q.length < p.length := by
      simp [q, q0, jj]
      omega
    have hle := hpmin q qclosed qne
    omega

private lemma minimal_closed_edgeRel_only_cycleSucc
    {n : ℕ} {B : Matrix (Fin n) (Fin n) (ZMod 2)}
    {p : RelSeries (edgeRel B)}
    (hclosed : p.head = p.last)
    (hpmin : ∀ q : RelSeries (edgeRel B), q.head = q.last → q.length ≠ 0 →
      p.length ≤ q.length)
    (hinj : Function.Injective (fun i : Fin p.length => p i.castSucc))
    [NeZero p.length] :
    ∀ i j : Fin p.length, i ≠ j → B (p i.castSucc) (p j.castSucc) ≠ 0 →
      j = cycleSucc p.length i := by
  intro i j hij hB
  by_contra hnot
  have hvertex_ne : p i.castSucc ≠ p j.castSucc := by
    intro hsame
    exact hij (hinj hsame)
  have hedge : (p i.castSucc, p j.castSucc) ∈ edgeRel B := ⟨hvertex_ne, hB⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · let qtail := p.drop j.castSucc
    let qhead := p.take i.castSucc
    have hconn : qtail.last = qhead.head := by
      simpa [qtail, qhead] using hclosed.symm
    let qpath := qtail.smash qhead hconn
    have hrel : (p i.castSucc, qpath.head) ∈ edgeRel B := by
      simpa [qpath, qtail, qhead] using hedge
    let q := qpath.cons (p i.castSucc) hrel
    have qclosed : q.head = q.last := by
      simp [q, qpath, qtail, qhead]
    have qne : q.length ≠ 0 := by
      simp [q]
    have hgap : i.val + 1 < j.val := by
      have hi_not_last : i.val + 1 < p.length := by
        have hijv : i.val < j.val := hlt
        have hjlt : j.val < p.length := j.isLt
        omega
      have hsucc_val : (cycleSucc p.length i).val = i.val + 1 := by
        simp [cycleSucc, hi_not_last]
      have hj_ne : j.val ≠ i.val + 1 := by
        intro hval
        apply hnot
        ext
        simp [hsucc_val, hval]
      omega
    have qlt : q.length < p.length := by
      simp [q, qpath, qtail, qhead]
      omega
    have hle := hpmin q qclosed qne
    omega
  · let q0 := p.take i.castSucc
    let jj : Fin (q0.length + 1) := ⟨j.val, by
      simp [q0]
      omega⟩
    let qpath := q0.drop jj
    have hrel : (p i.castSucc, qpath.head) ∈ edgeRel B := by
      convert hedge using 1
      · ext
        · rfl
        · simp [qpath, q0, jj]
          change (p.toFun ⟨j.val, by omega⟩).val = (p.toFun j.castSucc).val
          congr
    let q := qpath.cons (p i.castSucc) hrel
    have qclosed : q.head = q.last := by
      simp [q, qpath, q0, jj]
    have qne : q.length ≠ 0 := by
      simp [q]
    have hnot_wrap : ¬(i.val + 1 = p.length ∧ j.val = 0) := by
      rintro ⟨hilast, hjzero⟩
      apply hnot
      ext
      simp [cycleSucc, hilast, hjzero]
    have qlt : q.length < p.length := by
      simp [q, qpath, q0, jj]
      omega
    have hle := hpmin q qclosed qne
    omega

private lemma zmod_acyclic_of_principal
    {n : ℕ} (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (hprincipal :
      ∀ m : ℕ, m ∈ Set.Icc 1 n →
        ∀ reind : Fin m → Fin n, Function.Injective reind →
          (B.submatrix reind reind).det = 1)
    (hdiag : ∀ i, B i i = 1) :
    ∀ i, ¬ Relation.TransGen (fun x y : Fin n => x ≠ y ∧ B x y ≠ 0) i i := by
  classical
  intro i hcycle
  obtain ⟨p0, hp0head, hp0last, hp0ne⟩ := exists_relSeries_of_transGen hcycle
  let S : Set (RelSeries (edgeRel B)) := {p | p.head = p.last ∧ p.length ≠ 0}
  have hS : S.Nonempty := by
    refine ⟨p0, ?_⟩
    exact ⟨hp0head.trans hp0last.symm, hp0ne⟩
  let p : RelSeries (edgeRel B) := WellFounded.min (measure RelSeries.length).wf S hS
  have hpS : p ∈ S := WellFounded.min_mem (measure RelSeries.length).wf S hS
  have hclosed : p.head = p.last := hpS.1
  have hpne : p.length ≠ 0 := hpS.2
  have hpmin :
      ∀ q : RelSeries (edgeRel B), q.head = q.last → q.length ≠ 0 →
        p.length ≤ q.length := by
    intro q hqclosed hqne
    have hnot := (measure RelSeries.length).wf.not_lt_min S (x := q) ⟨hqclosed, hqne⟩
    exact Nat.le_of_not_gt hnot
  have hm2 : 2 ≤ p.length := closed_edgeRel_length_two_le hclosed hpne
  haveI : NeZero p.length := ⟨by omega⟩
  let c : Fin p.length → Fin n := fun i => p i.castSucc
  have hinj : Function.Injective c := minimal_closed_edgeRel_injective hpmin
  have hdiagc : ∀ i : Fin p.length, B (c i) (c i) = 1 := fun i => hdiag (c i)
  have hedge : ∀ i : Fin p.length, B (c i) (c (cycleSucc p.length i)) ≠ 0 := by
    intro i
    have hstep := p.step i
    by_cases hi : i.val + 1 < p.length
    · have hsucc : (cycleSucc p.length i).castSucc = i.succ := by
        ext
        simp [cycleSucc, hi]
      change B (p i.castSucc) (p (cycleSucc p.length i).castSucc) ≠ 0
      rw [hsucc]
      exact hstep.2
    · have hlast : i.val + 1 = p.length := by omega
      have hisucc : i.succ = Fin.last p.length := by
        ext
        simp [Fin.val_succ, hlast]
      have htarget : p i.succ = p (cycleSucc p.length i).castSucc := by
        have hcyc0 : (cycleSucc p.length i).castSucc = (0 : Fin (p.length + 1)) := by
          ext
          simp [cycleSucc, hi]
        calc
          p i.succ = p (Fin.last p.length) := by rw [hisucc]
          _ = p 0 := hclosed.symm
          _ = p (cycleSucc p.length i).castSucc := by rw [hcyc0]
      change B (p i.castSucc) (p (cycleSucc p.length i).castSucc) ≠ 0
      rw [← htarget]
      exact hstep.2
  have honly :
      ∀ i j : Fin p.length, i ≠ j → B (c i) (c j) ≠ 0 → j = cycleSucc p.length i := by
    intro i j hij hB
    exact minimal_closed_edgeRel_only_cycleSucc hclosed hpmin hinj i j hij hB
  have hdet0 : (B.submatrix c c).det = 0 :=
    det_eq_zero_of_cycle_rows hm2 B c hdiagc hedge honly
  have hcard : p.length ≤ n := by
    simpa [c, Fintype.card_fin] using Fintype.card_le_of_injective c hinj
  have hmIcc : p.length ∈ Set.Icc 1 n := by
    constructor <;> omega
  have hdet1 : (B.submatrix c c).det = 1 := hprincipal p.length hmIcc c hinj
  rw [hdet0] at hdet1
  norm_num at hdet1

/--
Say that an $n$-by-$n$ matrix $A=(a_{ij})_{1 \leq i,j \leq n}$ with integer entries is \emph{very odd} if, for every nonempty subset $S$ of $\{1,2,\dots,n\}$, the $|S|$-by-$|S|$ submatrix $(a_{ij})_{i,j \in S}$ has odd determinant. Prove that if $A$ is very odd, then $A^k$ is very odd for every $k \geq 1$.
-/
theorem putnam_2021_b5
(n : ℕ)
(npos : n ≥ 1)
(veryodd : Matrix (Fin n) (Fin n) ℤ → Prop)
(hveryodd : ∀ A, veryodd A ↔ ∀ m ∈ Set.Icc 1 n, ∀ reind : Fin m → Fin n, Function.Injective reind → Odd (A.submatrix reind reind).det)
: ∀ A, veryodd A → (∀ k ≥ 1, veryodd (A ^ k)) := by
  intro A hA k hk
  rw [hveryodd]
  intro m hm reind hreind
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := f.mapMatrix A
  have hAodd := (hveryodd A).mp hA
  have hprincipalB :
      ∀ m : ℕ, m ∈ Set.Icc 1 n →
        ∀ reind : Fin m → Fin n, Function.Injective reind →
          (B.submatrix reind reind).det = 1 := by
    intro m hm reind hreind
    have hodd := hAodd m hm reind hreind
    simpa [B, Matrix.submatrix_map] using
      (RingHom.map_det f (A.submatrix reind reind)).symm.trans
        (ZMod.intCast_eq_one_iff_odd.mpr hodd)
  have hdiagB : ∀ i, B i i = 1 := by
    intro i
    have hm1 : (1 : ℕ) ∈ Set.Icc 1 n := by
      constructor <;> omega
    have hdet := hprincipalB 1 hm1 (fun _ : Fin 1 => i)
      (by intro a b _; exact Subsingleton.elim _ _)
    simpa [B] using hdet
  have hacyc := zmod_acyclic_of_principal B hprincipalB hdiagB
  have hdetBpow :=
    zmod_principal_powers_of_acyclic B hdiagB hacyc k hk m reind hreind
  have hcast : f (((A ^ k).submatrix reind reind).det) = 1 := by
    rw [RingHom.map_det f ((A ^ k).submatrix reind reind)]
    convert hdetBpow using 2
    ext a b
    change ((A ^ k).map f) (reind a) (reind b) = (A.map f ^ k) (reind a) (reind b)
    rw [Matrix.map_pow]
  exact ZMod.intCast_eq_one_iff_odd.mp hcast
