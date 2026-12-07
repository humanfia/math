import Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven.FaceLaw

/-! The group law determined by the faces of a reduced Kan complex.
Two rows of a horn one dimension higher express translation of two face
entries. Independent translations commute. -/

namespace Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven.FaceLaw

universe u
noncomputable section

variable {P : Type u} {k : ℕ} (L : FaceLaw P k)

abbrev row (a b : P) (v : Fin k → P) : Fin (k+2) → P := Fin.cons a (Fin.cons b v)

def singleEntry (j : Fin k) (t : P) (l : Fin k) : P := if l = j then t else L.base

theorem good_iff_out_aux (a : P) (v : Fin k → P) :
    ∃! b, L.good (row a b v) := by
  convert L.complete 1 (row a L.base v) using 2 with b
  apply iff_of_eq
  congr 1
  funext i
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i) i
  · simp [row, Function.update]
  · simp [row, Function.update]
  · simp [row, Function.update, Fin.succ_succ_ne_one]

def out (a : P) (v : Fin k → P) : P := (L.good_iff_out_aux a v).choose

theorem good_iff_out (a b : P) (v : Fin k → P) : L.good (row a b v) ↔ b = L.out a v :=
  ⟨(L.good_iff_out_aux a v).choose_spec.2 _, fun h ↦ h ▸ (L.good_iff_out_aux a v).choose_spec.1⟩

theorem out_empty (a : P) : L.out a (fun _ ↦ L.base) = a := by
  symm
  apply (L.good_iff_out ..).mp
  convert L.duplicate 0 a using 1
  funext i
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i) i <;> simp [row,Fin.succ_succ_ne_one]

def translate (j : Fin k) (a t : P) := L.out a (L.singleEntry j t)

theorem single_base (j : Fin k) : L.singleEntry j L.base = fun _ ↦ L.base := by
  funext l
  simp [singleEntry]

theorem translate_base (j : Fin k) (a : P) : L.translate j a L.base = a := by
  simp [translate, L.single_base, L.out_empty]

variable [NeZero k]

theorem base_translate_zero (a : P) : L.translate 0 L.base a = a := by
  symm
  apply (L.good_iff_out ..).mp
  convert L.duplicate ((0 : Fin k).succ) a using 1
  funext i
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i) i <;>
    simp only [row, Fin.cons_succ, Fin.cons_zero, singleEntry, ← Fin.succ_castSucc,
      Fin.castSucc_zero, Fin.succ_inj, Fin.succ_ne_zero, false_or, true_or, ite_true]
  all_goals grind [Fin.ext_iff]

omit [NeZero k] in
private theorem good_of_matrix (M : Fin (k+3) → Fin (k+3) → P) (hs : ∀ a b, M a b = M b a)
    (z : Fin (k+3)) (h : ∀ i, i ≠ z → L.good (fun l ↦ M i (i.succAbove l))) :
    L.good (fun l ↦ M z (z.succAbove l)) :=
  L.exchange _ (fun i j hij ↦ by
    rw [Fin.succAbove_pred_of_lt _ _ hij, Fin.succAbove_castPred_of_lt _ _ hij]
    exact hs _ _) z h

/-- The row at vertex 0 is an old boundary and the row at vertex 1 is a new one.
An edge from vertex 2 to vertex j+3 translates the two corresponding entries. -/
theorem out_update (a : P) (v : Fin k → P) (j : Fin k) (t : P) :
    L.out a (Function.update v j (L.translate 0 (v j) t)) =
      L.translate j (L.out a v) t := by
  obtain _ | m := k
  · exact (NeZero.ne 0 rfl).elim
  let k := m+1
  let b := L.out a v
  let b' := L.translate j b t
  let v' := Function.update v j (L.translate 0 (v j) t)
  let w := L.singleEntry j t
  let M : Fin (k+3) → Fin (k+3) → P :=
    Fin.cons (Fin.cons L.base (row a b v))
      (Fin.cons (Fin.cons a (row L.base b' v'))
        (Fin.cons (Fin.cons b (row b' L.base w))
          (fun l ↦ Fin.cons (v l) (row (v' l) (w l) (fun _ ↦ L.base)))))
  have hs (i q : Fin (k+3)) : M i q = M q i := by
    refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i) i <;>
      refine Fin.cases ?_ (fun q ↦ Fin.cases ?_ (fun q ↦ Fin.cases ?_ (fun q ↦ ?_) q) q) q <;>
      rfl
  have r₀ : (fun l ↦ M 0 ((0 : Fin (k+3)).succAbove l)) = row a b v := by
    funext l
    rfl
  have r₁ : (fun l ↦ M (0 : Fin (k+2)).succ ((0 : Fin (k+2)).succ.succAbove l)) = row a b' v' := by
    funext l
    refine Fin.cases ?_ (fun l ↦ ?_) l <;>
      simp only [M, row, Fin.cons_zero, Fin.cons_succ, Fin.succ_succAbove_zero,
        Fin.succ_succAbove_succ, Fin.succAbove_zero_apply]
  have r₂ : (fun l ↦ M (0 : Fin (k+1)).succ.succ ((0 : Fin (k+1)).succ.succ.succAbove l)) =
      row b b' w := by
    funext l
    refine Fin.cases ?_ (fun l ↦ Fin.cases ?_ (fun l ↦ ?_) l) l <;>
      simp only [M, row, Fin.cons_zero, Fin.cons_succ, Fin.succ_succAbove_zero,
        Fin.succ_succAbove_succ, Fin.succAbove_zero_apply]
  have r₃ (q : Fin k) : (fun l ↦ M q.succ.succ.succ (q.succ.succ.succ.succAbove l)) =
      row (v q) (v' q) (L.singleEntry 0 (w q)) := by
    funext l
    refine Fin.cases ?_ (fun l ↦ Fin.cases ?_ (fun l ↦ ?_) l) l <;>
      simp only [M, row, Fin.cons_zero, Fin.cons_succ, Fin.succ_succAbove_zero,
        Fin.succ_succAbove_succ, singleEntry]
    refine Fin.cases ?_ (fun l ↦ ?_) l <;> simp
  symm
  apply (L.good_iff_out a b' v').mp
  rw [← r₁]
  apply L.good_of_matrix M hs
  intro i hi
  refine Fin.cases ?_ (fun i ↦ ?_) i hi
  · intro _
    rw [r₀, L.good_iff_out]
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · exact fun h ↦ False.elim (h rfl)
  refine Fin.cases ?_ (fun q _ ↦ ?_) i
  · intro _
    rw [r₂,L.good_iff_out]
    rfl
  rw [r₃,L.good_iff_out]
  by_cases h : q = j
  · simp [v', h, w, singleEntry, translate]
  · change Function.update v j _ q = L.translate 0 (v q) (L.singleEntry j t q)
    rw [Function.update_of_ne h, singleEntry, ite_eq_right h, L.translate_base]

omit [NeZero k] in
theorem update_single_self (j : Fin k) (u t : P) :
    Function.update (L.singleEntry j u) j t = L.singleEntry j t := by
  funext l
  by_cases h : l = j <;> simp [singleEntry, h, Function.update_of_ne]

theorem translate_assoc (x y z : P) :
    L.translate 0 (L.translate 0 x y) z = L.translate 0 x (L.translate 0 y z) := by
  have h := L.out_update x (L.singleEntry 0 y) 0 z
  rw [show L.singleEntry 0 y 0 = y from ite_eq_left rfl, L.update_single_self] at h
  exact h.symm

private def leftNeg (x : P) : P :=
  (L.complete 0 (row L.base L.base (L.singleEntry 0 x))).choose

theorem leftNeg_translate (x : P) : L.translate 0 (L.leftNeg x) x = L.base := by
  symm
  apply (L.good_iff_out ..).mp
  convert (L.complete 0 (row L.base L.base (L.singleEntry 0 x))).choose_spec.1 using 1
  funext l
  refine Fin.cases ?_ (fun l ↦ ?_) l <;> simp [row,leftNeg,Function.update]

abbrev group : AddGroup P :=
  letI : Zero P := ⟨L.base⟩
  letI : Add P := ⟨L.translate 0⟩
  letI : Neg P := ⟨L.leftNeg⟩
  AddGroup.ofLeftAxioms L.translate_assoc L.base_translate_zero L.leftNeg_translate

theorem commute (i j : Fin k) (hij : i ≠ j) (x u t : P) :
    L.translate i (L.translate j x t) u = L.translate j (L.translate i x u) t := by
  have step (i j : Fin k) (hij : i ≠ j) (u t : P) :
      L.out x (Function.update (L.singleEntry j t) i u) = L.translate i (L.translate j x t) u := by
    have h := L.out_update x (L.singleEntry j t) i u
    rwa [show L.singleEntry j t i = L.base from ite_eq_right hij,L.base_translate_zero] at h
  rw [← step i j hij, ← step j i hij.symm]
  congr 1
  funext l
  by_cases hi : l = i <;> by_cases hj : l = j <;> simp_all [singleEntry, Function.update]

private theorem adjacent_out {m : ℕ} (S : FaceLaw P (m+1)) (i : Fin m) (t : P) :
    S.out S.base (Function.update (S.singleEntry i.castSucc t) i.succ t) = S.base := by
  symm
  apply (S.good_iff_out ..).mp
  convert S.duplicate i.succ.succ t using 1
  funext j
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j <;>
    simp only [row, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, Fin.succ_inj,
      singleEntry, Function.update] <;> split_ifs <;> grind

section
variable [AddGroup P] (hz : L.base = 0) (hp : ∀ x y, L.translate 0 x y = x + y)
include hz hp

omit hz in
theorem translate_nonzero (j : Fin k) (hj : j ≠ 0) (a t : P) :
    L.translate j a t = L.translate j 0 t + a := by
  simpa [hp] using L.commute j 0 hj 0 t a

omit hz hp in
private theorem adjacent_translate {m : ℕ} (S : FaceLaw P (m+1))
    (h₀ : S.base = 0) (hadd : ∀ x y, S.translate 0 x y = x+y)
    (i : Fin m) (t : P) : S.translate i.succ 0 t = -S.translate i.castSucc 0 t := by
  have h := S.out_update S.base (S.singleEntry i.castSucc t) i.succ t
  rw [show S.singleEntry i.castSucc t i.succ = S.base from ite_eq_right (by grind), S.base_translate_zero,
    S.adjacent_out, h₀] at h
  change 0 = S.translate i.succ (S.translate i.castSucc 0 t) t at h
  rw [S.translate_nonzero hadd _ (Fin.succ_ne_zero _) ] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem translate_origin (j : Fin k) (t : P) :
    L.translate j 0 t = (-1 : ℤ)^j.val • t := by
  obtain _ | k := k
  · exact Fin.elim0 j
  induction j using Fin.induction with
  | zero => simp [hp]
  | succ i hi =>
    rw [L.adjacent_translate hz hp, hi]
    simp [pow_succ]

theorem commutative (hk : 3 ≤ k) (a b : P) : a+b = b+a := by
  let i : Fin k := ⟨1,by omega⟩
  let j : Fin k := ⟨2,by omega⟩
  have hi : i ≠ 0 := by simp [i, Fin.ext_iff]
  have hj : j ≠ 0 := by simp [j, Fin.ext_iff]
  have hi' (y t : P) : L.translate i y t = -t + y := by
    rw [L.translate_nonzero hp i hi, L.translate_origin hz hp]
    simp [i]
  have hj' (y t : P) : L.translate j y t = t + y := by
    rw [L.translate_nonzero hp j hj, L.translate_origin hz hp]
    simp [j]
  simpa only [hi', hj', neg_neg, add_zero] using L.commute i j (by simp [i,j,Fin.ext_iff]) 0 (-a) b

end

abbrev commGroup (hk : 3 ≤ k) : AddCommGroup P :=
  letI := L.group
  { L.group with add_comm := L.commutative rfl (fun _ _ ↦ rfl) hk }

section
variable [AddCommGroup P] (hz : L.base = 0) (hp : ∀ x y, L.translate 0 x y = x + y)
include hz hp

theorem translate_eq (j : Fin k) (a t : P) :
    L.translate j a t = a + (-1 : ℤ)^j.val • t := by
  by_cases h : j = 0
  · simp [h,hp]
  · rw [L.translate_nonzero hp j h, L.translate_origin hz hp, add_comm]

theorem out_eq_sum (a : P) (v : Fin k → P) :
    L.out a v = a + ∑ j, (-1 : ℤ)^j.val • v j := by
  have h (s : Finset (Fin k)) :
      L.out a (fun j ↦ if j ∈ s then v j else L.base) = a + ∑ j ∈ s, (-1 : ℤ)^j.val • v j := by
    induction s using Finset.induction with
    | empty => simp [L.out_empty]
    | insert j s hj ih =>
      let w (l : Fin k) := if l ∈ s then v l else L.base
      have he : (fun l ↦ if l ∈ insert j s then v l else L.base) =
          Function.update w j (L.translate 0 (w j) (v j)) := by
        funext l
        by_cases hl : l = j <;> simp [w,hl,hj,L.base_translate_zero,Function.update_of_ne]
      rw [he, L.out_update, L.translate_eq hz hp, show L.out a w = _ from ih,
        Finset.sum_insert hj]
      abel
  simpa using h Finset.univ

theorem good_iff_sum (v : Fin (k+2) → P) :
    L.good v ↔ ∑ i, (-1 : ℤ)^i.val • v i = 0 := by
  let w (j : Fin k) := v j.succ.succ
  have hv : row (v 0) (v 1) w = v :=
    funext fun i ↦ Fin.cases rfl (fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i) i
  rw [← hv, L.good_iff_out, L.out_eq_sum hz hp]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_succ, pow_zero, one_smul,
    neg_one_zsmul, mul_neg_one, neg_neg, row, Fin.cons_zero, Fin.cons_succ]
  constructor <;> intro h <;> abel_nf at h ⊢ <;> grind [add_comm]

end
end
end Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven.FaceLaw
