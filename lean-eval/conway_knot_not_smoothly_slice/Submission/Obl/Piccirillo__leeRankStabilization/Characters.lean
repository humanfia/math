import Submission.Obl.Piccirillo__leeRankStabilization.States

namespace Submission.Obl.Piccirillo__leeRankStabilization
open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open scoped Classical
noncomputable section
variable {d : Diagram}

def rootSign (n : ℕ) (o : Bool) : ℚ := if (n + o.toNat) % 2 = 1 then -1 else 1
def factor (n : ℕ) (o b : Bool) : ℚ := if b then rootSign n o else 1

@[simp] theorem root_sq (n : ℕ) (o : Bool) : rootSign n o * rootSign n o = 1 := by
  delta rootSign; split <;> norm_num
@[simp] theorem root_ne (n : ℕ) (o : Bool) : rootSign n o ≠ 0 := by
  delta rootSign; split <;> norm_num

theorem root_succ (n : ℕ) (o : Bool) : rootSign (n+1) o = -rootSign n o := by
  unfold rootSign
  split_ifs <;> norm_num
  all_goals omega

theorem character_prod {n : ℕ} (o : Bool) (f : Fin n → Bool) :
    character o f = ∏ i, factor i.val o (f i) := by
  apply Finset.prod_congr rfl
  intro i _
  cases f i <;> simp [factor,rootSign]

theorem character_toggle {n : ℕ} (o : Bool) (f : Fin n → Bool) (i : Fin n) :
    character o (toggle i f) = rootSign i.val o * character o f := by
  rw [character_prod,character_prod,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j : Fin n => factor j.val o (f j)) (Finset.mem_univ i)]
  have h : ∀ j ∈ Finset.univ.erase i, factor j.val o (toggle i f j) = factor j.val o (f j) :=
    fun j hj => by simp [toggle,(Finset.mem_erase.mp hj).1]
  rw [Finset.prod_congr rfl h]
  simp only [toggle,ite_true]
  rw [mul_left_comm (rootSign i.val o)]
  congr 1
  cases f i <;> simp [factor]

theorem cut_oriented (i : Level d) (k : Fin d.strands) :
    cut (oriented d) (0,k) = cut (oriented d) (i,k) := by
  rcases i with ⟨n,hn⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    let j : Crossing d := ⟨n,by omega⟩
    exact (ih (by omega)).trans (Quot.sound (CutEdge.through j k (Or.inl rfl)))

theorem oriented_strand (p u : CutNode d) : cut (oriented d) p = cut (oriented d) u ↔ p.2 = u.2 := by
  let proj : CutCircle (oriented d) → Fin d.strands := Quot.lift Prod.snd (by
    intro x y h
    cases h with
    | through | seam => rfl
    | across _ _ _ hv => exact (hv rfl).elim)
  exact ⟨congrArg proj,fun h => (cut_oriented p.1 p.2).symm.trans (h ▸ cut_oriented u.1 u.2)⟩

theorem row_flip (p : CutNode d) (o : Bool) (a : State d) :
    row o (flip p a) = rootSign p.2.val o * row o a := by
  rcases a with ⟨s,f⟩
  by_cases hs : s = oriented d
  · subst s
    simp only [row,flip,ite_true]
    rw [← character_toggle]
    congr 1
    funext k
    simp only [toggle,oriented_strand]
  · simp [row,flip,hs]

def coeffAt {I : Type} (D : I → I → ℚ) (u : Bool) (z a : I) : ℚ :=
  if u then D z a else D a z

theorem coeffAt_flip (p : CutNode d) (u : Bool) (z a : State d) :
    coeffAt entry u (flip p z) (flip p a) = coeffAt entry u z a := by
  cases u <;> apply entry_flip

theorem entry_same {a z : State d} (h : a.1 = z.1) : entry a z = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply ite_eq_right
  rintro ⟨⟨hf,ht,_⟩,_⟩
  rw [h,ht] at hf
  contradiction

/-- Both alternating tests kill the appropriate boundaries. Pair terms by
flipping the two strand labels at a crossing smoothed horizontally in a. -/
theorem row_boundary [Fintype (State d)] (hd : d.Valid) (o u : Bool) (a : State d) :
    ∑ z : State d, row o z * coeffAt entry u z a = 0 := by
  by_cases ha : a.1 = oriented d
  · apply Finset.sum_eq_zero
    intro z _
    by_cases hz : z.1 = oriented d
    · have he := hz.trans ha.symm
      cases u <;> simp [coeffAt,entry_same he,entry_same he.symm]
    · simp [row,hz]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  have hg : 0 < d.word[j].natAbs ∧ d.word[j].natAbs < d.strands := hd.2 _ (List.getElem_mem j.isLt)
  let l : CutNode d := (j.castSucc,⟨d.word[j].natAbs - 1,by omega⟩)
  let r : CutNode d := (j.castSucc,⟨d.word[j].natAbs,hg.2⟩)
  have hl : l.2.val + 1 = r.2.val := by change d.word[j].natAbs - 1 + 1 = d.word[j].natAbs; omega
  have hjoin : cut a.1 l = cut a.1 r := Quot.sound (.across j l.2 r.2 hj hl rfl _ (Or.inl rfl))
  let e := (flipEquiv l).trans (flipEquiv r)
  have hfix : e a = a := by
    change (⟨a.1,toggle (cut a.1 r) (toggle (cut a.1 l) a.2)⟩ : State d) = _
    rw [hjoin,toggle_twice]
  have hterm (z : State d) : row o (e z) * coeffAt entry u (e z) a = -(row o z * coeffAt entry u z a) := by
    have hh : coeffAt entry u (e z) (e a) = coeffAt entry u z a :=
      (coeffAt_flip r _ _ _).trans (coeffAt_flip l _ _ _)
    rw [hfix] at hh
    rw [hh]
    change row o (flip r (flip l z)) * _ = _
    rw [row_flip,row_flip,← hl,root_succ,← mul_assoc,neg_mul,root_sq]
    ring
  have hs := e.sum_comp (fun z => row o z * coeffAt entry u z a)
  simp only [hterm,Finset.sum_neg_distrib] at hs
  linarith

namespace Curl
variable (C : Curl)

def fullRow {d : Diagram} (h : 0 < d.word.length) (o : Bool) (a : Enhancement d) : ℚ :=
  if a.1 = oriented d then character o (fun k => a.2 (circleOf a.1 (⟨0,h⟩,k))) else 0

theorem fullRow_ext (a : State C.d) (l : Option Bool) (o : Bool) :
    fullRow (d := C.new) (by simp) o (C.ext a l) =
      l.elim 0 (fun b => factor C.d.strands o b * row o a) := by
  delta fullRow
  change (if C.extRes a.1 l.isSome = oriented C.new then _ else _) = _
  simp only [← C.oriented_ext,C.ext_inj]
  cases l with
  | none => simp
  | some b =>
    by_cases hs : a.1 = oriented C.d
    · simp only [Option.isSome_some,hs,and_self,ite_true,Option.elim_some]
      let f (k : Fin C.new.strands) := (C.ext a (some b)).2 (C.placed a.1 true 0 k)
      change character o f = _ * row o a
      delta row
      rw [ite_eq_left hs,character_prod,character_prod,Fin.prod_univ_castSucc,mul_comm]
      have h (i : Fin C.d.strands) : f i.castSucc = a.2 (cut a.1 (0,i)) := C.ext_label a (some b) 0 i
      have ht : f (Fin.last _) = b := C.ext_label_last a (some b) 0
      simp only [h,ht,Fin.val_castSucc,Fin.val_last]
    · simp [hs,row]

end Curl
end
end Submission.Obl.Piccirillo__leeRankStabilization
