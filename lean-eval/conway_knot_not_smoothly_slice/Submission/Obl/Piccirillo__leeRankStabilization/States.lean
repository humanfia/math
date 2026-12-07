import Submission.Obl.Piccirillo__leeRankStabilization.Circles
import Submission.Obl.Piccirillo__leeRankStabilization.Model

namespace Submission.Obl.Piccirillo__leeRankStabilization

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Lib.LeeSaddles (countTrue countTrue_reindex countTrue_chart)
open scoped Classical
noncomputable section

namespace Curl
variable (C : Curl)

theorem ext_inj {s t : Resolution C.d} {u v : Bool} :
    C.extRes s u = C.extRes t v ↔ s = t ∧ u = v := by
  constructor
  · intro h
    exact ⟨funext fun j => by simpa only [ext_old] using congrFun h (C.old j),
      (C.bit_inj u v).mp (by simpa only [ext_tip] using congrFun h C.tip)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem ext_surj (r : Resolution C.new) :
    ∃ v : Bool, C.extRes (fun j => r (C.old j)) v = r := by
  let v := decide (r C.tip = C.neg)
  refine ⟨v,funext fun j => ?_⟩
  obtain ⟨i,rfl⟩ := C.lev.surjective j
  induction i using Fin.lastCases with
  | cast i => exact C.ext_old _ _ i
  | last =>
    change C.extRes _ v C.tip = r C.tip
    rw [ext_tip]
    dsimp [v,lastBit]
    cases r C.tip <;> cases C.neg <;> decide

theorem oriented_ext : C.extRes (oriented C.d) true = oriented C.new := by
  funext j
  obtain ⟨i,rfl⟩ := C.lev.surjective j
  induction i using Fin.lastCases with
  | cast i => exact (C.ext_old _ _ i).trans (C.oriented_old i).symm
  | last => exact (C.ext_tip _ true).trans C.oriented_tip.symm

def codeLabel (a : State C.d) (l : Option Bool) : C.Code a.1 l.isSome → Bool :=
  Sum.elim a.2 (fun _ => l.getD false)

def ext (a : State C.d) (l : Option Bool) : Enhancement C.new :=
  ⟨C.extRes a.1 l.isSome,C.codeLabel a l ∘ C.chart a.1 l.isSome⟩

@[simp] theorem ext_label (a : State C.d) (l : Option Bool) (i : Level C.d) (k : Fin C.d.strands) :
    (C.ext a l).2 (C.placed a.1 l.isSome i k.castSucc) = a.2 (cut a.1 (i,k)) := by
  change C.codeLabel a l (C.chart _ _ _) = _
  rw [chart_old]; rfl

@[simp] theorem ext_label_last (a : State C.d) (l : Option Bool) (i : Level C.d) :
    (C.ext a l).2 (C.placed a.1 l.isSome i (Fin.last _)) = l.getD (a.2 (C.mark a.1)) := by
  change C.codeLabel a l (C.chart _ _ _) = _
  rw [chart_last]
  cases l <;> rfl

def states : State C.d × Option Bool ≃ Enhancement C.new := Equiv.ofBijective (fun x => C.ext x.1 x.2) ⟨by
  rintro ⟨⟨s,a⟩,l⟩ ⟨⟨t,b⟩,u⟩ he
  obtain ⟨rfl,hlu⟩ := C.ext_inj.mp (congrArg Sigma.fst he)
  have inj (l u : Option Bool) (r : l.isSome = u.isSome) (he : C.ext ⟨s,a⟩ l = C.ext ⟨s,b⟩ u) :
      a = b ∧ l = u := by
    cases l <;> cases u <;> try contradiction
    all_goals
      have hh := eq_of_heq (Sigma.mk.inj_iff.mp he).2
      constructor
      · funext c
        obtain ⟨p,rfl⟩ := Quot.exists_rep c
        exact (C.ext_label _ _ p.1 p.2).symm.trans ((congrFun hh _).trans (C.ext_label _ _ p.1 p.2))
    · rfl
    · exact congrArg some ((C.ext_label_last _ _ 0).symm.trans ((congrFun hh _).trans (C.ext_label_last _ _ 0)))
  obtain ⟨rfl,rfl⟩ := inj l u hlu he
  rfl, by
  rintro ⟨s,a⟩
  obtain ⟨v,hv⟩ := C.ext_surj s
  generalize ht : (fun j => s (C.old j)) = t at hv
  subst s
  let b (c : CutCircle t) := a ((C.chart t v).symm (.inl c))
  cases v
  · refine ⟨(⟨t,b⟩,none),congrArg (Sigma.mk _) (funext fun c => ?_)⟩
    obtain ⟨z,rfl⟩ := (C.chart t false).symm.surjective c
    change C.codeLabel ⟨t,b⟩ none ((C.chart t false) ((C.chart t false).symm z)) = _
    rw [Equiv.apply_symm_apply]
    rcases z with c | ⟨_,hf⟩
    · rfl
    · contradiction
  · let x := a ((C.chart t true).symm (.inr ⟨(),rfl⟩))
    refine ⟨(⟨t,b⟩,some x),congrArg (Sigma.mk _) (funext fun c => ?_)⟩
    obtain ⟨z,rfl⟩ := (C.chart t true).symm.surjective c
    change C.codeLabel ⟨t,b⟩ (some x) ((C.chart t true) ((C.chart t true).symm z)) = _
    rw [Equiv.apply_symm_apply]
    cases z <;> rfl⟩

theorem prefix_old (j : Crossing C.d) (s : Resolution C.d) (v : Bool) :
    sign (C.old j) (C.extRes s v) = sign j s := by
  apply congrArg ((-1 : ℚ) ^ ·)
  symm
  apply Nat.card_congr
  refine ⟨fun k => ⟨C.old k.val,k.property.1,by rw [ext_old]; exact k.property.2⟩,
    fun k => ⟨⟨k.val.val,by have h : k.val.val < j.val := k.property.1; omega⟩,k.property.1,?_⟩,fun _ => rfl,fun _ => rfl⟩
  exact (C.ext_old s v _).symm.trans k.property.2

theorem prefix_tip (s : Resolution C.d) (v : Bool) :
    sign C.tip (C.extRes s v) = (-1 : ℚ) ^ ones s := by
  apply congrArg ((-1 : ℚ) ^ ·)
  symm
  apply Nat.card_congr
  refine ⟨fun k => ⟨C.old k.val,k.val.isLt,(C.ext_old s v k.val).trans k.property⟩,
    fun k => ⟨⟨k.val.val,k.property.1⟩,?_⟩,fun _ => rfl,fun _ => rfl⟩
  exact (C.ext_old s v _).symm.trans k.property.2

theorem sum_cross (f : Crossing C.new → ℚ) : ∑ j, f j = (∑ j, f (C.old j)) + f C.tip := by
  rw [← C.lev.sum_comp f,Fin.sum_univ_castSucc]

theorem ones_ext (s : Resolution C.d) (v : Bool) :
    ones (C.extRes s v) = ones s + (C.lastBit v).toNat := by
  change countTrue (C.extRes s v) = _
  rw [← countTrue_reindex C.lev]
  have he : (fun i => C.extRes s v (C.lev i)) = Fin.snoc (α := fun _ => Bool) s (C.lastBit v) := by
    funext i
    induction i using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc]
    · exact C.ext_tip s v
    · exact C.ext_old s v _
  rw [he]
  exact Piccirillo__leeRankUnusedStrand.Birth.count_snoc _ _

@[simp] theorem card_ext (s : Resolution C.d) (v : Bool) :
    Nat.card (Circle (C.extRes s v)) = Nat.card (CutCircle s) + v.toNat := by
  rw [Nat.card_congr (C.chart s v),Nat.card_sum]
  congr 1
  cases v
  · let _ : IsEmpty {_u : Unit // false = true} := ⟨fun x => Bool.noConfusion x.property⟩
    exact Nat.card_of_isEmpty
  · exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨⟨(),rfl⟩⟩⟩

@[simp] theorem count_ext (a : State C.d) (l : Option Bool) :
    xCount (C.ext a l) = countTrue a.2 + (l.getD false).toNat := by
  change countTrue (fun i => C.codeLabel a l (C.chart a.1 l.isSome i)) = _
  rw [countTrue_reindex (C.chart a.1 l.isSome) (C.codeLabel a l), countTrue_chart (Equiv.refl (C.Code a.1 l.isSome))]
  congr 1
  change Nat.card {u : {_u : Unit // l.isSome = true} // l.getD false = true} = _
  cases l with
  | none => apply Nat.card_eq_zero.mpr; left; exact ⟨fun u => Bool.noConfusion u.property⟩
  | some b => cases b
              · apply Nat.card_eq_zero.mpr; left; exact ⟨fun u => Bool.noConfusion u.property⟩
              · exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨⟨⟨(),rfl⟩,rfl⟩⟩⟩

theorem neg_count : C.new.word.countP (· < 0) = C.d.word.countP (· < 0) + C.neg.toNat := by
  change (C.d.word ++ [C.g]).countP _ = _
  simp only [List.countP_append,List.countP_singleton,neg]
  cases decide (C.g < 0) <;> rfl

theorem pos_count : C.new.word.countP (· > 0) = C.d.word.countP (· > 0) + (!C.neg).toNat := by
  have hn : C.g ≠ 0 := by intro hh; have := C.active; have := C.valid.1; simp_all
  change (C.d.word ++ [C.g]).countP _ = _
  simp only [List.countP_append,List.countP_singleton,neg]
  by_cases h : C.g < 0 <;> simp [h,show 0 < C.g ↔ ¬ C.g < 0 by omega]

theorem deg_ext (a : State C.d) (l : Option Bool) :
    homDegree (C.ext a l) = deg a + (C.lastBit l.isSome).toNat - C.neg.toNat := by
  change (ones (C.extRes a.1 _) : ℤ) - _ = _
  rw [ones_ext,C.neg_count]
  delta deg
  push_cast
  ring

theorem q_ext (a : State C.d) (l : Option Bool) :
    quantumDegree (C.ext a l) = q a + l.isSome.toNat - 2 * (l.getD false).toNat +
      (C.lastBit l.isSome).toNat + (!C.neg).toNat - 2 * C.neg.toNat := by
  change (Nat.card (Circle (C.extRes a.1 _)) : ℤ) - 2 * xCount (C.ext a l) + (ones (C.extRes a.1 _) : ℤ) + _ - _ = _
  rw [card_ext,count_ext,ones_ext,C.neg_count,C.pos_count]
  delta q
  push_cast
  ring

end Curl
end
end Submission.Obl.Piccirillo__leeRankStabilization
