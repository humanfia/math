-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/CompanionDegrees.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionAttachment
import Submission.Obl.Piccirillo__leeFusionRetraction.Oriented

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionDegrees

open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionCut
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionFrontiers

def letter : Fin 31 ⊕ Fin 31 → Crossing braid := Sum.elim leftCrossing rightCrossing

private def slot (j : Crossing braid) : Fin 31 ⊕ Fin 31 :=
  let k := (scanOrder.symm j).val
  if h : k < 31 then .inl ⟨k,h⟩ else .inr ⟨61-k,by omega⟩

def crossingIndex : (Fin 31 ⊕ Fin 31) ≃ Crossing braid where
  toFun := letter
  invFun := slot
  left_inv := by change ∀ k, slot (letter k) = k; decide +kernel
  right_inv j := Fin.ext ((show ∀ k : Fin 62, (letter (slot k)).val = k.val by decide +kernel) j)

def resolutionSplit : Resolution braid ≃ ((Fin 31 → Bool) × (Fin 31 → Bool)) :=
  (crossingIndex.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

@[simp] theorem split_left (s : Resolution braid) (i : Fin 31) :
    (resolutionSplit s).1 i = s (leftCrossing i) := rfl

@[simp] theorem split_right (s : Resolution braid) (i : Fin 31) :
    (resolutionSplit s).2 i = s (rightCrossing i) := rfl

def negative (j : Crossing braid) : Bool := decide (braid.word[j] < 0)

private theorem neg_word : braid.word.countP (· < 0) = 35 := by decide +kernel
private theorem pos_word : braid.word.countP (· > 0) = 27 := by decide +kernel

noncomputable def marks {A : Type*} (u : A → Bool) : ℕ := Nat.card {a : A // u a = true}

private theorem asSum {A : Type*} [Fintype A] (u : A → Bool) :
    (marks u : ℤ) = ∑ a : A, ((u a).toNat : ℤ) := by
  classical
  simp only [marks,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  cases u a <;> rfl

private theorem splitSum (f : Crossing braid → ℤ) :
    (∑ j, f j) = (∑ k : Fin 31, f (cell false k)) + ∑ k : Fin 31, f (cell true k) := by
  rw [← crossingIndex.sum_comp f,Fintype.sum_sum_type]
  rfl

def homAt (s : Resolution braid) (j : Crossing braid) : ℤ := (s j).toNat - (negative j).toNat
def quantumAt (s : Resolution braid) (j : Crossing braid) : ℤ :=
  (s j).toNat + (if negative j then -2 else 1 : ℤ)

def diskHom (s : Resolution braid) (r : Bool) : ℤ := ∑ k : Fin 31, homAt s (cell r k)
def diskQuantum (s : Resolution braid) (r : Bool) : ℤ := ∑ k : Fin 31, quantumAt s (cell r k)

set_option maxRecDepth 15000

theorem negative_sum : (∑ j : Crossing braid, ((negative j).toNat : ℤ)) = 35 := by decide +kernel

theorem shift_sum : (∑ j : Crossing braid, (if negative j then -2 else 1 : ℤ)) = -43 := by decide +kernel

theorem hom_split (a : Enhancement braid) : homDegree a = diskHom a.1 false + diskHom a.1 true := by
  unfold diskHom
  rw [← splitSum (homAt a.1)]
  change (marks a.1 : ℤ) - (braid.word.countP (· < 0) : ℤ) = _
  rw [asSum,neg_word]
  simp only [homAt,Finset.sum_sub_distrib,negative_sum]
  rfl

noncomputable def labelDegree {A : Type*} (u : A → Bool) : ℤ := (Nat.card A : ℤ) - 2*(marks u : ℤ)

theorem quantum_split (a : Enhancement braid) :
    quantumDegree a = diskQuantum a.1 false + diskQuantum a.1 true + labelDegree a.2 := by
  unfold diskQuantum
  rw [← splitSum (quantumAt a.1)]
  change ((Nat.card (Circle a.1) : ℤ) - 2*(marks a.2 : ℤ) + (marks a.1 : ℤ) +
    (braid.word.countP (· > 0) : ℤ) - 2*(braid.word.countP (· < 0) : ℤ)) = _
  rw [asSum a.1,pos_word,neg_word]
  simp only [quantumAt,labelDegree,Finset.sum_add_distrib,shift_sum]
  ring

theorem labelDegree_map {A B : Type*} (e : A ≃ B) (u : B → Bool) :
    labelDegree (u ∘ e) = labelDegree u := by
  unfold labelDegree marks
  have f : {a : A // (u ∘ e) a = true} ≃ {b : B // u b = true} :=
    e.subtypeEquiv fun _ => Iff.rfl
  rw [Nat.card_congr e,Nat.card_congr f]

theorem labelDegree_sum {A B : Type*} [Finite A] [Finite B] (u : A ⊕ B → Bool) :
    labelDegree u = labelDegree (u ∘ Sum.inl) + labelDegree (u ∘ Sum.inr) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [labelDegree,asSum,Nat.card_sum,Nat.cast_add,Fintype.sum_sum_type,Function.comp_apply]
  ring

theorem orientation_hom : ∀ r, diskHom negative r = 0 := by decide +kernel

theorem orientation_quantum : diskQuantum negative false = -9 ∧ diskQuantum negative true = 1 := by
  decide +kernel

def bitEdge {A : Type*} (i : A) (s t : A → Bool) : Prop :=
  s i = false ∧ t i = true ∧ ∀ k ≠ i, s k = t k

theorem left_edge (s t : Resolution braid) (i : Fin 31) :
    cubeEdge (leftCrossing i) s t ↔
      bitEdge i (resolutionSplit s).1 (resolutionSplit t).1 ∧
        (resolutionSplit s).2 = (resolutionSplit t).2 := by
  constructor
  · rintro ⟨hs,ht,rest⟩
    refine ⟨⟨hs,ht,fun k hk => rest _ ?_⟩,?_⟩
    · intro e; exact hk (Sum.inl.inj (crossingIndex.injective (a₁ := .inl k) (a₂ := .inl i) e))
    · funext k
      apply rest
      intro e
      cases crossingIndex.injective (a₁ := .inr k) (a₂ := .inl i) e
  · rintro ⟨⟨hs,ht,h⟩,hr⟩
    refine ⟨hs,ht,fun j hj => ?_⟩
    obtain ⟨k,rfl⟩ := crossingIndex.surjective j
    rcases k with k | k
    · exact h k (fun e => hj (congrArg leftCrossing e))
    · exact congrFun hr k

theorem right_edge (s t : Resolution braid) (i : Fin 31) :
    cubeEdge (rightCrossing i) s t ↔
      (resolutionSplit s).1 = (resolutionSplit t).1 ∧
        bitEdge i (resolutionSplit s).2 (resolutionSplit t).2 := by
  constructor
  · rintro ⟨hs,ht,rest⟩
    refine ⟨?_,hs,ht,fun k hk => rest _ ?_⟩
    · funext k
      apply rest
      intro e
      cases crossingIndex.injective (a₁ := .inl k) (a₂ := .inr i) e
    · intro e; exact hk (Sum.inr.inj (crossingIndex.injective (a₁ := .inr k) (a₂ := .inr i) e))
  · rintro ⟨hl,⟨hs,ht,h⟩⟩
    refine ⟨hs,ht,fun j hj => ?_⟩
    obtain ⟨k,rfl⟩ := crossingIndex.surjective j
    rcases k with k | k
    · exact congrFun hl k
    · exact h k (fun e => hj (congrArg rightCrossing e))

open Submission.Obl.Piccirillo__leeFusionRetraction

theorem oriented_degree (u : Circle negative → Bool) :
    quantumDegree (⟨negative,u⟩ : Enhancement braid) = 1 - 2*(marks u : ℤ) := by
  have hc : Nat.card (Circle negative) = 9 :=
    (Nat.card_congr (verticalCircles braid)).trans (Nat.card_fin braid.strands)
  rw [quantum_split]
  change diskQuantum negative false + diskQuantum negative true + labelDegree u = _
  rw [orientation_quantum.1,orientation_quantum.2,labelDegree,hc]
  ring

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionDegrees
