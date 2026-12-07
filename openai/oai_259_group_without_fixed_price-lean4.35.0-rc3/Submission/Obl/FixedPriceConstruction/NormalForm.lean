import Mathlib.GroupTheory.PushoutI
import Mathlib.Data.List.Chain

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.FixedPriceConstruction

open Monoid Monoid.CoprodI Monoid.PushoutI

variable {ι : Type*} {G : ι → Type*} {J : Type*}
  [∀ i, Group (G i)] [Group J] {φ : ∀ i, J →* G i}

set_option backward.isDefEq.respectTransparency false in
/-- A reduced word representing an element of one factor has at most one letter. -/
theorem reduced_length_le_one_of_mem_factor
    (hφ : ∀ i, Function.Injective (φ i)) {w : Word G}
    (hw : Reduced φ w) {i : ι} (h : ofCoprodI w.prod ∈ (of (φ := φ) i).range) :
    w.toList.length ≤ 1 := by
  classical
  obtain ⟨d⟩ := NormalWord.transversal_nonempty φ hφ
  obtain ⟨v, hv, hvIdx⟩ := hw.exists_normalWord_prod_eq d
  obtain ⟨g, hg⟩ := h
  by_cases hgJ : g ∈ (φ i).range
  · obtain ⟨j, rfl⟩ := hgJ
    have he : w = .empty := hw.eq_empty_of_mem_range hφ (by
      rw [← hg, of_apply_eq_base]
      exact ⟨j, rfl⟩)
    simp [he, Word.empty]
  · let v' : NormalWord d := NormalWord.cons g NormalWord.empty (by
      simp [Word.fstIdx, NormalWord.empty, Word.empty]) hgJ
    have hv' : v'.prod = (of (φ := φ) i) g := by
      simpa only [NormalWord.prod_empty, mul_one] using
        NormalWord.prod_cons g (NormalWord.empty : NormalWord d)
          (by simp [Word.fstIdx, NormalWord.empty, Word.empty]) hgJ
    have hprod : v.prod = v'.prod := (hv.trans hg.symm).trans hv'.symm
    have hvv : v = v' := NormalWord.prod_injective hprod
    have hlen := congrArg List.length hvIdx
    simpa [hvv, v', NormalWord.cons, Word.cons, NormalWord.empty, Word.empty] using hlen.symm.le

/-- Alternating lists of letters outside the base cannot represent a factor element. -/
theorem reduced_list_prod_not_mem_factor
    (hφ : ∀ i, Function.Injective (φ i)) (s : List (Σ i, G i))
    (hlen : 2 ≤ s.length) (hred : ∀ x ∈ s, x.2 ∉ (φ x.1).range)
    (hchain : s.IsChain (fun x y => x.1 ≠ y.1)) (i : ι) :
    (s.map (fun x => (of (φ := φ) x.1) x.2)).prod ∉ (of (φ := φ) i).range := by
  let w : Word G := ⟨s, fun x hx he => hred x hx (he ▸ (φ x.1).range.one_mem), hchain⟩
  have hw : Reduced φ w := hred
  have hprod : ofCoprodI (φ := φ) w.prod =
      (s.map (fun x => (of (φ := φ) x.1) x.2)).prod := by
    simp only [Word.prod, map_list_prod, List.map_map, Function.comp_def, ofCoprodI_of, w]
  intro h
  rw [← hprod] at h
  have := reduced_length_le_one_of_mem_factor hφ hw h
  have : s.length ≤ 1 := this
  omega

end Submission.Obl.FixedPriceConstruction
