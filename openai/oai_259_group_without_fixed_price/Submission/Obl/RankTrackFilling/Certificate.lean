import Submission.Obl.RankTrackFilling.FiniteFilling

set_option maxRecDepth 4096

namespace Submission.Obl.RankTrackFilling

open Submission.Lib.FixedPriceRankInfrastructure

lemma coefficient_inverse {n : ℕ} (A : Finset (Fin n)) (W : Word n)
    (hW : ∀ d ∈ W, d.1 ∈ A) : ∀ d ∈ inverseWord W, d.1 ∈ A := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  exact hW e (List.mem_reverse.mp he)

lemma mk_inverseWord {ι : Type} (W : List (ι × Bool)) :
    FreeGroup.mk (inverseWord W) = (FreeGroup.mk W)⁻¹ := by
  calc
    FreeGroup.mk (inverseWord W) = value FreeGroup.of (inverseWord W) := (value_free _).symm
    _ = (value FreeGroup.of W)⁻¹ :=
      Submission.Obl.RankMinimalGraph.wordValue_inverseWord FreeGroup.of W
    _ = (FreeGroup.mk W)⁻¹ := congrArg Inv.inv (value_free W)

lemma inverse_mk_signedRow {n : ℕ} (c : Fin n → Fin 100 → Fin n) (t : Fin n)
    (b : Bool) :
    (FreeGroup.mk (signedRow c t (!b)))⁻¹ =
      if b then rowRelator c t else (rowRelator c t)⁻¹ := by
  rw [← value_free, value_signedRow, value_row]
  cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    if_true, if_false, inv_inv, rowRelator]

/-- Inner disk orientation for a signed coefficient correction factor. -/
def coefficientBoundary {n : ℕ} (e : FreeGroup (Fin n) × (Word n × Bool)) : Word n :=
  if e.2.2 then inverseWord e.2.1 else e.2.1

lemma inverse_mk_coefficientBoundary {n : ℕ}
    (e : FreeGroup (Fin n) × (Word n × Bool)) :
    (FreeGroup.mk (coefficientBoundary e))⁻¹ =
      if e.2.2 then FreeGroup.mk e.2.1 else (FreeGroup.mk e.2.1)⁻¹ := by
  rcases e with ⟨a, Z, b⟩
  cases b <;> simp only [coefficientBoundary, Bool.false_eq_true, if_true, if_false,
    mk_inverseWord, inv_inv]

/-- A finite certificate suitable for the full-alphabet planar filling. -/
structure FillingCertificate {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (W : Word n) where
  N : ℕ
  M : ℕ
  r : Fin N → Fin n
  s : Fin N → Bool
  a : Fin (N + M) → FreeGroup (Fin n)
  C : Fin M → Word n
  mixed : ∀ i, ¬ rowColumns c (r i) ⊆ A
  coeff_nonempty : ∀ i, C i ≠ []
  coeff_mem : ∀ i, ∀ d ∈ C i, d.1 ∈ A
  coeff_null : ∀ i,
    value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) (C i) = 1
  minimum : ∀ T : List (coefficientPresentation c A × (Fin n × Bool)),
    (T.map (fun e => e.1 * value (coefficientOf c A)
      (signedRow c e.2.1 e.2.2) * e.1⁻¹)).prod = value (coefficientOf c A) W → N ≤ T.length
  equality :
    (List.ofFn (fun i : Fin (N + M) => a i *
      (FreeGroup.mk (Fin.addCases (fun j => signedRow c (r j) (s j)) C i))⁻¹ *
      (a i)⁻¹)).prod = FreeGroup.mk W

/-- The finite equality uses exactly a minimum number of mixed rows. -/
theorem exists_fillingCertificate {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (W : Word n)
    (hW : value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) W = 1) :
    Nonempty (FillingCertificate c A W) := by
  classical
  obtain ⟨U, hU, hmin, V, hV, hfill⟩ := finite_filling c A W hW
  let V' := V.filter (fun e => decide (e.2.1 ≠ []))
  have hV' (e) (he : e ∈ V') :
      (∀ d ∈ e.2.1, d.1 ∈ A) ∧
      value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) e.2.1 = 1 :=
    hV e (List.mem_filter.mp he).1
  have hV'ne (i : Fin V'.length) : (V'.get i).2.1 ≠ [] :=
    of_decide_eq_true (List.mem_filter.mp (List.get_mem V' i)).2
  have hfilter : conjugateProduct (fun Z : Word n => FreeGroup.mk Z) V' =
      conjugateProduct (fun Z : Word n => FreeGroup.mk Z) V := by
    apply conjugateProduct_filter _ (fun Z => Z ≠ [])
    intro Z hZ
    have hz : Z = [] := not_not.mp hZ
    subst Z
    rfl
  let r : Fin U.length → Fin n := fun i => (U.get i).2.1
  let s : Fin U.length → Bool := fun i => !(U.get i).2.2
  let a : Fin (U.length + V'.length) → FreeGroup (Fin n) :=
    Fin.addCases (fun i => (U.get i).1) (fun i => (V'.get i).1)
  let C : Fin V'.length → Word n := fun i => coefficientBoundary (V'.get i)
  refine ⟨{
    N := U.length
    M := V'.length
    r := r
    s := s
    a := a
    C := C
    mixed := ?_
    coeff_nonempty := ?_
    coeff_mem := ?_
    coeff_null := ?_
    minimum := ?_
    equality := ?_
  }⟩
  · intro i
    exact hU (U.get i) (List.get_mem U i)
  · intro i hz
    apply hV'ne i
    have hlen : (C i).length = (V'.get i).2.1.length := by
      dsimp only [C, coefficientBoundary]
      split
      · exact Submission.Obl.RankMinimalGraph.length_inverseWord _
      · rfl
    exact List.length_eq_zero_iff.mp (hlen.symm.trans (congrArg List.length hz))
  · intro i
    have hi := (hV' (V'.get i) (List.get_mem V' i)).1
    dsimp only [C, coefficientBoundary]
    split
    · exact coefficient_inverse A _ hi
    · exact hi
  · intro i
    have hi := (hV' (V'.get i) (List.get_mem V' i)).2
    dsimp only [C, coefficientBoundary]
    split
    · calc
        value PresentedGroup.of (inverseWord (V'.get i).2.1) =
            (value PresentedGroup.of (V'.get i).2.1)⁻¹ :=
          Submission.Obl.RankMinimalGraph.wordValue_inverseWord _ _
        _ = 1 := by rw [hi, inv_one]
    · exact hi
  · intro T hT
    apply hmin T
    simp only [value_signedRow] at hT
    exact hT
  · have hs : (fun i : Fin (U.length + V'.length) => a i *
        (FreeGroup.mk (Fin.addCases (fun j => signedRow c (r j) (s j)) C i))⁻¹ *
        (a i)⁻¹) = Fin.addCases
          (fun i => conjugateFactor (rowRelator c) (U.get i))
          (fun i => conjugateFactor (fun Z : Word n => FreeGroup.mk Z) (V'.get i)) := by
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp only [a, r, s, Fin.addCases_left, inverse_mk_signedRow]
        rfl
      · intro j
        simp only [a, C, Fin.addCases_right, inverse_mk_coefficientBoundary]
        rfl
    rw [hs]
    change (List.ofFn (Fin.append
      (fun i => conjugateFactor (rowRelator c) (U.get i))
      (fun i => conjugateFactor (fun Z : Word n => FreeGroup.mk Z) (V'.get i)))).prod = _
    rw [List.ofFn_fin_append, List.prod_append]
    rw [List.ofFn_comp', List.ofFn_get, List.ofFn_comp', List.ofFn_get]
    change conjugateProduct (rowRelator c) U *
      conjugateProduct (fun Z : Word n => FreeGroup.mk Z) V' = FreeGroup.mk W
    rw [hfilter]
    exact hfill.symm

end Submission.Obl.RankTrackFilling
