import Submission.Obl.RankMarkedCut.Complement
import Submission.Lib.FixedPriceRankInfrastructure.WordSaturation

namespace Submission.Obl.RankMarkedCut

open Submission.Obl.RankMinimalGraph

variable {α G : Type} [Group G]

/-- Original positive spelling of a relator row. -/
def row (c : Fin 100 → α) : List (α × Bool) := List.ofFn (fun i => (c i, true))

/-- Either orientation of the original row. -/
def signedRow (c : Fin 100 → α) (b : Bool) : List (α × Bool) :=
  if b then row c else inverseWord (row c)

@[simp] theorem length_row (c : Fin 100 → α) : (row c).length = 100 := by simp only [row, List.length_ofFn]

@[simp] theorem length_signedRow (c : Fin 100 → α) (b : Bool) :
    (signedRow c b).length = 100 := by cases b <;> simp [signedRow]

/-- Inverting a word preserves the index list up to reversal. -/
theorem indices_inverseWord (W : List (α × Bool)) :
    (inverseWord W).map Prod.fst = (W.map Prod.fst).reverse := by
  simp [inverseWord, List.map_map, List.map_reverse, Function.comp_def]

/-- The index list of an injective row is duplicate-free in either orientation. -/
theorem indices_signedRow_nodup (c : Fin 100 → α) (hc : Function.Injective c) (b : Bool) :
    ((signedRow c b).map Prod.fst).Nodup := by
  have hrow : ((row c).map Prod.fst).Nodup := by
    simpa only [row, List.map_ofFn, Function.comp_def] using List.nodup_ofFn.mpr hc
  cases b <;> simp [signedRow, indices_inverseWord, hrow]

/-- Every orientation of a defining row evaluates to one. -/
theorem value_signedRow (x : α → G) (c : Fin 100 → α)
    (hv : wordValue x (row c) = 1) (b : Bool) : wordValue x (signedRow c b) = 1 := by
  cases b <;> simp [signedRow, hv]

variable [DecidableEq α]

/-- Either row spelling has precisely the columns specified by `c`. -/
theorem support_signedRow (c : Fin 100 → α) (b : Bool) :
    Submission.Lib.FixedPriceRankInfrastructure.wordSupport (signedRow c b) =
      Finset.univ.image c := by
  have hp : Submission.Lib.FixedPriceRankInfrastructure.wordSupport (row c) =
      Finset.univ.image c := by
    unfold Submission.Lib.FixedPriceRankInfrastructure.wordSupport
    simp only [row, List.map_ofFn, Function.comp_def]
    ext a
    simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]
  cases b <;> simp only [signedRow, Bool.false_eq_true, if_false, if_true]
  · unfold Submission.Lib.FixedPriceRankInfrastructure.wordSupport at *
    rw [indices_inverseWord, List.toFinset_reverse]
    exact hp
  · exact hp

/-- The accepted support-to-occurrence bound supplies the row degree bound. -/
theorem exterior_signedRow_length (A : Finset α) (c : Fin 100 → α)
    (hc : 91 ≤ ((Finset.univ.image c) \ A).card) (b : Bool) :
    91 ≤ ((signedRow c b).filter (fun u => decide (u.1 ∉ A))).length := by
  have hh := Submission.Lib.FixedPriceRankInfrastructure.wordSupport_sdiff_card_le_exteriorCount
    A (signedRow c b)
  rw [support_signedRow] at hh
  exact hc.trans hh

end Submission.Obl.RankMarkedCut
