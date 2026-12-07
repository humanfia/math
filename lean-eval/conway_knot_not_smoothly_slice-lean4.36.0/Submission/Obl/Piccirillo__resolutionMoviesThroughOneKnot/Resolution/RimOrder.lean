-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/RimOrder.lean.
-- Adapted from this LOT tree, o011 at 79ef445, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/RimOrder.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.SideClocks

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function LeanEval.KnotTheory
open Equiv Equiv.Perm
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink Submission.Lib.BraidBands
open Piccirillo__polygonalClosureOfBoundaryClass

noncomputable section

variable {d : ℕ} (B : Presentation d)

abbrev Side := Fin B.bands × Bool

def owner (q : Side B) := sideRim B q.1 q.2

def clock (q : Side B) := (exists_side_clock B q.1 q.2).choose

def start (q : Side B) := clock B q 0

def finish (q : Side B) := clock B q 1

theorem start_mem (q : Side B) : start B q ∈ Ico 0 1 :=
  (exists_side_clock B q.1 q.2).choose_spec.1

theorem finish_lt_turn (q : Side B) : finish B q < start B q + 1 :=
  (exists_side_clock B q.1 q.2).choose_spec.2.1

theorem start_lt_finish (q : Side B) : start B q < finish B q :=
  (exists_side_clock B q.1 q.2).choose_spec.2.2.1 (by simp) (by simp) zero_lt_one

theorem clock_eq (q : Side B) {u : ℝ} (hu : u ∈ Icc 0 1) :
    rimParameter (owner B q) (clock B q u) = sidePath B q.1 q.2 u :=
  (exists_side_clock B q.1 q.2).choose_spec.2.2.2 u hu

theorem side_label_eq {q r : Side B} {x : Plane}
    (hq : x ∈ longSide B q.1 q.2) (hr : x ∈ longSide B r.1 r.2) : q = r := by
  obtain ⟨u,hu,eu⟩ := hq
  obtain ⟨v,hv,ev⟩ := hr
  have ms (s : Bool) : sideLevel s ∈ Icc 0 1 := by cases s <;> simp [sideLevel]
  have eq := band_injective B (a₁ := (q.1,⟨(u,sideLevel q.2),hu,ms _⟩))
    (a₂ := (r.1,⟨(v,sideLevel r.2),hv,ms _⟩)) (eu.trans ev.symm)
  apply Prod.ext (x := q) (y := r) (show q.1 = r.1 from congrArg (fun z : Fin B.bands × ↥strip => z.1) eq)
  have hs := congrArg (fun z : Fin B.bands × ↥strip => z.2.val.2) eq
  change sideLevel q.2 = sideLevel r.2 at hs
  cases hq : q.2 <;> cases hr : r.2 <;> simp_all [sideLevel]

theorem longSide_of_interval (q : Side B) {x : ℝ} (hx : x ∈ Icc (start B q) (finish B q)) :
    rimParameter (owner B q) x ∈ longSide B q.1 q.2 := by
  obtain ⟨t,ht,et⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) (right_mem_Icc.mpr zero_le_one)
    (clock B q).continuous.continuousOn hx
  rw [←et,clock_eq B q ht]
  exact sidePath_mem B q.1 q.2 ht

theorem start_label_eq {q r : Side B} (ho : owner B q = owner B r)
    (hs : start B q = start B r) : q = r := by
  apply side_label_eq B (longSide_of_interval B q (left_mem_Icc.mpr (start_lt_finish B q).le))
  rw [ho,hs]
  exact longSide_of_interval B r (left_mem_Icc.mpr (start_lt_finish B r).le)

theorem finish_lt_start {q r : Side B} (ho : owner B q = owner B r)
    (hs : start B q < start B r) : finish B q < start B r := by
  by_contra! hf
  have hm := longSide_of_interval B q ⟨hs.le,hf⟩
  rw [ho] at hm
  have eq := side_label_eq B hm (longSide_of_interval B r (left_mem_Icc.mpr (start_lt_finish B r).le))
  exact (ne_of_lt hs) (congrArg (start B) eq)

theorem finish_lt_next_turn {q r : Side B} (ho : owner B q = owner B r)
    (hs : start B r ≤ start B q) : finish B q < start B r + 1 := by
  rcases eq_or_ne q r with rfl|hne
  · exact finish_lt_turn B q
  by_contra! hf
  have lt : start B q < start B r + 1 := by linarith [(start_mem B q).2,(start_mem B r).1]
  have hm := longSide_of_interval B q ⟨lt.le,hf⟩
  rw [ho,rimParameter_periodic] at hm
  exact hne (side_label_eq B hm (longSide_of_interval B r (left_mem_Icc.mpr (start_lt_finish B r).le)))

theorem owner_surjective (hn : 0 < B.bands) : Surjective (owner B) := by
  intro k
  by_contra missing
  have avoid (q : Side B) : owner B q ≠ k := fun eq => missing ⟨q,eq⟩
  let r := Setoid.ker (fun t : Option (Fin d) => t = k)
  let j : Fin B.bands := ⟨0,hn⟩
  have all := side_rims_connected B r
    (fun a b h => (Equiv.Perm.sameCycle_one.mp h) ▸ r.refl a)
    (fun j _ => propext ⟨fun h => (avoid (j,false) h).elim,fun h => (avoid (j,true) h).elim⟩)
    (owner B (j,false)) k
  exact avoid (j,false) (Eq.mpr all rfl)

/-- Every rim is listed once in its oriented circular order. -/
structure Listing where
  size : Option (Fin d) → ℕ
  label : ((k : Option (Fin d)) × Fin (size k)) ≃ Side B
  owner_label : ∀ k i, owner B (label ⟨k,i⟩) = k
  sorted : ∀ k, StrictMono (fun i => start B (label ⟨k,i⟩))

private theorem exists_sorted_enum {α : Type*} [Fintype α] (f : α → ℝ) (hf : Injective f) :
    ∃ e : Fin (Fintype.card α) ≃ α, StrictMono (fun i => f (e i)) := by
  let : LinearOrder α := LinearOrder.lift' f hf
  let e := Fintype.orderIsoFinOfCardEq α rfl
  exact ⟨e.toEquiv,fun i j h => (show e i < e j from e.strictMono h)⟩

def listing : Listing B := by
  classical
  let F (k : Option (Fin d)) := {q : Side B // owner B q = k}
  have enum (k) := exists_sorted_enum (fun q : F k => start B q.val)
    (fun q r h => Subtype.ext (start_label_eq B (q.2.trans r.2.symm) h))
  let e (k) := (enum k).choose
  exact ⟨fun k => Fintype.card (F k),
    (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv (owner B)),
    fun k i => (e k i).2,fun k => (enum k).choose_spec⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
