-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/BandCircuits.lean.
-- Adapted from this LOT tree, o011 at 29ec25a, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/BandCircuits.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.RimOrder

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function Equiv Equiv.Perm
open Submission.Lib.BandedUnlink Submission.Lib.BraidBands

noncomputable section

variable {d : ℕ} {B : Presentation d}

namespace Listing

variable (L : Listing B)

/-- The exterior arc after a long edge leads to the next edge of the same rim. -/
def successor : Perm (Side B) :=
  L.label.permCongr (Equiv.sigmaCongrRight (fun k => finRotate (L.size k)))

theorem successor_apply (k : Option (Fin d)) (i : Fin (L.size k)) :
    L.successor (L.label ⟨k,i⟩) = L.label ⟨k, finRotate _ i⟩ := by
  simp [successor,Equiv.permCongr_apply]

theorem pow_successor (k : Option (Fin d)) (i : Fin (L.size k)) (n : ℕ) :
    (L.successor ^ n) (L.label ⟨k,i⟩) = L.label ⟨k, (finRotate _)^[n] i⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',mul_apply,ih,successor_apply,iterate_succ_apply']

theorem owner_successor (q : Side B) : owner B (L.successor q) = owner B q := by
  obtain ⟨⟨k,i⟩,rfl⟩ := L.label.surjective q
  rw [successor_apply,L.owner_label,L.owner_label]

theorem sameCycle_iff {q r : Side B} :
    L.successor.SameCycle q r ↔ owner B q = owner B r := by
  obtain ⟨⟨k,i⟩,rfl⟩ := L.label.surjective q
  obtain ⟨⟨l,j⟩,rfl⟩ := L.label.surjective r
  rw [L.owner_label,L.owner_label]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    rw [L.pow_successor] at hn
    exact congrArg Sigma.fst (L.label.injective hn)
  · rintro rfl
    let := i.neZero
    let a := j-i
    refine ⟨(a.val : ℤ),?_⟩
    rw [zpow_natCast,L.pow_successor,←finCycle_eq_finRotate_iterate,finCycle_apply]
    simp [a]

theorem card_cycles (hn : 0 < B.bands) : Nat.card (Orbits L.successor) = d+1 := by
  have he : SameCycle.setoid L.successor = Setoid.ker (owner B) := Setoid.ext fun _ _ => L.sameCycle_iff
  change Nat.card (Quotient _) = _
  rw [he,Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (owner_surjective B hn))]
  simp

theorem connected_bands (hn : 0 < B.bands) :
    BandsConnected L.successor (fun j => ((j,false),(j,true))) (List.ofFn (id : Fin B.bands → _)) := by
  intro r hr he x y
  let take (k) := (owner_surjective B hn k).choose
  have ht (k) : owner B (take k) = k := (owner_surjective B hn k).choose_spec
  have same (q : Side B) : r q (take (owner B q)) :=
    hr (L.sameCycle_iff.mpr (ht _).symm)
  let c := Setoid.comap take r
  have full := side_rims_connected B c
    (fun a b h => (sameCycle_one.mp h) ▸ c.refl a)
    (fun j hj => r.trans (r.symm (same (j,false))) (r.trans (he j hj) (same (j,true))))
    (owner B x) (owner B y)
  exact r.trans (same x) (r.trans full (r.symm (same y)))

end Listing

/-- Removing a band changes its two local exit labels by a transposition. -/
def pairing (T : Finset (Fin B.bands)) : Perm (Side B) :=
  Function.Involutive.toPerm (fun q => (q.1, if q.1 ∈ T then !q.2 else q.2))
    (by rintro ⟨j,s⟩; by_cases h : j ∈ T <;> simp [h])

theorem pairing_apply (T : Finset (Fin B.bands)) (q : Side B) :
    pairing T q = (q.1,if q.1 ∈ T then !q.2 else q.2) := rfl

theorem pairing_empty : pairing (B := B) ∅ = 1 := by ext ⟨j,s⟩ <;> simp [pairing]

theorem swap_pairing {j : Fin B.bands} {T : Finset (Fin B.bands)} (h : j ∉ T) :
    swap (j,false) (j,true) * pairing (B := B) T = pairing (insert j T) := by
  ext ⟨i,s⟩ : 1
  rw [mul_apply]
  by_cases eq : i = j
  · subst i
    cases s <;> simp [pairing_apply,h]
  · have aux (b : Bool) : swap (j,false) (j,true) (i,b) = (i,b) :=
      swap_apply_of_ne_of_ne (fun e => eq (congrArg Prod.fst e)) (fun e => eq (congrArg Prod.fst e))
    simpa [pairing_apply,eq] using aux (if i ∈ T then !s else s)

theorem afterBands_eq_pairing (p : Perm (Side B)) (js : List (Fin B.bands)) (hs : js.Nodup) :
    afterBands p (fun j => ((j,false),(j,true))) js = p * pairing js.toFinset := by
  induction js generalizing p with
  | nil => simp [afterBands,pairing_empty]
  | cons j js ih =>
    rw [List.nodup_cons] at hs
    change afterBands (p * swap (j,false) (j,true)) _ js = _
    rw [ih _ hs.2,mul_assoc,swap_pairing (by simpa using hs.1),List.toFinset_cons]

/-- The two oriented local choices followed by the fixed exterior successor
give the transition permutation of the resolution with these bands removed. -/
def resolution (L : Listing B) (T : Finset (Fin B.bands)) := L.successor * pairing T

/-- Removing precisely d bands joins every upper rim into one circuit. -/
theorem exists_common_circuit (L : Listing B) (hn : 0 < B.bands) :
    ∃ T : Finset (Fin B.bands), T.card = d ∧ ∀ q r, (resolution L T).SameCycle q r := by
  let : Nonempty (Side B) := ⟨⟨⟨0,hn⟩,false⟩⟩
  let js := List.ofFn (id : Fin B.bands → _)
  obtain ⟨S,hS,hlen,hc⟩ := select_bands L.successor _ js (L.connected_bands hn)
  have un : js.Nodup := List.nodup_ofFn.mpr injective_id
  have sn := un.sublist hS
  refine ⟨S.toFinset,?_,?_⟩
  · rw [List.toFinset_card_of_nodup sn]
    rw [L.card_cycles hn] at hlen
    omega
  · rwa [afterBands_eq_pairing _ _ sn] at hc

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
