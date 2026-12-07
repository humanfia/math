-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSelectors.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSeamReadout

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSelectors

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSeamReadout
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSeamColors Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring

variable (G : Layout) (T : Move)

@[mk_iff selectorConditions] structure Selects (count : ℕ) (selector : Array ℕ) : Prop where
  count_eq : count = ClosedCount T
  slot : ∀ i : Fin (Size G), let k := selector.getD i.val 0
    if k < G.after then rootAt T i.val = rootAt T (outputAt G k)
    else k - G.after < count ∧ rootAt T i.val = T.closed

scoped instance (count : ℕ) (selector : Array ℕ) : Decidable (Selects G T count selector) :=
  decidable_of_iff _ (selectorConditions ..).symm

variable {G T} {n : ℕ} {lookup : Array ℕ} (H : Selects G T n lookup)

def chosen {width count : ℕ} (arr : Array ℕ) (φ : Fin width → Bool) (free : Fin count → Bool) (j : ℕ) : Bool :=
  let k := arr.getD j 0
  if h : k < width then φ ⟨k,h⟩ else if h : k-width < count then free ⟨k-width,h⟩ else false

variable (F : ForestOK G T) (O : OutputOK G T) {φ : Fin G.after → Bool}

theorem read (θ : Compatible O φ) (i : Fin (Size G)) :
    θ.val.val i = chosen lookup φ ((chart F O φ θ).val ∘ finCongr H.count_eq) i.val := by
  let k := lookup.getD i.val 0
  have spec := H.slot i
  by_cases hk : k < G.after
  · have h : rootAt T i.val = rootAt T (outputAt G k) := by simpa only [hk,ite_true,k] using spec
    refine (exposed_color F O θ i ⟨k,hk⟩ h).trans ?_
    change _ = (if h : k < G.after then φ ⟨k,h⟩ else _)
    rw [dite_eq_left hk]
  · have h : k-G.after < n ∧ rootAt T i.val = T.closed := by
      change (if k < G.after then _ else _) at spec
      simpa only [hk,ite_false] using spec
    have point : Fin n := ⟨k-G.after,h.1⟩
    refine (closed_color F O θ i (finCongr H.count_eq point) h.2).trans ?_
    change _ = (if h : k < G.after then φ ⟨k,h⟩ else
      if h : k-G.after < n then ((chart F O φ θ).val ∘ finCongr H.count_eq) ⟨k-G.after,h⟩ else false)
    rw [dite_eq_right hk,dite_eq_left h.1]
    rfl

/-- In the fully colored tensor block the mathematical extension and the
recorded array select the same old or crossing color at every position. -/
theorem inverse (fit : Fits O.newMatch φ) (free : Fin (ClosedCount T) → Bool) (i : Fin (Size G)) :
    ((chart F O φ).symm ⟨free,fit⟩).val.val i = chosen lookup φ (free ∘ finCongr H.count_eq) i.val := by
  have e := read H F O ((chart F O φ).symm ⟨free,fit⟩) i
  rwa [Equiv.apply_symm_apply] at e

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSelectors
