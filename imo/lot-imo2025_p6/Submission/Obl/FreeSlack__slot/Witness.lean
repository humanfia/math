import Submission.Obl.FreeSlack__slot.Coin

/-!
# `FreeSlack.slot`: the witness condition of the statement

The frozen statement's coincidence hypothesis is `∃ w`, where `w` must simultaneously be
the cross flag and the own flag of its row.  This file shows that this is equivalent to
the existence of a coincident row `coinRow`.
-/

set_option linter.unusedVariables false

namespace Submission.Obl.FreeSlack__slot

open Imo2025P6
open Submission.Lib.FoolingSlots

variable {n : ℕ} [NeZero n]

attribute [local instance] Classical.propDecidable

/-- The witness formula of the frozen statement (verbatim). -/
def Witness (B : Finset (Point n)) (k cst : Fin n) (w : Point n) : Prop :=
  (w.1 ≠ k ∧ ∃ q : Fin n,
      ((w.1.val < k.val ∧ q.val = w.1.val + 1) ∨
        (k.val < w.1.val ∧ q.val + 1 = w.1.val)) ∧ (q, w.2) ∈ B) ∧
  (w.1 ≠ k ∧ ∃ c : Fin n, (w.1, c) ∈ B ∧
      ((w.2.val + 1 = c.val ∧ c.val < cst.val) ∨
        (c.val + 1 = w.2.val ∧ cst.val < c.val)))

section Witness

variable {S : Setup n} {k cst : Fin n}

lemma exists_witness_iff (hkI : (k, cst) ∈ S.I) (hσk : S.sigma k = cst) :
    (∃ w : Point n, Witness S.B k cst w) ↔ ∃ r : Fin n, coinRow S.sigma k cst r := by
  constructor
  · rintro ⟨w, ⟨⟨hwk, hwcross⟩, -, hwown⟩⟩
    have hcross : w = crossFlag S.sigma k w.1 :=
      (crossPart_iff S.sigma_mem S.sigma_injective S.hinjrow hwk).mp hwcross
    have hownmem : w ∈ ownSet S.sigma k cst :=
      (ownPart_iff S.sigma_mem S.sigma_injective S.hinjrow hσk hwk).mp hwown
    obtain ⟨r, hrf, hrz⟩ := Finset.mem_image.mp hownmem
    obtain ⟨hrerase, hvalid⟩ := Finset.mem_filter.mp hrf
    obtain ⟨hrk, -⟩ := Finset.mem_erase.mp hrerase
    have hz1 : w.1 = r := (congrArg Prod.fst hrz).symm
    have hz2 : w.2 = ownCell S.sigma cst r := (congrArg Prod.snd hrz).symm
    refine ⟨r, hrk, hvalid.1, hvalid.2, ?_⟩
    have h1 : w.2 = S.sigma (crossRow k r) := by
      have h2 : w.2 = S.sigma (crossRow k w.1) := by
        rw [hcross]
        exact crossFlag_snd S.sigma k w.1
      rw [hz1] at h2
      exact h2
    rw [← hz2]
    exact h1
  · rintro ⟨r, hrk, hr0, hrn, hown⟩
    refine ⟨crossFlag S.sigma k r, ⟨hrk, ?_⟩, ⟨hrk, ?_⟩⟩
    · exact (crossPart_iff S.sigma_mem S.sigma_injective S.hinjrow hrk).mpr
        (by rw [crossFlag_fst])
    · exact (ownPart_iff S.sigma_mem S.sigma_injective S.hinjrow hσk hrk).mpr
        (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ _⟩, ⟨hr0, hrn⟩⟩, by rw [hown]; rfl⟩)

end Witness

end Submission.Obl.FreeSlack__slot
