-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SemanticDiskIdentity.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SemanticDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SemanticDisk

open DiskMatchingData CompanionFrontiers

private def small (n w : ℕ) : Bool :=
  (Closing.circles n [w,w]).all (fun g => Closing.pop g ≤ 2)

theorem dot_identity {n w : ℕ} (h : small n w = true) (φ : Fin n → Bool) :
    dotCharacter n w w 0 φ = 1 := by
  apply List.prod_eq_one
  intro x hx
  obtain ⟨⟨m,i⟩,hm,rfl⟩ := List.mem_map.mp hx
  have hg : m ∈ Closing.circles n [w,w] := by
    obtain ⟨_,_,he⟩ := List.mem_zipIdx hm
    rw [he]
    apply List.getElem_mem
  have hc : Closing.pop m ≤ 2 := of_decide_eq_true (List.all_eq_true.mp h m hg)
  have pow : Closing.pop m / 2 - 1 = 0 := by omega
  simp [component,pow]

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private theorem selfTables : ∀ r n, (codes r n).toList.all (small (frontier r n).length) = true := by
  decide +kernel

/-- The undotted endomorphism of every actual matching evaluates to the
scalar one, for all port colors at every intermediate stage. -/
theorem identity_on_table (r : Bool) (n : Fin 32) (w : ℕ) (hw : w ∈ (codes r n).toList)
    (φ : Fin (frontier r n).length → Bool) : dotCharacter _ w w 0 φ = 1 :=
  dot_identity (List.all_eq_true.mp (selfTables r n) w hw) φ

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SemanticDisk
