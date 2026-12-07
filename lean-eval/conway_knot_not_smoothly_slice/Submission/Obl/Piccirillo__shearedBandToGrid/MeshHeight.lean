-- Adapted from LOT o059/x0206, 1098471, Submission/Obl/Piccirillo__conwayCompanionPictures/MeshHeight.lean.
import Submission.Obl.Piccirillo__shearedBandToGrid.MeshHeight.Rows0
import Submission.Obl.Piccirillo__shearedBandToGrid.MeshHeight.Rows4
import Submission.Obl.Piccirillo__shearedBandToGrid.MeshHeight.Rows8
import Submission.Obl.Piccirillo__shearedBandToGrid.MeshHeight.Rows12
import Submission.Obl.Piccirillo__shearedBandToGrid.MeshHeight.Endpoints
import Submission.Obl.Piccirillo__shearedBandToGrid.MeshKnots

namespace Submission.Obl.Piccirillo__shearedBandToGrid.MeshHeight

open Submission.Lib

set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

private theorem checked (i j : Fin 254) (hij : i < j) :
    HeightChecks.pair (normal i j) (vertex i) (vertex (i+1)) (vertex j) (vertex (j+1)) = true := by
  have allChunks (k : Fin 16) : chunk k.val = true := by
    fin_cases k
    · exact chunk0_ok
    · exact chunk1_ok
    · exact chunk2_ok
    · exact chunk3_ok
    · exact chunk4_ok
    · exact chunk5_ok
    · exact chunk6_ok
    · exact chunk7_ok
    · exact chunk8_ok
    · exact chunk9_ok
    · exact chunk10_ok
    · exact chunk11_ok
    · exact chunk12_ok
    · exact chunk13_ok
    · exact chunk14_ok
    · exact chunk15_ok

  have k : i.val / 16 < 16 := by omega
  have ht := List.all_eq_true.mp (allChunks ⟨_,k⟩) (i.val % 16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hi : i.val / 16 * 16 + i.val % 16 = i.val := Nat.div_add_mod' _ _
  change (if hh : i.val / 16 * 16 + i.val % 16 < 254 then row ⟨_,hh⟩ else true) = true at ht
  rw [hi,dite_eq_left i.isLt] at ht
  obtain h | h := Bool.or_eq_true_iff.mp (List.all_eq_true.mp ht j (List.mem_finRange j))
  · exact False.elim (hij.not_ge (of_decide_eq_true h))
  · exact h

/-- After the planar transport, change all heights by simultaneous linear
interpolation. The two visits to each crossing stay disjoint. -/
theorem heights_path : IntegralPolygonMoves.Path MeshKnots.transported MeshKnots.grid ∧
    KirbyBands.Simple MeshKnots.transported := by
  have start : (List.ofFn fun i => (vertex i).point false) = MeshKnots.transported := endpoint_identification false
  have finish : (List.ofFn fun i => (vertex i).point true) = MeshKnots.grid := endpoint_identification true
  rw [←start,←finish]
  exact HeightChecks.path_and_simple (by decide) vertex (by decide +kernel) normal checked

end Submission.Obl.Piccirillo__shearedBandToGrid.MeshHeight
