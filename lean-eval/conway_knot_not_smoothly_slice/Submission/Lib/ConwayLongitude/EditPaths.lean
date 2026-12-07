-- Adapted from: here:o059
import Submission.Lib.ConwayKirbyCompact.MarkedEdits
import Submission.Lib.KirbySplice

namespace Submission.Lib.ConwayLongitude

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice
open Submission.Lib.KirbyMovieChecks Submission.Lib.ConwayKirbyCompact

abbrev Edits := Relation.ReflTransGen (fun d e : Diagram => Edit d e ∧ e.Valid)

theorem blue_adjust_of_section {r g p q : Loop} (hd : (Diagram.mk r p g).Valid)
    (hs : MovieSection (edges r ++ edges g) p q) : Adjust r g p q := by
  have hm := hs hd.2.1
  clear hs
  rw [edge_carrier_union] at hm
  have aux : (Diagram.mk r q g).Valid ∧ Adjust r g p q := by
    induction hm with
    | refl => exact ⟨hd, .refl⟩
    | tail _ h ih =>
      have mv : MovieSection (edges r ++ edges g) _ _ := fun _ => .single
        ⟨edge_carrier_union r g ▸ h.1, h.2⟩
      have hv := (marked_blue_movie ih.1 mv).1
      exact ⟨hv, .tail ih.2 ⟨h.1,hv⟩⟩
  exact aux.2

theorem edits_of_blue_adjust {r g p q : Loop} (h : Adjust r g p q) :
    Edits ⟨r,p,g⟩ ⟨r,q,g⟩ := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact .tail ih ⟨.blue he.1,he.2⟩

end Submission.Lib.ConwayLongitude
