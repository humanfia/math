-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/ReplayReader.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.FaceComparison
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplaySemanticDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open SemanticDisk ColorBundle
noncomputable section

private theorem vertex_replay (v : ℕ) :
    readVertex v = ⟨(DiskReplay.readVertex v).matching,(DiskReplay.readVertex v).hom,
      (DiskReplay.readVertex v).quantum⟩ := by
  by_cases h : v = 0 <;> simp [readVertex,DiskReplay.readVertex,h] <;> rfl

theorem data_replay (t : DiskReplay.Table) : (DiskTable.fromReplay t).disk = ReplaySemanticDisk.data t := by
  change Disk.mk _ _ _ _ = Disk.mk _ _ _ _
  congr 1
  · funext i
    exact vertex_replay _
  · funext i
    exact readIncoming_replay _

private theorem entries_congr {n a b : ℕ} (j : ℕ) (φ : Fin n → Bool) (xs : List Term)
    (f g : SemanticDisk.Character n) (h : ∀ d, f a b d φ = g a b d φ) :
    entries f a b j φ xs = entries g a b j φ xs := by
  unfold entries terms
  congr 1
  apply List.map_congr_left
  intro t _
  rw [h]

/-- On all compatible fibers of a checked table the two definitions of a
dotted disk give identical maps, including the marked row. -/
theorem read_replay (t : SemanticDisk.Table)
    (known : ℕ → Prop)
    (vertex : ∀ x : Site t, known (t.data.vertex x.val.val).matching)
    (mark : known t.data.oriented)
    (faces : ∀ a b, known a → known b → faceCheck t.width a b = true)
    (bound : ∀ a, known a → ∀ j : Fin t.width, mate a j < t.width) :
    readWith t (ReplaySemanticDisk.character t.width) = SemanticDisk.read t := by
  have same {a b : ℕ} (ha : known a) (hb : known b) {φ : Fin t.width → Bool}
      (fa : Fits (PortColors.partner a) φ) (fb : Fits (PortColors.partner b) φ)
      (i : ℕ) (xs : List Term) :
      entries (ReplaySemanticDisk.character _) a b i φ xs =
        entries (dotCharacter _) a b i φ xs :=
    entries_congr i φ xs _ _ (fun d => replay_value (faces _ _ ha hb) d φ (bound _ ha) (bound _ hb) fa fb)
  change Marked.mk _ _ = Marked.mk _ _
  congr 1
  · funext φ j i
    exact same (vertex i.val) (vertex j.val) i.property j.property _ _
  · funext φ j i
    exact same (vertex i.val) mark i.property j.property _ _

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
