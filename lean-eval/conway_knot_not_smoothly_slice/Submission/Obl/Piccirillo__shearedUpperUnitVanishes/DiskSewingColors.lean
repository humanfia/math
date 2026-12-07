-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSewingColors.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorLaws

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SewingColors

open DiskValue

/-- The exposed ports and either end of each seam account for every disk port. -/
def Covers (l : Layout) : Prop :=
  ∀ i < l.size, i ∈ l.outerPorts ∨ ∃ e ∈ l.seams, e.1 = i ∨ e.2 = i

private def covers (l : Layout) : Bool :=
  (List.range l.size).all fun i => l.outerPorts.contains i ||
    l.seams.any fun e => e.1 == i || e.2 == i

/-- A joint side follows the seam identifications. At an exposed port its
selector is either that port or its partner in the exterior matching. -/
structure Boundary (s : Joint.Side) (l : Layout) : Prop where
  covered : Covers l
  bound : ∀ e ∈ l.seams, e.1 < l.size
  seam : ∀ e ∈ l.seams, s.selector.getD e.1 0 = s.selector.getD e.2 0
  outer : ∀ j : Fin l.outerPorts.length,
    s.selector.getD l.outerPorts[j] 0 = j.val ∨
    s.selector.getD l.outerPorts[j] 0 = (partner s.matching j).val

def check (s : Joint.Side) (l : Layout) : Bool :=
  covers l && (l.seams.all fun e => e.1 < l.size && s.selector.getD e.1 0 == s.selector.getD e.2 0) &&
    (List.finRange l.outerPorts.length).all fun j =>
      let h := s.selector.getD l.outerPorts[j] 0
      h == j.val || h == (partner s.matching j).val

theorem check_sound {s : Joint.Side} {l : Layout} (h : check s l = true) : Boundary s l := by
  simp only [check,covers,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
    List.contains_iff_mem,beq_iff_eq,decide_eq_true_eq,List.mem_range] at h
  exact ⟨h.1.1,fun e he => (h.1.2 e he).1,fun e he => (h.1.2 e he).2,fun j => h.2 j (List.mem_finRange j)⟩

private theorem seam_color {s : Joint.Side} {l : Layout} (bound : Boundary s l)
    (φ : Color l.outerPorts.length) (u : ℕ) {e : ℕ × ℕ} (he : e ∈ l.seams) :
    s.color φ u e.1 = s.color φ u e.2 := by simp only [Joint.Side.color,bound.seam e he]

private theorem outer_color {s : Joint.Side} {l : Layout} (bound : Boundary s l)
    {φ : Color l.outerPorts.length} (fit : fits s.matching φ = true) (u : ℕ)
    (i : Fin l.outerPorts.length) : s.color φ u l.outerPorts[i] = φ i := by
  rcases bound.outer i with h|h
  · simp only [Joint.Side.color,h,dite_eq_left i.isLt]
  · simpa only [Joint.Side.color,h,dite_eq_left (partner s.matching i).isLt] using (of_decide_eq_true fit i)

theorem common {A B : Joint.Side} {l : Layout} (ha : Boundary A l) (hb : Boundary B l)
    {φ : Color l.outerPorts.length} (fa : fits A.matching φ = true) (fb : fits B.matching φ = true)
    (u v : ℕ) :
    ((l.seams.map Prod.fst).all (fun i => A.color φ u i == B.color φ v i)) =
      (List.range l.size).all (fun i => A.color φ u i == B.color φ v i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,beq_iff_eq,List.mem_range]
  constructor
  · intro glued i hi
    rcases ha.covered i hi with h|⟨e,he,h|h⟩
    · obtain ⟨j,hj,e⟩ := List.getElem_of_mem h
      subst i
      exact (outer_color ha fa u ⟨j,hj⟩).trans (outer_color hb fb v ⟨j,hj⟩).symm
    · exact h ▸ glued e.1 (List.mem_map_of_mem he)
    · exact h ▸ (seam_color ha φ u he).symm.trans ((glued e.1 (List.mem_map_of_mem he)).trans (seam_color hb φ v he))
  · intro all i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact all _ (ha.bound e he)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SewingColors
