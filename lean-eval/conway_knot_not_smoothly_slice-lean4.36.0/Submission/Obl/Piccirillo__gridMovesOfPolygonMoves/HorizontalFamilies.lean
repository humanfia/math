import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HorizontalMovie
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HorizontalEvent

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame.HorizontalEvent

open LeanEval.KnotTheory Set

variable {V : Type*} {A B : SliceFrame V} (E : HorizontalEvent A B)

/-- The only repeated value of the boundary ruler occurs at the two
adjacent indices of the horizontal edge. -/
theorem plane_fiber {i j : ℕ} (eq : E.plane i = E.plane j) :
    i = j ∨ (i = E.lower ∧ j = E.lower+1) ∨ (j = E.lower ∧ i = E.lower+1) := by
  have asc {u v : ℕ} (lt : u < v) (same : E.plane u = E.plane v) :
      u = E.lower ∧ v = E.lower+1 := by
    have start : u = E.lower := by
      by_contra ne
      exact ((E.strict u ne).trans_le (E.monotone lt)).ne same
    refine ⟨start, ?_⟩
    by_contra ne
    have step := E.strict (u+1) (by omega)
    exact ((E.monotone (Nat.le_succ u)).trans_lt (step.trans_le (E.monotone (by omega : u+2 ≤ v)))).ne same
  rcases lt_trichotomy i j with lt|eq'|gt
  · exact .inr (.inl (asc lt eq))
  · exact .inl eq'
  · exact .inr (.inr (asc gt eq.symm))

private theorem at_end {v : V}
    (h : A.cycle.level v = E.lower ∨ A.cycle.level v = E.lower+1) :
    v = E.edge ∨ v = A.cycle.next E.edge := by
  rcases E.adjacent with ⟨p,q⟩|⟨p,q⟩ <;> rcases h with h|h
  · exact .inl (E.distinct (h.trans p.symm))
  · exact .inr (E.distinct (h.trans q.symm))
  · exact .inr (E.distinct (h.trans q.symm))
  · exact .inl (E.distinct (h.trans p.symm))

theorem single_plane (v : V) (a : v ≠ E.edge) (b : v ≠ A.cycle.next E.edge)
    (j : ℕ) (h : E.plane j = E.plane (A.cycle.level v)) : j = A.cycle.level v := by
  rcases E.plane_fiber h with same|⟨_,q⟩|⟨q,_⟩
  · exact same
  · exact ((E.at_end (.inr q)).elim a b).elim
  · exact ((E.at_end (.inl q)).elim a b).elim

theorem wall_sloped (v : V) (ne : v ≠ E.edge) :
    E.normal (A.pos (A.cycle.next v)) ≠ E.normal (A.pos v) := by
  rw [← E.at_left, ← E.at_left]
  intro eq
  rcases E.plane_fiber eq with same|pair|pair
  · exact A.cycle.sloped _ same
  all_goals
    have finish : v = A.cycle.next E.edge :=
      (E.at_end (v := v) (by tauto)).resolve_left ne
    rcases E.at_end (v := A.cycle.next v) (by tauto) with back|same
    · exact A.cycle.long E.edge (by simpa [finish] using back)
    · exact ne (A.cycle.next.injective same)

include E in
theorem right_distinct : Function.Injective B.cycle.level := by
  classical
  let s := Equiv.swap E.edge (A.cycle.next E.edge)
  have eq : B.cycle.level = A.cycle.level ∘ s := by
    funext v
    by_cases a : v = E.edge
    · subst v
      simpa [s] using E.swap_start
    by_cases b : v = A.cycle.next E.edge
    · subst v
      simpa [s] using E.swap_end
    simp [s, Equiv.swap_apply_of_ne_of_ne a b, E.fixed v a b]
  rw [eq]
  exact E.distinct.comp s.injective

/-- Read the event from its other regular side. -/
def symm : HorizontalEvent B A where
  next := E.next.symm
  pos := E.pos.symm
  normal := E.normal
  hemisphere_left := E.hemisphere_right
  hemisphere_right := E.hemisphere_left
  plane := E.plane
  monotone := E.monotone
  at_left := E.at_right
  at_right := E.at_left
  edge := E.edge
  lower := E.lower
  contact := E.contact
  strict := E.strict
  adjacent := by
    rw [← E.next, E.swap_start, E.swap_end]
    rcases E.adjacent with ⟨p,q⟩|⟨p,q⟩
    · exact .inr ⟨q,p⟩
    · exact .inl ⟨q,p⟩
  swap_start := by rw [← E.next, E.swap_end]
  swap_end := by rw [← E.next, E.swap_start]
  fixed v a b := (E.fixed v a (by rwa [E.next])).symm
  distinct := E.right_distinct

noncomputable def normalAt (t : unitInterval) : R3 →L[ℝ] ℝ :=
  (1-t.val) • E.normal + t.val • A.normal

noncomputable def heightAt (t : unitInterval) (j : ℕ) : ℝ :=
  (1-t.val) * E.plane j + t.val * A.height j

theorem transverseAt (t : unitInterval) : E.normalAt t depthAxis ≠ 0 := by
  rcases t.property.1.eq_or_lt with z|p
  · have ne : E.normal depthAxis ≠ 0 := fun h => by simpa [h] using E.hemisphere_left
    simpa [normalAt, ← z] using ne
  change (1-t.val) * E.normal depthAxis + t.val * A.normal depthAxis ≠ 0
  rcases mul_pos_iff.mp E.hemisphere_left with h|h
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) h.1.le) (mul_pos p h.2)).ne'
  · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) h.1.le)
      (mul_neg_of_pos_of_neg p h.2)).ne

theorem increasingAt {t : unitInterval} (ht : 0 < t) : StrictMono (E.heightAt t) := by
  intro i j h
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (E.monotone h.le) (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left (A.increasing h) ht)

theorem heightAt_vertex (t : unitInterval) (v : V) :
    E.heightAt t (A.cycle.level v) = E.normalAt t (A.pos v) := by
  simp [heightAt, normalAt, E.at_left, A.at_vertex]

/-- The spatial polygon remains fixed as its slicing direction and ruler
interpolate from the singular configuration to the left regular frame. -/
noncomputable def leftFamily : HorizontalMovie A.cycle E.edge unitInterval where
  frame t := {
    pos := A.pos
    embedded := A.embedded
    normal := E.normalAt t
    transverse := E.transverseAt t
    height := E.heightAt t
    monotone := fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left (E.monotone h) (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left (A.increasing.monotone h) t.property.1)
    at_vertex := E.heightAt_vertex t
    short := by
      rcases E.adjacent with ⟨p,q⟩|⟨p,q⟩ <;> simp [SlicedCycle.width, p, q]
    sloped := by
      intro v ne
      rcases eq_or_lt_of_le (show (0 : unitInterval) ≤ t from t.property.1) with z|ht
      · subst t
        simpa [normalAt] using E.wall_sloped v ne
      · rw [← E.heightAt_vertex, ← E.heightAt_vertex]
        exact (E.increasingAt ht).injective.ne (A.cycle.sloped v)
    single := by
      intro v a b j eq
      rcases eq_or_lt_of_le (show (0 : unitInterval) ≤ t from t.property.1) with z|ht
      · subst t
        exact E.single_plane v a b j (by simpa [heightAt] using eq)
      · exact (E.increasingAt ht).injective eq }
  continuous_pos _ := continuous_const
  continuous_normal := by unfold normalAt; fun_prop
  continuous_height _ := by unfold heightAt; fun_prop

noncomputable def rightFamily : HorizontalMovie B.cycle E.edge unitInterval := E.symm.leftFamily

theorem leftRegular (t : unitInterval) (ht : t ∈ Ioi (0 : unitInterval)) :
    StrictMono (E.leftFamily.frame t).height := E.increasingAt ht

theorem rightRegular (t : unitInterval) (ht : t ∈ Ioi (0 : unitInterval)) :
    StrictMono (E.rightFamily.frame t).height := E.symm.leftRegular t ht

theorem leftEndpoint : ((E.leftFamily.on (Ioi 0) E.leftRegular).frame
    ⟨1, (show (0 : unitInterval) < 1 from zero_lt_one)⟩) = A := by
  apply SliceFrame.ext (A := (E.leftFamily.on (Ioi 0) E.leftRegular).frame _) (B := A) rfl rfl
  · change E.normalAt 1 = _
    simp [normalAt]
  · funext j
    change E.heightAt 1 j = _
    simp [heightAt]

theorem rightEndpoint : ((E.rightFamily.on (Ioi 0) E.rightRegular).frame
    ⟨1, (show (0 : unitInterval) < 1 from zero_lt_one)⟩) = B := E.symm.leftEndpoint

theorem leftWallNormal : (E.leftFamily.frame 0).normal = E.normal := by
  change E.normalAt 0 = _
  simp [normalAt]

theorem leftWallHeight : (E.leftFamily.frame 0).height = E.plane := by
  funext j
  change E.heightAt 0 j = _
  simp [heightAt]

theorem rightWallNormal : (E.rightFamily.frame 0).normal = E.normal := E.symm.leftWallNormal

theorem rightWallHeight : (E.rightFamily.frame 0).height = E.plane := E.symm.leftWallHeight

theorem wallGeometry : (E.leftFamily.frame 0).geometry = (E.rightFamily.frame 0).geometry := by
  unfold HorizontalFrame.geometry
  rw [CutGeometry.mk.injEq]
  exact ⟨E.next, E.pos, E.leftWallNormal.trans E.rightWallNormal.symm⟩

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame.HorizontalEvent
