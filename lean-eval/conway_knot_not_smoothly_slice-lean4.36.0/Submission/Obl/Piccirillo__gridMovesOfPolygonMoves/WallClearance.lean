import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WallLines

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap

private theorem sameSide_positive_product (a : ℝ × ℝ) {s t : ℝ} (pos : 0<s*t) (nz : a≠0) :
    sameSide (s • a) (t • a) := by
  have ne : s≠0 := fun h => by simp [h] at pos
  have product (x : ℝ) (hx : x≠0) : 0<(s*x)*(t*x) := by
    simpa only [show (s*x)*(t*x)=(s*t)*x^2 by ring] using mul_pos pos (sq_pos_of_ne_zero hx)
  constructor
  · intro h
    have ax : a.1=0 := (mul_eq_zero.mp h).resolve_left ne
    exact product a.2 (fun ay => nz (Prod.ext ax ay))
  · intro h
    have ay : a.2=0 := (mul_eq_zero.mp h).resolve_left ne
    exact product a.1 (fun ax => nz (Prod.ext ax ay))

namespace WallMovie

variable {V T : Type*} [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] (F : WallMovie V T)

omit [CompactSpace T] [Nonempty T] in
private theorem incident_clear (j : ℕ) (v w site : V) (a : v=site ∨ F.cycle.next v=site)
    (b : w=site ∨ F.cycle.next w=site) (t : T) (u z : unitInterval)
    (nu : F.bandPoint j v t u≠F.bandPoint j w t u) (nz : F.bandPoint j v t z≠F.bandPoint j w t z) :
    sameSide (F.bandPoint j v t u-F.bandPoint j w t u) (F.bandPoint j v t z-F.bandPoint j w t z) := by
  let scale (i : unitInterval) := F.slabHeight j t i-F.vertexHeight t site
  let dir := screen (F.direction v t-F.direction w t)
  have formula (i : unitInterval) : F.bandPoint j v t i-F.bandPoint j w t i=scale i • dir := by
    have one (e : V) (edge : e=site ∨ F.cycle.next e=site) :
        F.onLine e t (F.slabHeight j t i)=F.point t site+scale i • F.direction e t := by
      rcases edge with h|h
      · simpa only [scale,← h] using F.onLine_origin e t (F.slabHeight j t i)
      · simpa only [scale,← h] using F.onLine_end e t (F.slabHeight j t i)
    simp only [bandPoint,one v a,one w b,map_add,map_smul,add_sub_add_left_eq_sub,dir,map_sub,smul_sub]
  have du := sub_ne_zero.mpr nu
  have dz := sub_ne_zero.mpr nz
  rw [formula u] at du
  rw [formula z] at dz
  rw [formula u,formula z]
  have x : scale u≠0 := fun eq => du (by rw [eq,zero_smul])
  have y : scale z≠0 := fun eq => dz (by rw [eq,zero_smul])
  apply sameSide_positive_product dir _ (fun eq => du (by rw [eq,smul_zero]))
  by_cases below : F.cycle.level site≤j
  · have positive (i : unitInterval) : 0 ≤ scale i :=
      sub_nonneg.mpr ((F.monotone t below).trans (F.slabHeight_bounds j t i).1)
    exact mul_pos (lt_of_le_of_ne (positive _) x.symm) (lt_of_le_of_ne (positive _) y.symm)
  · have negative (i : unitInterval) : scale i ≤ 0 :=
      sub_nonpos.mpr ((F.slabHeight_bounds j t i).2.trans (F.monotone t (by omega)))
    exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (negative _) x) (lt_of_le_of_ne (negative _) y)

/-- A uniform mesh works on a closing slab. For incident edges the difference
is an exact multiple of the height above their common vertex. Other closed
edge pairs are uniformly separated even at the limiting instant. -/
theorem pair_clearance (j : ℕ) (v w : V) (cv : F.covers v j) (cw : F.covers w j) :
    ∃ ε > (0:ℝ), ∀ t u z, dist u z<ε → F.bandPoint j v t u≠F.bandPoint j w t u →
      F.bandPoint j v t z≠F.bandPoint j w t z →
      sameSide (F.bandPoint j v t u-F.bandPoint j w t u) (F.bandPoint j v t z-F.bandPoint j w t z) := by
  by_cases e : v=w
  · subst w
    exact ⟨1,zero_lt_one,fun _ _ _ _ ne _ => (ne rfl).elim⟩
  by_cases l : F.cycle.next v=w
  · exact ⟨1,zero_lt_one,fun t u z _ => F.incident_clear j v w w (.inr l) (.inl rfl) t u z⟩
  by_cases r : F.cycle.next w=v
  · exact ⟨1,zero_lt_one,fun t u z _ => F.incident_clear j v w v (.inl rfl) (.inr r) t u z⟩
  let diff (p : T × unitInterval) := F.bandPoint j v p.1 p.2-F.bandPoint j w p.1 p.2
  have cont : Continuous diff := (F.bandPoint_continuous j v).sub (F.bandPoint_continuous j w)
  have sep (p : T × unitInterval) : diff p≠0 := by
    intro van
    have hit := sub_eq_zero.mp van
    let h := F.slabHeight j p.1 p.2
    have eq := screen_height_ext (F.transverse p.1) hit ((F.onLine_height v p.1 h).trans (F.onLine_height w p.1 h).symm)
    rcases F.incident_of_intersection p.1 v w (F.parameter_mem cv p.1 p.2) (F.parameter_mem cw p.1 p.2) eq with id|id|id
    · exact e id
    · exact l id
    · exact r id
  obtain ⟨ε,pos,clear⟩ := uniform_sameSide diff cont sep
  exact ⟨ε,pos,fun t u z near _ _ => clear (t,u) (t,z) (by simpa using near)⟩

end WallMovie

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
