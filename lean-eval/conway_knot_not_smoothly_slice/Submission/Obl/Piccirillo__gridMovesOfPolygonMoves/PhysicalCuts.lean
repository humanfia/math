import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.EdgeLocations
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.MeshPositions

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set AffineMap LeanEval.KnotTheory

/-- A directed embedded polygon together with a height functional. -/
structure CutGeometry (V : Type*) where
  next : Equiv.Perm V
  pos : V → R3
  embedded : Function.Injective (fun z : V × Ico (0:ℝ) 1 => lineMap (pos z.1) (pos (next z.1)) z.2.val)
  normal : R3 →L[ℝ] ℝ
  transverse : normal depthAxis≠0

namespace CutGeometry

variable {V : Type*} (F : CutGeometry V)

noncomputable abbrev edge (v : V) (s : ℝ) := lineMap (F.pos v) (F.pos (F.next v)) s
abbrev altitude (v : V) := F.normal (F.pos v)

/-- Closed polygon edges intersect at a common endpoint, with the terminal
parameter on one and the initial parameter on the other. -/
theorem closed_incidence {e f : V} {s t : ℝ} (hs : s∈Icc 0 1) (ht : t∈Icc 0 1)
    (eq : F.edge e s=F.edge f t) :
    e=f ∨ (F.next e=f ∧ s=1 ∧ t=0) ∨ (F.next f=e ∧ t=1 ∧ s=0) := by
  let loc (v : V) (s : Icc (0:ℝ) 1) : V × Ico (0:ℝ) 1 :=
    if h : s.val=1 then (F.next v,⟨0,by norm_num⟩) else (v,⟨s.val,s.property.1,lt_of_le_of_ne s.property.2 h⟩)
  have hit (v : V) (s : Icc (0:ℝ) 1) : F.edge (loc v s).1 (loc v s).2.val=F.edge v s.val := by
    by_cases h : s.val=1
    · simp only [edge,loc,dite_eq_left h,h,lineMap_apply_zero,lineMap_apply_one]
    · simp only [edge,loc,dite_eq_right h]
  have same := F.embedded ((hit e ⟨s,hs⟩).trans (eq.trans (hit f ⟨t,ht⟩).symm))
  have x := congrArg Prod.fst same
  have y := congrArg (fun z : V × Ico (0:ℝ) 1 => z.2.val) same
  by_cases a : s=1 <;> by_cases b : t=1 <;> simp only [loc,a,b,dite_true,dite_false] at x y
  · exact .inl (F.next.injective x)
  · exact .inr (.inl ⟨x,a,y.symm⟩)
  · exact .inr (.inr ⟨x.symm,b,y⟩)
  · exact .inl x

/-- Ownership of a real-valued formal section, including its directed
initial endpoint and excluding its directed final endpoint. -/
def owns (levels : V → ℕ) (e : V) (z : ℝ) : Prop :=
  ((levels e:ℝ)≤z ∧ z<levels (F.next e)) ∨ ((levels (F.next e):ℝ)<z ∧ z≤levels e)

theorem excludes_terminal {levels : V → ℕ} {e : V} {z : ℝ} (own : F.owns levels e z) :
    z≠(levels (F.next e):ℝ) := own.elim (fun h => h.2.ne) (fun h => h.1.ne')

/-- A physical edge point at simultaneous formal and physical heights. Along
the exceptional horizontal edge the formal height gives its actual clock. -/
structure Cut (levels : V → ℕ) (flat : V) (z height : ℝ) where
  origin : V
  clock : ℝ
  bound : clock∈Icc 0 1
  owns : F.owns levels origin z
  at_height : F.normal (F.edge origin clock)=height
  on_flat : origin=flat → z=(1-clock)*(levels origin:ℝ)+clock*(levels (F.next origin):ℝ)

namespace Cut

variable {F} {levels : V → ℕ} {flat : V} {z height : ℝ}
  (p q : F.Cut levels flat z height)

noncomputable abbrev point := F.edge p.origin p.clock

/-- Coincident transverse positions on the same formal section can only
belong to one edge. The two horizontal endpoints may share a physical height
across several indices; all other vertex heights have their own index. -/
theorem same_origin (single : ∀ v, v≠flat → v≠F.next flat → F.altitude v=height → z=levels v)
    (eq : screen p.point=screen q.point) : p.origin=q.origin := by
  have hit := screen_height_ext F.transverse eq (p.at_height.trans q.at_height.symm)
  have impossible (p q : F.Cut levels flat z height) (adj : F.next p.origin=q.origin)
      (u : p.clock=1) (v : q.clock=0) : False := by
    apply F.excludes_terminal p.owns
    by_cases a : p.origin=flat
    · simpa only [u,sub_self,zero_mul,one_mul,zero_add] using p.on_flat a
    by_cases b : q.origin=flat
    · rw [adj]
      simpa only [v,sub_zero,one_mul,zero_mul,add_zero] using q.on_flat b
    rw [adj]
    apply single q.origin b (fun id => a (F.next.injective (adj.trans id)))
    simpa only [edge,v,lineMap_apply_zero,altitude] using q.at_height
  rcases F.closed_incidence p.bound q.bound hit with e|⟨adj,u,v⟩|⟨adj,u,v⟩
  · exact e
  · exact (impossible p q adj u v).elim
  · exact (impossible q p adj u v).elim

theorem same_origin_of_heights {z' h' : ℝ} (r : F.Cut levels flat z' h') (plane : z=z') (lev : height=h')
    (single : ∀ v, v≠flat → v≠F.next flat → F.altitude v=height → z=levels v)
    (eq : screen p.point=screen r.point) : p.origin=r.origin := by
  subst z'
  subst h'
  exact p.same_origin r single eq

end Cut
end CutGeometry

/-- At a vertex with unique physical height, linear interpolation in an
adjacent interval reaches that height precisely at the vertex index. -/
theorem unique_interpolated_height (h : ℕ → ℝ) (mono : Monotone h) {k j : ℕ}
    (unique : ∀ i, h i=h k → i=k) (s : unitInterval)
    (hit : (1-s.val)*h j+s.val*h (j+1)=h k) : (j:ℝ)+s.val=k := by
  have lo := mono (Nat.le_succ j)
  by_cases t0 : s.val=0
  · have jk := unique j (by simpa [t0] using hit)
    simp [t0,jk]
  by_cases t1 : s.val=1
  · have jk := unique (j+1) (by simpa [t1] using hit)
    exact_mod_cast (show (j:ℝ)+s.val=(k:ℝ) by rw [t1,←jk]; push_cast; rfl)
  by_cases id : h j=h (j+1)
  · rw [←id] at hit
    have height : h j=h k := by linarith only [hit]
    have x := unique j height
    have y := unique (j+1) (id.symm.trans height)
    omega
  have gap := sub_pos.mpr (lt_of_le_of_ne lo id)
  have s0 := lt_of_le_of_ne s.property.1 (Ne.symm t0)
  have s1 := sub_pos.mpr (lt_of_le_of_ne s.property.2 t1)
  have low : h j<h k := by nlinarith [mul_pos gap s0]
  have high : h k<h (j+1) := by nlinarith [mul_pos gap s1]
  have := mono.reflect_lt low
  have := mono.reflect_lt high
  omega

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
