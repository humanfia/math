import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.WallIndices

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap

namespace HeightRuler

variable {V : Type*} {M : CycleMovie V} (r : HeightRuler M) (N : ℕ+) (t : unitInterval)

/-- The uniformly interpolated physical planes of the actual sampling
algorithm, presented on the original polygon edges. -/
noncomputable def geometry : WallGeometry V where
  next := M.next
  long := M.next_long
  pos := M.point t
  embedded := M.distinct t
  normal := M.height
  transverse := M.transverse
  height := r.meshHeight N
  monotone := interpolatePlanes_mono r.increasing.monotone N
  sloped v := by simpa only [M.stationary t] using M.sloped v

def indices : (r.geometry N t).Indices where
  level v := r.number v*N.val
  represents v := by
    change interpolatePlanes r.height N ((r.number v*N.val:ℕ):ℤ)=M.height (M.point t v)
    rw [Nat.cast_mul,interpolatePlanes_multiple,r.vertex_height,M.stationary t]

/-- The same fine-level cycle as the nested mesh, with one label on the
original edge and one integer point index. Its type is independent of time. -/
def flatCycle : SlicedCycle V where
  next := M.next
  long := M.next_long
  level v := r.number v*N.val
  sloped v eq := r.next_number_ne v (Nat.eq_of_mul_eq_mul_right N.2 eq)

theorem flat_width (v : V) : (r.flatCycle N).width v=r.cycle.width v*N.val := by
  have hn : 0<N.val := N.2
  by_cases up : r.number v<r.number (M.next v) <;>
    simp [flatCycle,SlicedCycle.width,cycle,Nat.mul_lt_mul_right hn,up,Nat.sub_mul]

private theorem block_lt (N : ℕ+) {i j w : ℕ} (hi : i<w) (hj : j<N.val) :
    i*N.val+j<w*N.val := by
  calc
    _ < i*N.val+N.val := Nat.add_lt_add_left hj _
    _ = (i+1)*N.val := (Nat.succ_mul ..).symm
    _ ≤ w*N.val := Nat.mul_le_mul_right _ hi

private theorem block_div_mod (N : ℕ+) (i j : ℕ) (hj : j<N.val) :
    (i*N.val+j)/N.val=i ∧ (i*N.val+j)%N.val=j := by
  have hn : 0<N.val := N.2
  rw [Nat.mul_comm i N.val,Nat.mul_add_div hn,Nat.mul_add_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,add_zero]
  trivial

def flatten (p : (r.mesh N).Node) : (r.flatCycle N).Node :=
  ⟨p.1.1,p.1.2.val*N.val+p.2.val,by rw [r.flat_width]; exact block_lt N p.1.2.isLt (p.2.isLt.trans_eq (r.mesh_width N p.1))⟩

private theorem flatten_injective : Function.Injective (r.flatten N) := by
  rintro ⟨⟨v,i⟩,j⟩ ⟨⟨w,k⟩,l⟩ eq
  obtain rfl : v=w := congrArg Sigma.fst eq
  have h := congrArg (fun p : (r.flatCycle N).Node => p.2.val) eq
  change i.val*N.val+j.val=k.val*N.val+l.val at h
  have left := block_div_mod N i.val j.val (j.isLt.trans_eq (r.mesh_width N ⟨v,i⟩))
  have right := block_div_mod N k.val l.val (l.isLt.trans_eq (r.mesh_width N ⟨v,k⟩))
  obtain rfl : i=k := Fin.ext (left.1.symm.trans ((congrArg (·/N.val) h).trans right.1))
  exact congrArg (Sigma.mk _) (Fin.ext (Nat.add_left_cancel h))

private theorem flatten_surjective : Function.Surjective (r.flatten N) := by
  rintro ⟨v,⟨j,hj⟩⟩
  rw [r.flat_width] at hj
  have hn : 0<N.val := N.2
  let e : r.cycle.Node := ⟨v,j/N.val,(Nat.div_lt_iff_lt_mul hn).mpr hj⟩
  refine ⟨⟨e,j%N.val,by rw [r.mesh_width]; exact Nat.mod_lt _ hn⟩,congrArg (Sigma.mk v) (Fin.ext ?_)⟩
  change j/N.val*N.val+j%N.val=j
  simpa only [Nat.mul_comm N.val] using Nat.div_add_mod j N.val

noncomputable def flatNodes : (r.mesh N).Node ≃ (r.flatCycle N).Node :=
  Equiv.ofBijective (r.flatten N) ⟨r.flatten_injective N,r.flatten_surjective N⟩

theorem flatten_perm (p : (r.mesh N).Node) :
    (r.flatCycle N).perm (r.flatten N p)=r.flatten N ((r.mesh N).perm p) := by
  rcases p with ⟨⟨v,i⟩,j⟩
  let e : r.cycle.Node := ⟨v,i⟩
  let p : (r.mesh N).Node := ⟨e,j⟩
  have hj : j.val<N.val := j.isLt.trans_eq (r.mesh_width N e)
  have hi := i.isLt
  change (r.flatCycle N).advance (r.flatten N p)=r.flatten N ((r.mesh N).advance p)
  by_cases inside : j.val+1<N.val
  · rw [(r.mesh N).advance_inside (by change j.val+1 < (r.mesh N).width e; exact inside.trans_eq (r.mesh_width N e).symm)]
    rw [(r.flatCycle N).advance_inside (by
      change i.val*N.val+j.val+1<(r.flatCycle N).width v
      rw [r.flat_width,add_assoc]
      exact block_lt N hi inside)]
    exact congrArg (Sigma.mk v) (Fin.ext (Nat.add_assoc ..))
  · have closed : j.val+1=N.val := by omega
    have block : i.val*N.val+j.val+1=(i.val+1)*N.val := by rw [add_assoc,closed,Nat.succ_mul]
    rw [(r.mesh N).advance_end (by change ¬j.val+1 < (r.mesh N).width e; exact fun h => inside (h.trans_eq (r.mesh_width N e)))]
    change _=r.flatten N ((r.mesh N).start (r.cycle.advance e))
    by_cases remain : i.val+1<r.cycle.width v
    · rw [r.cycle.advance_inside (p := e) remain]
      rw [(r.flatCycle N).advance_inside (by
        change i.val*N.val+j.val+1<(r.flatCycle N).width v
        rw [r.flat_width,block]
        exact Nat.mul_lt_mul_of_pos_right remain N.2)]
      exact congrArg (Sigma.mk v) (Fin.ext (by change i.val*N.val+j.val+1=(i.val+1)*N.val+0; omega))
    · rw [r.cycle.advance_end (p := e) remain,(r.flatCycle N).advance_end (by
        change ¬i.val*N.val+j.val+1<(r.flatCycle N).width v
        rw [r.flat_width,block,show i.val+1=r.cycle.width v by omega]
        omega)]
      apply congrArg (Sigma.mk (M.next v))
      exact Fin.ext (by change 0=0*N.val+0; simp)

theorem flatten_slice (p : (r.mesh N).Node) : (r.flatCycle N).slice (r.flatten N p)=(r.mesh N).slice p := by
  let e := p.1
  have step := r.cycle.directed_slice_step e
  change r.cycle.slice (r.cycle.perm e)=if r.number e.1<r.number (M.next e.1) then
    r.cycle.slice e+1 else r.cycle.slice e-1 at step
  rw [r.slice_eq_ordinal,r.slice_eq_ordinal] at step
  have hn : 0<N.val := N.2
  by_cases up : r.number e.1<r.number (M.next e.1)
  · rw [ite_eq_left up] at step
    have plus : r.ordinal e<r.ordinal (r.cycle.perm e) := by omega
    change (if r.number e.1*N.val < r.number (M.next e.1)*N.val then _ else _)=
      (if r.ordinal e*N.val < r.ordinal (r.cycle.perm e)*N.val then _ else _)
    rw [ite_eq_left (Nat.mul_lt_mul_of_pos_right up hn),ite_eq_left (Nat.mul_lt_mul_of_pos_right plus hn)]
    change ((r.number e.1*N.val:ℕ):ℤ)+(e.2.val*N.val+p.2.val:ℕ)=((r.ordinal e*N.val:ℕ):ℤ)+p.2.val
    rw [ordinal,ite_eq_left up]
    push_cast
    ring
  · rw [ite_eq_right up] at step
    have minus : ¬r.ordinal e<r.ordinal (r.cycle.perm e) := by omega
    change (if r.number e.1*N.val < r.number (M.next e.1)*N.val then _ else _)=
      (if r.ordinal e*N.val < r.ordinal (r.cycle.perm e)*N.val then _ else _)
    rw [ite_eq_right (mt (Nat.mul_lt_mul_right hn).mp up),ite_eq_right (mt (Nat.mul_lt_mul_right hn).mp minus)]
    change ((r.number e.1*N.val:ℕ):ℤ)-(e.2.val*N.val+p.2.val:ℕ)=((r.ordinal e*N.val:ℕ):ℤ)-p.2.val
    have bound := e.2.isLt
    simp [SlicedCycle.width,cycle,up] at bound
    rw [ordinal,ite_eq_right up]
    push_cast [Nat.cast_sub (by omega : e.2.val≤r.number e.1)]
    ring

/-- The original grid-reading algorithm, before changing its vertex labels. -/
noncomputable def meshChart : SectionChart r.cycle.Node := ⟨r.mesh N,r.meshPoint N t⟩

theorem flatten_point (p : (r.mesh N).Node) :
    (r.indices N t).chart.point (r.flatten N p)=r.meshPoint N t p := by
  let a := r.indices N t
  let q : a.cycle.Node := r.flatten N p
  have hk : p.2.val<N.val := p.2.isLt.trans_eq (r.mesh_width N p.1)
  obtain ⟨s,onEdge⟩ := r.subedge_on_edge t p.1 ((p.2.val:ℝ)/N.val)
  have lev : M.height (M.edge t p.1.1 s)=r.meshHeight N ((r.flatCycle N).slice (r.flatten N p)) := by
    rw [← onEdge,r.height_mesh_edge N t p.1 hk.le,r.flatten_slice,r.mesh_slice]
  have event := a.frame.point_of_height q s lev
  change screen (a.frame.sectionPoint q)=screen (r.subedge t p.1 ((p.2.val:ℝ)/N.val))
  rw [onEdge]
  exact congrArg screen event

/-- Both subdivision schemes give exactly the same grids, even at ties. -/
noncomputable def flatEquiv : ChartEquiv (r.meshChart N t) (r.indices N t).chart where
  nodes := r.flatNodes N
  perm := r.flatten_perm N
  slice := r.flatten_slice N
  point := r.flatten_point N t

theorem flat_reading [Fintype V] [Nonempty V] (b : Bool) :
    (r.indices N t).chart.reads b (r.grid N t b) :=
  ((r.flatEquiv N t).reads_iff b _).mp (r.rankedAt N t b)

end HeightRuler

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
