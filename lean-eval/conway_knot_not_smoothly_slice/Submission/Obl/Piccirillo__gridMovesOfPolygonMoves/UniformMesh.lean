import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SpatialTracks

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set

namespace HeightRuler

variable {V : Type*} {M : CycleMovie V} (r : HeightRuler M)

/-- Subdivide each directed coarse segment into exactly `N` edges. -/
def mesh (N : ℕ+) : SlicedCycle r.cycle.Node where
  next := r.cycle.perm
  long := r.cycle.perm_long
  level e := r.ordinal e * N.val
  sloped e := by
    have h := r.cycle.slice_step e
    simp only [r.slice_eq_ordinal] at h
    exact fun eq => by
      have bad := Nat.eq_of_mul_eq_mul_right N.2 eq
      omega

private theorem adjacent_ord (e : r.cycle.Node) :
    (r.rises e ∧ r.ordinal (r.cycle.perm e)=r.ordinal e+1) ∨
    (¬ r.rises e ∧ r.ordinal e=r.ordinal (r.cycle.perm e)+1) := by
  have h := r.cycle.slice_step e
  simp only [r.slice_eq_ordinal] at h
  unfold rises
  omega

theorem mesh_width (N : ℕ+) (e : r.cycle.Node) : (r.mesh N).width e = N.val := by
  rcases r.adjacent_ord e with ⟨_,up⟩ | ⟨_,down⟩
  · simp [mesh,SlicedCycle.width,up,Nat.add_mul]
  · simp [mesh,SlicedCycle.width,down,Nat.add_mul]

/-- The fine-slice index of fraction `k/N` of a directed coarse segment. -/
noncomputable def meshIndex (N : ℕ+) (e : r.cycle.Node) (k : ℕ) : ℤ :=
  r.tracks.band e * N.val + (if r.rises e then (k:ℤ) else (N.val:ℤ)-k)

theorem mesh_slice (N : ℕ+) (p : (r.mesh N).Node) :
    (r.mesh N).slice p = r.meshIndex N p.1 p.2.val := by
  rcases r.adjacent_ord p.1 with ⟨up,o⟩ | ⟨down,o⟩
  · simp [SlicedCycle.slice,meshIndex,tracks,lowNode,mesh,up,o,Nat.add_mul]
  · simp [SlicedCycle.slice,meshIndex,tracks,lowNode,mesh,down,o,Nat.add_mul]
    ring

theorem mesh_slice_next (N : ℕ+) (p : (r.mesh N).Node) :
    (r.mesh N).slice ((r.mesh N).perm p) = r.meshIndex N p.1 (p.2.val+1) := by
  change (r.mesh N).slice ((r.mesh N).advance p) = _
  by_cases inside : p.2.val+1 < (r.mesh N).width p.1
  · rw [(r.mesh N).advance_inside inside,r.mesh_slice]
  · rw [(r.mesh N).advance_end inside,(r.mesh N).start_slice]
    have bound := p.2.isLt
    have width := r.mesh_width N p.1
    rw [show p.2.val+1=N.val by omega]
    change ((r.ordinal (r.cycle.perm p.1)*N.val:ℕ):ℤ) = _
    rcases r.adjacent_ord p.1 with ⟨up,o⟩ | ⟨down,_⟩
    · simp [meshIndex,tracks,lowNode,up,o,Nat.add_mul]
    · simp [meshIndex,tracks,lowNode,down]

def meshBand (N : ℕ+) (j : ℤ) : ℤ := j / N.val

noncomputable def meshClock (N : ℕ+) (b j : ℤ) : unitInterval :=
  projIcc 0 1 zero_le_one (((j-b*N.val : ℤ):ℝ)/N.val)

private theorem clock_offset (N : ℕ+) (b k : ℤ) (hk : k ∈ Icc 0 (N.val:ℤ)) :
    (meshClock N b (b*N.val + k)).val = (k:ℝ)/N.val := by
  have hn : 0 < (N.val : ℝ) := by exact_mod_cast N.2
  have h : (k:ℝ)/N.val ∈ Icc 0 1 := ⟨div_nonneg (by exact_mod_cast hk.1) hn.le,
    (div_le_one hn).mpr (by exact_mod_cast hk.2)⟩
  simp only [meshClock,add_sub_cancel_left,projIcc_of_mem _ h]

theorem mesh_band_index (N : ℕ+) (e : r.cycle.Node) {k : ℕ} (hk : k<N.val) :
    meshBand N (min (r.meshIndex N e k) (r.meshIndex N e (k+1))) = r.tracks.band e := by
  have ne : (N.val:ℤ) ≠ 0 := by exact_mod_cast N.2.ne'
  have div (x : ℤ) (hx : 0 ≤ x) (hn : x < (N.val:ℤ)) :
      meshBand N (r.tracks.band e * N.val + x) = r.tracks.band e := by
    rw [meshBand,add_comm,Int.add_mul_ediv_right _ _ ne,Int.ediv_eq_zero_of_lt hx hn,zero_add]
  by_cases up : r.rises e
  · simp only [meshIndex,up,ite_true,Nat.cast_add_one,min_eq_left (by omega : r.tracks.band e*N.val+(k:ℤ) ≤ r.tracks.band e*N.val+((k:ℤ)+1))]
    exact div (k:ℤ) (by omega) (by exact_mod_cast hk)
  · simp only [meshIndex,up,ite_false,Nat.cast_add_one]
    rw [min_eq_right (by omega)]
    exact div _ (by omega) (by omega)

private theorem mesh_clock_index (N : ℕ+) (e : r.cycle.Node) {k : ℕ} (hk : k≤N.val) :
    (meshClock N (r.tracks.band e) (r.meshIndex N e k)).val =
      if r.rises e then (k:ℝ)/N.val else ((N.val:ℝ)-k)/N.val := by
  by_cases h : r.rises e
  · simp only [meshIndex,h,ite_true,clock_offset N _ (k:ℤ) ⟨by omega,by omega⟩,Int.cast_natCast]
  · simp only [meshIndex,h,ite_false,clock_offset N _ ((N.val:ℤ)-k) ⟨by omega,by omega⟩,Int.cast_sub,Int.cast_natCast]

theorem mesh_on_track (N : ℕ+) (e : r.cycle.Node) (t : unitInterval) {k : ℕ} (hk : k≤N.val) :
    screen (r.subedge t e ((k:ℝ)/N.val)) =
      r.tracks.atHeight e t (meshClock N (r.tracks.band e) (r.meshIndex N e k)) := by
  rw [r.track_screen,r.onTrack_subedge,r.mesh_clock_index N e hk]
  congr 2
  by_cases up : r.rises e <;> simp [directedTime,up]
  field_simp [(by exact_mod_cast N.2.ne' : (N.val:ℝ)≠0)]
  ring

theorem mesh_clock_dist (N : ℕ+) (e : r.cycle.Node) {k : ℕ} (hk : k<N.val) :
    dist (meshClock N (r.tracks.band e) (r.meshIndex N e k))
      (meshClock N (r.tracks.band e) (r.meshIndex N e (k+1))) = 1/(N.val:ℝ) := by
  rw [Subtype.dist_eq,Real.dist_eq,r.mesh_clock_index N e hk.le,r.mesh_clock_index N e hk]
  have hn : (0:ℝ) < N.val := by exact_mod_cast N.2
  by_cases up : r.rises e
  · simp only [up,ite_true,Nat.cast_add_one]
    rw [← sub_div,show (k:ℝ)-(k+1) = -1 by ring,abs_div,abs_neg,abs_one,abs_of_pos hn]
  · simp only [up,ite_false,Nat.cast_add_one]
    rw [← sub_div,show (N.val:ℝ)-k-(N.val-(k+1)) = 1 by ring,abs_div,abs_one,abs_of_pos hn]

end HeightRuler

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
