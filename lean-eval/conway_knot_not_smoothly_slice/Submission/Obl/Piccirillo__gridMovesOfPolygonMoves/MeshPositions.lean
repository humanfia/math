import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.UniformMesh
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.PlaneInterpolation

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set AffineMap

namespace HeightRuler

variable {V : Type*} {M : CycleMovie V} (r : HeightRuler M)

/-- Actual height of a fine section, obtained by interpolating between the
two adjacent coarse sections. -/
noncomputable def meshHeight (N : ℕ+) : ℤ → ℝ := interpolatePlanes r.height N

theorem meshHeight_offset (N : ℕ+) (b k : ℕ) (hk : k ≤ N.val) :
    r.meshHeight N ((b:ℤ)*N.val+k) =
      (1-(k:ℝ)/N.val)*r.height b + ((k:ℝ)/N.val)*r.height (b+1) :=
  interpolatePlanes_offset r.height N b k hk

theorem interpolate_meshIndex (h : ℕ → ℝ) (N : ℕ+) (e : r.cycle.Node) {k : ℕ} (hk : k≤N.val) :
    (1-(k:ℝ)/N.val)*h (r.ordinal e)+((k:ℝ)/N.val)*h (r.ordinal (r.cycle.perm e))=
      interpolatePlanes h N (r.meshIndex N e k) := by
  by_cases up : r.rises e
  · have o := r.high_ordinal e
    simp [highNode,lowNode,up] at o
    simp [meshIndex,tracks,lowNode,interpolatePlanes_offset h N _ _ hk,o]
  · have o := r.high_ordinal e
    simp [highNode,lowNode,up] at o
    simp only [meshIndex,tracks,lowNode,up,ite_false,← Nat.cast_sub hk]
    rw [interpolatePlanes_offset h _ _ _ (Nat.sub_le _ _),o,Nat.cast_sub hk]
    field_simp [(by exact_mod_cast N.2.ne' : (N.val:ℝ) ≠ 0)]
    ring

theorem height_mesh_edge (N : ℕ+) (t : unitInterval) (e : r.cycle.Node) {k : ℕ} (hk : k≤N.val) :
    M.height (r.subedge t e ((k:ℝ)/N.val)) = r.meshHeight N (r.meshIndex N e k) := by
  rw [subedge,lineMap_apply_module,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    r.height_sample,r.height_sample]
  exact r.interpolate_meshIndex r.height N e hk

noncomputable def meshPoint (N : ℕ+) (t : unitInterval) (p : (r.mesh N).Node) : ℝ × ℝ :=
  screen (r.subedge t p.1 ((p.2.val:ℝ)/N.val))

theorem continuous_meshPoint (N : ℕ+) (p : (r.mesh N).Node) :
    Continuous (fun t => r.meshPoint N t p) := by
  apply screen.continuous.comp
  simp only [subedge,lineMap_apply_module]
  apply Continuous.add
  · exact (continuous_const (y := 1-(p.2.val:ℝ)/N.val)).smul (r.continuous_sample p.1)
  · exact (continuous_const (y := (p.2.val:ℝ)/N.val)).smul (r.continuous_sample (r.cycle.perm p.1))

private theorem index_lt (N : ℕ+) (p : (r.mesh N).Node) : p.2.val < N.val :=
  p.2.isLt.trans_eq (r.mesh_width N p.1)

theorem meshPoint_same_slice (N : ℕ+) (t : unitInterval) {p q : (r.mesh N).Node}
    (slice : (r.mesh N).slice p = (r.mesh N).slice q) (eq : r.meshPoint N t p = r.meshPoint N t q) : p=q := by
  rw [r.mesh_slice,r.mesh_slice] at slice
  have position := screen_height_ext M.transverse eq
    ((r.height_mesh_edge N t p.1 (r.index_lt N p).le).trans
      ((congrArg (r.meshHeight N) slice).trans (r.height_mesh_edge N t q.1 (r.index_lt N q).le).symm))
  let time (x : (r.mesh N).Node) : Ico (0:ℝ) 1 :=
    ⟨(x.2.val:ℝ)/N.val,div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_lt_one (by exact_mod_cast N.2)).mpr (by exact_mod_cast r.index_lt N x)⟩
  have both : (p.1,time p) = (q.1,time q) :=
    r.subedge_injective t (a₁ := (p.1,time p)) (a₂ := (q.1,time q)) position
  have he := congrArg Prod.fst both
  have moments := congrArg (fun u : r.cycle.Node × Ico (0:ℝ) 1 => u.2.val) both
  have phase : p.2.val = q.2.val := by
    exact_mod_cast (div_left_inj₀ (by exact_mod_cast N.2.ne' : (N.val:ℝ)≠0)).mp moments
  rcases p with ⟨u,i⟩
  rcases q with ⟨v,j⟩
  change u=v at he
  subst v
  exact congrArg (Sigma.mk u) (Fin.ext phase)

theorem meshPoint_next (N : ℕ+) (p : (r.mesh N).Node) (t : unitInterval) :
    r.meshPoint N t ((r.mesh N).perm p) = screen (r.subedge t p.1 ((p.2.val+1:ℝ)/N.val)) := by
  change r.meshPoint N t ((r.mesh N).advance p) = _
  by_cases inside : p.2.val+1 < (r.mesh N).width p.1
  · rw [(r.mesh N).advance_inside inside]
    simp [meshPoint]
  · rw [(r.mesh N).advance_end inside]
    have width := r.mesh_width N p.1
    have bound := p.2.isLt
    have last : (p.2.val:ℝ)+1 = N.val := by exact_mod_cast (show p.2.val+1=N.val by omega)
    simp [last,meshPoint,SlicedCycle.start,subedge,mesh,(by exact_mod_cast N.2.ne' : (N.val:ℝ) ≠ 0)]

/-- Each neighboring pair of fine samples is read on a single coarse track
at clocks exactly `1/N` apart. -/
theorem mesh_segment (N : ℕ+) (p : (r.mesh N).Node) :
    let q := (r.mesh N).perm p
    let i := (r.mesh N).slice p
    let j := (r.mesh N).slice q
    let b := r.tracks.band p.1
    b = meshBand N (min i j) ∧
    (∀ t, r.meshPoint N t p = r.tracks.atHeight p.1 t (meshClock N b i)) ∧
    (∀ t, r.meshPoint N t q = r.tracks.atHeight p.1 t (meshClock N b j)) ∧
    dist (meshClock N b i) (meshClock N b j) = 1/(N.val:ℝ) := by
  dsimp only
  rw [r.mesh_slice_next,r.mesh_slice]
  have hk := r.index_lt N p
  refine ⟨(r.mesh_band_index N p.1 hk).symm,fun t => r.mesh_on_track N p.1 t hk.le,?_,
    r.mesh_clock_dist N p.1 hk⟩
  intro t
  rw [r.meshPoint_next]
  simpa only [Nat.cast_add_one] using r.mesh_on_track N p.1 t (show p.2.val+1 ≤ N.val from hk)

end HeightRuler

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
