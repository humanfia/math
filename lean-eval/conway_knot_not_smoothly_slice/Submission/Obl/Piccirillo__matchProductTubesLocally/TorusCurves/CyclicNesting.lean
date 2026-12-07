-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/CyclicNesting.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicDisks

/-! Radial order and growth of the disks of a lifted torus circle. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicPlane

open Set Metric Function Topology Bornology Real Submission.Lib.SquareTubeGeometry

private theorem compare_plane_disks (p q : Plane ≃ₜ Plane)
    (common : (p '' closedBall 0 1 ∩ q '' closedBall 0 1).Nonempty)
    (dis : Disjoint (frontier (p '' closedBall 0 1)) (frontier (q '' closedBall 0 1))) :
    p '' closedBall 0 1 ⊆ interior (q '' closedBall 0 1) ∨
      q '' closedBall 0 1 ⊆ interior (p '' closedBall 0 1) := by
  let : ConnectedSpace Square :=
    Submission.Lib.RoundTubeGeometry.squareAngle.connectedSpace_iff.mpr inferInstance
  have exterior := preconnected_disk_exterior (p : C(Plane,Plane)) p.isOpenMap
    (fun x => ⟨univ,isOpen_univ,mem_univ x,p.injective.injOn⟩) p.injective.injOn
  have rim : IsPreconnected (frontier (q '' closedBall 0 1)) := by
    rw [←q.image_frontier,frontier_closedBall _ one_ne_zero,image_eq_range]
    exact isPreconnected_range (q.continuous.comp continuous_subtype_val)
  apply nested_of_disjoint_frontiers ((isConnected_closedBall zero_le_one).isPreconnected.image p
    p.continuous.continuousOn) exterior rim dis common
  by_contra h
  have eq : p '' closedBall 0 1 ∪ q '' closedBall 0 1 = univ :=
    compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp h)
  exact NormedSpace.unbounded_univ ℝ Plane (eq ▸
    (((isCompact_closedBall _ _).image p.continuous).union ((isCompact_closedBall _ _).image q.continuous)).isBounded)

theorem scale_strictMono : StrictMono scale := by
  intro i j h
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (by positivity)

theorem scale_zero : scale 0 = 1 := by simp [scale]

theorem exists_large_scale (a : ℝ) : ∃ k : ℕ, a < scale k := by
  obtain ⟨k,hk⟩ := exists_nat_gt a
  refine ⟨k,hk.trans_le ?_⟩
  have grow := Real.add_one_le_exp ((k:ℝ)*(2*π))
  have init : (k:ℝ) ≤ (k:ℝ)*(2*π) := le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three])
  simpa only [scale,Int.cast_natCast] using (show (k:ℝ) ≤ Real.exp ((k:ℝ)*(2*π)) by linarith)

namespace LiftedDisk

variable {f h : C(Square,Torus)}

theorem compare (d : LiftedDisk f) (e : LiftedDisk h) (i j : ℤ)
    (dis : Disjoint (frontier (d.region i)) (frontier (e.region j))) :
    d.region i ⊆ interior (e.region j) ∨ e.region j ⊆ interior (d.region i) :=
  compare_plane_disks _ _ ⟨0,interior_subset (d.center_region i),interior_subset (e.center_region j)⟩ dis

theorem region_add (d : LiftedDisk f) (k n : ℤ) : d.region (k+n) = dilate n '' d.region k := by
  rw [region,region,image_image]
  apply congrArg (fun G : Plane → Plane => G '' closedBall 0 1)
  funext x
  change scale (k+n) • (d.chart x) = scale n • (scale k • (d.chart x))
  rw [scale_add,smul_smul,mul_comm]

theorem nested (d : LiftedDisk f) (fi : Injective f) {i j : ℤ} (lt : i < j) :
    d.region i ⊆ interior (d.region j) := by
  apply (d.compare d i j (d.disjoint_periods fi lt.ne)).resolve_right
  intro back
  let z : Square := ⟨(1,0),by simp [Prod.norm_def]⟩
  let a := shift i (d.curve z)
  have ar : a.val ∈ frontier (d.region i) := d.frontier_region i ▸ mem_range_self z
  have ac : a.val ∈ d.region i := (d.compact_region i).isClosed.frontier_subset ar
  have av : 0 < ‖a.val‖ := norm_pos_iff.mpr (fun eq => a.property (mem_singleton_iff.mpr eq))
  obtain ⟨x,hx,hmax⟩ := (d.compact_region i).exists_isMaxOn ⟨a.val,ac⟩ continuous_norm.continuousOn
  have xpos : 0 < ‖x‖ := av.trans_le (hmax ac)
  have big : 1 < scale (j-i) := scale_zero ▸ scale_strictMono (show 0 < j-i by omega)
  have later : dilate (j-i) x ∈ d.region j := by
    have eq := d.region_add i (j-i)
    rw [show i+(j-i) = j by omega] at eq
    rw [eq]
    exact mem_image_of_mem _ hx
  have hbounded : ‖scale (j-i) • x‖ ≤ ‖x‖ := hmax (interior_subset (back later))
  rw [norm_smul,Real.norm_of_nonneg (scale_pos _).le] at hbounded
  exact (lt_mul_of_one_lt_left xpos big).not_ge hbounded

/-- Every compact set in the plane lies strictly inside some forward translate. -/
theorem contains_compact (d : LiftedDisk f) {K : Set Plane} (hc : IsCompact K) :
    ∃ n : ℕ, K ⊆ interior (d.region n) := by
  obtain ⟨r,rpos,hr⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds (d.center_region 0))
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0:Plane)
  obtain ⟨n,hn⟩ := exists_large_scale (R/r)
  have grow : R < scale n * r := (div_lt_iff₀ rpos).mp hn
  refine ⟨n,?_⟩
  rw [show (n:ℤ) = 0+n by omega,d.region_add,←(dilate (n:ℤ)).image_interior]
  intro x hx
  refine ⟨(scale n)⁻¹ • x,hr (mem_ball_zero_iff.mpr ?_),?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (scale_pos _)).le,←div_eq_inv_mul]
    exact (div_lt_iff₀ (scale_pos _)).mpr ((mem_closedBall_zero_iff.mp (hR hx)).trans_lt (mul_comm (scale n) r ▸ grow))
  · change scale n • ((scale n)⁻¹ • x) = x
    exact smul_inv_smul₀ (scale_pos _).ne' x

end LiftedDisk

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicPlane
