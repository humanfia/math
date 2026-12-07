import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Meridian.PushWall

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Filter Topology LeanEval.KnotTheory Lib.PolyhedralPairs
open Piccirillo__collarTriangulatedRegion (Formulas)

/-- Flatten the minimum of finitely many affine heights whose derivatives
are all one along a common vector. Both directions are globally finite PL. -/
theorem flatten_minimum {ι : Type*} (I : Finset ι) (ne : I.Nonempty) (A : ι → R3 →ᵃ[ℝ] ℝ)
    (v : R3) (slope : ∀ i ∈ I, (A i).linear v = 1) :
    ∃ (e : R3 ≃ₜ R3) (l : R3 →ᵃ[ℝ] ℝ), Formulas e ∧ Formulas e.symm ∧ l.linear v = 1 ∧
      ∀ x, l (e x) = I.inf' ne (fun i => A i x) := by
  classical
  obtain ⟨j,hj⟩ := (show I.Nonempty from ne)
  let m (x : R3) := I.inf' ne (fun i => A i x)
  let l := A j
  have dir (i : ι) (hi : i ∈ I) (x : R3) (t : ℝ) : A i (x+t • v) = A i x+t := by
    rw [add_comm x,← vadd_eq_add,AffineMap.map_vadd,map_smul,slope i hi,vadd_eq_add,smul_eq_mul,mul_one,add_comm]
  have cm : Continuous m := by
    have h := Continuous.finset_inf' ne (fun i (_ : i ∈ I) => (A i).continuous_of_finiteDimensional)
    exact h.congr (fun x => Finset.inf'_apply ..)
  have fm : Formulas m := by
    refine ⟨I.image A,fun x => ?_⟩
    obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_inf' ne (fun i => A i x)
    exact ⟨A i,Finset.mem_image_of_mem _ hi,eq⟩
  have dm (x : R3) (t : ℝ) : m (x+t • v) = m x + t := by
    apply le_antisymm
    · obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_inf' ne (fun i => A i x)
      exact (Finset.inf'_le _ hi).trans_eq ((dir i hi x t).trans (congrArg (· + t) eq.symm))
    · apply Finset.le_inf'
      intro i hi
      rw [dir i hi]
      exact add_le_add_left (Finset.inf'_le _ hi) _
  let a (x : R3) := m x-l x
  have ca : Continuous a := cm.sub l.continuous_of_finiteDimensional
  have fa : Formulas a := fm.sub (.affine _)
  have along (x : R3) (t : ℝ) : a (x+t • v) = a x := by
    simp [a,l,dm,dir j hj]
  let e : R3 ≃ₜ R3 := {
    toFun := fun x => x+a x • v
    invFun := fun x => x+(-a x) • v
    left_inv := fun x => by dsimp only; rw [along,neg_smul]; abel
    right_inv := fun x => by dsimp only; rw [along,neg_smul]; abel
    continuous_toFun := continuous_id.add (ca.smul continuous_const)
    continuous_invFun := continuous_id.add (ca.neg.smul continuous_const) }
  let scale := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v).toAffineMap
  refine ⟨e,l,(Formulas.affine (AffineMap.id ℝ R3)).add ((Formulas.affine scale).comp fa),
    (Formulas.affine (AffineMap.id ℝ R3)).add ((Formulas.affine scale).comp ((Formulas.affine (-AffineMap.id ℝ ℝ)).comp fa)),
    slope j hj,?_⟩
  intro x
  exact (dir j hj x _).trans (by dsimp [a,l]; abel)

/-- Every wall point of a nondegenerate tetrahedron has a finite PL ambient
chart whose affine height recognizes both the closed side and its frontier. -/
theorem tetrahedral_wall_chart (b : AffineBasis (Fin 4) ℝ R3) {x : R3} (wall : x ∈ frontier (solid b)) :
    ∃ (e : R3 ≃ₜ R3) (l : R3 →ᵃ[ℝ] ℝ), Formulas e ∧ Formulas e.symm ∧ l.linear ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, (y ∈ solid b ↔ 0 ≤ l (e y)) ∧ (y ∈ frontier (solid b) ↔ l (e y) = 0) := by
  classical
  have closed : IsClosed (solid b) := ((finite_range b).isCompact_convexHull ℝ).isClosed
  have all (y : R3) : y ∈ solid b ↔ ∀ i, 0 ≤ b.coord i y := by rw [solid,b.convexHull_eq_nonneg_coord]; rfl
  have inside (y : R3) : y ∈ interior (solid b) ↔ ∀ i, 0 < b.coord i y := by rw [solid,b.interior_convexHull]; rfl
  have nonneg := (all x).mp (closed.frontier_subset wall)
  let I := Finset.univ.filter (fun i => b.coord i x = 0)
  have ne : I.Nonempty := by
    by_contra! no
    exact wall.2 ((inside x).mpr (fun i => lt_of_le_of_ne (nonneg i) (fun e =>
      have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm⟩
      no ▸ (Finset.notMem_empty i) <| hi)))
  let c := Finset.univ.centroid ℝ b
  have pos := (inside c).mp b.centroid_mem_interior_convexHull
  let A (i : Fin 4) := (b.coord i c)⁻¹ • b.coord i
  let v := c-x
  have slope (i : Fin 4) (hi : i ∈ I) : (A i).linear v = 1 := by
    have zz := (Finset.mem_filter.mp hi).2
    change (b.coord i c)⁻¹ * (b.coord i).linear (c-x) = 1
    have d : (b.coord i).linear (c-x) = b.coord i c - b.coord i x := (b.coord i).linear_apply_vsub c x
    rw [d,zz,sub_zero,inv_mul_cancel₀ (pos i).ne']
  obtain ⟨e,l,ef,inv,lv,eq⟩ := flatten_minimum I ne A v slope
  have nz : l.linear ≠ 0 := fun eq => by simp [eq] at lv
  have others : ∀ᶠ y in 𝓝 x, ∀ i ∉ I, 0 < b.coord i y := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ I
    · exact Eventually.of_forall (fun _ no => (no hi).elim)
    · have p : 0 < b.coord i x := lt_of_le_of_ne (nonneg i) (fun e => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm⟩))
      have ev : ∀ᶠ y in 𝓝 x, 0 < b.coord i y := (b.coord i).continuous_of_finiteDimensional.continuousAt.eventually (lt_mem_nhds p)
      exact ev.mono (fun _ hy _ => hy)
  refine ⟨e,l,ef,inv,nz,?_⟩
  filter_upwards [others] with y outside
  have side : y ∈ solid b ↔ 0 ≤ l (e y) := by
    rw [all,eq,Finset.le_inf'_iff]
    constructor
    · exact fun h i _ => mul_nonneg (inv_pos.mpr (pos i)).le (h i)
    · intro h i
      by_cases hi : i ∈ I
      · exact nonneg_of_mul_nonneg_right (h i hi) (inv_pos.mpr (pos i))
      · exact (outside i hi).le
  have core : y ∈ interior (solid b) ↔ 0 < l (e y) := by
    rw [inside,eq,Finset.lt_inf'_iff]
    constructor
    · exact fun h i _ => mul_pos (inv_pos.mpr (pos i)) (h i)
    · intro h i
      by_cases hi : i ∈ I
      · exact pos_of_mul_pos_right (h i hi) (inv_pos.mpr (pos i)).le
      · exact outside i hi
  refine ⟨side,?_⟩
  change y ∈ closure (solid b) ∧ y ∉ interior (solid b) ↔ _
  rw [closed.closure_eq,side,core,not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1,fun e => ⟨e.ge,e.le⟩⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
