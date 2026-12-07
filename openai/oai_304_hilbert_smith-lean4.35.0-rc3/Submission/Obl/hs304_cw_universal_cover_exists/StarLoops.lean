import Submission.Obl.hs304_cw_universal_cover_exists.StarNbhd
import Submission.Obl.hs304_finite_cw_no_edges_loops.AnnulusDeformation
import Submission.Obl.hs304_finite_cw_no_edges_loops.AttachmentCover
import Submission.Obl.hs304_finite_cw_no_edges_loops.CellDeletion
import Submission.Obl.hs304_cw_compact_finite_subcomplex.Compact

/-!
# Loops in a star neighbourhood are null-homotopic

Let `x` lie in the open `n`-cell `a`. A loop at `x` inside `star n a` meets finitely many cells
(`finite_cells_meeting_compact`, from o090). Working down from the top dimension, the loop is
pushed radially out of each cell of dimension `> n` it meets (`annulus_deformation`, from
o091), staying inside the star, until it lies in the open cell `a`, which is contractible.

* `loop_null_of_star`: every loop at `x` inside `star n a` is homotopic to the constant loop;
* `exists_open_loops_null`: every point of a Hausdorff CW complex has an open neighbourhood
  whose loops at that point are null-homotopic in the whole space.
-/

open Set Metric Topology Filter
open Submission.Obl.hs304_finite_cw_no_edges_loops (annulus_deformation radialPoint
  norm_radialPoint_le norm_le_norm_radialPoint radialPoint_ne_zero chartHomeomorph
  disjoint_closedCell_topCell)

namespace Submission.Obl.hs304_cw_universal_cover_exists

open Topology.RelCWComplex

noncomputable section

/-- Paths inside a simply connected subspace with the same endpoints are homotopic. -/
theorem homotopic_of_mem_simplyConnected {Y : Type*} [TopologicalSpace Y] (S : Set Y)
    [SimplyConnectedSpace S] {y z : Y} (p q : Path y z) (hp : ∀ t, p t ∈ S)
    (hq : ∀ t, q t ∈ S) : p.Homotopic q := by
  have hy : y ∈ S := by simpa using hp 0
  have hz : z ∈ S := by simpa using hp 1
  let pS : Path (⟨y, hy⟩ : S) ⟨z, hz⟩ :=
    { toFun t := ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let qS : Path (⟨y, hy⟩ : S) ⟨z, hz⟩ :=
    { toFun t := ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  have hm := (SimplyConnectedSpace.paths_homotopic pS qS).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(S, Y))
  have hpmap : pS.map continuous_subtype_val = p := by ext t; rfl
  have hqmap : qS.map continuous_subtype_val = q := by ext t; rfl
  simpa only [hpmap, hqmap] using hm

/-- Radial motion does not change the direction of a nonzero vector. -/
theorem radialPoint_dir {m : ℕ} (t : unitInterval) {z : Fin m → ℝ} (hz : z ≠ 0) :
    ‖radialPoint t z‖⁻¹ • radialPoint t z = ‖z‖⁻¹ • z := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc : 0 < (1 - (t : ℝ)) + (t : ℝ) / ‖z‖ := by
    rcases lt_or_eq_of_le t.2.2 with ht | ht
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (div_nonneg t.2.1 hnorm.le)
    · rw [ht]
      simpa using inv_pos.mpr hnorm
  change ‖((1 - (t : ℝ)) + (t : ℝ) / ‖z‖) • z‖⁻¹ • (((1 - (t : ℝ)) + (t : ℝ) / ‖z‖) • z) =
    ‖z‖⁻¹ • z
  generalize (1 - (t : ℝ)) + (t : ℝ) / ‖z‖ = c at hc ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  field_simp

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

omit [T2Space X] in
/-- An open cell is contractible. -/
theorem contractibleSpace_openCell (n : ℕ) (a : cell (univ : Set X) n) :
    ContractibleSpace (openCell n a) := by
  have hsrc : (map n a).source = ball 0 1 := source_eq n a
  have htgt : map n a '' ball 0 1 = (map n a).target := by
    rw [← hsrc]; exact (map n a).image_source_eq_target
  let e := chartHomeomorph (map n a) (map n a).symm (ball 0 1)
    ((continuousOn n a).mono ball_subset_closedBall)
    (by rw [htgt]; exact continuousOn_symm n a)
    (by rw [← hsrc]; exact (map n a).leftInvOn)
  have := (convex_ball (0 : Fin n → ℝ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  exact e.symm.contractibleSpace

omit [T2Space X] in
/-- A loop inside an open cell is null-homotopic. -/
theorem loop_null_of_openCell {n : ℕ} {a : cell (univ : Set X) n} {x : X} (γ : Path x x)
    (hγ : ∀ t, γ t ∈ openCell n a) : γ.Homotopic (Path.refl x) := by
  have := contractibleSpace_openCell n a
  have hx : x ∈ openCell n a := by simpa using hγ 0
  exact homotopic_of_mem_simplyConnected (openCell n a) γ (Path.refl x) hγ (fun _ => hx)

variable {n : ℕ} {a : cell (univ : Set X) n}

/-- Push a loop in the star radially out of one cell `β` of dimension `> n`, onto a closed set
`A` containing the boundary of `β` and missing its interior. -/
theorem push_step {k : ℕ} (hnk : n ≤ k) (β : cell (univ : Set X) (k + 1)) (A : Set X)
    (hA : IsClosed A) (hfr : cellFrontier (k + 1) β ⊆ A)
    (hdisj : Disjoint (openCell (k + 1) β) A) {x : X} (hxA : x ∈ A) (γ : Path x x)
    (hγ : ∀ t, γ t ∈ star n a ∧ (γ t ∈ A ∨ γ t ∈ closedCell (k + 1) β)) :
    ∃ γ' : Path x x, (∀ t, γ' t ∈ star n a ∧ γ' t ∈ A) ∧ γ.Homotopic γ' := by
  set Φ : (Fin (k + 1) → ℝ) → X := map (k + 1) β with hΦ
  have hinj : InjOn Φ (ball 0 1) := by
    rw [← source_eq (k + 1) β]; exact (map (k + 1) β).injOn
  obtain ⟨F, hF0, hF1, hFA, hFrad⟩ := annulus_deformation Φ A (1 / 2) (by norm_num)
    (continuousOn (k + 1) β) hA hinj hfr hdisj
  -- points of the closed cell off `A` are interior points in the collar
  have hball : ∀ z ∈ closedBall (0 : Fin (k + 1) → ℝ) 1, Φ z ∉ A → z ∈ ball 0 1 := by
    intro z hz hzA
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
    · exact mem_ball_zero_iff.mpr hlt
    · exact absurd (hfr ⟨z, mem_sphere_zero_iff_norm.mpr heq, rfl⟩) hzA
  have hmem : ∀ t, γ t ∈ A ∪ Φ '' {z : Fin (k + 1) → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    intro t
    obtain ⟨hstar, hA' | ⟨z, hz, hzt⟩⟩ := hγ t
    · exact Or.inl hA'
    · by_cases hzA : γ t ∈ A
      · exact Or.inl hzA
      · have hzb := hball z hz (by rw [show Φ z = γ t from hzt]; exact hzA)
        have h := (map_mem_star_iff hnk β hzb).mp (hzt ▸ hstar)
        exact Or.inr ⟨z, ⟨h.1.le, mem_closedBall_zero_iff.mp hz⟩, hzt⟩
  let lift : C(unitInterval, ↥(A ∪ Φ '' {z : Fin (k + 1) → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1})) :=
    ⟨fun t => ⟨γ t, hmem t⟩, γ.continuous.subtype_mk _⟩
  have hx0 : (lift 0 : X) ∈ A := by simpa [lift] using hxA
  have hx1 : (lift 1 : X) ∈ A := by simpa [lift] using hxA
  have hstar : ∀ s t, F (s, lift t) ∈ star n a := by
    intro s t
    by_cases htA : γ t ∈ A
    · rw [hFA s (lift t) htA]; exact (hγ t).1
    · obtain ⟨z, hz, hzt⟩ := (hmem t).resolve_left htA
      have hlt : lift t = ⟨Φ z, Or.inr ⟨z, hz, rfl⟩⟩ := Subtype.ext hzt.symm
      rw [hlt, hFrad s z hz]
      have hzc : z ∈ closedBall (0 : Fin (k + 1) → ℝ) 1 := mem_closedBall_zero_iff.mpr hz.2
      have hzb := hball z hzc (by rw [show Φ z = γ t from hzt]; exact htA)
      obtain ⟨h12, hdir⟩ := (map_mem_star_iff hnk β hzb).mp (hzt ▸ (hγ t).1)
      have hz0 : z ≠ 0 := by
        rintro rfl
        norm_num at h12
      refine (map_mem_star_iff_of_mem_closedBall hnk β
        (mem_closedBall_zero_iff.mpr (norm_radialPoint_le s hz0 hz.2))).mpr ⟨?_, ?_⟩
      · exact h12.trans_le (norm_le_norm_radialPoint s hz0 hz.2)
      · rw [radialPoint_dir s hz0]; exact hdir
  let γ' : Path x x :=
    { toFun t := F (1, lift t)
      continuous_toFun := F.continuous.comp (continuous_const.prodMk lift.continuous)
      source' := (hFA 1 (lift 0) hx0).trans γ.source
      target' := (hFA 1 (lift 1) hx1).trans γ.target }
  refine ⟨γ', fun t => ⟨hstar 1 t, hF1 (lift t)⟩, ⟨?_⟩⟩
  refine
    { toFun ts := F (ts.1, lift ts.2)
      continuous_toFun := F.continuous.comp
        (continuous_fst.prodMk (lift.continuous.comp continuous_snd))
      map_zero_left := fun t => ?_
      map_one_left := fun _ => rfl
      prop' := ?_ }
  · exact hF0 (lift t)
  · intro t s hs
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact hFA t (lift 0) hx0
    · exact hFA t (lift 1) hx1

/-- Push a loop in the star out of finitely many cells of dimension `k + 1 > n`, into the
`k`-skeleton. -/
theorem push_finset {k : ℕ} (hnk : n ≤ k) {x : X}
    (hx : x ∈ (skeletonLT (univ : Set X) ((k + 1 : ℕ) : ℕ∞) : Set X))
    (T : Finset (cell (univ : Set X) (k + 1))) :
    ∀ γ : Path x x, (∀ t, γ t ∈ star n a ∧
        (γ t ∈ (skeletonLT (univ : Set X) ((k + 1 : ℕ) : ℕ∞) : Set X) ∨
          ∃ β ∈ T, γ t ∈ closedCell (k + 1) β)) →
      ∃ γ' : Path x x, (∀ t, γ' t ∈ star n a ∧
        γ' t ∈ (skeletonLT (univ : Set X) ((k + 1 : ℕ) : ℕ∞) : Set X)) ∧ γ.Homotopic γ' := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro γ hγ
    refine ⟨γ, fun t => ⟨(hγ t).1, ?_⟩, Path.Homotopic.refl _⟩
    rcases (hγ t).2 with h | ⟨β, hβ, -⟩
    · exact h
    · exact absurd hβ (Finset.notMem_empty β)
  | insert β T hβT ih =>
    intro γ hγ
    set A : Set X := (skeletonLT (univ : Set X) ((k + 1 : ℕ) : ℕ∞) : Set X) ∪
      ⋃ β' ∈ T, closedCell (k + 1) β' with hAdef
    have hA : IsClosed A :=
      (skeletonLT _ _).closed.union (isClosed_biUnion_finset fun _ _ => isClosed_closedCell)
    have hfr : cellFrontier (k + 1) β ⊆ A :=
      fun y hy => Or.inl (cellFrontier_subset_skeletonLT _ _ hy)
    have hdisj : Disjoint (openCell (k + 1) β) A := by
      refine Disjoint.union_right (disjoint_skeletonLT_openCell le_rfl).symm ?_
      refine disjoint_iUnion₂_right.mpr fun β' hβ' => ?_
      have hne : (⟨k + 1, β'⟩ : Σ m, cell (univ : Set X) m) ≠ ⟨k + 1, β⟩ := by
        intro h
        exact hβT ((eq_of_heq (Sigma.mk.inj h).2) ▸ hβ')
      exact (disjoint_closedCell_topCell univ β' β le_rfl hne).symm
    obtain ⟨γ'', hγ''A, hγγ''⟩ := push_step hnk β A hA hfr hdisj (Or.inl hx) γ (by
      intro t
      refine ⟨(hγ t).1, ?_⟩
      rcases (hγ t).2 with h | ⟨β', hβ', h⟩
      · exact Or.inl (Or.inl h)
      · rcases Finset.mem_insert.mp hβ' with rfl | hβ'
        · exact Or.inr h
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨β', hβ', h⟩)))
    obtain ⟨γ', hγ', hγ''γ'⟩ := ih γ'' (by
      intro t
      refine ⟨(hγ''A t).1, ?_⟩
      rcases (hγ''A t).2 with h | h
      · exact Or.inl h
      · obtain ⟨β', hβ', h⟩ := mem_iUnion₂.mp h
        exact Or.inr ⟨β', hβ', h⟩)
    exact ⟨γ', hγ', hγγ''.trans hγ''γ'⟩

/-- Points of the star in the `(m+1)`-skeleton with `m ≤ n` lie in the open cell `a`. -/
theorem mem_openCell_of_mem_star_skeletonLT {m : ℕ} (hm : m ≤ n) {y : X} (hy : y ∈ star n a)
    (hyS : y ∈ (skeletonLT (univ : Set X) ((m + 1 : ℕ) : ℕ∞) : Set X)) : y ∈ openCell n a := by
  rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff] at hyS
  obtain ⟨m', hm', β, hβ⟩ := hyS
  have hm'' : m' < m + 1 := by exact_mod_cast hm'
  exact mem_openCell_of_mem_star_of_le hy hβ (by omega)

/-- Loops at a point of the open cell `a`, inside the star and a skeleton, are null. -/
theorem loop_null_of_skeleton {x : X} (hx : x ∈ openCell n a) (M : ℕ) :
    ∀ γ : Path x x, (∀ t, γ t ∈ star n a ∧
      γ t ∈ (skeletonLT (univ : Set X) ((M + 1 : ℕ) : ℕ∞) : Set X)) →
      γ.Homotopic (Path.refl x) := by
  induction M with
  | zero =>
    intro γ hγ
    exact loop_null_of_openCell γ fun t =>
      mem_openCell_of_mem_star_skeletonLT (Nat.zero_le n) (hγ t).1 (hγ t).2
  | succ k ih =>
    intro γ hγ
    by_cases hk : k + 1 ≤ n
    · exact loop_null_of_openCell γ fun t =>
        mem_openCell_of_mem_star_skeletonLT hk (hγ t).1 (hγ t).2
    have hnk : n ≤ k := by omega
    have hfin := Submission.Obl.hs304_cw_compact_finite_subcomplex.finite_cells_meeting_compact
      (univ : Set X) (isCompact_range γ.continuous) (subset_univ _)
    have hT : (Sigma.mk (k + 1) ⁻¹' {s : Σ m, cell (univ : Set X) m |
        (range γ ∩ openCell s.1 s.2).Nonempty}).Finite :=
      hfin.preimage sigma_mk_injective.injOn
    have hxS : x ∈ (skeletonLT (univ : Set X) ((k + 1 : ℕ) : ℕ∞) : Set X) := by
      refine skeletonLT_mono ?_ (openCell_subset_skeletonLT n a hx)
      exact_mod_cast (show n + 1 ≤ k + 1 by omega)
    obtain ⟨γ', hγ', hγγ'⟩ := push_finset hnk hxS hT.toFinset γ (by
      intro t
      refine ⟨(hγ t).1, ?_⟩
      have h := (hγ t).2
      rw [SetLike.mem_coe, CWComplex.mem_skeletonLT_iff] at h
      obtain ⟨m', hm', β, hβ⟩ := h
      have hm'' : m' < k + 1 + 1 := by exact_mod_cast hm'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm'' with hlt | rfl
      · left
        refine skeletonLT_mono ?_ (openCell_subset_skeletonLT m' β hβ)
        exact_mod_cast (show m' + 1 ≤ k + 1 by omega)
      · right
        refine ⟨β, ?_, openCell_subset_closedCell _ _ hβ⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨γ t, mem_range_self t, hβ⟩)
    exact hγγ'.trans (ih γ' hγ')

/-- Every loop at a point of the open cell `a` inside its star is null-homotopic. -/
theorem loop_null_of_star {x : X} (hx : x ∈ openCell n a) (γ : Path x x)
    (hγ : ∀ t, γ t ∈ star n a) : γ.Homotopic (Path.refl x) := by
  have hfin := Submission.Obl.hs304_cw_compact_finite_subcomplex.finite_cells_meeting_compact
    (univ : Set X) (isCompact_range γ.continuous) (subset_univ _)
  obtain ⟨M, hM⟩ := (hfin.image Sigma.fst).bddAbove
  refine loop_null_of_skeleton hx M γ fun t => ⟨hγ t, ?_⟩
  have h : γ t ∈ ⋃ m, ⋃ j, openCell (C := (univ : Set X)) m j := by
    rw [CWComplex.iUnion_openCell_eq_complex]; trivial
  obtain ⟨m, β, hβ⟩ : ∃ m, ∃ β : cell (univ : Set X) m, γ t ∈ openCell m β := by
    simpa only [mem_iUnion] using h
  have hmM : m ≤ M := hM ⟨⟨m, β⟩, ⟨γ t, mem_range_self t, hβ⟩, rfl⟩
  refine skeletonLT_mono ?_ (openCell_subset_skeletonLT m β hβ)
  exact_mod_cast (show m + 1 ≤ M + 1 by omega)

/-- **Semilocal simple connectivity** of a Hausdorff CW complex: every point has an open
neighbourhood all of whose loops at that point are null-homotopic in the whole space. -/
theorem exists_open_loops_null (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x) := by
  have h : x ∈ ⋃ m, ⋃ j, openCell (C := (univ : Set X)) m j := by
    rw [CWComplex.iUnion_openCell_eq_complex]; trivial
  obtain ⟨m, β, hβ⟩ : ∃ m, ∃ β : cell (univ : Set X) m, x ∈ openCell m β := by
    simpa only [mem_iUnion] using h
  exact ⟨star m β, star_open, mem_star_of_mem_openCell hβ, loop_null_of_star hβ⟩

end

end Submission.Obl.hs304_cw_universal_cover_exists
