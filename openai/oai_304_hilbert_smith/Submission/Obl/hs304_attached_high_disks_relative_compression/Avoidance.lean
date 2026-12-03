import Submission.Obl.hs304_attached_high_disks_relative_compression.Topology
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

noncomputable section

namespace Submission.Obl.hs304_attached_high_disks_relative_compression

open Set Metric Topology

abbrev CubeSpace (k : ℕ) := Fin k → unitInterval

/-- The ordinary cube as a closed subspace of a real vector space. -/
def cubeVal (k : ℕ) : C(CubeSpace k, Fin k → ℝ) :=
  ⟨fun x i => (x i).val, continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i))⟩

theorem cubeVal_isClosedEmbedding (k : ℕ) : IsClosedEmbedding (cubeVal k) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (cubeVal k).continuous
  · intro x y h
    ext i
    exact congrArg (fun z : Fin k → ℝ => z i) h
  · exact (cubeVal k).continuous.isClosedMap

/-- Maps from a cube to a higher-dimensional vector space have nonzero approximations. -/
theorem exists_nonzero_approx_cube {k d : ℕ} (hd : k < d)
    (f : C(CubeSpace k, CellSpace d)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C(CubeSpace k, CellSpace d), (∀ x, g x ≠ 0) ∧
      ∀ x, dist (g x) (f x) < ε := by
  let : TietzeExtension (CellSpace d) := TietzeExtension.of_tvs ℝ
  obtain ⟨F, hF⟩ := f.exists_extension (cubeVal_isClosedEmbedding k)
  obtain ⟨v, hv, hclose, _⟩ := F.continuous.exists_contDiff_approx (1 : ℕ∞)
    (ε := fun _ => ε / 2) continuous_const (fun _ => half_pos hε)
  have hdim : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (CellSpace d) := by
    simpa using hd
  have hdense := (hv.differentiable (by simp)).dense_compl_range_of_finrank_lt_finrank hdim
  obtain ⟨a, ha, hdist⟩ := Metric.mem_closure_iff.mp (hdense (0 : CellSpace d)) (ε / 2) (half_pos hε)
  have hanorm : ‖a‖ < ε / 2 := by simpa using hdist
  let g : C(CubeSpace k, CellSpace d) :=
    ⟨fun x => v (cubeVal k x) - a,
      (hv.continuous.comp (cubeVal k).continuous).sub continuous_const⟩
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    exact ha ⟨cubeVal k x, sub_eq_zero.mp hx⟩
  · intro x
    have hFx : F (cubeVal k x) = f x :=
      congrArg (fun h : C(CubeSpace k, CellSpace d) => h x) hF
    have hvx : ‖v (cubeVal k x) - f x‖ < ε / 2 := by
      simpa only [dist_eq_norm, hFx] using hclose (cubeVal k x)
    have hnorm : ‖v (cubeVal k x) - a - f x‖ ≤
        ‖v (cubeVal k x) - f x‖ + ‖a‖ := by
      have heq : v (cubeVal k x) - a - f x = (v (cubeVal k x) - f x) - a := by abel
      rw [heq]
      exact norm_sub_le _ _
    change ‖v (cubeVal k x) - a - f x‖ < ε
    linarith

/-- A cutoff equal to one near zero and zero outside radius one quarter. -/
def avoidanceWeight (r : ℝ) : ℝ := max 0 (min 1 (2 - 8 * r))

theorem continuous_avoidanceWeight : Continuous avoidanceWeight := by
  unfold avoidanceWeight
  fun_prop

theorem avoidanceWeight_bounds (r : ℝ) : 0 ≤ avoidanceWeight r ∧ avoidanceWeight r ≤ 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem avoidanceWeight_small {r : ℝ} (hr : r ≤ 1 / 8) : avoidanceWeight r = 1 := by
  have h : (1 : ℝ) ≤ 2 - 8 * r := by linarith
  simp only [avoidanceWeight, min_eq_left h, max_eq_right zero_le_one]

theorem avoidanceWeight_large {r : ℝ} (hr : 1 / 4 ≤ r) : avoidanceWeight r = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)


/-- Paste a homotopy supported on a closed subset of an open subspace.
The supported-pasting argument is adapted from the private
`Smale.OpenHomotopyExtension` in `LeanPool.HopfProblem`, file
`LeanPool/HopfProblem/Recognition/Smale2.lean`. -/
theorem extend_supported_homotopy {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y]
    (U : Set K) (hU : IsOpen U) (S : Set K) (hS : IsClosed S) (hSU : S ⊆ U)
    (g : C(K, Y)) (F : C(unitInterval × U, Y))
    (hzero : ∀ x : U, F (0, x) = g x)
    (hfixed : ∀ t (x : U), x.val ∉ S → F (t, x) = g x) :
    ∃ g₁ : C(K, Y), ∃ H : g.Homotopy g₁,
      (∀ t (x : U), H (t, x) = F (t, x)) ∧
      (∀ t x, x ∉ S → H (t, x) = g x) := by
  classical
  let T : unitInterval × K → Y := fun p =>
    if hx : p.2 ∈ U then F (p.1, ⟨p.2, hx⟩) else g p.2
  have hlocal (t) (x : U) : T (t, x) = F (t, x) := by
    exact dite_eq_left x.property
  have houtside (t) (x : K) (hx : x ∉ S) : T (t, x) = g x := by
    by_cases hxU : x ∈ U
    · exact (hlocal t ⟨x, hxU⟩).trans (hfixed t ⟨x, hxU⟩ hx)
    · exact dite_eq_right hxU
  have hcontU : ContinuousOn T (Prod.snd ⁻¹' U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun p : Prod.snd ⁻¹' U => F (p.val.1, ⟨p.val.2, p.property⟩)) :=
      F.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    convert h using 1
    funext p
    exact hlocal p.val.1 ⟨p.val.2, p.property⟩
  have hcontAway : ContinuousOn T (Prod.snd ⁻¹' Sᶜ) := by
    apply (g.continuous.comp continuous_snd).continuousOn.congr
    intro p hp
    exact houtside p.1 p.2 hp
  have hcover : (Prod.snd ⁻¹' U : Set (unitInterval × K)) ∪ Prod.snd ⁻¹' Sᶜ = univ := by
    apply Set.eq_univ_of_forall
    intro p
    by_cases hp : p.2 ∈ S
    · exact Or.inl (hSU hp)
    · exact Or.inr hp
  have hcont : Continuous T := by
    apply continuousOn_univ.mp
    rw [← hcover]
    exact hcontU.union_of_isOpen hcontAway (hU.preimage continuous_snd)
      (hS.isOpen_compl.preimage continuous_snd)
  let g₁ : C(K, Y) := ⟨fun x => T (1, x), hcont.comp (continuous_const.prodMk continuous_id)⟩
  let H : g.Homotopy g₁ :=
    { toFun := T
      continuous_toFun := hcont
      map_zero_left := by
        intro x
        by_cases hx : x ∈ U
        · exact (hlocal 0 ⟨x, hx⟩).trans (hzero ⟨x, hx⟩)
        · exact houtside 0 x (fun h => hx (hSU h))
      map_one_left := fun _ => rfl }
  exact ⟨g₁, H, hlocal, houtside⟩

namespace DiskAttachment

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
  (c : DiskAttachment f)

/-- Perturb a low-dimensional cube away from one selected cell centre. -/
theorem avoid_cell_center {k : ℕ} (i : c.ι) (hd : k < c.dim i) (g : C(CubeSpace k, Y)) :
    ∃ g₁ : C(CubeSpace k, Y),
      g.HomotopicRel g₁ (g ⁻¹' Set.range f) ∧
      (∀ x, g₁ x ≠ c.cell i ⟨0, by simp⟩) ∧
      (∀ x, g₁ x = g x ∨ g₁ x ∈ c.openCell i) := by
  classical
  let U : Set (CubeSpace k) := g ⁻¹' c.openCell i
  have hU : IsOpen U := (c.isOpen_openCell i).preimage g.continuous
  let e := (c.interiorMap_isOpenEmbedding i).isEmbedding.toHomeomorph
  let uB : C(U, OpenDisk (c.dim i)) :=
    ⟨fun x => e.symm ⟨g x, x.property⟩,
      e.symm.continuous.comp ((g.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  let u : C(U, CellSpace (c.dim i)) :=
    ⟨fun x => (uB x).val, continuous_subtype_val.comp uB.continuous⟩
  have recover (x : U) : c.interiorMap i (uB x) = g x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨g x, x.property⟩)
  let S : Set (CubeSpace k) :=
    g ⁻¹' (c.interiorMap i '' {z | ‖(z : CellSpace (c.dim i))‖ ≤ (1 / 4 : ℝ)})
  have hS : IsClosed S := (c.isClosed_innerBall i (1 / 4) (by norm_num)).preimage g.continuous
  have hSU : S ⊆ U := by
    rintro x ⟨z, _, hz⟩
    exact ⟨z, hz⟩
  have inS (x : U) (hx : ‖u x‖ ≤ 1 / 4) : x.val ∈ S :=
    ⟨uB x, hx, recover x⟩
  let uS : C(S, CellSpace (c.dim i)) :=
    u.comp ⟨Set.inclusion hSU, continuous_inclusion _⟩
  let : TietzeExtension (CellSpace (c.dim i)) := TietzeExtension.of_tvs ℝ
  obtain ⟨P, hP⟩ := uS.exists_restrict_eq hS
  have hPu (x : U) (hx : ‖u x‖ ≤ 1 / 4) : P x.val = u x :=
    congrArg (fun h : C(S, CellSpace (c.dim i)) => h ⟨x.val, inS x hx⟩) hP
  obtain ⟨v, hvne, hvclose⟩ := exists_nonzero_approx_cube hd P (1 / 16) (by norm_num)
  let w : C(U, ℝ) := ⟨fun x => avoidanceWeight ‖u x‖,
    continuous_avoidanceWeight.comp u.continuous.norm⟩
  let L : C(unitInterval × U, CellSpace (c.dim i)) :=
    ⟨fun p => u p.2 + ((p.1 : ℝ) * w p.2) • (v p.2.val - u p.2), by fun_prop⟩
  have wzero (x : U) (hx : 1 / 4 ≤ ‖u x‖) : w x = 0 := avoidanceWeight_large hx
  have Lfixed (t) (x : U) (hx : 1 / 4 ≤ ‖u x‖) : L (t, x) = u x := by
    change u x + ((t : ℝ) * w x) • (v x.val - u x) = u x
    rw [wzero x hx, mul_zero, zero_smul, add_zero]
  have Lclose (t : unitInterval) (x : U) : dist (L (t, x)) (u x) < (1 / 16 : ℝ) := by
    by_cases hx : 1 / 4 ≤ ‖u x‖
    · rw [Lfixed t x hx, dist_self]
      norm_num
    · have happrox : dist (v x.val) (u x) < (1 / 16 : ℝ) := by
        rw [← hPu x (le_of_not_ge hx)]
        exact hvclose x.val
      apply lt_of_le_of_lt _ happrox
      rw [dist_eq_norm, dist_eq_norm]
      change ‖u x + ((t : ℝ) * w x) • (v x.val - u x) - u x‖ ≤ ‖v x.val - u x‖
      have hw := avoidanceWeight_bounds ‖u x‖
      have hb : 0 ≤ (t : ℝ) * w x := mul_nonneg t.property.1 hw.1
      have hb1 : (t : ℝ) * w x ≤ 1 :=
        (mul_le_of_le_one_left hw.1 t.property.2).trans hw.2
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) hb1
  have Lball (t : unitInterval) (x : U) : ‖L (t, x)‖ < 1 := by
    by_cases hx : 1 / 4 ≤ ‖u x‖
    · rw [Lfixed t x hx]
      exact mem_ball_zero_iff.mp (uB x).property
    · have hbound : ‖L (t, x)‖ ≤ dist (L (t, x)) (u x) + ‖u x‖ := by
        rw [dist_eq_norm]
        calc
          ‖L (t, x)‖ = ‖(L (t, x) - u x) + u x‖ := by rw [sub_add_cancel]
          _ ≤ ‖L (t, x) - u x‖ + ‖u x‖ := norm_add_le _ _
      have := Lclose t x
      linarith
  have Lne (x : U) : L (1, x) ≠ 0 := by
    by_cases hx : ‖u x‖ ≤ 1 / 8
    · have hw : w x = 1 := avoidanceWeight_small hx
      have heq : L (1, x) = v x.val := by
        change u x + ((1 : ℝ) * w x) • (v x.val - u x) = v x.val
        rw [hw, mul_one, one_smul, add_sub_cancel]
      rw [heq]
      exact hvne x.val
    · intro hzero
      have hc := Lclose 1 x
      rw [hzero, dist_zero_left] at hc
      linarith
  let F : C(unitInterval × U, Y) :=
    (c.interiorMap i).comp ⟨fun p => ⟨L p, mem_ball_zero_iff.mpr (Lball p.1 p.2)⟩,
      L.continuous.subtype_mk _⟩
  have Fzero (x : U) : F (0, x) = g x := by
    have hL : (⟨L (0, x), mem_ball_zero_iff.mpr (Lball 0 x)⟩ : OpenDisk (c.dim i)) = uB x := by
      apply Subtype.ext
      change u x + ((0 : ℝ) * w x) • (v x.val - u x) = u x
      simp
    exact (congrArg (c.interiorMap i) hL).trans (recover x)
  have Ffixed (t) (x : U) (hx : x.val ∉ S) : F (t, x) = g x := by
    have hux : 1 / 4 ≤ ‖u x‖ := by
      by_contra h
      exact hx (inS x (le_of_not_ge h))
    have hL : (⟨L (t, x), mem_ball_zero_iff.mpr (Lball t x)⟩ : OpenDisk (c.dim i)) = uB x :=
      Subtype.ext (Lfixed t x hux)
    exact (congrArg (c.interiorMap i) hL).trans (recover x)
  obtain ⟨g₁, H, Hlocal, Houtside⟩ := extend_supported_homotopy U hU S hS hSU g F Fzero Ffixed
  have old_outside (x : CubeSpace k) (hx : g x ∈ Set.range f) : x ∉ S := by
    intro hxS
    exact (c.disjoint_openCell_base i).notMem_of_mem_left (hSU hxS) hx
  refine ⟨g₁, ⟨{toHomotopy := H, prop' := fun t x hx => Houtside t x (old_outside x hx)}⟩,
    ?_, ?_⟩
  · intro x hzero
    by_cases hx : x ∈ U
    · have hH : g₁ x = F (1, ⟨x, hx⟩) := (H.apply_one x).symm.trans (Hlocal 1 ⟨x, hx⟩)
      have heq :
          (⟨L (1, ⟨x, hx⟩), mem_ball_zero_iff.mpr (Lball 1 ⟨x, hx⟩)⟩ : OpenDisk (c.dim i)) =
          ⟨0, by simp⟩ := by
        apply c.interiorMap_injective i
        exact hH.symm.trans hzero
      exact Lne ⟨x, hx⟩ (congrArg Subtype.val heq)
    · have heq : g₁ x = g x := (H.apply_one x).symm.trans
        (Houtside 1 x (fun h => hx (hSU h)))
      have hx0 : g x ∈ c.openCell i := by
        rw [← heq, hzero]
        exact ⟨⟨0, by simp⟩, rfl⟩
      exact hx hx0
  · intro x
    by_cases hx : x ∈ U
    · right
      have heq : g₁ x = F (1, ⟨x, hx⟩) := (H.apply_one x).symm.trans (Hlocal 1 ⟨x, hx⟩)
      exact ⟨⟨L (1, ⟨x, hx⟩), mem_ball_zero_iff.mpr (Lball 1 ⟨x, hx⟩)⟩, heq.symm⟩
    · left
      exact (H.apply_one x).symm.trans (Houtside 1 x (fun h => hx (hSU h)))

end DiskAttachment

end Submission.Obl.hs304_attached_high_disks_relative_compression
