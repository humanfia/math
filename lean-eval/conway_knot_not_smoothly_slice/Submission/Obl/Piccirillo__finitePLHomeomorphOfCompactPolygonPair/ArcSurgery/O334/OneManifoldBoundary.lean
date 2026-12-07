
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.OneManifold

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter Metric
section Basics
variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.HasRealNhd, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:34-35, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- `x` has an open neighbourhood homeomorphic to `ℝ`. -/
def HasRealNhd (x : X) : Prop := ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.HasHalfChart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:37-39, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- A half-chart centred at `x`: an open neighbourhood homeomorphic to `[0, ∞)` with `x ↦ 0`. -/
def HasHalfChart (x : X) : Prop :=
  ∃ (U : Set X) (_ : IsOpen U) (hx : x ∈ U) (φ : U ≃ₜ Ici (0 : ℝ)), (φ ⟨x, hx⟩ : ℝ) = 0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.exists_isOpenEmbedding_range_Ioo, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:66-72, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- An open interval is the range of an open embedding of `ℝ`. -/
theorem exists_isOpenEmbedding_range_Ioo {a b : ℝ} (hab : a < b) :
    ∃ k : ℝ → ℝ, IsOpenEmbedding k ∧ range k = Ioo a b := by
  let o : ℝ ≃o Ioo a b := (orderIsoIooNegOneOne ℝ).trans (iooOrderIsoNegOneOne hab).symm
  refine ⟨Subtype.val ∘ o, isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
    o.toHomeomorph.isOpenEmbedding, ?_⟩
  rw [range_comp, o.surjective.range_eq, image_univ, Subtype.range_coe]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.hasRealNhd_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:74-82, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- Neighbourhoods homeomorphic to `ℝ` are ranges of open embeddings of `ℝ`. -/
theorem hasRealNhd_iff {x : X} :
    HasRealNhd x ↔ ∃ e : ℝ → X, IsOpenEmbedding e ∧ x ∈ range e := by
  constructor
  · rintro ⟨U, hU, hxU, ⟨φ⟩⟩
    exact ⟨Subtype.val ∘ φ.symm, hU.isOpenEmbedding_subtypeVal.comp φ.symm.isOpenEmbedding,
      φ ⟨x, hxU⟩, by simp⟩
  · rintro ⟨e, he, hx⟩
    exact ⟨range e, he.isOpen_range, hx, ⟨he.isEmbedding.toHomeomorph.symm⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.HasRealNhd.mono, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:84-97, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- Shrinking a neighbourhood homeomorphic to `ℝ` inside a given open set. -/
theorem HasRealNhd.mono {x : X} (hx : HasRealNhd x) {O : Set X} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ e : ℝ → X, IsOpenEmbedding e ∧ x ∈ range e ∧ range e ⊆ O := by
  obtain ⟨e, he, s₀, rfl⟩ := hasRealNhd_iff.mp hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hO.preimage he.continuous) s₀ hxO
  obtain ⟨k, hk, hkr⟩ := exists_isOpenEmbedding_range_Ioo (show s₀ - ε < s₀ + ε by linarith)
  have hs₀ : s₀ ∈ range k := by rw [hkr]; constructor <;> linarith
  obtain ⟨t₀, ht₀⟩ := hs₀
  refine ⟨e ∘ k, he.comp hk, ⟨t₀, by simp [ht₀]⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hkt : k t ∈ Ioo (s₀ - ε) (s₀ + ε) := hkr ▸ mem_range_self t
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hkt.1, hkt.2]

end Basics
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter Metric
section Boundary
variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.hasRealNhd_of_halfChart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:105-141, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- Points of a half-chart other than its centre have neighbourhoods homeomorphic to `ℝ`. -/
theorem hasRealNhd_of_halfChart {U : Set X} (hU : IsOpen U) (φ : U ≃ₜ Ici (0 : ℝ)) {y : X}
    (hy : y ∈ U) (hne : (φ ⟨y, hy⟩ : ℝ) ≠ 0) : HasRealNhd y := by
  rw [hasRealNhd_iff]
  let e : ℝ → X := fun u => (φ.symm ⟨Real.exp u, (Real.exp_pos u).le⟩ : X)
  have hc : Continuous e :=
    continuous_subtype_val.comp (φ.symm.continuous.comp
      (Real.continuous_exp.subtype_mk fun u => (Real.exp_pos u).le))
  have hi : Injective e := by
    intro u v huv
    have h1 := Subtype.ext huv
    have h2 := φ.symm.injective h1
    exact Real.exp_injective (congrArg Subtype.val h2)
  have hexpo : IsOpenMap Real.exp := fun V hV =>
    isOpen_image_of_strictMonoOn (U := univ) Real.continuous_exp.continuousOn
      (Real.exp_strictMono.strictMonoOn univ) hV (subset_univ V)
  have ho : IsOpenMap e := by
    intro V hV
    set T : Set (Ici (0 : ℝ)) := Subtype.val ⁻¹' (Real.exp '' V)
    have hT : IsOpen T := (hexpo V hV).preimage continuous_subtype_val
    have heq : e '' V = Subtype.val '' (φ.symm '' T) := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨φ.symm ⟨Real.exp u, (Real.exp_pos u).le⟩, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, ⟨u, hu, hut⟩, rfl⟩, rfl⟩
        refine ⟨u, hu, ?_⟩
        have : (⟨Real.exp u, (Real.exp_pos u).le⟩ : Ici (0 : ℝ)) = t := Subtype.ext hut
        simp only [e, this]
    rw [heq]
    exact hU.isOpenMap_subtype_val _ (φ.symm.isOpenMap _ hT)
  refine ⟨e, IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi ho, ?_⟩
  have hpos : 0 < (φ ⟨y, hy⟩ : ℝ) := lt_of_le_of_ne (φ ⟨y, hy⟩).2 (Ne.symm hne)
  refine ⟨Real.log (φ ⟨y, hy⟩ : ℝ), ?_⟩
  have : (⟨Real.exp (Real.log (φ ⟨y, hy⟩ : ℝ)), (Real.exp_pos _).le⟩ : Ici (0 : ℝ)) =
      φ ⟨y, hy⟩ := Subtype.ext (Real.exp_log hpos)
  simp only [e, this, Homeomorph.symm_apply_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.isClosed_setOf_not_hasRealNhd, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:143-150, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- The set of points without a neighbourhood homeomorphic to `ℝ` is closed. -/
theorem isClosed_setOf_not_hasRealNhd : IsClosed {x : X | ¬ HasRealNhd x} := by
  rw [← isOpen_compl_iff]
  simp only [compl_ofPred, not_not]
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hU, hxU, hφ⟩ := hx
  exact ⟨U, fun y hy => ⟨U, hU, hy, hφ⟩, hU, hxU⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.finite_setOf_not_hasRealNhd, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:152-174, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- If every boundary point has a half-chart, a compact space has finitely many boundary
points. -/
theorem finite_setOf_not_hasRealNhd [CompactSpace X]
    (hhalf : ∀ x : X, ¬ HasRealNhd x → HasHalfChart x) : {x : X | ¬ HasRealNhd x}.Finite := by
  classical
  set B := {x : X | ¬ HasRealNhd x}
  have hBc : IsCompact B := isClosed_setOf_not_hasRealNhd.isCompact
  choose U hU hxU φ hφ using fun b : B => hhalf b.1 b.2
  obtain ⟨t, ht⟩ := hBc.elim_finite_subcover (fun b : B => U b) (fun b => hU b)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  refine (t.finite_toSet.image Subtype.val).subset fun x hx => ?_
  obtain ⟨b, hbt, hxb⟩ : ∃ b ∈ t, x ∈ U b := by
    have := ht hx
    simp only [mem_iUnion] at this
    obtain ⟨b, hb, hxb⟩ := this
    exact ⟨b, hb, hxb⟩
  have h0 : (φ b ⟨x, hxb⟩ : ℝ) = 0 := by
    by_contra hne
    exact hx (hasRealNhd_of_halfChart (hU b) (φ b) hxb hne)
  have hxb' : x = b.1 := by
    have : φ b ⟨x, hxb⟩ = φ b ⟨b.1, hxU b⟩ := Subtype.ext (h0.trans (hφ b).symm)
    exact congrArg Subtype.val ((φ b).injective this)
  exact ⟨b, hbt, hxb'.symm⟩

end Boundary
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter Metric
section Cutoff
variable {X : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.halfChartInv, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:182-184, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- The inverse of a half-chart, extended to `ℝ` by clamping negative parameters to `0`. -/
def halfChartInv {U : Set X} (φ : U ≃ₜ Ici (0 : ℝ)) (r : ℝ) : X :=
  (φ.symm ⟨max r 0, le_max_right r 0⟩ : X)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.continuous_halfChartInv, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:186-189, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
theorem continuous_halfChartInv {U : Set X} (φ : U ≃ₜ Ici (0 : ℝ)) :
    Continuous (halfChartInv φ) :=
  continuous_subtype_val.comp (φ.symm.continuous.comp
    ((continuous_id.max continuous_const).subtype_mk _))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.halfChartInv_mem, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:191-192, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
theorem halfChartInv_mem {U : Set X} (φ : U ≃ₜ Ici (0 : ℝ)) (r : ℝ) : halfChartInv φ r ∈ U :=
  (φ.symm _).2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.halfChart_halfChartInv, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:194-199, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
theorem halfChart_halfChartInv {U : Set X} (φ : U ≃ₜ Ici (0 : ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    (φ ⟨halfChartInv φ r, halfChartInv_mem φ r⟩ : ℝ) = r := by
  have : (⟨halfChartInv φ r, halfChartInv_mem φ r⟩ : U) = φ.symm ⟨max r 0, le_max_right r 0⟩ :=
    rfl
  rw [this, Homeomorph.apply_symm_apply]
  exact max_eq_left hr

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.halfChartInv_halfChart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:201-206, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
theorem halfChartInv_halfChart {U : Set X} (φ : U ≃ₜ Ici (0 : ℝ)) {x : X} (hx : x ∈ U) :
    halfChartInv φ (φ ⟨x, hx⟩ : ℝ) = x := by
  have : (⟨max (φ ⟨x, hx⟩ : ℝ) 0, le_max_right (φ ⟨x, hx⟩ : ℝ) 0⟩ : Ici (0 : ℝ)) =
      φ ⟨x, hx⟩ :=
    Subtype.ext (max_eq_left (φ ⟨x, hx⟩).2)
  simp only [halfChartInv, this, Homeomorph.symm_apply_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.isOpen_halfChartInv_image_Ico, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:208-226, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
theorem isOpen_halfChartInv_image_Ico {U : Set X} (hU : IsOpen U) (φ : U ≃ₜ Ici (0 : ℝ))
    (ε : ℝ) : IsOpen (halfChartInv φ '' Ico 0 ε) := by
  have heq : halfChartInv φ '' Ico 0 ε =
      Subtype.val '' (φ.symm '' (Subtype.val ⁻¹' Iio ε : Set (Ici (0 : ℝ)))) := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨φ.symm ⟨max r 0, le_max_right r 0⟩, ⟨⟨max r 0, le_max_right r 0⟩, ?_, rfl⟩, rfl⟩
      show max r 0 < ε
      rw [max_eq_left hr.1]
      exact hr.2
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t.1, ⟨t.2, ht⟩, ?_⟩
      have : (⟨max t.1 0, le_max_right t.1 0⟩ : Ici (0 : ℝ)) = t :=
        Subtype.ext (max_eq_left t.2)
      simp only [halfChartInv, this]
  rw [heq]
  exact hU.isOpenMap_subtype_val _ (φ.symm.isOpenMap _ (isOpen_Iio.preimage
    continuous_subtype_val))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.exists_cutoff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:228-388, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- **Cutoff at the boundary**: for finitely many half-charts centred at the points of `B`, a
continuous `f : X → [0, 1]` vanishing exactly on `B` and equal to a rescaled half-chart
coordinate near each centre. -/
theorem exists_cutoff [T2Space X] {B : Set X} [Fintype B]
    (U : B → Set X) (hU : ∀ b, IsOpen (U b)) (φ : ∀ b, U b ≃ₜ Ici (0 : ℝ))
    (hbU : ∀ b : B, (b : X) ∈ U b) (hφb : ∀ b : B, (φ b ⟨b, hbU b⟩ : ℝ) = 0) :
    ∃ (f : X → ℝ) (ε : B → ℝ), Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, f x = 0 ↔ x ∈ B) ∧
        ∀ b, 0 < ε b ∧ ∀ r ∈ Ico 0 (ε b), f (halfChartInv (φ b) r) = r / ε b := by
  classical
  obtain ⟨W, hW, hWdisj⟩ := (Set.toFinite B).t2_separation
  set σ : B → ℝ → X := fun b => halfChartInv (φ b)
  have hσc : ∀ b, Continuous (σ b) := fun b => continuous_halfChartInv (φ b)
  have hσ0 : ∀ b : B, σ b 0 = b := by
    intro b
    have := halfChartInv_halfChart (φ b) (hbU b)
    rwa [hφb b] at this
  -- radii keeping `σ b [0, ε b]` inside `W b`
  have hδ : ∀ b : B, ∃ δ > 0, ∀ r, |r| < δ → σ b r ∈ W b := by
    intro b
    have hmem : σ b ⁻¹' W b ∈ 𝓝 (0 : ℝ) :=
      (hσc b).continuousAt.preimage_mem_nhds ((hW b).2.mem_nhds (by rw [hσ0 b]; exact (hW b).1))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    exact ⟨δ, hδ, fun r hr => hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hr)⟩
  choose δ hδpos hδW using hδ
  set ε : B → ℝ := fun b => δ b / 2
  have hεpos : ∀ b, 0 < ε b := fun b => half_pos (hδpos b)
  have hεW : ∀ b, ∀ r ∈ Icc 0 (ε b), σ b r ∈ W b := by
    intro b r hr
    apply hδW
    rw [abs_of_nonneg hr.1]
    have h1 : ε b = δ b / 2 := rfl
    have h2 := hr.2
    linarith [hδpos b]
  -- the truncated coordinates
  let g : B → X → ℝ := fun b x => if h : x ∈ U b then min (φ b ⟨x, h⟩ : ℝ) (ε b) else ε b
  have hg0 : ∀ b x, 0 ≤ g b x := by
    intro b x
    simp only [g]
    split_ifs with h
    · exact le_min (φ b ⟨x, h⟩).2 (hεpos b).le
    · exact (hεpos b).le
  have hgε : ∀ b x, g b x ≤ ε b := by
    intro b x
    simp only [g]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hglt : ∀ b x, g b x < ε b → ∃ h : x ∈ U b, (φ b ⟨x, h⟩ : ℝ) < ε b ∧
      g b x = (φ b ⟨x, h⟩ : ℝ) := by
    intro b x hx
    simp only [g] at hx ⊢
    split_ifs at hx ⊢ with h
    · refine ⟨h, ?_, ?_⟩
      · by_contra hge
        rw [min_eq_right (le_of_not_gt hge)] at hx
        exact lt_irrefl _ hx
      · exact min_eq_left (le_of_lt (by
          by_contra hge
          rw [min_eq_right (le_of_not_gt hge)] at hx
          exact lt_irrefl _ hx))
    · exact absurd hx (lt_irrefl _)
  have hgW : ∀ b x, g b x < ε b → x ∈ W b := by
    intro b x hx
    obtain ⟨h, hlt, -⟩ := hglt b x hx
    have := hεW b _ ⟨(φ b ⟨x, h⟩).2, hlt.le⟩
    rwa [show σ b (φ b ⟨x, h⟩ : ℝ) = x from halfChartInv_halfChart (φ b) h] at this
  have hguniq : ∀ b b' x, g b x < ε b → g b' x < ε b' → b = b' := by
    intro b b' x h1 h2
    by_contra hne
    have hne' : (b : X) ≠ b' := fun h => hne (Subtype.ext h)
    exact (hWdisj b.2 b'.2 hne').le_bot ⟨hgW b x h1, hgW b' x h2⟩
  have hgc : ∀ b, Continuous (g b) := by
    intro b
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U b
    · have hon : ContinuousOn (g b) (U b) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : (U b).domRestrict (g b) = fun y : U b => min (φ b y : ℝ) (ε b) := by
          funext y
          simp [g, y.2]
        rw [this]
        exact (continuous_subtype_val.comp (φ b).continuous).min continuous_const
      exact hon.continuousAt ((hU b).mem_nhds hx)
    · have hK : IsClosed (σ b '' Icc 0 (ε b)) := (isCompact_Icc.image (hσc b)).isClosed
      have hxK : x ∉ σ b '' Icc 0 (ε b) := by
        rintro ⟨r, -, rfl⟩
        exact hx (halfChartInv_mem (φ b) r)
      have hev : g b =ᶠ[𝓝 x] fun _ => ε b := by
        filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
        simp only [g]
        split_ifs with h
        · refine min_eq_right ?_
          by_contra hlt
          push Not at hlt
          exact hy ⟨_, ⟨(φ b ⟨y, h⟩).2, hlt.le⟩, halfChartInv_halfChart (φ b) h⟩
        · rfl
      exact (continuousAt_const).congr hev.symm
  -- the cutoff
  let f : X → ℝ := fun x => 1 + ∑ b, (g b x / ε b - 1)
  have hterm0 : ∀ b x, ¬ g b x < ε b → g b x / ε b - 1 = 0 := by
    intro b x h
    have : g b x = ε b := le_antisymm (hgε b x) (le_of_not_gt h)
    rw [this, div_self (hεpos b).ne', sub_self]
  have hf1 : ∀ x, (∀ b, ¬ g b x < ε b) → f x = 1 := by
    intro x hx
    simp only [f]
    rw [Finset.sum_eq_zero fun b _ => hterm0 b x (hx b), add_zero]
  have hfb : ∀ b x, g b x < ε b → f x = g b x / ε b := by
    intro b x hx
    simp only [f]
    rw [Finset.sum_eq_single b (fun b' _ hb' => hterm0 b' x fun h => hb' (hguniq b' b x h hx))
      (fun h => (h (Finset.mem_univ b)).elim)]
    ring
  refine ⟨f, ε, ?_, ?_, ?_, fun b => ⟨hεpos b, fun r hr => ?_⟩⟩
  · exact continuous_const.add (continuous_finsetSum _ fun b _ =>
      ((hgc b).div_const _).sub continuous_const)
  · intro x
    by_cases hx : ∃ b, g b x < ε b
    · obtain ⟨b, hb⟩ := hx
      rw [hfb b x hb]
      exact ⟨div_nonneg (hg0 b x) (hεpos b).le, (div_le_one (hεpos b)).mpr (hgε b x)⟩
    · push Not at hx
      rw [hf1 x fun b => not_lt.mpr (hx b)]
      exact ⟨zero_le_one, le_rfl⟩
  · intro x
    constructor
    · intro h0
      by_cases hx : ∃ b, g b x < ε b
      · obtain ⟨b, hb⟩ := hx
        rw [hfb b x hb] at h0
        have hg : g b x = 0 := by
          rcases div_eq_zero_iff.mp h0 with h | h
          · exact h
          · exact absurd h (hεpos b).ne'
        obtain ⟨hU', -, hgeq⟩ := hglt b x hb
        have hφ0 : (φ b ⟨x, hU'⟩ : ℝ) = 0 := hgeq ▸ hg
        have hxb : x = b := by
          have := halfChartInv_halfChart (φ b) hU'
          rw [hφ0] at this
          rw [← this]
          exact hσ0 b
        rw [hxb]
        exact b.2
      · push Not at hx
        rw [hf1 x fun b => not_lt.mpr (hx b)] at h0
        exact absurd h0 one_ne_zero
    · intro hx
      have hgb : g ⟨x, hx⟩ x = 0 := by
        simp only [g, hbU ⟨x, hx⟩, dite_true]
        rw [hφb ⟨x, hx⟩]
        exact min_eq_left (hεpos _).le
      rw [hfb ⟨x, hx⟩ x (by rw [hgb]; exact hεpos _), hgb, zero_div]
  · have hgr : g b (σ b r) = r := by
      have hmem : σ b r ∈ U b := halfChartInv_mem (φ b) r
      simp only [g, hmem, ↓reduceDIte]
      show min (φ b ⟨halfChartInv (φ b) r, hmem⟩ : ℝ) (ε b) = r
      rw [halfChart_halfChartInv (φ b) hr.1]
      exact min_eq_left hr.2.le
    rw [hfb b _ (by rw [hgr]; exact hr.2), hgr]

end Cutoff
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter Metric
section Double
variable {X : Type*} [TopologicalSpace X] {f : X → ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.SqrtDouble, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:396-397, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- The square-root double of `X` along the zeros of `f`. -/
abbrev SqrtDouble (f : X → ℝ) := {p : X × ℝ // p.2 ^ 2 = f p.1}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.upperSheet, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:399-401, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- The upper sheet. -/
def upperSheet (hf0 : ∀ x, 0 ≤ f x) (x : X) : SqrtDouble f :=
  ⟨(x, Real.sqrt (f x)), by simp only; rw [Real.sq_sqrt (hf0 x)]⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.lowerSheet, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:403-405, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- The lower sheet. -/
def lowerSheet (hf0 : ∀ x, 0 ≤ f x) (x : X) : SqrtDouble f :=
  ⟨(x, -Real.sqrt (f x)), by simp only; rw [neg_sq, Real.sq_sqrt (hf0 x)]⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.continuous_upperSheet, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:407-409, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
theorem continuous_upperSheet (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    Continuous (upperSheet hf0) :=
  (continuous_id.prodMk (Real.continuous_sqrt.comp hf)).subtype_mk _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.continuous_lowerSheet, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:411-413, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
theorem continuous_lowerSheet (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) :
    Continuous (lowerSheet hf0) :=
  (continuous_id.prodMk (Real.continuous_sqrt.comp hf).neg).subtype_mk _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.compactSpace_sqrtDouble, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:415-423, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
theorem compactSpace_sqrtDouble [CompactSpace X] (hf : Continuous f) (hf1 : ∀ x, f x ≤ 1) :
    CompactSpace (SqrtDouble f) := by
  suffices h : IsCompact {p : X × ℝ | p.2 ^ 2 = f p.1} from isCompact_iff_compactSpace.mp h
  refine (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
    (isClosed_eq (continuous_snd.pow 2) (hf.comp continuous_fst)) ?_
  intro p hp
  refine ⟨mem_univ _, ?_⟩
  have h : p.2 ^ 2 ≤ 1 := hp ▸ hf1 p.1
  constructor <;> nlinarith [sq_nonneg (p.2 + 1), sq_nonneg (p.2 - 1)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.connectedSpace_sqrtDouble, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:425-444, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
theorem connectedSpace_sqrtDouble [ConnectedSpace X] (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    {b : X} (hb : f b = 0) : ConnectedSpace (SqrtDouble f) := by
  have hcover : range (upperSheet hf0) ∪ range (lowerSheet hf0) = univ := by
    apply eq_univ_of_forall
    intro p
    have hp := p.2
    have ht : p.1.2 = Real.sqrt (f p.1.1) ∨ p.1.2 = -Real.sqrt (f p.1.1) := by
      have h2 : p.1.2 ^ 2 = Real.sqrt (f p.1.1) ^ 2 := by rw [Real.sq_sqrt (hf0 _)]; exact hp
      exact sq_eq_sq_iff_eq_or_eq_neg.mp h2
    rcases ht with ht | ht
    · exact Or.inl ⟨p.1.1, Subtype.ext (Prod.ext rfl ht.symm)⟩
    · exact Or.inr ⟨p.1.1, Subtype.ext (Prod.ext rfl ht.symm)⟩
  have hcommon : upperSheet hf0 b = lowerSheet hf0 b := by
    apply Subtype.ext
    simp [upperSheet, lowerSheet, hb]
  have hc := (isConnected_range (continuous_upperSheet hf hf0)).union
    ⟨upperSheet hf0 b, mem_range_self b, hcommon ▸ mem_range_self b⟩
    (isConnected_range (continuous_lowerSheet hf hf0))
  rw [hcover] at hc
  exact connectedSpace_iff_univ.mpr hc

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.hasRealNhd_sqrtDouble_of_pos, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:446-478, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- Charts of the double on the upper sheet. -/
theorem hasRealNhd_sqrtDouble_of_pos (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hreal : ∀ x, 0 < f x → HasRealNhd x) (p : SqrtDouble f) (hp : 0 < p.1.2) :
    HasRealNhd p := by
  rw [hasRealNhd_iff]
  have hfx : 0 < f p.1.1 := by rw [← p.2]; positivity
  obtain ⟨e₀, he₀, ⟨u₀, hu₀⟩, hsub⟩ :=
    (hreal _ hfx).mono (isOpen_lt (continuous_const : Continuous (fun _ : X => (0 : ℝ))) hf) hfx
  refine ⟨upperSheet hf0 ∘ e₀, ?_, ⟨u₀, ?_⟩⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((continuous_upperSheet hf hf0).comp he₀.continuous) ?_ ?_
    · intro u v huv
      exact he₀.injective (congrArg (fun q : SqrtDouble f => q.1.1) huv)
    · intro V hV
      have heq : (upperSheet hf0 ∘ e₀) '' V =
          {q : SqrtDouble f | q.1.1 ∈ e₀ '' V ∧ 0 < q.1.2} := by
        ext q
        constructor
        · rintro ⟨u, hu, rfl⟩
          refine ⟨⟨u, hu, rfl⟩, ?_⟩
          show 0 < Real.sqrt (f (e₀ u))
          exact Real.sqrt_pos.mpr (hsub ⟨u, rfl⟩)
        · rintro ⟨⟨u, hu, hqu⟩, hq⟩
          refine ⟨u, hu, Subtype.ext (Prod.ext hqu ?_)⟩
          show Real.sqrt (f (e₀ u)) = q.1.2
          rw [hqu, ← q.2, Real.sqrt_sq hq.le]
      rw [heq]
      exact ((he₀.isOpenMap V hV).preimage ((continuous_fst : Continuous (Prod.fst : X × ℝ → X)).comp (continuous_subtype_val : Continuous (Subtype.val : SqrtDouble f → X × ℝ)))).inter
        ((isOpen_Ioi (a := (0 : ℝ))).preimage ((continuous_snd : Continuous (Prod.snd : X × ℝ → ℝ)).comp (continuous_subtype_val : Continuous (Subtype.val : SqrtDouble f → X × ℝ))))
  · apply Subtype.ext
    refine Prod.ext hu₀ ?_
    show Real.sqrt (f (e₀ u₀)) = p.1.2
    rw [hu₀, ← p.2, Real.sqrt_sq hp.le]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.hasRealNhd_sqrtDouble_of_neg, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:480-512, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- Charts of the double on the lower sheet. -/
theorem hasRealNhd_sqrtDouble_of_neg (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hreal : ∀ x, 0 < f x → HasRealNhd x) (p : SqrtDouble f) (hp : p.1.2 < 0) :
    HasRealNhd p := by
  rw [hasRealNhd_iff]
  have hfx : 0 < f p.1.1 := by rw [← p.2]; nlinarith
  obtain ⟨e₀, he₀, ⟨u₀, hu₀⟩, hsub⟩ :=
    (hreal _ hfx).mono (isOpen_lt (continuous_const : Continuous (fun _ : X => (0 : ℝ))) hf) hfx
  refine ⟨lowerSheet hf0 ∘ e₀, ?_, ⟨u₀, ?_⟩⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((continuous_lowerSheet hf hf0).comp he₀.continuous) ?_ ?_
    · intro u v huv
      exact he₀.injective (congrArg (fun q : SqrtDouble f => q.1.1) huv)
    · intro V hV
      have heq : (lowerSheet hf0 ∘ e₀) '' V =
          {q : SqrtDouble f | q.1.1 ∈ e₀ '' V ∧ q.1.2 < 0} := by
        ext q
        constructor
        · rintro ⟨u, hu, rfl⟩
          refine ⟨⟨u, hu, rfl⟩, ?_⟩
          show -Real.sqrt (f (e₀ u)) < 0
          exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (hsub ⟨u, rfl⟩))
        · rintro ⟨⟨u, hu, hqu⟩, hq⟩
          refine ⟨u, hu, Subtype.ext (Prod.ext hqu ?_)⟩
          show -Real.sqrt (f (e₀ u)) = q.1.2
          rw [hqu, ← q.2, ← neg_sq, Real.sqrt_sq (by linarith), neg_neg]
      rw [heq]
      exact ((he₀.isOpenMap V hV).preimage ((continuous_fst : Continuous (Prod.fst : X × ℝ → X)).comp (continuous_subtype_val : Continuous (Subtype.val : SqrtDouble f → X × ℝ)))).inter
        ((isOpen_Iio (a := (0 : ℝ))).preimage ((continuous_snd : Continuous (Prod.snd : X × ℝ → ℝ)).comp (continuous_subtype_val : Continuous (Subtype.val : SqrtDouble f → X × ℝ))))
  · apply Subtype.ext
    refine Prod.ext hu₀ ?_
    show -Real.sqrt (f (e₀ u₀)) = p.1.2
    rw [hu₀, ← p.2, ← neg_sq, Real.sqrt_sq (by linarith), neg_neg]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.hasRealNhd_sqrtDouble_of_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:514-561, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- Charts of the double at the fold over a half-chart centre. -/
theorem hasRealNhd_sqrtDouble_of_zero {U : Set X} (hU : IsOpen U)
    (φ : U ≃ₜ Ici (0 : ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hfσ : ∀ r ∈ Ico 0 ε, f (halfChartInv φ r) = r / ε) (p : SqrtDouble f) (hp : p.1.2 = 0)
    (hb : halfChartInv φ 0 = p.1.1) : HasRealNhd p := by
  rw [hasRealNhd_iff]
  set σ := halfChartInv φ
  obtain ⟨k, hk, hkr⟩ := exists_isOpenEmbedding_range_Ioo (show (-1 : ℝ) < 1 by norm_num)
  have hk2 : ∀ u, (k u) ^ 2 < 1 := by
    intro u
    have hku : k u ∈ Ioo (-1 : ℝ) 1 := hkr ▸ mem_range_self u
    nlinarith [hku.1, hku.2]
  have hr : ∀ u, ε * (k u) ^ 2 ∈ Ico 0 ε := fun u =>
    ⟨by positivity, by nlinarith [hk2 u]⟩
  let e : ℝ → SqrtDouble f := fun u => ⟨(σ (ε * (k u) ^ 2), k u), by
    simp only
    rw [hfσ _ (hr u)]
    field_simp⟩
  have hec : Continuous e :=
    ((continuous_halfChartInv φ).comp (continuous_const.mul (hk.continuous.pow 2))).prodMk
      hk.continuous |>.subtype_mk _
  refine ⟨e, IsOpenEmbedding.of_continuous_injective_isOpenMap hec ?_ ?_, ?_⟩
  · intro u v huv
    exact hk.injective (congrArg (fun q : SqrtDouble f => q.1.2) huv)
  · intro V hV
    have heq : e '' V = {q : SqrtDouble f | q.1.1 ∈ σ '' Ico 0 ε ∧ q.1.2 ∈ k '' V} := by
      ext q
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨_, hr u, rfl⟩, ⟨u, hu, rfl⟩⟩
      · rintro ⟨⟨r, hrI, hqr⟩, ⟨u, hu, hqu⟩⟩
        refine ⟨u, hu, Subtype.ext (Prod.ext ?_ hqu)⟩
        show σ (ε * (k u) ^ 2) = q.1.1
        have hq := q.2
        rw [← hqr, hfσ r hrI, ← hqu] at hq
        have : r = ε * (k u) ^ 2 := by field_simp at hq; linarith
        rw [← this, hqr]
    rw [heq]
    exact ((isOpen_halfChartInv_image_Ico hU φ ε).preimage
      ((continuous_fst : Continuous (Prod.fst : X × ℝ → X)).comp (continuous_subtype_val : Continuous (Subtype.val : SqrtDouble f → X × ℝ)))).inter
        ((hk.isOpenMap V hV).preimage ((continuous_snd : Continuous (Prod.snd : X × ℝ → ℝ)).comp (continuous_subtype_val : Continuous (Subtype.val : SqrtDouble f → X × ℝ))))
  · obtain ⟨u₀, hu₀⟩ : (0 : ℝ) ∈ range k := by rw [hkr]; constructor <;> norm_num
    refine ⟨u₀, Subtype.ext (Prod.ext ?_ ?_)⟩
    · show σ (ε * (k u₀) ^ 2) = p.1.1
      rw [hu₀]
      simpa using hb
    · show k u₀ = p.1.2
      rw [hu₀, hp]

end Double
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter Metric
section ArcClassification

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.nonempty_Icc_homeomorph_unit, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:567-579, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- A nondegenerate compact interval is homeomorphic to `[0, 1]`. -/
theorem nonempty_Icc_homeomorph_unit {a b : ℝ} (hab : a < b) :
    Nonempty (Icc a b ≃ₜ Icc (0 : ℝ) 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let F : Icc a b ≃ Icc (0 : ℝ) 1 :=
    { toFun := fun t => ⟨(t - a) / (b - a), div_nonneg (by linarith [t.2.1]) hba.le,
        (div_le_one hba).mpr (by linarith [t.2.2])⟩
      invFun := fun s => ⟨a + (b - a) * s, by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
      left_inv := fun t => by ext; simp only; field_simp; ring
      right_inv := fun s => by ext; simp only; field_simp; ring }
  have hFc : Continuous F :=
    (((continuous_subtype_val.sub continuous_const).div_const _)).subtype_mk _
  exact ⟨hFc.homeoOfEquivCompactToT2⟩

end ArcClassification
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
open Set Function Topology Filter Metric
section ArcClassification
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.OneManifold.nonempty_homeomorph_Icc_of_boundary, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OneManifoldBoundary.lean:583-688, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OneManifoldBoundary.lean (namespace renamed).
--     Adapted from this tree, o273 session x0477, commit f858051,
--     Submission/Obl/hs_level_loop_theorem_smooth_neat_surface_disk/OneManifoldBoundary.lean.
/-- A compact connected one-manifold with a boundary point is an interval. -/
theorem nonempty_homeomorph_Icc_of_boundary
    (hloc : ∀ x : X, HasRealNhd x ∨ HasHalfChart x)
    (hall : ¬ ∀ x : X, HasRealNhd x) : Nonempty (X ≃ₜ Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨b₀, hb₀⟩ := not_forall.mp hall
  set B := {x : X | ¬ HasRealNhd x} with hB_def
  have hBfin : B.Finite := finite_setOf_not_hasRealNhd fun x hx => (hloc x).resolve_left hx
  have : Fintype B := hBfin.fintype
  have hhalf : ∀ b : B, HasHalfChart (b : X) := fun b => (hloc b).resolve_left b.2
  choose U hU hbU φ hφb using hhalf
  obtain ⟨f, ε, hfc, hf01, hf0, hfε⟩ := exists_cutoff U hU φ hbU hφb
  have hf0' : ∀ x, 0 ≤ f x := fun x => (hf01 x).1
  have hreal : ∀ x, 0 < f x → HasRealNhd x := by
    intro x hx
    by_contra h
    have : f x = 0 := (hf0 x).mpr h
    linarith
  have hσ0 : ∀ b : B, halfChartInv (φ b) 0 = b := by
    intro b
    have := halfChartInv_halfChart (φ b) (hbU b)
    rwa [hφb b] at this
  -- the double is a circle
  have := compactSpace_sqrtDouble hfc fun x => (hf01 x).2
  have := connectedSpace_sqrtDouble hfc hf0' ((hf0 b₀).mpr hb₀)
  have hDloc : ∀ p : SqrtDouble f, HasRealNhd p := by
    intro p
    rcases lt_trichotomy p.1.2 0 with hneg | hzero | hpos
    · exact hasRealNhd_sqrtDouble_of_neg hfc hf0' hreal p hneg
    · have hfp : f p.1.1 = 0 := by rw [← p.2, hzero]; ring
      have hpB : p.1.1 ∈ B := (hf0 _).mp hfp
      obtain ⟨hεpos, hσ⟩ := hfε ⟨p.1.1, hpB⟩
      exact hasRealNhd_sqrtDouble_of_zero (hU _) (φ _) hεpos hσ p hzero (hσ0 ⟨p.1.1, hpB⟩)
    · exact hasRealNhd_sqrtDouble_of_pos hfc hf0' hreal p hpos
  obtain ⟨Φ⟩ := nonempty_homeomorph_sphere_of_locally_real hDloc
  -- a point of the lower sheet off the fold
  let b : B := ⟨b₀, hb₀⟩
  obtain ⟨hεb, hσb⟩ := hfε b
  set x₁ := halfChartInv (φ b) (ε b / 2) with hx₁
  have hfx₁ : f x₁ = 1 / 2 := by
    rw [hx₁, hσb _ ⟨by positivity, by linarith⟩]
    field_simp
  set p₁ := lowerSheet hf0' x₁ with hp₁_def
  have hp₁ : ∀ x, upperSheet hf0' x ≠ p₁ := by
    intro x hx
    have h1 : Real.sqrt (f x) = -Real.sqrt (f x₁) :=
      congrArg (fun q : SqrtDouble f => q.1.2) hx
    have h2 : 0 < Real.sqrt (f x₁) := Real.sqrt_pos.mpr (by rw [hfx₁]; norm_num)
    linarith [Real.sqrt_nonneg (f x)]
  -- stereographic projection from `Φ p₁`
  set v : EuclideanSpace ℝ (Fin 2) := (Φ p₁ : EuclideanSpace ℝ (Fin 2)) with hv_def
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (Φ p₁).2
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have hfin : Module.finrank ℝ (ℝ ∙ v)ᗮ = 1 := Submodule.finrank_orthogonal_span_singleton hv0
  let st := stereographic hv
  let lin : (ℝ ∙ v)ᗮ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp [hfin])
  have hsrc : ∀ x, Φ (upperSheet hf0' x) ∈ st.source := by
    intro x
    rw [stereographic_source hv]
    intro hx
    apply hp₁ x
    apply Φ.injective
    exact (hx.trans (Subtype.ext rfl))
  let F : X → ℝ := fun x => lin (st (Φ (upperSheet hf0' x)))
  have hFc : Continuous F :=
    lin.continuous.comp (st.continuousOn.comp_continuous
      (Φ.continuous.comp (continuous_upperSheet hfc hf0')) hsrc)
  have hFi : Injective F := by
    intro x y hxy
    have h1 := lin.injective hxy
    have h2 := st.injOn (hsrc x) (hsrc y) h1
    have h3 := Φ.injective h2
    exact congrArg (fun q : SqrtDouble f => q.1.1) h3
  -- `range F` is a nondegenerate compact interval
  have hJc : IsCompact (range F) := isCompact_range hFc
  have hJconn : IsConnected (range F) := isConnected_range hFc
  have hne : F b₀ ≠ F x₁ := by
    intro h
    have := hFi h
    have h0 : f b₀ = 0 := (hf0 b₀).mpr hb₀
    rw [this, hfx₁] at h0
    norm_num at h0
  set a := sInf (range F)
  set c := sSup (range F)
  have hamem : a ∈ range F := hJc.sInf_mem (range_nonempty F)
  have hcmem : c ∈ range F := hJc.sSup_mem (range_nonempty F)
  have hJ : range F = Icc a c := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨csInf_le hJc.bddBelow ⟨x, rfl⟩, le_csSup hJc.bddAbove ⟨x, rfl⟩⟩
    · exact hJconn.isPreconnected.Icc_subset hamem hcmem
  have hac : a < c := by
    rcases lt_or_ge a c with h | h
    · exact h
    · exfalso
      apply hne
      have h1 : F b₀ ∈ Icc a c := hJ ▸ mem_range_self b₀
      have h2 : F x₁ ∈ Icc a c := hJ ▸ mem_range_self x₁
      linarith [h1.1, h1.2, h2.1, h2.2]
  -- assemble
  have hXJ : X ≃ₜ range F :=
    (hFc.subtype_mk fun x => mem_range_self x).homeoOfEquivCompactToT2
      (f := Equiv.ofInjective F hFi)
  obtain ⟨hIcc⟩ := nonempty_Icc_homeomorph_unit hac
  exact ⟨(hXJ.trans (Homeomorph.setCongr hJ)).trans hIcc⟩

end ArcClassification
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction.OneManifold
end
end

end
