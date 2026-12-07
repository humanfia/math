
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.OneManifoldBoundary

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.rayCompression, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RayCharts.lean:12-36, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/RayCharts.lean (namespace renamed).
/-- Compress a half-line to a finite half-open interval, preserving its endpoint. -/
noncomputable def rayCompression {a : ℝ} (ha : 0 < a) : Ici (0 : ℝ) ≃ₜ Ico (0 : ℝ) a := by
  let f : Ici (0 : ℝ) → Ico (0 : ℝ) a := fun r =>
    ⟨a * r / (1 + r), div_nonneg (mul_nonneg ha.le r.property)
      (by have hr : (0 : ℝ) ≤ r := r.property; linarith),
      (div_lt_iff₀ (by have hr : (0 : ℝ) ≤ r := r.property; linarith)).mpr
        (by nlinarith)⟩
  have hm : StrictMono f := by
    intro r s hrs
    change a * r / (1 + r) < a * s / (1 + s)
    have hr : (0 : ℝ) ≤ r := r.property
    have hs : (0 : ℝ) ≤ s := s.property
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos ha (sub_pos.mpr hrs)]
  have hs : Function.Surjective f := by
    intro s
    have hd : 0 < a - s := sub_pos.mpr s.property.2
    refine ⟨⟨s / (a - s), div_nonneg s.property.1 hd.le⟩, Subtype.ext ?_⟩
    change a * (s / (a - s)) / (1 + s / (a - s)) = s
    have hden : 1 + (s : ℝ) / (a - s) ≠ 0 := by
      have := div_nonneg s.property.1 hd.le
      linarith
    field_simp [hd.ne', hden, ha.ne']
    ring
  exact (OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hm) hs).toHomeomorph

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.rayCompression_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RayCharts.lean:38-41, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/RayCharts.lean (namespace renamed).
@[simp] theorem rayCompression_zero {a : ℝ} (ha : 0 < a) :
    ((rayCompression ha) ⟨0, by simp⟩ : ℝ) = 0 := by
  change a * 0 / (1 + 0) = 0
  simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.hasHalfChart_of_openEmbedding, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RayCharts.lean:43-49, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/RayCharts.lean (namespace renamed).
theorem hasHalfChart_of_openEmbedding {Z : Type*} [TopologicalSpace Z]
    {f : Ici (0 : ℝ) → Z} (hf : IsOpenEmbedding f) :
    OneManifold.HasHalfChart (f ⟨0, by simp⟩) := by
  let e := hf.isEmbedding.toHomeomorph
  refine ⟨range f, hf.isOpen_range, mem_range_self _, e.symm, ?_⟩
  change (e.symm (e ⟨0, by simp⟩) : ℝ) = 0
  rw [e.symm_apply_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.hasHalfChart_of_piece, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RayCharts.lean:51-92, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/RayCharts.lean (namespace renamed).
/-- A relatively open half-line coordinate patch gives a centred half-chart. -/
theorem hasHalfChart_of_piece {Z : Type*} [TopologicalSpace Z]
    {P : Set Z} (hP : IsOpen P) {f : P → Ici (0 : ℝ)} (hf : IsOpenEmbedding f)
    (x : P) (hx : (f x : ℝ) = 0) : OneManifold.HasHalfChart (x : Z) := by
  obtain ⟨a, ha, hball⟩ := Metric.isOpen_iff.mp hf.isOpen_range (f x) (mem_range_self x)
  let j : Ico (0 : ℝ) a → Ici (0 : ℝ) := Set.inclusion Ico_subset_Ici_self
  have hj : IsOpenEmbedding j := by
    apply IsOpenEmbedding.inclusion
    change IsOpen {r : Ici (0 : ℝ) | (0 ≤ (r : ℝ)) ∧ (r : ℝ) < a}
    have heq : {r : Ici (0 : ℝ) | (0 ≤ (r : ℝ)) ∧ (r : ℝ) < a} =
        {r : Ici (0 : ℝ) | (r : ℝ) < a} := by
      ext r
      exact ⟨fun h => h.2, fun h => ⟨r.property, h⟩⟩
    rw [heq]
    exact isOpen_lt continuous_subtype_val continuous_const
  let g : Ici (0 : ℝ) → Ici (0 : ℝ) := j ∘ rayCompression ha
  have hg : IsOpenEmbedding g := hj.comp (rayCompression ha).isOpenEmbedding
  have hgmem : ∀ t, g t ∈ range f := by
    intro t
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hx, sub_zero,
      abs_of_nonneg (g t).property]
    exact (rayCompression ha t).property.2
  let g' : Ici (0 : ℝ) → range f := Set.codRestrict g (range f) hgmem
  have hg' : IsOpenEmbedding g' :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hg.continuous.codRestrict hgmem)
      (fun a b hab => hg.injective (congrArg Subtype.val hab))
      (hg.isOpenMap.codRestrict hgmem)
  let e := hf.isEmbedding.toHomeomorph
  let k : Ici (0 : ℝ) → Z := Subtype.val ∘ e.symm ∘ g'
  have hk : IsOpenEmbedding k := hP.isOpenEmbedding_subtypeVal.comp
    (e.symm.isOpenEmbedding.comp hg')
  have hgzero : g' ⟨0, by simp⟩ = e x := by
    apply Subtype.ext
    apply Subtype.ext
    change (rayCompression ha ⟨0, by simp⟩ : ℝ) = (f x : ℝ)
    rw [rayCompression_zero, hx]
  have hkzero : k ⟨0, by simp⟩ = x := by
    change (e.symm (g' ⟨0, by simp⟩) : Z) = x
    rw [hgzero, e.symm_apply_apply]
  simpa only [hkzero] using hasHalfChart_of_openEmbedding hk

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.hasHalfChart_in_open, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RayCharts.lean:94-118, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/RayCharts.lean (namespace renamed).
/-- A centred half-chart restricts to an open subspace containing its centre. -/
theorem hasHalfChart_in_open {Z : Type*} [TopologicalSpace Z]
    {C : Set Z} (hC : IsOpen C) (x : C)
    (hx : OneManifold.HasHalfChart (x : Z)) : OneManifold.HasHalfChart x := by
  obtain ⟨U, hU, hxU, e, he⟩ := hx
  let P : Set C := Subtype.val ⁻¹' U
  have hP : IsOpen P := hU.preimage continuous_subtype_val
  let f : P → U := fun z => ⟨z.1.1, z.2⟩
  have hf : IsOpenEmbedding f := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    · intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun y : U => (y : Z)) hab))
    · intro W hW
      have heq : f '' W = Subtype.val ⁻¹' (Subtype.val '' (Subtype.val '' W)) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨w, hw, rfl⟩, hwy⟩
          exact ⟨w, hw, Subtype.ext hwy⟩
      rw [heq]
      exact (hC.isOpenEmbedding_subtypeVal.isOpenMap _
        (hP.isOpenEmbedding_subtypeVal.isOpenMap W hW)).preimage continuous_subtype_val
  exact hasHalfChart_of_piece hP (e.isOpenEmbedding.comp hf) ⟨x, hxU⟩ he

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.not_hasRealNhd_of_hasHalfChart, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RayCharts.lean:120-142, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/RayCharts.lean (namespace renamed).
/-- An endpoint of a half-chart cannot also have a real-line neighbourhood. -/
theorem not_hasRealNhd_of_hasHalfChart {Z : Type*} [TopologicalSpace Z]
    {x : Z} (hx : OneManifold.HasHalfChart x) : ¬ OneManifold.HasRealNhd x := by
  obtain ⟨U, hU, hxU, e, he⟩ := hx
  intro hr
  obtain ⟨k, hk, ⟨t, ht⟩, hkr⟩ := hr.mono hU hxU
  let k' : ℝ → U := fun s => ⟨k s, hkr (mem_range_self s)⟩
  let g : ℝ → ℝ := fun s => e (k' s)
  have hgc : Continuous g := continuous_subtype_val.comp
    (e.continuous.comp (hk.continuous.subtype_mk _))
  have hgi : Function.Injective g := by
    intro s r hsr
    exact hk.injective (congrArg Subtype.val (e.injective (Subtype.ext hsr)))
  have hg0 : g t = 0 := by
    have hkt : k' t = ⟨x, hxU⟩ := Subtype.ext ht
    change (e (k' t) : ℝ) = 0
    rw [hkt, he]
  have hgn : ∀ s, 0 ≤ g s := fun s => (e (k' s)).property
  rcases hgc.strictMono_of_inj hgi with hm | hm
  · have := hm (show t - 1 < t by linarith)
    linarith [hgn (t - 1)]
  · have := hm (show t < t + 1 by linarith)
    linarith [hgn (t + 1)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.hasRealNhd_map, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RayCharts.lean:144-149, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/RayCharts.lean (namespace renamed).
theorem hasRealNhd_map {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ Z) {x : X} (hx : OneManifold.HasRealNhd x) :
    OneManifold.HasRealNhd (e x) := by
  obtain ⟨k, hk, t, ht⟩ := OneManifold.hasRealNhd_iff.mp hx
  exact OneManifold.hasRealNhd_iff.mpr
    ⟨e ∘ k, e.isOpenEmbedding.comp hk, t, congrArg e ht⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.hasRealNhd_interval_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/RayCharts.lean:151-185, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/RayCharts.lean (namespace renamed).
/-- The real-neighbourhood points of a closed interval are precisely its interior. -/
theorem hasRealNhd_interval_iff (t : Icc (0 : ℝ) 1) :
    OneManifold.HasRealNhd t ↔ 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  constructor
  · intro ht
    obtain ⟨k, hk, s, hs⟩ := OneManifold.hasRealNhd_iff.mp ht
    let g : ℝ → ℝ := fun r => k r
    have hgc : Continuous g := continuous_subtype_val.comp hk.continuous
    have hgi : Function.Injective g := fun a b hab => hk.injective (Subtype.ext hab)
    have hgs : g s = t := congrArg Subtype.val hs
    rcases hgc.strictMono_of_inj hgi with hm | hm
    · have hleft := hm (show s - 1 < s by linarith)
      have hright := hm (show s < s + 1 by linarith)
      constructor
      · linarith [(k (s - 1)).property.1]
      · linarith [(k (s + 1)).property.2]
    · have hleft := hm (show s < s + 1 by linarith)
      have hright := hm (show s - 1 < s by linarith)
      constructor
      · linarith [(k (s + 1)).property.1]
      · linarith [(k (s - 1)).property.2]
  · intro ht
    obtain ⟨k, hk, hkr⟩ :=
      OneManifold.exists_isOpenEmbedding_range_Ioo (show (0 : ℝ) < 1 by norm_num)
    have hkm : ∀ s, k s ∈ Icc (0 : ℝ) 1 := fun s =>
      Ioo_subset_Icc_self (hkr ▸ mem_range_self s)
    let k' : ℝ → Icc (0 : ℝ) 1 := Set.codRestrict k _ hkm
    have hk' : IsOpenEmbedding k' :=
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        (hk.continuous.codRestrict hkm)
        (fun a b hab => hk.injective (congrArg Subtype.val hab))
        (hk.isOpenMap.codRestrict hkm)
    have htm : (t : ℝ) ∈ range k := by rw [hkr]; exact ht
    obtain ⟨s, hs⟩ := htm
    exact OneManifold.hasRealNhd_iff.mpr ⟨k', hk', s, Subtype.ext hs⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
