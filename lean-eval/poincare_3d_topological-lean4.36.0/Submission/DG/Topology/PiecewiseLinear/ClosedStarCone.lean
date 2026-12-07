-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ConeManifold.lean, DifferentialGeometry/Topology/PiecewiseLinear/RadialIndependence.lean, DifferentialGeometry/Topology/PiecewiseLinear/ConeSlab.lean, DifferentialGeometry/Topology/PiecewiseLinear/ClosedStarCone.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SurfaceRegion
import Submission.DG.Topology.PiecewiseLinear.ConeBase
import Submission.DG.Topology.PiecewiseLinear.ConeHalfSpace
import Submission.DG.Topology.PiecewiseLinear.PLPath
import Submission.DG.Topology.PiecewiseLinear.ClosedStarFiber
import Submission.DG.Topology.PiecewiseLinear.SlabFiberInterior
import Submission.DG.Topology.PiecewiseLinear.BallRegularClosed
import Submission.DG.Topology.SlabBoundary

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConeManifold.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsConeBase.isPLBall_of_apex_mem_frontier {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {p : E}
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL : IsConeBase p L)
    (hM : IsCombinatorialManifoldWithBoundary (n + 1) (coneComplex hL))
    (hp : p ∈ frontier (coneComplex hL).space) : IsPLBall n L.space := by
  classical
  let _ : Finite (coneComplex hL).faces := (coneComplex_faces_finite hL (Set.toFinite
      L.faces)).to_subtype
  have hlink : SimplicialComplex.geometricLink (coneComplex hL) {p} = L :=
    Geometry.SimplicialComplex.ext (geometricLink_coneComplex_faces hL)
  have hpB : p ∈ (boundaryComplex (n + 1) (coneComplex hL)).space := by
    rwa [← frontier_space_eq_boundaryComplex_space_of_finrank hdim (coneComplex hL) hM]
  rw [← hlink]
  exact (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision
    (coneComplex hL) (coneComplex hL) hM (IsSubdivision.refl _) (Or.inr (Or.inl rfl))).mpr hpB

open Classical in
theorem IsConeBase.isPLBall_of_isPLSphere_frontier
    (hdim : Module.finrank ℝ E = 3) {p : E}
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL : IsConeBase p L)
    (hreg : closure (interior (coneComplex hL).space) = (coneComplex hL).space)
    (hS : IsPLSphere 2 (frontier (coneComplex hL).space))
    (hp : p ∈ frontier (coneComplex hL).space) : IsPLBall 2 L.space := by
  classical
  let _ : Finite (coneComplex hL).faces := (coneComplex_faces_finite hL (Set.toFinite
      L.faces)).to_subtype
  exact hL.isPLBall_of_apex_mem_frontier hdim
    (isCombinatorialManifoldWithBoundary_of_isPLSphere_frontier (coneComplex hL) hdim hreg hS) hp

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConeManifold.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/RadialIndependence.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem affineIndependent_insert_of_isRadiallyInjective {p : E} {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E))
    (hp : p ∉ convexHull ℝ (s : Set E))
    (hrad : IsRadiallyInjective p (convexHull ℝ (s : Set E))) :
    AffineIndependent ℝ ((↑) : {x // x ∈ (insert p s : Finset E)} → E) := by
  classical
  have hps : p ∉ s := fun h => hp (subset_convexHull ℝ _ h)
  refine (affineIndependent_insert_iff hps hs).mpr ?_
  rintro ⟨c, hc, hcp⟩
  have hsne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hc
  let d : ℝ := (s.card : ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hsne))
  have hdsum : ∑ _v ∈ s, d = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, d]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hsne))
  let q : E := ∑ v ∈ s, d • v
  have hq : q ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun _ _ => hd.le) hdsum
      (fun v hv => subset_convexHull ℝ _ hv)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∈ s, 0 < d + t * (c v - d) := by
    rw [Filter.eventually_all_finset]
    intro v hv
    have hf : ContinuousAt (fun t : ℝ => d + t * (c v - d)) 0 := by fun_prop
    exact hf.eventually (Ioi_mem_nhds (by simpa using hd))
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have htlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
  have hnear' : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 < t ∧ t < 1) ∧ ∀ v ∈ s, 0 < d + t * (c v - d) :=
    Filter.Eventually.and (Filter.Eventually.and htpos htlt) (nhdsWithin_le_nhds hnear)
  obtain ⟨t, ⟨ht, ht1⟩, hcoeff⟩ := hnear'.exists
  have hsum : ∑ v ∈ s, (d + t * (c v - d)) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hc, hdsum]
    ring
  have hy : (∑ v ∈ s, (d + t * (c v - d)) • v) ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _).sum_mem (fun v hv => (hcoeff v hv).le) hsum
      (fun v hv => subset_convexHull ℝ _ hv)
  have heq : (∑ v ∈ s, (d + t * (c v - d)) • v) = p + (1 - t) • (q - p) := by
    calc
      _ = (∑ v ∈ s, d • v) + t • (∑ v ∈ s, (c v • v - d • v)) := by
        simp only [add_smul, mul_smul, sub_smul, Finset.sum_add_distrib, Finset.smul_sum]
      _ = q + t • (p - q) := by rw [Finset.sum_sub_distrib, hcp]
      _ = p + (1 - t) • (q - p) := by
        simp only [sub_smul, one_smul, smul_sub]
        abel
  have hyq := hrad q hq _ hy (1 - t) (sub_pos.mpr ht1) heq
  have hzero : t • (p - q) = 0 := by
    have hyq' := heq.symm.trans hyq
    have hform : p + (1 - t) • (q - p) = q + t • (p - q) := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    rw [hform] at hyq'
    exact add_left_cancel (hyq'.trans (add_zero q).symm)
  have hpq : p = q := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left ht.ne')
  exact hp (hpq ▸ hq)

theorem isConeBase_of_isRadiallyInjective {p : E} (K : Geometry.SimplicialComplex ℝ E)
    (hp : p ∉ K.space) (hrad : IsRadiallyInjective p K.space) : IsConeBase p K where
  notMem_space := hp
  radial := hrad
  indep s hs := by
    classical
    rw [← Finset.coe_insert]
    exact affineIndependent_insert_of_isRadiallyInjective (K.indep hs)
      (fun h => hp (K.convexHull_subset_space hs h))
      (fun x hx y hy => hrad x (K.convexHull_subset_space hs hx) y (K.convexHull_subset_space hs
          hy))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/RadialIndependence.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConeSlab.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem IsConeBase.le_one_of_mem_coneComplex {p x : E}
    {K : Geometry.SimplicialComplex ℝ E} (hK : IsConeBase p K)
    (hx : x ∈ K.space) {t : ℝ} (ht : 0 < t)
    (hy : p + t • (x - p) ∈ (coneComplex hK).space) : t ≤ 1 := by
  classical
  have hxp : x - p ≠ 0 := sub_ne_zero.mpr (fun h => hK.notMem_space (h ▸ hx))
  rcases (mem_coneComplex_space_iff hK).mp hy with hy | ⟨z, hz, s, hs, hs1, heq⟩
  · have hzero : t • (x - p) = 0 := add_left_cancel (hy.trans (add_zero p).symm)
    exact ((smul_eq_zero.mp hzero).elim ht.ne' hxp).elim
  · have hxz := hK.radial.eq_of_add_smul_eq hx hz ht hs heq
    rw [← hxz] at heq
    have hts : t = s := smul_left_injective ℝ hxp (add_left_cancel heq)
    exact hts.symm ▸ hs1

open Classical in
theorem IsConeBase.isRadiallyInjective_inter_slab_union_fiber {p : E}
    {K : Geometry.SimplicialComplex ℝ E} (hK : IsConeBase p K)
    (ℓ : E →ᵃ[ℝ] ℝ) {b : ℝ} (hpb : ℓ p < b) :
    IsRadiallyInjective p ((K.space ∩ ℓ ⁻¹' Icc (ℓ p) b) ∪
      ((coneComplex hK).space ∩ {x | ℓ x = b})) := by
  classical
  let B := (K.space ∩ ℓ ⁻¹' Icc (ℓ p) b) ∪ ((coneComplex hK).space ∩ {x | ℓ x = b})
  have hcone : B ⊆ (coneComplex hK).space := by
    rintro x (hx | hx)
    · exact space_subset_coneComplex_space hK hx.1
    · exact hx.1
  have hbound : ∀ x ∈ B, ℓ x ≤ b := by
    rintro x (hx | hx)
    · exact hx.2.2
    · exact hx.2.le
  have hpair : ∀ x ∈ B, ∀ y ∈ B, ∀ t : ℝ, 0 < t →
      y = p + t • (x - p) → x ∈ K.space → ℓ y = b → y = x := by
    intro x hx y hy t ht heq hxK hyb
    have ht1 := hK.le_one_of_mem_coneComplex hxK ht (heq ▸ hcone hy)
    have hheight := affineMap_apply_add_smul_sub ℓ p x t
    rw [← heq, hyb] at hheight
    have htone : t = 1 := by nlinarith [hbound x hx]
    simpa only [htone, one_smul, add_sub_cancel] using heq
  intro x hx y hy t ht heq
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hK.radial x hx.1 y hy.1 t ht heq
  · exact hpair x (Or.inl hx) y (Or.inr hy) t ht heq hx.1 hy.2
  · have hinv : x = p + t⁻¹ • (y - p) := by
      rw [heq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    exact (hpair y (Or.inl hy) x (Or.inr hx) t⁻¹ (inv_pos.mpr ht) hinv hy.1 hx.2).symm
  · have hheight := affineMap_apply_add_smul_sub ℓ p x t
    rw [← heq, hx.2, hy.2] at hheight
    have htone : t = 1 := by nlinarith
    simpa only [htone, one_smul, add_sub_cancel] using heq

open Classical in
theorem coneComplex_space_inter_slab {p : E}
    {K L : Geometry.SimplicialComplex ℝ E} (hK : IsConeBase p K) (hL : IsConeBase p L)
    (ℓ : E →ᵃ[ℝ] ℝ) {b : ℝ} (hpb : ℓ p < b)
    (hspace : L.space = (K.space ∩ ℓ ⁻¹' Icc (ℓ p) b) ∪
      ((coneComplex hK).space ∩ {x | ℓ x = b})) :
    (coneComplex hL).space = (coneComplex hK).space ∩ ℓ ⁻¹' Icc (ℓ p) b := by
  classical
  have hbase : L.space ⊆ (coneComplex hK).space ∩ ℓ ⁻¹' Icc (ℓ p) b := by
    intro x hx
    rcases hspace.subset hx with hx | hx
    · exact ⟨space_subset_coneComplex_space hK hx.1, hx.2⟩
    · exact ⟨hx.1, by change ℓ p ≤ ℓ x ∧ ℓ x ≤ b; rw [hx.2]; exact ⟨hpb.le, le_rfl⟩⟩
  have hsegment : ∀ z ∈ (coneComplex hK).space, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      p + t • (z - p) ∈ (coneComplex hK).space := by
    intro z hz t ht ht1
    rcases (mem_coneComplex_space_iff hK).mp hz with rfl | ⟨w, hw, s, hs, hs1, rfl⟩
    · simpa only [sub_self, smul_zero, add_zero] using apex_mem_coneComplex_space hK
    · rcases ht.eq_or_lt with rfl | ht
      · simpa only [zero_smul, add_zero] using apex_mem_coneComplex_space hK
      · rw [add_sub_cancel_left, smul_smul]
        exact (mem_coneComplex_space_iff hK).mpr (Or.inr ⟨w, hw, t * s, mul_pos ht hs,
          (mul_le_mul_of_nonneg_right ht1 hs.le).trans (by simpa using hs1), rfl⟩)
  apply Subset.antisymm
  · intro x hx
    rcases (mem_coneComplex_space_iff hL).mp hx with rfl | ⟨z, hz, t, ht, ht1, rfl⟩
    · exact ⟨apex_mem_coneComplex_space hK, le_rfl, hpb.le⟩
    · have hz' := hbase hz
      refine ⟨hsegment z hz'.1 t ht.le ht1, ?_⟩
      change ℓ p ≤ ℓ (p + t • (z - p)) ∧ ℓ (p + t • (z - p)) ≤ b
      rw [affineMap_apply_add_smul_sub]
      constructor <;> nlinarith [hz'.2.1, hz'.2.2]
  · rintro x ⟨hx, hxab⟩
    rcases (mem_coneComplex_space_iff hK).mp hx with rfl | ⟨z, hz, t, ht, ht1, rfl⟩
    · exact apex_mem_coneComplex_space hL
    · have hxheight : ℓ p ≤ ℓ p + t * (ℓ z - ℓ p) ∧ ℓ p + t * (ℓ z - ℓ p) ≤ b := by
        simpa only [mem_preimage, mem_Icc, affineMap_apply_add_smul_sub] using hxab
      have hpz : ℓ p ≤ ℓ z := by nlinarith [hxheight.1]
      by_cases hzb : ℓ z ≤ b
      · exact (mem_coneComplex_space_iff hL).mpr
          (Or.inr ⟨z, hspace.symm.subset (Or.inl ⟨hz, hpz, hzb⟩), t, ht, ht1, rfl⟩)
      · have hzb' : b < ℓ z := lt_of_not_ge hzb
        have hden : 0 < ℓ z - ℓ p := sub_pos.mpr (hpb.trans hzb')
        let u := (b - ℓ p) / (ℓ z - ℓ p)
        have hu : 0 < u := div_pos (sub_pos.mpr hpb) hden
        have hu1 : u ≤ 1 := (div_le_one hden).mpr (by linarith)
        have humul : u * (ℓ z - ℓ p) = b - ℓ p := div_mul_cancel₀ _ hden.ne'
        have htu : t ≤ u := by nlinarith [hxheight.2]
        let y := p + u • (z - p)
        have hyK : y ∈ (coneComplex hK).space :=
          (mem_coneComplex_space_iff hK).mpr (Or.inr ⟨z, hz, u, hu, hu1, rfl⟩)
        have hyb : ℓ y = b := by
          rw [show y = p + u • (z - p) from rfl, affineMap_apply_add_smul_sub, humul]
          ring
        refine (mem_coneComplex_space_iff hL).mpr
          (Or.inr ⟨y, hspace.symm.subset (Or.inr ⟨hyK, hyb⟩), t / u, div_pos ht hu,
            (div_le_one hu).mpr htu, ?_⟩)
        rw [show y = p + u • (z - p) from rfl, add_sub_cancel_left, smul_smul,
          div_mul_cancel₀ _ hu.ne']

open Classical in
theorem IsConeBase.exists_coneComplex_inter_slab [FiniteDimensional ℝ E] {p : E}
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] (hK : IsConeBase p K)
    (ℓ : E →ᵃ[ℝ] ℝ) {b : ℝ} (hpb : ℓ p < b) :
    ∃ (L : Geometry.SimplicialComplex ℝ E) (hL : IsConeBase p L), L.faces.Finite ∧
      L.space = (K.space ∩ ℓ ⁻¹' Icc (ℓ p) b) ∪ ((coneComplex hK).space ∩ {x | ℓ x = b}) ∧
      (coneComplex hL).space = (coneComplex hK).space ∩ ℓ ⁻¹' Icc (ℓ p) b := by
  classical
  let _ : Finite (coneComplex hK).faces := (coneComplex_faces_finite hK (Set.toFinite
      K.faces)).to_subtype
  have hfiber : IsPolyhedron ((coneComplex hK).space ∩ {x | ℓ x = b}) := by
    have h : IsPolyhedron ((coneComplex hK).space ∩ ℓ ⁻¹' Icc b b) :=
      (isPolyhedron_space (coneComplex hK)).inter_preimage isHPolytope_Icc.isPolyhedron ℓ
    rwa [show ℓ ⁻¹' Icc b b = {x | ℓ x = b} by ext x; simp [Icc_self, eq_comm]] at h
  have hpoly : IsPolyhedron ((K.space ∩ ℓ ⁻¹' Icc (ℓ p) b) ∪
      ((coneComplex hK).space ∩ {x | ℓ x = b})) :=
    ((isPolyhedron_space K).inter_preimage isHPolytope_Icc.isPolyhedron ℓ).union hfiber
  obtain ⟨L, hLfin, hspace⟩ := hpoly.exists_simplicialComplex
  have hpL : p ∉ L.space := by
    intro hp
    rcases hspace.subset hp with hp | hp
    · exact hK.notMem_space hp.1
    · exact hpb.ne hp.2
  have hL : IsConeBase p L := isConeBase_of_isRadiallyInjective L hpL (by
    rw [hspace]
    exact hK.isRadiallyInjective_inter_slab_union_fiber ℓ hpb)
  exact ⟨L, hL, hLfin, hspace, coneComplex_space_inter_slab hK hL ℓ hpb hspace⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConeSlab.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ClosedStarCone.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifoldWithBoundary.isPLBall_closedStar {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {p : E} (hp : {p} ∈ K.faces) :
    IsPLBall (n + 1) (closedStar K p) := by
  classical
  let _ : Finite (SimplicialComplex.geometricLink K {p}).faces :=
    ((Set.toFinite K.faces).subset (SimplicialComplex.geometricLink_le K {p})).to_subtype
  rw [closedStar_eq_coneComplex_space K hp]
  rcases hK p hp with hL | hL
  · exact (isConeBase_geometricLink K).isPLBall_of_isPLSphere hL
  · exact (isConeBase_geometricLink K).isPLBall_of_isPLBall hL

open Classical in
theorem exists_isPLBall_coneComplex_eq_closedStar_slab
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hdim : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : {p} ∈ K.faces) {b : ℝ} (hpb : ℓ p < b)
    (hgap : ∀ v ∈ K.vertices, v ≠ p → ℓ v < ℓ p ∨ b < ℓ v)
    (hD : IsPLBall 2 (K.space ∩ {x | ℓ x = ℓ p}))
    (hS : IsPLSphere 2 (frontier (closedStar K p ∩ ℓ ⁻¹' Icc (ℓ p) b))) :
    ∃ (L : Geometry.SimplicialComplex ℝ E) (hL : IsConeBase p L), L.faces.Finite ∧
      IsPLBall 2 L.space ∧ (coneComplex hL).space = closedStar K p ∩ ℓ ⁻¹' Icc (ℓ p) b := by
  classical
  let B := SimplicialComplex.geometricLink K {p}
  let _ : Finite B.faces :=
    ((Set.toFinite K.faces).subset (SimplicialComplex.geometricLink_le K {p})).to_subtype
  obtain ⟨L, hL, hLfin, -, hcone⟩ :=
    (isConeBase_geometricLink K (p := p)).exists_coneComplex_inter_slab
      ℓ.toLinearMap.toAffineMap hpb
  let _ : Finite L.faces := hLfin.to_subtype
  have heq : (coneComplex hL).space = closedStar K p ∩ ℓ ⁻¹' Icc (ℓ p) b := by
    rw [closedStar_eq_coneComplex_space K hp]
    exact hcone
  let A := starComplex K p
  let _ : Finite A.faces := (starComplex_faces_finite K p).to_subtype
  have hAspace : A.space = closedStar K p := starComplex_space K p hp
  have hstar : IsPLBall 3 (closedStar K p) := hK.isPLBall_closedStar hp
  have hAreg : closure (interior A.space) = A.space := by
    rw [hAspace]
    exact hstar.closure_interior_of_finrank hdim
  have hAD : IsPLBall 2 (A.space ∩ {x | ℓ.toLinearMap x = ℓ.toLinearMap p}) := by
    rw [hAspace]
    exact isPLBall_closedStar_inter_fiber K hp ℓ.toLinearMap hD
  have hreg : closure (interior (closedStar K p ∩ ℓ ⁻¹' Icc (ℓ p) b)) =
      closedStar K p ∩ ℓ ⁻¹' Icc (ℓ p) b := by
    have h := closure_interior_space_inter_slab_of_isPLBall_fiber A hAreg ℓ.toLinearMap
      (hinj.mono (fun _ hv => starComplex_faces_subset K p hv)) hpb ⟨le_rfl, hpb.le⟩
      (fun v hv => hgap v (starComplex_faces_subset K p hv)) hAD
    rwa [hAspace] at h
  have hpstar : p ∈ closedStar K p := by
    rw [closedStar_eq_coneComplex_space K hp]
    exact apex_mem_coneComplex_space (isConeBase_geometricLink K)
  have hpfront : p ∈ frontier (closedStar K p ∩ ℓ ⁻¹' Icc (ℓ p) b) := by
    rw [Topology.frontier_inter_preimage_Icc_of_ne_zero hstar.isPolyhedron.isClosed ℓ hℓ hpb.le]
    exact Or.inr ⟨hpstar, by simp⟩
  refine ⟨L, hL, hLfin, ?_, heq⟩
  apply hL.isPLBall_of_isPLSphere_frontier hdim
  · rwa [heq]
  · rwa [heq]
  · rwa [heq]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ClosedStarCone.lean ======
