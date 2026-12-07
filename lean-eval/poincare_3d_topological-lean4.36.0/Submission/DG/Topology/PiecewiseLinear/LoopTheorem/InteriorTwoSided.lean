-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/TransversePlaneNormalForm.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCrossingChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/InteriorTwoSided.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SingularGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.TransversePlaneCoordinates
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphOpen
import Submission.DG.Topology.PiecewiseLinear.VertexChartTransport
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.NormalCell
import Submission.DG.Topology.InvarianceOfDomainManifold

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TransversePlaneNormalForm.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLBoundaryCrossingAt.exists_linearEquiv_normalForm {M A B : Set E} {x : E}
    (hx : HasPLBoundaryCrossingAt M A B x) :
    ∃ (U V : Set E) (h : E → E) (L : E ≃ₗ[ℝ] ℝ × ℝ × ℝ),
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ IsPLHomeomorphOn h U V ∧ h x = 0 ∧
        ∀ᶠ y in 𝓝 x,
          (y ∈ M ↔ 0 ≤ (L (h y)).1) ∧
            (y ∈ A ↔ (L (h y)).2.2 = 0 ∧ 0 ≤ (L (h y)).1) ∧
              (y ∈ B ↔ (L (h y)).2.1 = 0 ∧ 0 ≤ (L (h y)).1) ∧
                (y ∈ A ∩ B ↔ (L (h y)).2 = 0 ∧ 0 ≤ (L (h y)).1) := by
  obtain ⟨U, V, h, P, Q, ℓ, hU, hV, hxU, hPLh, hhx, hP, hQ, hPQ, hsup, hu, hnear⟩ := hx
  obtain ⟨L, h1, h2, h3, h4⟩ :=
    exists_linearEquiv_of_transverse_planes_of_transverse_functional hP hQ hPQ hsup hu
  have hbranch : ∀ z : E, ((L z).2.2 = 0 ∧ (L z).2.1 = 0) ↔ (L z).2 = 0 := by
    intro z
    rw [← h1 z, ← h2 z, ← Submodule.mem_inf]
    exact h3 z
  refine ⟨U, V, h, L, hU, hV, hxU, hPLh, hhx, ?_⟩
  filter_upwards [hnear] with y hy
  obtain ⟨hM, hA, hB⟩ := hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM, h4 (h y)]
  · rw [hA, h1 (h y), h4 (h y)]
  · rw [hB, h2 (h y), h4 (h y)]
  · rw [Set.mem_inter_iff, hA, hB]
    constructor
    · rintro ⟨⟨hPy, hge⟩, hQy, -⟩
      refine ⟨(hbranch (h y)).mp ⟨(h1 (h y)).mp hPy, (h2 (h y)).mp hQy⟩, ?_⟩
      rw [← h4 (h y)]
      exact hge
    · rintro ⟨hz, hge⟩
      obtain ⟨hz2, hz1⟩ := (hbranch (h y)).mpr hz
      have hge' : 0 ≤ ℓ (h y) := by
        rw [h4 (h y)]
        exact hge
      exact ⟨⟨(h1 (h y)).mpr hz2, hge'⟩, (h2 (h y)).mpr hz1, hge'⟩

theorem HasPLCrossingAt.exists_linearEquiv_normalForm {A B : Set E} {x : E}
    (hx : HasPLCrossingAt A B x) :
    ∃ (U V : Set E) (h : E → E) (L : E ≃ₗ[ℝ] ℝ × ℝ × ℝ),
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ IsPLHomeomorphOn h U V ∧ h x = 0 ∧
        ((∀ᶠ y in 𝓝 x, (y ∈ A ↔ (L (h y)).2.2 = 0) ∧ (y ∈ B ↔ (L (h y)).2.1 = 0)) ∨
          (∀ᶠ y in 𝓝 x, (y ∈ A ↔ (L (h y)).2.2 = 0) ∧
              (y ∈ B ↔ (L (h y)).2.1 = 0 ∧ 0 ≤ (L (h y)).1)) ∨
            ∀ᶠ y in 𝓝 x, (y ∈ A ↔ (L (h y)).2.2 = 0 ∧ 0 ≤ (L (h y)).1) ∧
              (y ∈ B ↔ (L (h y)).2.1 = 0)) := by
  obtain ⟨U, V, h, P, Q, α, β, hU, hV, hxU, hPLh, hhx, hP, hQ, hPQ, hsup, hα, hβ, hzero, hnear⟩ :=
    hx
  rcases hzero with rfl | rfl
  · rcases hβ with rfl | hβ'
    · obtain ⟨L, h1, h2⟩ := exists_linearEquiv_of_transverse_planes hP hQ hPQ hsup
      refine ⟨U, V, h, L, hU, hV, hxU, hPLh, hhx, Or.inl ?_⟩
      filter_upwards [hnear] with y hy
      obtain ⟨hA, hB⟩ := hy
      simp only [LinearMap.zero_apply, le_refl, and_true] at hA hB
      exact ⟨by rw [hA, h1 (h y)], by rw [hB, h2 (h y)]⟩
    · obtain ⟨L, h1, h2, -, h4⟩ :=
        exists_linearEquiv_of_transverse_planes_of_transverse_functional hP hQ hPQ hsup
          (exists_mem_apply_eq_one_of_exists_mem_apply_ne_zero hβ')
      refine ⟨U, V, h, L, hU, hV, hxU, hPLh, hhx, Or.inr (Or.inl ?_)⟩
      filter_upwards [hnear] with y hy
      obtain ⟨hA, hB⟩ := hy
      simp only [LinearMap.zero_apply, le_refl, and_true] at hA
      exact ⟨by rw [hA, h1 (h y)], by rw [hB, h2 (h y), h4 (h y)]⟩
  · rcases hα with rfl | hα'
    · obtain ⟨L, h1, h2⟩ := exists_linearEquiv_of_transverse_planes hP hQ hPQ hsup
      refine ⟨U, V, h, L, hU, hV, hxU, hPLh, hhx, Or.inl ?_⟩
      filter_upwards [hnear] with y hy
      obtain ⟨hA, hB⟩ := hy
      simp only [LinearMap.zero_apply, le_refl, and_true] at hA hB
      exact ⟨by rw [hA, h1 (h y)], by rw [hB, h2 (h y)]⟩
    · obtain ⟨L, h1, h2, -, h4⟩ :=
        exists_linearEquiv_of_transverse_planes_of_transverse_functional hP hQ hPQ hsup
          (exists_mem_apply_eq_one_of_exists_mem_apply_ne_zero hα')
      refine ⟨U, V, h, L, hU, hV, hxU, hPLh, hhx, Or.inr (Or.inr ?_)⟩
      filter_upwards [hnear] with y hy
      obtain ⟨hA, hB⟩ := hy
      simp only [LinearMap.zero_apply, le_refl, and_true] at hB
      exact ⟨by rw [hA, h1 (h y), h4 (h y)], by rw [hB, h2 (h y)]⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TransversePlaneNormalForm.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCrossingChart.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem frontier_fst_nonneg :
    frontier {z : ℝ × ℝ × ℝ | 0 ≤ z.1} = {z : ℝ × ℝ × ℝ | z.1 = 0} := by
  change frontier ((Prod.fst : ℝ × ℝ × ℝ → ℝ) ⁻¹' Ici 0) = _
  rw [← isOpenMap_fst.preimage_frontier_eq_frontier_preimage continuous_fst, frontier_Ici]
  rfl

theorem HasPLBoundaryCrossingAt.exists_openPartialHomeomorph_halfSpace
    {M A B W : Set E} {x : E} (hx : HasPLBoundaryCrossingAt M A B x) (hW : W ∈ 𝓝 x) :
    ∃ e : OpenPartialHomeomorph E (ℝ × ℝ × ℝ),
      x ∈ e.source ∧ e.source ⊆ W ∧ e x = 0 ∧
        IsPiecewiseAffineOn e e.source ∧ IsPiecewiseAffineOn e.symm e.target ∧
          e.IsImage M {z | 0 ≤ z.1} ∧ e.IsImage (frontier M) {z | z.1 = 0} ∧
            e.IsImage A {z | z.2.2 = 0 ∧ 0 ≤ z.1} ∧
              e.IsImage B {z | z.2.1 = 0 ∧ 0 ≤ z.1} ∧
                e.IsImage (A ∩ B) {z | z.2 = 0 ∧ 0 ≤ z.1} := by
  obtain ⟨U, V, h, L, hU, hV, hxU, hh, hhx, hnear⟩ := hx.exists_linearEquiv_normalForm
  let φ : E → ℝ × ℝ × ℝ := fun y => L (h y)
  have hV' : IsOpen ((fun y => L y) '' V) :=
    L.toContinuousLinearEquiv.toHomeomorph.isOpenMap V hV
  have hφ : IsPLHomeomorphOn φ U ((fun y => L y) '' V) :=
    hh.trans (isPLHomeomorphOn_linearEquiv L hV)
  have hN : {y | y ∈ U ∧ y ∈ W ∧ (y ∈ M ↔ 0 ≤ (φ y).1) ∧
      (y ∈ A ↔ (φ y).2.2 = 0 ∧ 0 ≤ (φ y).1) ∧
      (y ∈ B ↔ (φ y).2.1 = 0 ∧ 0 ≤ (φ y).1)} ∈ 𝓝 x := by
    filter_upwards [hU.mem_nhds hxU, hW, hnear] with y hyU hyW hy
    exact ⟨hyU, hyW, hy.1, hy.2.1, hy.2.2.1⟩
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp hN
  have hOU : O ⊆ U := fun y hy => (hOsub hy).1
  have hO' : IsOpen (φ '' O) := hφ.isOpen_image_of_isOpen hV' hO hOU
  have hφO := hφ.restrict_isOpen hO hOU hO'
  let e := hφO.toOpenPartialHomeomorph hO hO'
  have hM : e.IsImage M {z | 0 ≤ z.1} := by
    intro y hy
    exact (hOsub hy).2.2.1.symm
  have hBd : e.IsImage (frontier M) {z | z.1 = 0} := by
    simpa only [frontier_fst_nonneg] using hM.frontier
  refine ⟨e, hxO, fun y hy => (hOsub hy).2.1, ?_, hφO.isPiecewiseAffineOn,
    hφO.isPiecewiseAffineOn_invFunOn, hM, hBd, ?_, ?_, ?_⟩
  · change L (h x) = 0
    rw [hhx, map_zero]
  · intro y hy
    exact (hOsub hy).2.2.2.1.symm
  · intro y hy
    exact (hOsub hy).2.2.2.2.symm
  · intro y hy
    change ((φ y).2 = 0 ∧ 0 ≤ (φ y).1) ↔ y ∈ A ∩ B
    rw [mem_inter_iff, (hOsub hy).2.2.2.1, (hOsub hy).2.2.2.2,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    tauto

theorem HasPLBoundaryCrossingAt.exists_openPartialHomeomorph_slab_left
    {M A B W : Set E} {x : E} (hx : HasPLBoundaryCrossingAt M A B x) (hW : W ∈ 𝓝 x)
    {c : ℝ} (hc : 0 < c) :
    ∃ e : OpenPartialHomeomorph E (ℝ × ℝ × ℝ),
      x ∈ e.source ∧ e.source ⊆ W ∧ e x = 0 ∧
        IsPiecewiseAffineOn e e.source ∧ IsPiecewiseAffineOn e.symm e.target ∧
          (∀ y ∈ e.source, (e y).1 < c) ∧
            e.IsImage M {z | 0 ≤ z.1 ∧ z.1 ≤ c} ∧
              e.IsImage (frontier M) {z | z.1 = 0 ∨ z.1 = c} ∧
                e.IsImage A {z | z.2.2 = 0 ∧ 0 ≤ z.1 ∧ z.1 ≤ c} ∧
                  e.IsImage B {z | z.2.1 = 0 ∧ 0 ≤ z.1 ∧ z.1 ≤ c} ∧
                    e.IsImage (A ∩ B) {z | z.2 = 0 ∧ 0 ≤ z.1 ∧ z.1 ≤ c} := by
  obtain ⟨e, hxe, heW, he0, he, hei, hM, hBd, hA, hB, hAB⟩ :=
    hx.exists_openPartialHomeomorph_halfSpace hW
  have hlt : {y | (e y).1 < c} ∈ 𝓝 x :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hxe)).fst.preimage_mem_nhds
      (Iio_mem_nhds (by simpa only [he0, Prod.fst_zero] using hc))
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp hlt
  let e' := e.restrOpen O hO
  have hsrc : e'.source ⊆ e.source := inter_subset_left
  have htgt : e'.target ⊆ e.target := inter_subset_left
  have hbound : ∀ y ∈ e'.source, (e y).1 < c := fun y hy => hOsub hy.2
  refine ⟨e', ⟨hxe, hxO⟩, hsrc.trans heW, he0,
    he.mono e'.open_source hsrc, hei.mono e'.open_target htgt, hbound, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    change (0 ≤ (e y).1 ∧ (e y).1 ≤ c) ↔ y ∈ M
    exact ⟨fun hz => (hM hy.1).mp hz.1,
      fun hz => ⟨(hM hy.1).mpr hz, (hbound y hy).le⟩⟩
  · intro y hy
    change ((e y).1 = 0 ∨ (e y).1 = c) ↔ y ∈ frontier M
    rw [or_iff_left (hbound y hy).ne]
    exact hBd hy.1
  · intro y hy
    change ((e y).2.2 = 0 ∧ 0 ≤ (e y).1 ∧ (e y).1 ≤ c) ↔ y ∈ A
    exact ⟨fun hz => (hA hy.1).mp ⟨hz.1, hz.2.1⟩,
      fun hz => ⟨((hA hy.1).mpr hz).1, ((hA hy.1).mpr hz).2, (hbound y hy).le⟩⟩
  · intro y hy
    change ((e y).2.1 = 0 ∧ 0 ≤ (e y).1 ∧ (e y).1 ≤ c) ↔ y ∈ B
    exact ⟨fun hz => (hB hy.1).mp ⟨hz.1, hz.2.1⟩,
      fun hz => ⟨((hB hy.1).mpr hz).1, ((hB hy.1).mpr hz).2, (hbound y hy).le⟩⟩
  · intro y hy
    change ((e y).2 = 0 ∧ 0 ≤ (e y).1 ∧ (e y).1 ≤ c) ↔ y ∈ A ∩ B
    exact ⟨fun hz => (hAB hy.1).mp ⟨hz.1, hz.2.1⟩,
      fun hz => ⟨((hAB hy.1).mpr hz).1, ((hAB hy.1).mpr hz).2, (hbound y hy).le⟩⟩

theorem HasPLBoundaryCrossingAt.exists_openPartialHomeomorph_slab_right
    {M A B W : Set E} {x : E} (hx : HasPLBoundaryCrossingAt M A B x) (hW : W ∈ 𝓝 x)
    {c : ℝ} (hc : 0 < c) :
    ∃ e : OpenPartialHomeomorph E (ℝ × ℝ × ℝ),
      x ∈ e.source ∧ e.source ⊆ W ∧ e x = (c, 0, 0) ∧
        IsPiecewiseAffineOn e e.source ∧ IsPiecewiseAffineOn e.symm e.target ∧
          (∀ y ∈ e.source, 0 < (e y).1) ∧
            e.IsImage M {z | 0 ≤ z.1 ∧ z.1 ≤ c} ∧
              e.IsImage (frontier M) {z | z.1 = 0 ∨ z.1 = c} ∧
                e.IsImage A {z | z.2.2 = 0 ∧ 0 ≤ z.1 ∧ z.1 ≤ c} ∧
                  e.IsImage B {z | z.2.1 = 0 ∧ 0 ≤ z.1 ∧ z.1 ≤ c} ∧
                    e.IsImage (A ∩ B) {z | z.2 = 0 ∧ 0 ≤ z.1 ∧ z.1 ≤ c} := by
  obtain ⟨e, hxe, heW, he0, he, hei, hlt, hM, hBd, hA, hB, hAB⟩ :=
    hx.exists_openPartialHomeomorph_slab_left hW hc
  let r : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
    (Homeomorph.subLeft c).prodCongr (Homeomorph.refl (ℝ × ℝ))
  let R : (ℝ × ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ × ℝ) :=
    (AffineMap.const ℝ (ℝ × ℝ × ℝ) c -
      (LinearMap.fst ℝ ℝ (ℝ × ℝ)).toAffineMap).prod
      (LinearMap.snd ℝ ℝ (ℝ × ℝ)).toAffineMap
  have hr : IsPiecewiseAffineOn r univ :=
    (isPiecewiseAffineOn_of_affine R isOpen_univ).congr fun _ _ => rfl
  have hri : IsPiecewiseAffineOn r.symm univ := by
    refine (isPiecewiseAffineOn_of_affine R isOpen_univ).congr ?_
    intro y _
    change (-y.1 + c, y.2) = (c - y.1, y.2)
    rw [sub_eq_add_neg, add_comm (-y.1) c]
  let e' := e.trans r.toOpenPartialHomeomorph
  have hsource : e'.source = e.source := by
    change e.source ∩ e ⁻¹' univ = e.source
    rw [preimage_univ, inter_univ]
  have he' : IsPiecewiseAffineOn e' e'.source := by
    have hcomp := hr.comp he
    exact hcomp
  have hei' : IsPiecewiseAffineOn e'.symm e'.target := hei.comp hri
  have hinterval (t : ℝ) : (0 ≤ c - t ∧ c - t ≤ c) ↔ (0 ≤ t ∧ t ≤ c) := by
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hends (t : ℝ) : (c - t = 0 ∨ c - t = c) ↔ (t = 0 ∨ t = c) := by
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  refine ⟨e', hsource.symm ▸ hxe, hsource.symm ▸ heW, ?_, he', hei', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (c - (e x).1, (e x).2) = (c, 0, 0)
    rw [he0]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    rfl
  · intro y hy
    change 0 < c - (e y).1
    exact sub_pos.mpr (hlt y (hsource ▸ hy))
  · intro y hy
    change (0 ≤ c - (e y).1 ∧ c - (e y).1 ≤ c) ↔ y ∈ M
    rw [hinterval]
    exact hM (hsource ▸ hy)
  · intro y hy
    change (c - (e y).1 = 0 ∨ c - (e y).1 = c) ↔ y ∈ frontier M
    rw [hends]
    exact hBd (hsource ▸ hy)
  · intro y hy
    change ((e y).2.2 = 0 ∧ 0 ≤ c - (e y).1 ∧ c - (e y).1 ≤ c) ↔ y ∈ A
    rw [hinterval]
    exact hA (hsource ▸ hy)
  · intro y hy
    change ((e y).2.1 = 0 ∧ 0 ≤ c - (e y).1 ∧ c - (e y).1 ≤ c) ↔ y ∈ B
    rw [hinterval]
    exact hB (hsource ▸ hy)
  · intro y hy
    change ((e y).2 = 0 ∧ 0 ≤ c - (e y).1 ∧ c - (e y).1 ≤ c) ↔ y ∈ A ∩ B
    rw [hinterval]
    exact hAB (hsource ▸ hy)

theorem HasPLCrossingAt.exists_openPartialHomeomorph_slab_interior
    {M A B W : Set E} {x : E} (hx : HasPLCrossingAt A B x) (hxM : x ∈ interior M)
    (hW : W ∈ 𝓝 x) {c r : ℝ} (hr : 0 < r) (hrc : r < c) :
    ∃ e : OpenPartialHomeomorph E (ℝ × ℝ × ℝ),
      x ∈ e.source ∧ e.source ⊆ W ∧ e x = (r, 0, 0) ∧
        IsPiecewiseAffineOn e e.source ∧ IsPiecewiseAffineOn e.symm e.target ∧
          (∀ y ∈ e.source, 0 < (e y).1 ∧ (e y).1 < c) ∧
            e.IsImage M {z | 0 ≤ z.1 ∧ z.1 ≤ c} ∧
              e.IsImage (frontier M) {z | z.1 = 0 ∨ z.1 = c} ∧
                (∀ y ∈ e.source, y ∈ A → (e y).2.2 = 0) ∧
                  (∀ y ∈ e.source, y ∈ B → (e y).2.1 = 0) := by
  obtain ⟨U, V, h, L, hU, hV, hxU, hh, hhx, hcase⟩ := hx.exists_linearEquiv_normalForm
  have hnear : ∀ᶠ y in 𝓝 x,
      (y ∈ A → (L (h y)).2.2 = 0) ∧ (y ∈ B → (L (h y)).2.1 = 0) := by
    rcases hcase with hc | hc | hc
    · filter_upwards [hc] with y hy
      exact ⟨fun hyA => hy.1.mp hyA, fun hyB => hy.2.mp hyB⟩
    · filter_upwards [hc] with y hy
      exact ⟨fun hyA => hy.1.mp hyA, fun hyB => (hy.2.mp hyB).1⟩
    · filter_upwards [hc] with y hy
      exact ⟨fun hyA => (hy.1.mp hyA).1, fun hyB => hy.2.mp hyB⟩
  let t : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) := Homeomorph.addRight (r, 0, 0)
  let φ : E → ℝ × ℝ × ℝ := fun y => t (L (h y))
  have hV' : IsOpen ((fun y => L y) '' V) :=
    L.toContinuousLinearEquiv.toHomeomorph.isOpenMap V hV
  have ht : IsPiecewiseAffineOn t univ :=
    (isPLHomeomorphOn_add_const (r, (0 : ℝ), (0 : ℝ))).isPiecewiseAffineOn
  have hφ : IsPLHomeomorphOn φ U (t '' ((fun y => L y) '' V)) :=
    (hh.trans (isPLHomeomorphOn_linearEquiv L hV)).postcomp_openPartialHomeomorph
      t.toOpenPartialHomeomorph ht (subset_univ _)
  have hφopen : IsOpen (t '' ((fun y => L y) '' V)) := t.isOpenMap _ hV'
  have hφx : φ x = (r, 0, 0) := by
    change L (h x) + (r, 0, 0) = (r, 0, 0)
    rw [hhx, map_zero, zero_add]
  have hcont : ContinuousAt (fun y => (φ y).1) x :=
    (hφ.isPiecewiseAffineOn.continuousOn.continuousAt (hU.mem_nhds hxU)).fst
  have hgt : {y | 0 < (φ y).1} ∈ 𝓝 x :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds (a := (0 : ℝ)) (by simpa only [hφx] using hr))
  have hlt : {y | (φ y).1 < c} ∈ 𝓝 x :=
    hcont.preimage_mem_nhds (Iio_mem_nhds (by simpa only [hφx] using hrc))
  have hN : {y | y ∈ U ∧ y ∈ W ∧ y ∈ interior M ∧ 0 < (φ y).1 ∧ (φ y).1 < c ∧
      (y ∈ A → (φ y).2.2 = 0) ∧ (y ∈ B → (φ y).2.1 = 0)} ∈ 𝓝 x := by
    filter_upwards [hU.mem_nhds hxU, hW, isOpen_interior.mem_nhds hxM, hgt, hlt, hnear]
      with y hyU hyW hyM hygt hylt hy
    refine ⟨hyU, hyW, hyM, hygt, hylt, ?_, ?_⟩
    · intro hyA
      change (L (h y)).2.2 + 0 = 0
      rw [hy.1 hyA, zero_add]
    · intro hyB
      change (L (h y)).2.1 + 0 = 0
      rw [hy.2 hyB, zero_add]
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp hN
  have hOU : O ⊆ U := fun y hy => (hOsub hy).1
  have hO' : IsOpen (φ '' O) := hφ.isOpen_image_of_isOpen hφopen hO hOU
  have hφO := hφ.restrict_isOpen hO hOU hO'
  let e := hφO.toOpenPartialHomeomorph hO hO'
  refine ⟨e, hxO, fun y hy => (hOsub hy).2.1, hφx, hφO.isPiecewiseAffineOn,
    hφO.isPiecewiseAffineOn_invFunOn, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun y hy => ⟨(hOsub hy).2.2.2.1, (hOsub hy).2.2.2.2.1⟩
  · intro y hy
    exact iff_of_true ⟨(hOsub hy).2.2.2.1.le, (hOsub hy).2.2.2.2.1.le⟩
      (interior_subset (hOsub hy).2.2.1)
  · intro y hy
    have hnot : y ∉ frontier M :=
      (mem_interior_iff_notMem_frontier (interior_subset (hOsub hy).2.2.1)).mp
        (hOsub hy).2.2.1
    exact iff_of_false (fun hz => hz.elim (hOsub hy).2.2.2.1.ne'
      (hOsub hy).2.2.2.2.1.ne) hnot
  · exact fun y hy => (hOsub hy).2.2.2.2.2.1
  · exact fun y hy => (hOsub hy).2.2.2.2.2.2

def HasPLTwoSidedCrossingAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : Set F) (x : F) : Prop :=
  ∃ (U V : Set F) (h : F → F) (P Q : Submodule ℝ F),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ IsPLHomeomorphOn h U V ∧ h x = 0 ∧
      Module.finrank ℝ P = 2 ∧ Module.finrank ℝ Q = 2 ∧
        Module.finrank ℝ (P ⊓ Q : Submodule ℝ F) = 1 ∧ P ⊔ Q = ⊤ ∧
          ∀ᶠ y in 𝓝 x, (y ∈ A ↔ h y ∈ P) ∧ (y ∈ B ↔ h y ∈ Q)

theorem HasPLTwoSidedCrossingAt.hasPLCrossingAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A B : Set F} {x : F} (hx : HasPLTwoSidedCrossingAt A B x) :
    HasPLCrossingAt A B x := by
  obtain ⟨U, V, h, P, Q, hU, hV, hxU, hh, hhx, hP, hQ, hI, hsup, hnear⟩ := hx
  refine ⟨U, V, h, P, Q, 0, 0, hU, hV, hxU, hh, hhx, hP, hQ, hI, hsup, Or.inl rfl,
    Or.inl rfl, Or.inl rfl, ?_⟩
  filter_upwards [hnear] with y hy
  refine ⟨?_, ?_⟩
  · simpa only [LinearMap.zero_apply, le_refl, and_true] using hy.1
  · simpa only [LinearMap.zero_apply, le_refl, and_true] using hy.2

theorem HasPLTwoSidedCrossingAt.exists_linearEquiv_normalForm {A B : Set E} {x : E}
    (hx : HasPLTwoSidedCrossingAt A B x) :
    ∃ (U V : Set E) (h : E → E) (L : E ≃ₗ[ℝ] ℝ × ℝ × ℝ),
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ IsPLHomeomorphOn h U V ∧ h x = 0 ∧
        ∀ᶠ y in 𝓝 x, (y ∈ A ↔ (L (h y)).2.2 = 0) ∧ (y ∈ B ↔ (L (h y)).2.1 = 0) := by
  obtain ⟨U, V, h, P, Q, hU, hV, hxU, hh, hhx, hP, hQ, hI, hsup, hnear⟩ := hx
  obtain ⟨L, h1, h2⟩ := exists_linearEquiv_of_transverse_planes hP hQ hI hsup
  refine ⟨U, V, h, L, hU, hV, hxU, hh, hhx, ?_⟩
  filter_upwards [hnear] with y hy
  exact ⟨hy.1.trans (h1 (h y)), hy.2.trans (h2 (h y))⟩

theorem HasPLTwoSidedCrossingAt.exists_openPartialHomeomorph_slab_interior_isImage
    {M A B W : Set E} {x : E} (hx : HasPLTwoSidedCrossingAt A B x) (hxM : x ∈ interior M)
    (hW : W ∈ 𝓝 x) {c r : ℝ} (hr : 0 < r) (hrc : r < c) :
    ∃ e : OpenPartialHomeomorph E (ℝ × ℝ × ℝ),
      x ∈ e.source ∧ e.source ⊆ W ∧ e x = (r, 0, 0) ∧
        IsPiecewiseAffineOn e e.source ∧ IsPiecewiseAffineOn e.symm e.target ∧
          (∀ y ∈ e.source, 0 < (e y).1 ∧ (e y).1 < c) ∧
            e.IsImage M {z | 0 ≤ z.1 ∧ z.1 ≤ c} ∧
              e.IsImage (frontier M) {z | z.1 = 0 ∨ z.1 = c} ∧
                e.IsImage A {z | z.2.2 = 0} ∧
                  e.IsImage B {z | z.2.1 = 0} ∧
                    e.IsImage (A ∩ B) {z | z.2 = 0} := by
  obtain ⟨U, V, h, L, hU, hV, hxU, hh, hhx, hnear⟩ := hx.exists_linearEquiv_normalForm
  let t : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) := Homeomorph.addRight (r, 0, 0)
  let φ : E → ℝ × ℝ × ℝ := fun y => t (L (h y))
  have hV' : IsOpen ((fun y => L y) '' V) :=
    L.toContinuousLinearEquiv.toHomeomorph.isOpenMap V hV
  have ht : IsPiecewiseAffineOn t univ :=
    (isPLHomeomorphOn_add_const (r, (0 : ℝ), (0 : ℝ))).isPiecewiseAffineOn
  have hφ : IsPLHomeomorphOn φ U (t '' ((fun y => L y) '' V)) :=
    (hh.trans (isPLHomeomorphOn_linearEquiv L hV)).postcomp_openPartialHomeomorph
      t.toOpenPartialHomeomorph ht (subset_univ _)
  have hφopen : IsOpen (t '' ((fun y => L y) '' V)) := t.isOpenMap _ hV'
  have hφx : φ x = (r, 0, 0) := by
    change L (h x) + (r, 0, 0) = (r, 0, 0)
    rw [hhx, map_zero, zero_add]
  have hsheetA : ∀ y : E, (φ y).2.2 = (L (h y)).2.2 := by
    intro y
    change (L (h y)).2.2 + 0 = (L (h y)).2.2
    rw [add_zero]
  have hsheetB : ∀ y : E, (φ y).2.1 = (L (h y)).2.1 := by
    intro y
    change (L (h y)).2.1 + 0 = (L (h y)).2.1
    rw [add_zero]
  have hcont : ContinuousAt (fun y => (φ y).1) x :=
    (hφ.isPiecewiseAffineOn.continuousOn.continuousAt (hU.mem_nhds hxU)).fst
  have hgt : {y | 0 < (φ y).1} ∈ 𝓝 x :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds (a := (0 : ℝ)) (by simpa only [hφx] using hr))
  have hlt : {y | (φ y).1 < c} ∈ 𝓝 x :=
    hcont.preimage_mem_nhds (Iio_mem_nhds (by simpa only [hφx] using hrc))
  have hN : {y | y ∈ U ∧ y ∈ W ∧ y ∈ interior M ∧ 0 < (φ y).1 ∧ (φ y).1 < c ∧
      (y ∈ A ↔ (φ y).2.2 = 0) ∧ (y ∈ B ↔ (φ y).2.1 = 0)} ∈ 𝓝 x := by
    filter_upwards [hU.mem_nhds hxU, hW, isOpen_interior.mem_nhds hxM, hgt, hlt, hnear]
      with y hyU hyW hyM hygt hylt hy
    refine ⟨hyU, hyW, hyM, hygt, hylt, ?_, ?_⟩
    · rw [hsheetA y]
      exact hy.1
    · rw [hsheetB y]
      exact hy.2
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp hN
  have hOU : O ⊆ U := fun y hy => (hOsub hy).1
  have hO' : IsOpen (φ '' O) := hφ.isOpen_image_of_isOpen hφopen hO hOU
  have hφO := hφ.restrict_isOpen hO hOU hO'
  let e := hφO.toOpenPartialHomeomorph hO hO'
  refine ⟨e, hxO, fun y hy => (hOsub hy).2.1, hφx, hφO.isPiecewiseAffineOn,
    hφO.isPiecewiseAffineOn_invFunOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun y hy => ⟨(hOsub hy).2.2.2.1, (hOsub hy).2.2.2.2.1⟩
  · intro y hy
    exact iff_of_true ⟨(hOsub hy).2.2.2.1.le, (hOsub hy).2.2.2.2.1.le⟩
      (interior_subset (hOsub hy).2.2.1)
  · intro y hy
    have hnot : y ∉ frontier M :=
      (mem_interior_iff_notMem_frontier (interior_subset (hOsub hy).2.2.1)).mp
        (hOsub hy).2.2.1
    exact iff_of_false (fun hz => hz.elim (hOsub hy).2.2.2.1.ne'
      (hOsub hy).2.2.2.2.1.ne) hnot
  · intro y hy
    exact (hOsub hy).2.2.2.2.2.1.symm
  · intro y hy
    exact (hOsub hy).2.2.2.2.2.2.symm
  · intro y hy
    change (φ y).2 = 0 ↔ y ∈ A ∩ B
    rw [mem_inter_iff, (hOsub hy).2.2.2.2.2.1, (hOsub hy).2.2.2.2.2.2, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero]
    tauto

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCrossingChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/InteriorTwoSided.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

def HasPLTwoSidedDoubleCrossingAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (P : Set E) (y : F) : Prop :=
  ∃ (a b : E) (A B : Set E), a ∈ A ∧ b ∈ B ∧ f a = y ∧ f b = y ∧
    A ⊆ P ∧ B ⊆ P ∧ Disjoint A B ∧ A ∈ 𝓝[P] a ∧ B ∈ 𝓝[P] b ∧
      IsPLHomeomorphOn f A (f '' A) ∧ IsPLHomeomorphOn f B (f '' B) ∧
        HasPLTwoSidedCrossingAt (f '' A) (f '' B) y ∧ ∀ᶠ z in 𝓝 y, P ∩ f ⁻¹' {z} ⊆ A ∪ B

theorem HasPLTwoSidedDoubleCrossingAt.hasPLDoubleCrossingAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {P : Set E} {y : F} (hc : HasPLTwoSidedDoubleCrossingAt f P y) :
    HasPLDoubleCrossingAt f P y := by
  obtain ⟨a, b, A, B, haA, hbB, hfa, hfb, hAP, hBP, hdisj, hAnhds, hBnhds, hfA, hfB,
    hcross, hfiber⟩ := hc
  exact ⟨a, b, A, B, haA, hbB, hfa, hfb, hAP, hBP, hdisj, hAnhds, hBnhds, hfA, hfB,
    hcross.hasPLCrossingAt, hfiber⟩

theorem mem_frontier_of_halfPlane_sheet_model {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (hEdim : Module.finrank ℝ E = 2) {f : E → F} {P C : Set E}
    {a : E} {y : F} (haC : a ∈ C) (hCP : C ⊆ P) (hCnhds : C ∈ 𝓝[P] a) (hfay : f a = y)
    (hfC : IsPLHomeomorphOn f C (f '' C)) {U V : Set F} {h : F → F} {R : Submodule ℝ F}
    {ℓ : F →ₗ[ℝ] ℝ} (hU : IsOpen U) (hyU : y ∈ U) (hh : IsPLHomeomorphOn h U V)
    (hhy : h y = 0) (hRdim : Module.finrank ℝ R = 2) {u : F} (huR : u ∈ R) (hℓu : ℓ u ≠ 0)
    (hlocal : ∀ᶠ z in 𝓝 y, z ∈ f '' C ↔ h z ∈ R ∧ 0 ≤ ℓ (h z)) :
    a ∈ frontier P := by
  obtain ⟨w, hwR, hℓw⟩ : ∃ w ∈ R, ℓ w = 1 := by
    refine ⟨(ℓ u)⁻¹ • u, R.smul_mem _ huR, ?_⟩
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓu]
  have haP : a ∈ P := hCP haC
  refine (mem_frontier_iff_notMem_interior haP).mpr ?_
  intro haInt
  have hCnhds' : C ∈ 𝓝 a := by
    obtain ⟨O, hO, hOP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hCnhds
    refine Filter.mem_of_superset (Filter.inter_mem hO (isOpen_interior.mem_nhds haInt)) ?_
    intro x hx
    exact hOP ⟨hx.1, interior_subset hx.2⟩
  have hfcont : ContinuousAt f a :=
    (hfC.isPiecewiseAffineOn.continuousOn a haC).continuousAt hCnhds'
  let L : Set F := {z | z ∈ f '' C ↔ h z ∈ R ∧ 0 ≤ ℓ (h z)}
  have hL : L ∈ 𝓝 y := by
    change ∀ᶠ z in 𝓝 y, z ∈ f '' C ↔ h z ∈ R ∧ 0 ≤ ℓ (h z)
    exact hlocal
  have hUpre : f ⁻¹' U ∈ 𝓝 a := by
    apply hfcont
    rw [hfay]
    exact hU.mem_nhds hyU
  have hLpre : f ⁻¹' L ∈ 𝓝 a := by
    apply hfcont
    rw [hfay]
    exact hL
  have hsource : C ∩ f ⁻¹' U ∩ f ⁻¹' L ∈ 𝓝 a :=
    Filter.inter_mem (Filter.inter_mem hCnhds' hUpre) hLpre
  obtain ⟨W, hWsub, hWopen, haW⟩ := mem_nhds_iff.mp hsource
  let e : R ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hRdim)
  let g : E → EuclideanSpace ℝ (Fin 2) := fun x ↦ e (R.orthogonalProjectionOnto (h (f x)))
  have hWdata (x : E) (hxW : x ∈ W) :
      x ∈ C ∧ f x ∈ U ∧ h (f x) ∈ R ∧ 0 ≤ ℓ (h (f x)) := by
    have hx := hWsub hxW
    have hxlocal : f x ∈ f '' C ↔ h (f x) ∈ R ∧ 0 ≤ ℓ (h (f x)) := hx.2
    exact ⟨hx.1.1, hx.1.2, hxlocal.mp ⟨x, hx.1.1, rfl⟩⟩
  have hgcont : ContinuousOn g W := by
    have hfW : ContinuousOn f W :=
      hfC.isPiecewiseAffineOn.continuousOn.mono fun x hx ↦ (hWdata x hx).1
    have hhW : ContinuousOn (h ∘ f) W :=
      hh.isPiecewiseAffineOn.continuousOn.comp hfW fun x hx ↦ (hWdata x hx).2.1
    have hproj : Continuous fun z : F ↦ e (R.orthogonalProjectionOnto z) :=
      e.continuous.comp R.orthogonalProjectionOnto.continuous
    simpa only [g, Function.comp_apply, Function.comp_def] using
      hproj.continuousOn.comp hhW (fun _ _ ↦ mem_univ _)
  have hginj : InjOn g W := by
    intro x hx z hz hxz
    obtain ⟨hxC, hxU, hxR, -⟩ := hWdata x hx
    obtain ⟨hzC, hzU, hzR, -⟩ := hWdata z hz
    have hprojx : R.orthogonalProjectionOnto (h (f x)) = (⟨h (f x), hxR⟩ : R) :=
      R.orthogonalProjectionOnto_mem_subspace_eq_self ⟨h (f x), hxR⟩
    have hprojz : R.orthogonalProjectionOnto (h (f z)) = (⟨h (f z), hzR⟩ : R) :=
      R.orthogonalProjectionOnto_mem_subspace_eq_self ⟨h (f z), hzR⟩
    have hsub : (⟨h (f x), hxR⟩ : R) = ⟨h (f z), hzR⟩ := by
      apply e.injective
      simpa only [g, hprojx, hprojz] using hxz
    have hhfz : h (f x) = h (f z) := congrArg Subtype.val hsub
    have hfz : f x = f z := hh.bijOn.injOn hxU hzU hhfz
    exact hfC.bijOn.injOn hxC hzC hfz
  have hgopen : IsOpen (g '' W) :=
    DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq
      (by simp [hEdim]) hWopen hgcont hginj
  have hga : g a = 0 := by simp only [g, hfay, hhy, map_zero]
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ g '' W := ⟨a, haW, hga⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hgopen 0 hzero
  let wR : R := ⟨w, hwR⟩
  have hwRne : wR ≠ 0 := by
    intro hzerow
    have hw0 : w = 0 := congrArg Subtype.val hzerow
    rw [hw0, map_zero] at hℓw
    norm_num at hℓw
  have hewne : e wR ≠ 0 := by simpa using e.injective.ne hwRne
  have hewpos : 0 < ‖e wR‖ := norm_pos_iff.mpr hewne
  let δ : ℝ := ε / (2 * ‖e wR‖)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hewpos)
  let z : EuclideanSpace ℝ (Fin 2) := (-δ) • e wR
  have hzball : z ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖(-δ) • e wR‖ < ε
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ]
    change ε / (2 * ‖e wR‖) * ‖e wR‖ < ε
    field_simp
    nlinarith
  obtain ⟨x, hxW, hgxz⟩ := hball hzball
  obtain ⟨-, -, hxR, hxnonneg⟩ := hWdata x hxW
  have hprojx : R.orthogonalProjectionOnto (h (f x)) = (⟨h (f x), hxR⟩ : R) :=
    R.orthogonalProjectionOnto_mem_subspace_eq_self ⟨h (f x), hxR⟩
  have hcoord : e (⟨h (f x), hxR⟩ : R) = (-δ) • e wR := by
    simpa only [g, hprojx, z] using hgxz
  have hsub : (⟨h (f x), hxR⟩ : R) = (-δ) • wR := by
    apply e.injective
    simpa only [map_smul] using hcoord
  have hvalue := congrArg (fun v : R ↦ ℓ (v : F)) hsub
  change ℓ (h (f x)) = ℓ ((-δ) • w) at hvalue
  rw [map_smul, hℓw, smul_eq_mul, mul_one] at hvalue
  linarith

theorem HasPLDoubleCrossingAt.hasPLTwoSidedDoubleCrossingAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (hEdim : Module.finrank ℝ E = 2)
    {f : E → F} {P : Set E} {y : F} (hc : HasPLDoubleCrossingAt f P y)
    (hi : P ∩ f ⁻¹' {y} ⊆ interior P) :
    HasPLTwoSidedDoubleCrossingAt f P y := by
  obtain ⟨a, b, A, B, haA, hbB, hfa, hfb, hAP, hBP, hdisj, hAnhds, hBnhds, hfA, hfB,
    hcross, hfiber⟩ := hc
  obtain ⟨U, V, h, R, S, α, β, hU, hV, hyU, hh, hhy, hRdim, hSdim, hIdim, hsup, hα, hβ,
    -, hlocal⟩ := hcross
  have hlocalA : ∀ᶠ z in 𝓝 y, z ∈ f '' A ↔ h z ∈ R ∧ 0 ≤ α (h z) :=
    hlocal.mono fun _ hz ↦ hz.1
  have hlocalB : ∀ᶠ z in 𝓝 y, z ∈ f '' B ↔ h z ∈ S ∧ 0 ≤ β (h z) :=
    hlocal.mono fun _ hz ↦ hz.2
  have hnotfront : ∀ x ∈ P, f x = y → x ∉ frontier P := by
    intro x hxP hxy hxfront
    exact (mem_frontier_iff_notMem_interior hxP).mp hxfront (hi ⟨hxP, hxy⟩)
  have hαzero : α = 0 := by
    rcases hα with hα0 | ⟨v, hvRS, hαv⟩
    · exact hα0
    · exact absurd (mem_frontier_of_halfPlane_sheet_model hEdim haA hAP hAnhds hfa hfA hU
        hyU hh hhy hRdim hvRS.1 hαv hlocalA) (hnotfront a (hAP haA) hfa)
  have hβzero : β = 0 := by
    rcases hβ with hβ0 | ⟨v, hvRS, hβv⟩
    · exact hβ0
    · exact absurd (mem_frontier_of_halfPlane_sheet_model hEdim hbB hBP hBnhds hfb hfB hU
        hyU hh hhy hSdim hvRS.2 hβv hlocalB) (hnotfront b (hBP hbB) hfb)
  refine ⟨a, b, A, B, haA, hbB, hfa, hfb, hAP, hBP, hdisj, hAnhds, hBnhds, hfA, hfB,
    ⟨U, V, h, R, S, hU, hV, hyU, hh, hhy, hRdim, hSdim, hIdim, hsup, ?_⟩, hfiber⟩
  filter_upwards [hlocal] with z hz
  refine ⟨?_, ?_⟩
  · rw [hz.1, hαzero]
    simp
  · rw [hz.2, hβzero]
    simp

theorem NormalSingularCellData.mem_interior_domain_of_notMem_boundary {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {D : SingularTwoCell M}
    {BdM B : Set M} (hD : NormalSingularCellData D BdM B) {y : M} (hyBd : y ∉ BdM)
    {x : EuclideanSpace ℝ (Fin 2)} (hxdom : x ∈ D.domain) (hxy : D x = y) :
    x ∈ interior D.domain := by
  by_contra hxnot
  have hxfront : x ∈ frontier D.domain := (mem_frontier_iff_notMem_interior hxdom).mpr hxnot
  have hmemrange : D x ∈ Set.range D.boundary := ⟨⟨x, hxfront⟩, rfl⟩
  rw [← hD.image_inter_boundary] at hmemrange
  exact hyBd (hxy ▸ hmemrange.2)

theorem NormalSingularCellData.hasPLTwoSidedDoubleCrossingAt_of_notMem_boundary {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {D : SingularTwoCell M}
    {BdM B : Set M} (hD : NormalSingularCellData D BdM B) {y : M}
    (hy : y ∈ doublePointSet D D.domain) (hyBd : y ∉ BdM) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLTwoSidedDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source) (e y) := by
  obtain ⟨e, he, hye, hcross⟩ := hD.crossing y hy
  refine ⟨e, he, hye, ?_⟩
  rcases hcross with ⟨hmem, -⟩ | ⟨-, hdouble⟩
  · exfalso
    obtain ⟨z, ⟨hzsrc, hzBd⟩, hze⟩ := hmem
    exact hyBd (e.injOn hzsrc hye hze ▸ hzBd)
  · have hEdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    refine hdouble.hasPLTwoSidedDoubleCrossingAt hEdim ?_
    rintro x ⟨⟨hxdom, hxsrc⟩, hxy⟩
    have hxy' : e (D x) = e y := hxy
    have hxDy : D x = y := e.injOn hxsrc hye hxy'
    have hxint : x ∈ interior D.domain :=
      hD.mem_interior_domain_of_notMem_boundary hyBd hxdom hxDy
    have hdomnhds : D.domain ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxint
    have hcont : ContinuousAt D x := (D.continuousOn x hxdom).continuousAt hdomnhds
    have hpre : D ⁻¹' e.source ∈ 𝓝 x := hcont (e.open_source.mem_nhds hxsrc)
    exact mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hdomnhds hpre)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/InteriorTwoSided.lean ======
