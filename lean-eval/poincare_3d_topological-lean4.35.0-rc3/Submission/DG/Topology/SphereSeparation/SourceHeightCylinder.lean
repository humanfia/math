-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PlanarJordan/InnermostSmoothDisk.lean, DifferentialGeometry/Topology/SphereSeparation/HeightDisk.lean, DifferentialGeometry/Topology/SphereSeparation/HeightCylinder.lean, DifferentialGeometry/Topology/SphereSeparation/SourceHeightCylinder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PlanarJordan.SmoothSchoenflies
import Submission.DG.Topology.SphereSeparation.HeightSection
import Submission.DG.Topology.Handle.Embedding
import Submission.DG.Topology.Embedding.Graph
import Submission.DG.Topology.SphereSeparation.CylinderSides
import Submission.DG.Analysis.Calculus.Interpolation.RadialContraction
import Submission.DG.Topology.Embedding.Cylinder

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/InnermostSmoothDisk.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PlanarJordan

theorem exists_innermost_smooth_disk
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (e : ι → AddCircle (1 : ℝ) → Schoenflies.Plane)
    (he : ∀ i ∈ s, Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ (e i))
    (hdisjoint : (s : Set ι).Pairwise fun i j => Disjoint (range (e i)) (range (e j))) :
    ∃ i ∈ s, ∃ Φ : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane,
      Φ '' sphere (0 : Schoenflies.Plane) 1 = range (e i) ∧
      Φ '' ball (0 : Schoenflies.Plane) 1 = Schoenflies.inside (range (e i)) ∧
      Φ '' closedBall (0 : Schoenflies.Plane) 1 =
        closure (Schoenflies.inside (range (e i))) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ s, j ≠ i →
        Disjoint (cthickening δ (Φ '' closedBall (0 : Schoenflies.Plane) 1))
          (range (e j)) := by
  let r := Complex.orthonormalBasisOneI.repr
  let a : Circle ≃ₜ sphere (0 : Schoenflies.Plane) 1 :=
    r.toHomeomorph.subtype (fun z => by
      change z ∈ sphere (0 : ℂ) 1 ↔ r z ∈ sphere 0 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, r.norm_map])
  let q : sphere (0 : Schoenflies.Plane) 1 ≃ₜ AddCircle (1 : ℝ) :=
    a.symm.trans (AddCircle.homeomorphCircle one_ne_zero).symm
  let f := fun i => e i ∘ q
  have hfe (i : ι) (hi : i ∈ s) : Topology.IsEmbedding (f i) :=
    (he i hi).isEmbedding.comp q.isEmbedding
  have hrange (i : ι) : range (f i) = range (e i) := by
    dsimp only [f]
    rw [range_comp, q.surjective.range_eq, image_univ]
  have hfd : (s : Set ι).Pairwise fun i j => Disjoint (range (f i)) (range (f j)) := by
    intro i hi j hj hij
    rw [hrange, hrange]
    exact hdisjoint hi hj hij
  obtain ⟨i, hi, F, _, _, hclosed, δ, hδ, hclear⟩ :=
    exists_innermost_circle_disk s hs f hfe hfd
  obtain ⟨Φ, hΦ, hball, hΦclosed⟩ := smooth_schoenflies (he i hi)
  have hdisk : Φ '' closedBall (0 : Schoenflies.Plane) 1 =
      F '' closedBall (0 : Schoenflies.Plane) 1 := by
    rw [hΦclosed, hclosed, hrange]
  refine ⟨i, hi, Φ, hΦ, hball, hΦclosed, δ, hδ, ?_⟩
  intro j hj hji
  rw [hdisk, ← hrange j]
  exact hclear j hj hji

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/InnermostSmoothDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightDisk.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem exists_innermost_height_level_disk_coordinates {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {a : ℝ} (hne : ∃ x, e x 2 = a)
    (hr : ∀ x, e x 2 = a → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0) :
    ∃ (η : AddCircle (1 : ℝ) → SphereTwo) (γ : AddCircle (1 : ℝ) → Schoenflies.Plane)
      (Φ : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane),
      IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 2) ∞ η ∧
      (∀ z, e (η z) = (EuclideanSpace.equivProdLast 2).symm (γ z, a)) ∧
      IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ ∧
      Φ '' sphere (0 : Schoenflies.Plane) 1 = range γ ∧
      Φ '' ball (0 : Schoenflies.Plane) 1 = Schoenflies.inside (range γ) ∧
      Φ '' closedBall (0 : Schoenflies.Plane) 1 = closure (Schoenflies.inside (range γ)) ∧
      ∃ δ : ℝ, 0 < δ ∧
        (fun y : Schoenflies.Plane => (EuclideanSpace.equivProdLast 2).symm (y, a)) ⁻¹' range e ∩
          cthickening δ (Φ '' closedBall (0 : Schoenflies.Plane) 1) = range γ := by
  classical
  obtain ⟨hfinite, η, γ, hη, hγ, hcompat, hdisj, hcover⟩ :=
    exists_planar_height_level_circle_parametrizations he a hr
  let I := ConnectedComponents {x : SphereTwo // e x 2 = a}
  let : Finite I := hfinite
  let : Fintype I := Fintype.ofFinite I
  have hnonempty : Nonempty I := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨ConnectedComponents.mk (⟨x, hx⟩ : {x : SphereTwo // e x 2 = a})⟩
  let : Nonempty I := hnonempty
  obtain ⟨i, _, Φ, hΦ, hball, hclosed, δ, hδ, hclear⟩ :=
    PlanarJordan.exists_innermost_smooth_disk (Finset.univ : Finset I) Finset.univ_nonempty
      γ (fun i _ => hγ i) (fun i _ j _ hij => hdisj hij)
  refine ⟨η i, γ i, Φ, hη i, hcompat i, hγ i, hΦ, hball, hclosed, δ, hδ, ?_⟩
  rw [← hcover]
  ext y
  constructor
  · rintro ⟨hy, hyD⟩
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
    by_cases hji : j = i
    · exact hji ▸ hyj
    · exact False.elim (disjoint_left.mp (hclear j (Finset.mem_univ j) hji) hyD hyj)
  · intro hy
    refine ⟨mem_iUnion.mpr ⟨i, hy⟩, self_subset_cthickening _ ?_⟩
    rw [← hΦ] at hy
    exact image_mono sphere_subset_closedBall hy

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem exists_innermost_height_level_disk {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {a : ℝ} (hne : ∃ x, e x 2 = a)
    (hr : ∀ x, e x 2 = a → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0) :
    ∃ (η : AddCircle (1 : ℝ) → SphereTwo) (γ : AddCircle (1 : ℝ) → Schoenflies.Plane)
      (Φ : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane) (b : ClosedCell 2 → EuclideanThree),
      IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 2) ∞ η ∧
      (∀ z, e (η z) = (EuclideanSpace.equivProdLast 2).symm (γ z, a)) ∧
      IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ ∧
      IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ b ∧
      (∀ x, b x = (EuclideanSpace.equivProdLast 2).symm (Φ x.val, a)) ∧
      (∀ x, b x 2 = a) ∧
      Φ '' sphere (0 : Schoenflies.Plane) 1 = range γ ∧
      Φ '' ball (0 : Schoenflies.Plane) 1 = Schoenflies.inside (range γ) ∧
      Φ '' closedBall (0 : Schoenflies.Plane) 1 = closure (Schoenflies.inside (range γ)) ∧
      range (b ∘ cellBoundaryInclusion 2) =
        (fun y : Schoenflies.Plane => (EuclideanSpace.equivProdLast 2).symm (y, a)) '' range γ ∧
      range (b ∘ cellBoundaryInclusion 2) = e '' range η ∧
      range b ∩ range e = range (b ∘ cellBoundaryInclusion 2) ∧
      ∃ δ : ℝ, 0 < δ ∧ cthickening δ (range b) ∩ (range e ∩ {z | z 2 = a}) =
        range (b ∘ cellBoundaryInclusion 2) := by
  obtain ⟨η, γ, Φ, hη, hcompat, hγ, hΦ, hball, hclosed, δ, hδ, hclear⟩ :=
    exists_innermost_height_level_disk_coordinates he hne hr
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  let lift : Schoenflies.Plane → EuclideanThree := fun y => L.symm (y, a)
  let b : ClosedCell 2 → EuclideanThree := fun x => lift (Φ x.val)
  have hb : IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ b := by
    have h := ((Handle.closedCellInclusion_isSmoothEmbedding 1).diffeomorph_comp Φ).graph
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Schoenflies.Plane => a))
    exact h.continuousLinearEquiv_comp L.symm
  have hlift : Isometry lift := EuclideanSpace.isometry_equivProdLast_symm_const 2 a
  have hheight (x : ClosedCell 2) : b x 2 = a :=
    EuclideanSpace.equivProdLast_symm_last 2 _
  have hbrange : range b = lift '' (Φ '' closedBall (0 : Schoenflies.Plane) 1) := by
    change range (lift ∘ Φ ∘ (Subtype.val : ClosedCell 2 → Schoenflies.Plane)) = _
    rw [range_comp, range_comp, range_closedCell]
  have hboundary : range (b ∘ cellBoundaryInclusion 2) = lift '' range γ := by
    have hh : b ∘ cellBoundaryInclusion 2 =
        lift ∘ Φ ∘ (Subtype.val : CellBoundary 2 → Schoenflies.Plane) := rfl
    rw [hh, range_comp, range_comp, range_cellBoundary, hΦ]
  have hclear' : cthickening δ (range b) ∩ (range e ∩ {z | z 2 = a}) =
      range (b ∘ cellBoundaryInclusion 2) := by
    rw [hbrange, hboundary]
    ext z
    constructor
    · rintro ⟨hzD, hze, hza⟩
      let y := (L z).1
      have hzy : lift y = z := by
        apply L.injective
        rw [L.apply_symm_apply]
        exact Prod.ext rfl hza.symm
      have hyD : y ∈ cthickening δ (Φ '' closedBall (0 : Schoenflies.Plane) 1) := by
        rw [← hzy, mem_cthickening_iff, Metric.infEDist_image hlift] at hzD
        exact hzD
      have hyγ : y ∈ range γ := hclear.subset ⟨by change lift y ∈ range e; rw [hzy]; exact hze, hyD⟩
      exact ⟨y, hyγ, hzy⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hye, hyD⟩ := hclear.symm.subset hy
      refine ⟨?_, hye, EuclideanSpace.equivProdLast_symm_last 2 _⟩
      rw [mem_cthickening_iff, Metric.infEDist_image hlift]
      exact hyD
  have hsection : range b ∩ range e = range (b ∘ cellBoundaryInclusion 2) := by
    apply Subset.antisymm
    · rintro z ⟨hz, hze⟩
      obtain ⟨x, rfl⟩ := hz
      exact hclear'.subset ⟨self_subset_cthickening _ (mem_range_self x), hze, hheight x⟩
    · rintro z ⟨x, rfl⟩
      exact ⟨mem_range_self _, (hclear'.symm.subset (mem_range_self x)).2.1⟩
  have hsource : range (b ∘ cellBoundaryInclusion 2) = e '' range η := by
    rw [hboundary, ← range_comp, ← range_comp]
    congr 1
    exact (funext hcompat).symm
  exact ⟨η, γ, Φ, b, hη, hcompat, hγ, hb, fun _ => rfl, hheight, hΦ, hball, hclosed,
    hboundary, hsource, hsection, δ, hδ, hclear'⟩

theorem exists_innermost_height_level_disk_family {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {a : ℝ} (hne : ∃ x, e x 2 = a)
    (hr : ∀ x, e x 2 = a → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0)
    {W : Set ℝ} (hW : IsOpen W) (haW : a ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ Icc (a - ε) (a + ε) ⊆ W ∧
      ∃ (η : AddCircle (1 : ℝ) → SphereTwo) (γ : AddCircle (1 : ℝ) → Schoenflies.Plane)
        (Φ : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
        (D : EuclideanThree ≃ₘ[ℝ] EuclideanThree) (b : ℝ → ClosedCell 2 → EuclideanThree),
        IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 2) ∞ η ∧
        (∀ z, e (η z) = (EuclideanSpace.equivProdLast 2).symm (γ z, a)) ∧
        IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ ∧
        Φ '' sphere (0 : Schoenflies.Plane) 1 = range γ ∧
        Φ '' ball (0 : Schoenflies.Plane) 1 = Schoenflies.inside (range γ) ∧
        Φ '' closedBall (0 : Schoenflies.Plane) 1 = closure (Schoenflies.inside (range γ)) ∧
        (∀ z, D z 2 = z 2) ∧ (∀ z, z 2 = a → D z = z) ∧
        (∀ t x, b t x = D ((EuclideanSpace.equivProdLast 2).symm (Φ x.val, t))) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡 3) ∞
          (fun p : ℝ × ClosedCell 2 => b p.1 p.2) ∧
        (∀ t, IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ (b t)) ∧
        (∀ t x, b t x 2 = t) ∧
        range (b a ∘ cellBoundaryInclusion 2) = e '' range η ∧
        (∀ t ∈ Icc (a - ε) (a + ε),
          range (b t) ∩ range e = range (b t ∘ cellBoundaryInclusion 2)) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (a - ε) (a + ε),
          (fun y : Schoenflies.Plane => D ((EuclideanSpace.equivProdLast 2).symm (y, t))) ⁻¹'
            range e ∩ cthickening δ (Φ '' closedBall (0 : Schoenflies.Plane) 1) = range γ) ∧
        ∃ K : Set EuclideanThree, IsCompact K ∧ K ⊆ {z | z 2 ∈ W} ∧ EqOn D id Kᶜ := by
  obtain ⟨η, γ, Φ, hη, hcompat, hγ, hΦ, hball, hclosed, δ, hδ, hclear⟩ :=
    exists_innermost_height_level_disk_coordinates he hne hr
  obtain ⟨ε, hε, hεW, D, hD, hDa, hlevels, K, hK, hKW, hfix⟩ :=
    exists_height_preserving_regular_level_diffeomorph he hr hW haW
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  let lift : ℝ → Schoenflies.Plane → EuclideanThree := fun t y => D (L.symm (y, t))
  let b : ℝ → ClosedCell 2 → EuclideanThree := fun t x => lift t (Φ x.val)
  have hb (t : ℝ) : IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ (b t) := by
    have h := ((Handle.closedCellInclusion_isSmoothEmbedding 1).diffeomorph_comp Φ).graph
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Schoenflies.Plane => t))
    exact (h.continuousLinearEquiv_comp L.symm).diffeomorph_comp D
  have hbjoint : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡 3) ∞
      (fun p : ℝ × ClosedCell 2 => b p.1 p.2) := by
    exact D.contMDiff.comp (L.symm.contDiff.contMDiff.comp
      ((Φ.contMDiff.comp ((Handle.closedCellInclusion_isSmoothEmbedding 1).contMDiff.comp
        contMDiff_snd)).prodMk_space contMDiff_fst))
  have hboundary (t : ℝ) : range (b t ∘ cellBoundaryInclusion 2) = lift t '' range γ := by
    have hh : b t ∘ cellBoundaryInclusion 2 =
        lift t ∘ Φ ∘ (Subtype.val : CellBoundary 2 → Schoenflies.Plane) := rfl
    rw [hh, range_comp, range_comp, range_cellBoundary, hΦ]
  have hclear' (t : ℝ) (ht : t ∈ Icc (a - ε) (a + ε)) :
      lift t ⁻¹' range e ∩ cthickening δ (Φ '' closedBall (0 : Schoenflies.Plane) 1) =
        range γ := by
    rw [show lift t ⁻¹' range e =
      (fun y : Schoenflies.Plane => L.symm (y, a)) ⁻¹' range e from
        preimage_height_section_eq D.injective hD (hlevels t ht)]
    exact hclear
  have hsource : range (b a ∘ cellBoundaryInclusion 2) = e '' range η := by
    rw [hboundary, ← range_comp, ← range_comp]
    congr 1
    funext z
    change D (L.symm (γ z, a)) = e (η z)
    rw [hDa _ (EuclideanSpace.equivProdLast_symm_last 2 _)]
    exact (hcompat z).symm
  have hsection (t : ℝ) (ht : t ∈ Icc (a - ε) (a + ε)) :
      range (b t) ∩ range e = range (b t ∘ cellBoundaryInclusion 2) := by
    rw [hboundary]
    apply Subset.antisymm
    · rintro z ⟨⟨x, rfl⟩, hxe⟩
      exact ⟨Φ x.val, (hclear' t ht).subset ⟨hxe,
        self_subset_cthickening _ ⟨x.val, by simpa using x.property, rfl⟩⟩, rfl⟩
    · rintro z ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hΦ.symm.subset hy
      refine ⟨⟨⟨x, ?_⟩, rfl⟩, ((hclear' t ht).symm.subset hy).1⟩
      simpa using sphere_subset_closedBall hx
  refine ⟨ε, hε, hεW, η, γ, Φ, D, b, hη, hcompat, hγ, hΦ, hball, hclosed,
    hD, hDa, fun _ _ => rfl, hbjoint, hb, ?_, hsource, hsection,
    ⟨δ, hδ, hclear'⟩, K, hK, hKW, hfix⟩
  intro t x
  exact (hD _).trans (EuclideanSpace.equivProdLast_symm_last 2 _)

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightCylinder.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem exists_innermost_height_cylinder_chart {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {a : ℝ} (hne : ∃ x, e x 2 = a)
    (hr : ∀ x, e x 2 = a → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0)
    {W : Set ℝ} (hW : IsOpen W) (haW : a ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ Icc (a - ε) (a + ε) ⊆ W ∧
      ∃ R : ℝ, 1 < R ∧ ∃ (η : AddCircle (1 : ℝ) → SphereTwo)
        (Ψ : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] EuclideanThree),
        IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 2) ∞ η ∧
        (∀ p, Ψ p 2 = a + p.2) ∧
        Ψ '' (sphere (0 : Schoenflies.Plane) 1 ×ˢ {0}) = e '' range η ∧
        Ψ ⁻¹' range e ∩ (closedBall (0 : Schoenflies.Plane) R ×ˢ Icc (-ε) ε) =
          sphere (0 : Schoenflies.Plane) 1 ×ˢ Icc (-ε) ε := by
  obtain ⟨ε, hε, hεW, η, γ, Φ, D, b, hη, hcompat, hγ, hΦ, hball, hclosed,
    hD, hDa, hb, hbsmooth, hbemb, hbheight, hsource, hsection,
    ⟨δ, hδ, hclear⟩, K, hK, hKW, hfix⟩ :=
      exists_innermost_height_level_disk_family he hne hr hW haW
  have hopen : IsOpen (Φ ⁻¹' thickening δ (Φ '' closedBall (0 : Schoenflies.Plane) 1)) :=
    isOpen_thickening.preimage Φ.continuous
  have hsub : closedBall (0 : Schoenflies.Plane) 1 ⊆
      Φ ⁻¹' thickening δ (Φ '' closedBall (0 : Schoenflies.Plane) 1) := by
    intro x hx
    change Φ x ∈ thickening δ (Φ '' closedBall (0 : Schoenflies.Plane) 1)
    exact self_subset_thickening hδ (Φ '' closedBall (0 : Schoenflies.Plane) 1)
      (mem_image_of_mem Φ hx)
  obtain ⟨R, hR, hRU⟩ := DifferentialGeometry.Analysis.exists_larger_closedBall_subset_open
    (by norm_num : (0 : ℝ) ≤ 1) hopen hsub
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  let T : ℝ ≃ₘ[ℝ] ℝ :=
    { toEquiv := Equiv.addRight a
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
  let P := Φ.prodCongr T
  let P' : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ) :=
    { toEquiv := P.toEquiv
      contMDiff_toFun := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact P.contMDiff
      contMDiff_invFun := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact P.symm.contMDiff }
  let Ψ := P'.trans (L.symm.toDiffeomorph.trans D)
  have hΨ (x : Schoenflies.Plane) (t : ℝ) : Ψ (x, t) = D (L.symm (Φ x, a + t)) := by
    change D (L.symm (Φ x, t + a)) = _
    rw [add_comm t a]
  have hclear' (x : Schoenflies.Plane) (hx : x ∈ closedBall 0 R)
      (t : ℝ) (ht : t ∈ Icc (-ε) ε) : Ψ (x, t) ∈ range e ↔ x ∈ sphere 0 1 := by
    have ht' : a + t ∈ Icc (a - ε) (a + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hxD : Φ x ∈ cthickening δ (Φ '' closedBall (0 : Schoenflies.Plane) 1) :=
      thickening_subset_cthickening _ _ (hRU hx)
    have hmem : Ψ (x, t) ∈ range e ↔ Φ x ∈ range γ := by
      rw [hΨ]
      exact ⟨fun h => (hclear (a + t) ht').subset ⟨h, hxD⟩,
        fun h => ((hclear (a + t) ht').symm.subset h).1⟩
    rw [hmem, ← hΦ]
    exact Φ.injective.mem_set_image
  refine ⟨ε, hε, hεW, R, hR, η, Ψ, hη, ?_, ?_, ?_⟩
  · rintro ⟨x, t⟩
    rw [hΨ, hD]
    exact EuclideanSpace.equivProdLast_symm_last 2 _
  · rw [← hsource]
    ext z
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      obtain rfl : t = 0 := ht
      refine ⟨⟨x, by simpa using hx⟩, ?_⟩
      rw [Function.comp_apply, hb, hΨ, add_zero]
      rfl
    · rintro ⟨x, rfl⟩
      refine ⟨(x.val, 0), ⟨by simpa using x.property, rfl⟩, ?_⟩
      rw [hΨ, Function.comp_apply, hb, add_zero]
      rfl
  · ext p
    rcases p with ⟨x, t⟩
    constructor
    · rintro ⟨hxe, hx, ht⟩
      exact ⟨(hclear' x hx t ht).mp hxe, ht⟩
    · rintro ⟨hx, ht⟩
      have hxR : x ∈ closedBall 0 R := closedBall_subset_closedBall hR.le (sphere_subset_closedBall hx)
      exact ⟨(hclear' x hxR t ht).mpr hx, hxR, ht⟩

theorem exists_innermost_height_cylinder_chart_with_radial_sides {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) (d : SphereSides (range e))
    {a : ℝ} (hne : ∃ x, e x 2 = a)
    (hr : ∀ x, e x 2 = a → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0)
    {W : Set ℝ} (hW : IsOpen W) (haW : a ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ Icc (a - ε) (a + ε) ⊆ W ∧
      ∃ R : ℝ, 1 < R ∧ ∃ (η : AddCircle (1 : ℝ) → SphereTwo)
        (Ψ : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] EuclideanThree),
        IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 2) ∞ η ∧
        (∀ p, Ψ p 2 = a + p.2) ∧
        Ψ '' (sphere (0 : Schoenflies.Plane) 1 ×ˢ {0}) = e '' range η ∧
        Ψ ⁻¹' range e ∩ (closedBall (0 : Schoenflies.Plane) R ×ˢ Icc (-ε) ε) =
          sphere (0 : Schoenflies.Plane) 1 ×ˢ Icc (-ε) ε ∧
        (((∀ p ∈ ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε,
            Ψ p ∈ d.compactSide ↔ ‖p.1‖ < 1) ∧
          (∀ p ∈ ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε,
            Ψ p ∈ d.endSide ↔ 1 < ‖p.1‖) ∧
          (∀ p ∈ ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε,
            Ψ p ∈ closure d.compactSide ↔ ‖p.1‖ ≤ 1)) ∨
        ((∀ p ∈ ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε,
            Ψ p ∈ d.endSide ↔ ‖p.1‖ < 1) ∧
          (∀ p ∈ ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε,
            Ψ p ∈ d.compactSide ↔ 1 < ‖p.1‖) ∧
          (∀ p ∈ ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε,
            Ψ p ∈ closure d.compactSide ↔ 1 ≤ ‖p.1‖))) := by
  obtain ⟨ε, hε, hεW, R, hR, η, Ψ, hη, hheight, hboundary, hsphere⟩ :=
    exists_innermost_height_cylinder_chart he hne hr hW haW
  refine ⟨ε, hε, hεW, R, hR, η, Ψ, hη, hheight, hboundary, hsphere, ?_⟩
  apply d.radial_sides_of_cylinder_chart Ψ.toHomeomorph (by
    rw [← Module.finrank_eq_rank']
    norm_num [Schoenflies.Plane, Module.finrank_fin_fun]) hε zero_lt_one hR
  intro x hx t ht
  have hxR : x ∈ closedBall (0 : Schoenflies.Plane) R := ball_subset_closedBall hx
  have htε : t ∈ Icc (-ε) ε := Ioo_subset_Icc_self ht
  constructor
  · intro hxS
    have hp : (x, t) ∈ sphere (0 : Schoenflies.Plane) 1 ×ˢ Icc (-ε) ε :=
      hsphere.subset ⟨hxS, hxR, htε⟩
    exact mem_sphere_zero_iff_norm.mp hp.1
  · intro hxn
    have hp : (x, t) ∈ Ψ ⁻¹' range e ∩
        (closedBall (0 : Schoenflies.Plane) R ×ˢ Icc (-ε) ε) :=
      hsphere.symm.subset ⟨mem_sphere_zero_iff_norm.mpr hxn, htε⟩
    exact hp.1

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SourceHeightCylinder.lean ======
section


open Set Metric Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_innermost_source_height_cylinder {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {a : ℝ} (hne : ∃ x, e x 2 = a)
    (hr : ∀ x, e x 2 = a → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0)
    {W : Set ℝ} (hW : IsOpen W) (haW : a ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ Icc (a - ε) (a + ε) ⊆ W ∧
      let T : Opens ℝ := ⟨Ioo (-ε) ε, isOpen_Ioo⟩
      ∃ R : ℝ, 1 < R ∧ ∃ (η : AddCircle (1 : ℝ) → SphereTwo)
        (Ψ : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] EuclideanThree)
        (q : AddCircle (1 : ℝ) → Schoenflies.Plane) (V : Opens SphereTwo)
        (C : (AddCircle (1 : ℝ) × T) ≃ₘ⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ), 𝓡 2⟯ V),
        IsSmoothEmbedding 𝓘(ℝ, ℝ) (𝓡 2) ∞ η ∧
        IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ q ∧
        range q = sphere (0 : Schoenflies.Plane) 1 ∧
        (∀ p, Ψ p 2 = a + p.2) ∧
        Ψ ⁻¹' range e ∩ (closedBall (0 : Schoenflies.Plane) R ×ˢ Icc (-ε) ε) =
          sphere (0 : Schoenflies.Plane) 1 ×ˢ Icc (-ε) ε ∧
        (V : Set SphereTwo) = e ⁻¹' (Ψ '' (sphere (0 : Schoenflies.Plane) 1 ×ˢ (T : Set ℝ))) ∧
        (∀ p, e (C p) = Ψ (q p.1, p.2.val)) ∧
        (∀ p, e (C p) 2 = a + p.2.val) ∧
        ∀ θ (t : T), t.val = 0 → (C (θ, t) : SphereTwo) = η θ := by
  obtain ⟨ε, hε, hεW, R, hR, η, Ψ, hη, hheight, hboundary, hsphere⟩ :=
    exists_innermost_height_cylinder_chart he hne hr hW haW
  let T : Opens ℝ := ⟨Ioo (-ε) ε, isOpen_Ioo⟩
  have hwall : ∀ x ∈ sphere (0 : Schoenflies.Plane) 1, ∀ t ∈ T, Ψ (x, t) ∈ range e := by
    intro x hx t ht
    have hp : (x, t) ∈ Ψ ⁻¹' range e ∩
        (closedBall (0 : Schoenflies.Plane) R ×ˢ Icc (-ε) ε) :=
      hsphere.symm.subset ⟨hx, Ioo_subset_Icc_self ht⟩
    exact hp.1
  obtain ⟨q, hq, hqrange, V, C, hV, hC, hCzero⟩ :=
    he.exists_cylinder_diffeomorph hη Ψ T hboundary hwall
  refine ⟨ε, hε, hεW, R, hR, η, Ψ, q, V, C, hη, hq, hqrange,
    hheight, hsphere, hV, hC, ?_, hCzero⟩
  intro p
  rw [hC, hheight]

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SourceHeightCylinder.lean ======
