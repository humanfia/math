-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Cover.lean, DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/DirectSmooth.lean, DifferentialGeometry/Topology/ThreeManifold/PairedBallSeam.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import Submission.DG.Topology.ThreeManifold.SelfAttachment.SmoothCollarAbsorption
import Submission.DG.Topology.ThreeManifold.SelfAttachment.CollarAbsorption
import Submission.DG.Topology.ThreeManifold.SelfAttachment.Smooth
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Pullback
import Submission.DG.Topology.Manifold.LocalDiffeomorph.OrientationComposition
import Submission.DG.Topology.Manifold.ClosedOrientedPullback
import Submission.DG.Topology.ThreeManifold.SelfAttachment.RetainedChart
import Submission.DG.Topology.Manifold.OrientedBallChartMap
import Submission.DG.Topology.ThreeManifold.PairedBallPuncturedAtlas
import Submission.DG.Topology.Manifold.Sigma

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Cover.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E F G R H K L S A B X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [TopologicalSpace S]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {P : ModelWithCorners ℝ G L} {Q : ModelWithCorners ℝ R S}
  [TopologicalSpace A] [ChartedSpace H A]
  [TopologicalSpace B] [ChartedSpace K B]
  [TopologicalSpace X] [ChartedSpace L X]
  [TopologicalSpace Y] [ChartedSpace S Y]
  {n : ℕ∞ω}

theorem isLocalDiffeomorph_of_comp_cover (u : A → X) (v : B → X)
    (hcover : range u ∪ range v = univ)
    (hu : IsLocalDiffeomorph I P n u) (hv : IsLocalDiffeomorph J P n v)
    (f : X → Y)
    (hfu : IsLocalDiffeomorph I Q n (f ∘ u))
    (hfv : IsLocalDiffeomorph J Q n (f ∘ v)) :
    IsLocalDiffeomorph P Q n f := by
  intro x
  have hx : x ∈ range u ∪ range v := hcover.symm ▸ mem_univ x
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact isLocalDiffeomorphAt_of_comp (hfu z) (hu z)
  · exact isLocalDiffeomorphAt_of_comp (hfv z) (hv z)

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Cover.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/DirectSmooth.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SelfAttachment

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  (c d : BallChart 3 (𝓡 3) M)
  (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (a : Sphere (n := 3) ≃ₜ Sphere (n := 3))

def directSeamDomain : TopologicalSpace.Opens (Sphere (n := 3) × ℝ) :=
  ⟨univ ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2), isOpen_univ.prod isOpen_Ioo⟩

def directSeam (p : directSeamDomain) : DirectQuotient c d hcd a :=
  if ht : 0 ≤ p.val.2 then
    Quot.mk _ (c.firstRadialMap d hcd p.val.1 (1 + p.val.2)
      ⟨by linarith, by linarith [p.property.2.2]⟩)
  else
    Quot.mk _ (c.secondRadialMap d hcd (a p.val.1) (1 - p.val.2)
      ⟨by linarith, by linarith [p.property.2.1]⟩)

theorem directSeam_zero (z : Sphere (n := 3)) :
    directSeam c d hcd a ⟨(z, 0), mem_univ _, by norm_num⟩ =
      Quot.mk _ (c.firstBoundaryMap d hcd z) := by
  rw [directSeam, dite_eq_left le_rfl]
  congr 1
  apply Subtype.ext
  change c.chart ((1 + 0 : ℝ) • z.val) = c.chart z.val
  simp only [add_zero, one_smul]

private def seamBandParameter (p : directSeamDomain) : bandInterior :=
  ⟨(p.val.1, 1 / 2 - p.val.2), mem_univ _,
    by constructor <;> linarith [p.property.2.1, p.property.2.2]⟩

private def seamBandAffine : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (Sphere (n := 3) × ℝ) (Sphere (n := 3) × ℝ) ∞ where
  toFun p := (p.1, 1 / 2 - p.2)
  invFun p := (p.1, 1 / 2 - p.2)
  left_inv p := by refine Prod.ext rfl ?_; dsimp; ring
  right_inv p := by refine Prod.ext rfl ?_; dsimp; ring
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)

private theorem seamBandParameter_isLocalDiffeomorph :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ seamBandParameter := by
  have h := DifferentialGeometry.isLocalDiffeomorph_restrict_open directSeamDomain
    (seamBandAffine.isLocalDiffeomorph.isLocalDiffeomorphOn directSeamDomain)
  intro p
  exact DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
    (V := bandInterior) (fun q : directSeamDomain => (seamBandParameter q).property) (h p)

theorem directToBand_directSeam (p : directSeamDomain) :
    directToBand c d hcd a (directSeam c d hcd a p) =
      bandInteriorInclusion c d hcd a
        ⟨(p.val.1, 1 / 2 - p.val.2), mem_univ _,
          by constructor <;> linarith [p.property.2.1, p.property.2.2]⟩ := by
  by_cases ht : 0 ≤ p.val.2
  · rw [directSeam, dite_eq_left ht]
    change coreToBand c d hcd a
      (c.firstClosedRadial d hcd (p.val.1, ⟨1 + p.val.2, by constructor <;> linarith [p.property.2.2]⟩)) = _
    rw [coreToBand_first, stretchedLowerCollar_of_radius_le_three_halves c d hcd a _
      (by dsimp; linarith [p.property.2.2])]
    apply congrArg (bandInclusion c d hcd a)
    refine Prod.ext rfl (Subtype.ext ?_)
    change 3 / 2 - (1 + p.val.2) = 1 / 2 - p.val.2
    ring
  · rw [directSeam, dite_eq_right ht]
    change coreToBand c d hcd a
      (c.secondClosedRadial d hcd (a p.val.1, ⟨1 - p.val.2, by constructor <;> linarith [p.property.2.1]⟩)) = _
    rw [coreToBand_second, stretchedUpperCollar_of_radius_le_three_halves c d hcd a _
      (by dsimp; linarith [p.property.2.1])]
    apply congrArg (bandInclusion c d hcd a)
    refine Prod.ext (a.symm_apply_apply _) (Subtype.ext ?_)
    change 1 - p.val.2 - 1 / 2 = 1 / 2 - p.val.2
    ring

variable [T2Space M]

def directCoreInteriorInclusion : coreInterior c d → DirectQuotient c d hcd a :=
  fun x => Quot.mk _ (coreInteriorToCore c d x)

theorem directToBand_directCoreInteriorInclusion (x : coreInterior c d) :
    directToBand c d hcd a (directCoreInteriorInclusion c d hcd a x) =
      coreToBand c d hcd a (coreInteriorToCore c d x) := rfl

theorem direct_local_maps_cover (q : DirectQuotient c d hcd a) :
    (∃ x, directCoreInteriorInclusion c d hcd a x = q) ∨
      ∃ z, directSeam c d hcd a ⟨(z, 0), mem_univ _, by norm_num [directSeamDomain]⟩ = q := by
  induction q using Quot.inductionOn with
  | h x =>
    by_cases hc : x.val ∈ c.chart '' Metric.closedBall 0 1
    · right
      obtain ⟨v, hv, hvx⟩ := hc
      have hvl : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      have hvg : 1 ≤ ‖v‖ := by
        by_contra h
        exact x.property (Or.inl ⟨v, mem_ball_zero_iff.mpr (not_le.mp h), hvx⟩)
      let z : Sphere (n := 3) := ⟨v, mem_sphere_zero_iff_norm.mpr (le_antisymm hvl hvg)⟩
      refine ⟨z, ?_⟩
      rw [directSeam_zero]
      exact congrArg (Quot.mk (directRel c d hcd a)) (Subtype.ext hvx)
    · by_cases hd : x.val ∈ d.chart '' Metric.closedBall 0 1
      · right
        obtain ⟨v, hv, hvx⟩ := hd
        have hvl : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
        have hvg : 1 ≤ ‖v‖ := by
          by_contra h
          exact x.property (Or.inr ⟨v, mem_ball_zero_iff.mpr (not_le.mp h), hvx⟩)
        let z : Sphere (n := 3) := ⟨v, mem_sphere_zero_iff_norm.mpr (le_antisymm hvl hvg)⟩
        refine ⟨a.symm z, ?_⟩
        rw [directSeam_zero]
        apply Quot.sound
        refine ⟨a.symm z, Or.inl ⟨rfl, ?_⟩⟩
        apply Subtype.ext
        change x.val = d.chart (a (a.symm z)).val
        rw [a.apply_symm_apply]
        exact hvx.symm
      · left
        exact ⟨⟨x.val, not_or.mpr ⟨hc, hd⟩⟩, rfl⟩

end DifferentialGeometry.Topology.SelfAttachment

namespace DifferentialGeometry.Topology.SmoothSelfAttachment

universe u

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {c d : OrientedBallChart M.toClosedOrientedManifold}
  {hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2)}
  {a : BoundaryAttachment} (s : SmoothSelfAttachment c d hcd a)

theorem directToBand_comp_directSeam_isLocalDiffeomorph :
    let _ := s.charts
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (SelfAttachment.directToBand c.toBallChart d.toBallChart hcd a.val.toHomeomorph ∘
        SelfAttachment.directSeam c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := by
  let _ := s.charts
  have heq : SelfAttachment.directToBand c.toBallChart d.toBallChart hcd a.val.toHomeomorph ∘
      SelfAttachment.directSeam c.toBallChart d.toBallChart hcd a.val.toHomeomorph =
      SelfAttachment.bandInteriorInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph ∘
        SelfAttachment.seamBandParameter := by
    funext p
    exact SelfAttachment.directToBand_directSeam c.toBallChart d.toBallChart hcd a.val.toHomeomorph p
  rw [heq]
  exact DifferentialGeometry.isLocalDiffeomorph_comp s.band_localDiffeomorph
    SelfAttachment.seamBandParameter_isLocalDiffeomorph

end DifferentialGeometry.Topology.SmoothSelfAttachment

namespace DifferentialGeometry.Topology.SmoothSelfAttachment

universe u
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {c d : OrientedBallChart M.toClosedOrientedManifold}
  {hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2)}
  {a : BoundaryAttachment} (s : SmoothSelfAttachment c d hcd a)

def directManifold : ConnectedClosedOrientedManifold.{u} 3 :=
  s.toConnectedClosedOrientedManifold.pullback
    (SelfAttachment.directBandHomeomorph c.toBallChart d.toBallChart hcd a.val.toHomeomorph)

def directBandOrientedDiffeomorph : ClosedOrientedManifold.OrientedDiffeomorph
    s.directManifold.toClosedOrientedManifold s.toConnectedClosedOrientedManifold.toClosedOrientedManifold :=
  s.toConnectedClosedOrientedManifold.pullbackOrientedDiffeomorph
    (SelfAttachment.directBandHomeomorph c.toBallChart d.toBallChart hcd a.val.toHomeomorph)

theorem directBandOrientedDiffeomorph_mk (x : c.toBallChart.DoublePunctured d.toBallChart) :
    s.directBandOrientedDiffeomorph.val (Quot.mk _ x) =
      SelfAttachment.coreToBand c.toBallChart d.toBallChart hcd a.val.toHomeomorph x := rfl

theorem directBandOrientedDiffeomorph_seam (z : SelfAttachment.Sphere (n := 3)) :
    s.directBandOrientedDiffeomorph.val (Quot.mk _ (c.toBallChart.firstBoundaryMap d.toBallChart hcd z)) =
      SelfAttachment.bandInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph
        (z, ⟨1 / 2, by norm_num⟩) :=
  SelfAttachment.directToBand_seam c.toBallChart d.toBallChart hcd a.val.toHomeomorph z

theorem exists_directManifold_orientedBallChart (e : OrientedBallChart M.toClosedOrientedManifold)
    (hc : Disjoint (e.chart '' Metric.closedBall 0 2) (c.chart '' Metric.closedBall 0 2))
    (hd : Disjoint (e.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2)) :
    ∃ e' : OrientedBallChart s.directManifold.toClosedOrientedManifold,
      ∀ x ∈ Metric.closedBall (0 : E3) 2,
        ∃ hx : e.chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ,
          e'.chart x = Quot.mk (SelfAttachment.directRel c.toBallChart d.toBallChart hcd a.val.toHomeomorph)
            ⟨e.chart x, hx⟩ := by
  have havoid : ∀ x ∈ Metric.closedBall (0 : E3) 2,
      e.chart x ∉ c.chart '' Metric.closedBall 0 1 ∪ d.chart '' Metric.closedBall 0 1 := by
    intro x hx h
    rcases h with h | h
    · exact Set.disjoint_left.mp hc ⟨x, hx, rfl⟩
        (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)) h)
    · exact Set.disjoint_left.mp hd ⟨x, hx, rfl⟩
        (Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)) h)
  obtain ⟨e₀, he₀⟩ := s.exists_orientedBallChart_core e havoid
  let F := s.directBandOrientedDiffeomorph
  refine ⟨e₀.map F.symm, ?_⟩
  intro x hx
  obtain ⟨hx', hmap⟩ := he₀ x hx
  refine ⟨hx', ?_⟩
  apply F.val.injective
  change F.val (F.val.symm (e₀.chart x)) = _
  rw [F.val.apply_symm_apply, hmap]
  exact (SelfAttachment.directBandHomeomorph_survivor c.toBallChart d.toBallChart hcd a.val.toHomeomorph
    e.toBallChart hc hd x hx hx').symm

theorem exists_directManifold_orientedBallChart_family {ι : Type*}
    (e : ι → OrientedBallChart M.toClosedOrientedManifold)
    (hc : ∀ i, Disjoint ((e i).chart '' Metric.closedBall 0 2) (c.chart '' Metric.closedBall 0 2))
    (hd : ∀ i, Disjoint ((e i).chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2)) :
    ∃ e' : ι → OrientedBallChart s.directManifold.toClosedOrientedManifold,
      ∀ i x, x ∈ Metric.closedBall (0 : E3) 2 →
        ∃ hx : (e i).chart x ∈ (c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ,
          (e' i).chart x = Quot.mk (SelfAttachment.directRel c.toBallChart d.toBallChart hcd a.val.toHomeomorph)
            ⟨(e i).chart x, hx⟩ := by
  choose e' he' using fun i => s.exists_directManifold_orientedBallChart (e i) (hc i) (hd i)
  exact ⟨e', he'⟩

theorem directSeam_isLocalDiffeomorph :
    let _ : ChartedSpace E3 (SelfAttachment.DirectQuotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.directManifold.charts
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (SelfAttachment.directSeam c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := by
  let _ : ChartedSpace E3 (SelfAttachment.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.charts
  let _ : IsManifold (𝓡 3) ∞ (SelfAttachment.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.smooth
  dsimp only
  exact isLocalDiffeomorph_pullback_of_comp (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (J := 𝓡 3)
    (Y := SelfAttachment.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph)
    (SelfAttachment.directBandHomeomorph c.toBallChart d.toBallChart hcd a.val.toHomeomorph)
    (SelfAttachment.directSeam c.toBallChart d.toBallChart hcd a.val.toHomeomorph)
    s.directToBand_comp_directSeam_isLocalDiffeomorph

theorem directCoreInteriorInclusion_isLocalDiffeomorph :
    let _ : ChartedSpace E3 (SelfAttachment.DirectQuotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.directManifold.charts
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (SelfAttachment.directCoreInteriorInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := by
  let _ : ChartedSpace E3 (SelfAttachment.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.charts
  let _ : IsManifold (𝓡 3) ∞ (SelfAttachment.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.smooth
  dsimp only
  exact isLocalDiffeomorph_pullback_of_comp (I := 𝓡 3) (J := 𝓡 3)
    (Y := SelfAttachment.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph)
    (SelfAttachment.directBandHomeomorph c.toBallChart d.toBallChart hcd a.val.toHomeomorph)
    (SelfAttachment.directCoreInteriorInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph)
    s.coreToBand_isLocalDiffeomorph

theorem directCoreInteriorInclusion_preserves_orientation :
    let _ : ChartedSpace E3 (SelfAttachment.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.charts
    let _ : IsManifold (𝓡 3) ∞ (SelfAttachment.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.smooth
    let _ : ChartedSpace E3 (SelfAttachment.DirectQuotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.directManifold.charts
    let _ : IsManifold (𝓡 3) ∞ (SelfAttachment.DirectQuotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.directManifold.smooth
    ∀ x : SelfAttachment.coreInterior c.toBallChart d.toBallChart,
      let L : E3 ≃L[ℝ] E3 := s.directCoreInteriorInclusion_isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x
      Orientation.map (Fin 3) L.toLinearEquiv
        (M.orientation.orientation x.val) = s.directManifold.orientation.orientation
          (SelfAttachment.directCoreInteriorInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph x) := by
  let _ : ChartedSpace E3 (SelfAttachment.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.charts
  let _ : IsManifold (𝓡 3) ∞ (SelfAttachment.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.smooth
  let _ : ChartedSpace E3 (SelfAttachment.DirectQuotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.directManifold.charts
  let _ : IsManifold (𝓡 3) ∞ (SelfAttachment.DirectQuotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) := s.directManifold.smooth
  dsimp only
  exact Manifold.local_orientation_of_comp
    (SelfAttachment.directCoreInteriorInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph)
    s.directBandOrientedDiffeomorph.val
    (SelfAttachment.coreToBand c.toBallChart d.toBallChart hcd a.val.toHomeomorph ∘
      SelfAttachment.coreInteriorToCore c.toBallChart d.toBallChart)
    s.directCoreInteriorInclusion_isLocalDiffeomorph s.directBandOrientedDiffeomorph.val.isLocalDiffeomorph
    s.coreToBand_isLocalDiffeomorph rfl
    (M.orientation.restrictOpen (SelfAttachment.coreInterior c.toBallChart d.toBallChart))
    s.directManifold.orientation s.orientation
    s.directBandOrientedDiffeomorph.property s.coreToBand_preserves_orientation

end DifferentialGeometry.Topology.SmoothSelfAttachment
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/DirectSmooth.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PairedBallSeam.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.PairedBallGluing

universe u v w
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (hdisj : Pairwise fun p q =>
    Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
      (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
  (s : E) (a : BoundaryAttachment)

def seamCore : TopologicalSpace.Opens (Σ v, PuncturedFactor N endpoint chart v) :=
  ⟨(range (fun z => (⟨endpoint s false, boundaryPoint N endpoint chart hdisj s false z⟩ :
      Σ v, PuncturedFactor N endpoint chart v)) ∪
    range (fun z => (⟨endpoint s true, boundaryPoint N endpoint chart hdisj s true z⟩ :
      Σ v, PuncturedFactor N endpoint chart v)))ᶜ,
    ((isCompact_range (continuous_sigmaMk.comp (continuous_boundaryPoint N endpoint chart hdisj s false))).isClosed.union
      (isCompact_range (continuous_sigmaMk.comp (continuous_boundaryPoint N endpoint chart hdisj s true))).isClosed).isOpen_compl⟩

def seamCoreInclusion : seamCore N endpoint chart hdisj s → Quot (seamRel N endpoint chart hdisj s a) :=
  fun x => Quot.mk _ x.val

include hdisj in
private theorem radial_not_mem_holes (e : E) (b : Bool)
    (z : sphere (0 : E3) 1) (r : ℝ) (hr : r ∈ Icc 1 2) :
    flagMap N endpoint chart (e, b) (r • z.val) ∉
      ⋃ p, flagMap N endpoint chart p '' ball (0 : E3) 1 := by
  intro hx
  obtain ⟨p, v, hv, heq⟩ := mem_iUnion.mp hx
  have hrad : r • z.val ∈ closedBall (0 : E3) 2 := by
    rw [mem_closedBall, dist_zero_right, BallChart.norm_radial z (by linarith [hr.1])]
    exact hr.2
  by_cases hp : p = (e, b)
  · subst p
    have hh : (chart e b).chart v = (chart e b).chart (r • z.val) := eq_of_heq (Sigma.mk.inj heq).2
    have hvsrc := (chart e b).toBallChart.ball_subset_source hv
    have he := (chart e b).chart.injOn hvsrc ((chart e b).closedBall_subset_source hrad) hh
    rw [he, mem_ball, dist_zero_right, BallChart.norm_radial z (by linarith [hr.1])] at hv
    exact (not_lt_of_ge hr.1) hv
  · exact disjoint_left.mp (hdisj hp)
      ⟨v, ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hv, heq⟩
      ⟨r • z.val, hrad, rfl⟩

def radialPoint (e : E) (b : Bool) (z : sphere (0 : E3) 1)
    (r : ℝ) (hr : r ∈ Icc 1 2) : PuncturedFactor N endpoint chart (endpoint e b) :=
  ⟨(chart e b).chart (r • z.val), radial_not_mem_holes N endpoint chart hdisj e b z r hr⟩

theorem radialPoint_one (e : E) (b : Bool) (z : sphere (0 : E3) 1) :
    radialPoint N endpoint chart hdisj e b z 1 (by norm_num) =
      boundaryPoint N endpoint chart hdisj e b z := by
  apply Subtype.ext
  change (chart e b).chart ((1 : ℝ) • z.val) = (chart e b).chart z.val
  rw [one_smul]

def seamChart (p : SelfAttachment.directSeamDomain) : Quot (seamRel N endpoint chart hdisj s a) :=
  if ht : 0 ≤ p.val.2 then
    Quot.mk _ ⟨endpoint s false,
      radialPoint N endpoint chart hdisj s false p.val.1 (1 + p.val.2)
        ⟨by linarith, by linarith [p.property.2.2]⟩⟩
  else
    Quot.mk _ ⟨endpoint s true,
      radialPoint N endpoint chart hdisj s true (a.val p.val.1) (1 - p.val.2)
        ⟨by linarith, by linarith [p.property.2.1]⟩⟩

theorem seamChart_zero (z : SelfAttachment.Sphere (n := 3)) :
    seamChart N endpoint chart hdisj s a ⟨(z, 0), mem_univ _, by norm_num [SelfAttachment.directSeamDomain]⟩ =
      Quot.mk _ ⟨endpoint s false, boundaryPoint N endpoint chart hdisj s false z⟩ := by
  rw [seamChart, dite_eq_left le_rfl]
  apply congrArg (Quot.mk _)
  apply congrArg (Sigma.mk (endpoint s false))
  apply Subtype.ext
  change (chart s false).chart ((1 + 0 : ℝ) • z.val) = (chart s false).chart z.val
  simp only [add_zero, one_smul]

theorem seam_local_maps_cover (q : Quot (seamRel N endpoint chart hdisj s a)) :
    (∃ x, seamCoreInclusion N endpoint chart hdisj s a x = q) ∨
      ∃ z, seamChart N endpoint chart hdisj s a
        ⟨(z, 0), mem_univ _, by norm_num [SelfAttachment.directSeamDomain]⟩ = q := by
  induction q using Quot.inductionOn with
  | h x =>
    by_cases hx : x ∈ seamCore N endpoint chart hdisj s
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · right
      have hx' : x ∈ range (fun z => (⟨endpoint s false, boundaryPoint N endpoint chart hdisj s false z⟩ :
          Σ v, PuncturedFactor N endpoint chart v)) ∪
        range (fun z => (⟨endpoint s true, boundaryPoint N endpoint chart hdisj s true z⟩ :
          Σ v, PuncturedFactor N endpoint chart v)) := not_not.mp hx
      rcases hx' with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact ⟨z, seamChart_zero N endpoint chart hdisj s a z⟩
      · refine ⟨a.val.symm z, ?_⟩
        rw [seamChart_zero]
        apply Quot.sound
        refine ⟨a.val.symm z, Or.inl ⟨rfl, ?_⟩⟩
        rw [a.val.apply_symm_apply]

end DifferentialGeometry.Topology.PairedBallGluing

namespace DifferentialGeometry.Topology.PairedBallGluing

universe u v w
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (hdisj : Pairwise fun p q =>
    Disjoint (flagMap N endpoint chart p '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)
      (flagMap N endpoint chart q '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2))
  (s : E) (a : BoundaryAttachment)

theorem mem_seamCore_iff (x : Σ v, PuncturedFactor N endpoint chart v) :
    x ∈ seamCore N endpoint chart hdisj s ↔
      (⟨x.fst, x.snd.val⟩ : Σ v, (N v).Carrier) ∉
        flagMap N endpoint chart (s, false) '' closedBall 0 1 ∪
          flagMap N endpoint chart (s, true) '' closedBall 0 1 := by
  have heq (b : Bool) :
      x ∈ range (fun z => (⟨endpoint s b, boundaryPoint N endpoint chart hdisj s b z⟩ :
        Σ v, PuncturedFactor N endpoint chart v)) ↔
        (⟨x.fst, x.snd.val⟩ : Σ v, (N v).Carrier) ∈ flagMap N endpoint chart (s, b) '' closedBall 0 1 := by
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, sphere_subset_closedBall z.property, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hge : 1 ≤ ‖y‖ := by
        by_contra h
        exact x.snd.property (mem_iUnion.mpr ⟨(s, b), y, mem_ball_zero_iff.mpr (not_le.mp h), hyx⟩)
      let z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
        ⟨y, mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp hy) hge)⟩
      refine ⟨z, ?_⟩
      have hi : Function.Injective (fun q : Σ v, PuncturedFactor N endpoint chart v =>
          (⟨q.fst, q.snd.val⟩ : Σ v, (N v).Carrier)) := by
        rintro ⟨v, p⟩ ⟨w, q⟩ h
        have hv : v = w := congrArg Sigma.fst h
        subst w
        exact congrArg (Sigma.mk v) (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))
      exact hi hyx
  exact not_congr (or_congr (heq false) (heq true))

end DifferentialGeometry.Topology.PairedBallGluing

namespace DifferentialGeometry.Topology.PairedBallGluing

universe u v w
private abbrev IC := (𝓡 2).prod 𝓘(ℝ, ℝ)
variable {V : Type v} {E : Type w}
  (N : V → ConnectedClosedOrientedManifold.{u} 3)
  (endpoint : E → Bool → V)
  (chart : (e : E) → (b : Bool) →
    OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
  (hdisj : Pairwise fun p q =>
    Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
      (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
  (s : E) (a : BoundaryAttachment)

theorem range_seamCoreInclusion_union_range_seamChart :
    range (seamCoreInclusion N endpoint chart hdisj s a) ∪
      range (seamChart N endpoint chart hdisj s a) = univ := by
  apply eq_univ_of_forall
  intro q
  rcases seam_local_maps_cover N endpoint chart hdisj s a q with h | ⟨z, hz⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, hz⟩

variable [∀ v, ChartedSpace (EuclideanHalfSpace 3) (PuncturedFactor N endpoint chart v)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 3) Y]

variable [ChartedSpace (EuclideanHalfSpace 3) (Quot (seamRel N endpoint chart hdisj s a))]

theorem isLocalDiffeomorph_seamQuotient_of_comp_local_maps
    (hcore : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (seamCoreInclusion N endpoint chart hdisj s a))
    (hseam : IsLocalDiffeomorph IC (𝓡∂ 3) ∞ (seamChart N endpoint chart hdisj s a))
    (f : Quot (seamRel N endpoint chart hdisj s a) → Y)
    (hfcore : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (f ∘ seamCoreInclusion N endpoint chart hdisj s a))
    (hfseam : IsLocalDiffeomorph IC (𝓡∂ 3) ∞ (f ∘ seamChart N endpoint chart hdisj s a)) :
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ f :=
  DifferentialGeometry.isLocalDiffeomorph_of_comp_cover _ _
    (range_seamCoreInclusion_union_range_seamChart N endpoint chart hdisj s a)
    hcore hseam f hfcore hfseam

def seamDiffeomorphOfLocalMaps
    (h : Quot (seamRel N endpoint chart hdisj s a) ≃ₜ Y)
    (hcore : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (seamCoreInclusion N endpoint chart hdisj s a))
    (hseam : IsLocalDiffeomorph IC (𝓡∂ 3) ∞ (seamChart N endpoint chart hdisj s a))
    (hhcore : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (h ∘ seamCoreInclusion N endpoint chart hdisj s a))
    (hhseam : IsLocalDiffeomorph IC (𝓡∂ 3) ∞ (h ∘ seamChart N endpoint chart hdisj s a)) :
    Diffeomorph (𝓡∂ 3) (𝓡∂ 3) (Quot (seamRel N endpoint chart hdisj s a)) Y ∞ :=
  (isLocalDiffeomorph_seamQuotient_of_comp_local_maps N endpoint chart hdisj s a
    hcore hseam h hhcore hhseam).diffeomorphOfBijective h.bijective

theorem seamDiffeomorphOfLocalMaps_apply
    (h : Quot (seamRel N endpoint chart hdisj s a) ≃ₜ Y)
    (hcore : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (seamCoreInclusion N endpoint chart hdisj s a))
    (hseam : IsLocalDiffeomorph IC (𝓡∂ 3) ∞ (seamChart N endpoint chart hdisj s a))
    (hhcore : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (h ∘ seamCoreInclusion N endpoint chart hdisj s a))
    (hhseam : IsLocalDiffeomorph IC (𝓡∂ 3) ∞ (h ∘ seamChart N endpoint chart hdisj s a))
    (x : Quot (seamRel N endpoint chart hdisj s a)) :
    seamDiffeomorphOfLocalMaps N endpoint chart hdisj s a h hcore hseam hhcore hhseam x = h x := rfl

omit [ChartedSpace (EuclideanHalfSpace 3) (Quot (seamRel N endpoint chart hdisj s a))] in
theorem exists_smooth_seam_atlas_of_comp_local_maps [IsManifold (𝓡∂ 3) ∞ Y]
    (h : Quot (seamRel N endpoint chart hdisj s a) ≃ₜ Y)
    (hhcore : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
      (h ∘ seamCoreInclusion N endpoint chart hdisj s a))
    (hhseam : IsLocalDiffeomorph IC (𝓡∂ 3) ∞ (h ∘ seamChart N endpoint chart hdisj s a)) :
    ∃ C : ChartedSpace (EuclideanHalfSpace 3) (Quot (seamRel N endpoint chart hdisj s a)),
      let _ := C
      IsManifold (𝓡∂ 3) ∞ (Quot (seamRel N endpoint chart hdisj s a)) ∧
        IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (seamCoreInclusion N endpoint chart hdisj s a) ∧
        IsLocalDiffeomorph IC (𝓡∂ 3) ∞ (seamChart N endpoint chart hdisj s a) ∧
        ∃ D : Diffeomorph (𝓡∂ 3) (𝓡∂ 3) (Quot (seamRel N endpoint chart hdisj s a)) Y ∞,
          ∀ x, D x = h x := by
  let C := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace (H := EuclideanHalfSpace 3) h
  let _ := C
  let _ := DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback (I := 𝓡∂ 3) (n := ∞) h
  refine ⟨C, inferInstance, ?_, ?_,
    DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph (I := 𝓡∂ 3) (n := ∞) h, fun _ => rfl⟩
  · exact isLocalDiffeomorph_pullback_of_comp h _ hhcore
  · exact isLocalDiffeomorph_pullback_of_comp h _ hhseam

end DifferentialGeometry.Topology.PairedBallGluing
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PairedBallSeam.lean ======
