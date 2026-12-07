-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/BoundaryFrameOrientationSign.lean, DifferentialGeometry/Topology/Manifold/SphereCylinderReturnDegree.lean, DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/DoubleCylinderClosing.lean, DifferentialGeometry/Topology/ThreeManifold/SphereTwoTimesCircleFactor.lean, DifferentialGeometry/Geometry/Neck/SpatialClosedNeckTube.lean, DifferentialGeometry/Geometry/Neck/CompactClassification.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.HypersurfaceOrientation
import Submission.DG.Topology.Manifold.RoundCylinderBoundaryOrientation
import Submission.DG.Topology.Manifold.PartialDiffeomorph.OrientationSign
import Submission.DG.Topology.Manifold.CylinderCollar.BoundaryNormal
import Submission.DG.Topology.Manifold.SphereDiffeomorphDegree
import Submission.DG.Topology.ThreeManifold.SelfAttachment.DoubleCylinderSmoothRealization
import Submission.DG.Topology.ThreeManifold.SphereMappingTorusTrivialization
import Submission.DG.Topology.ThreeManifold.SphereTwoTimesCircleOrientationClosure
import Submission.DG.Topology.ThreeManifold.ConnectedSum.OppositeInvarianceObstruction
import Submission.DG.Topology.ThreeManifold.SphereTwoTimesCircleLift
import Submission.DG.Geometry.Neck.SpatialFrontierStep
import Submission.DG.Geometry.Neck.SpatialFrontierOrientation
import Submission.DG.Geometry.Neck.SpatialFreshBand
import Submission.DG.Topology.Manifold.CylinderCollar.SlabGluing
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBoundary

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryFrameOrientationSign.lean ======
section


set_option autoImplicit false
noncomputable section
open Function Module

namespace DifferentialGeometry.Topology.Manifold

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem boundaryFrameSign_iff_transverseCoefficient_neg (c : ℝ) :
    (∀ s : ℝ, 0 < c * s ↔ s < 0) ↔ c < 0 := by
  constructor
  · intro h
    have hneg : 0 < c * (-1) := (h (-1)).mpr (by norm_num)
    linarith
  · intro hc s
    constructor <;> intro hs <;> nlinarith

theorem det_normalFirst_transverse (t a b c d : ℝ) :
    Matrix.det (Matrix.of ![![t, 0, 0], ![0, a, c], ![0, b, d]]) =
      t * (a * d - b * c) := by
  simp [Matrix.det_fin_three]
  ring

theorem det_normalFirst_reference (a b c d : ℝ) :
    Matrix.det (Matrix.of ![![1, 0, 0], ![0, a, c], ![0, b, d]]) =
      a * d - b * c := by
  simp [Matrix.det_fin_three]
  ring

theorem boundaryFrameSign_matrix (t : ℝ) :
    (∀ a b c d : ℝ,
      0 < Matrix.det (Matrix.of ![![t, 0, 0], ![0, a, c], ![0, b, d]]) ↔
        Matrix.det (Matrix.of ![![1, 0, 0], ![0, a, c], ![0, b, d]]) < 0) ↔ t < 0 := by
  constructor
  · intro h
    refine (boundaryFrameSign_iff_transverseCoefficient_neg t).mp ?_
    intro s
    have hs := h s 0 0 1
    simpa only [det_normalFirst_transverse, det_normalFirst_reference, mul_one, mul_zero,
      sub_zero, one_mul] using hs
  · intro ht a b c d
    rw [det_normalFirst_transverse, det_normalFirst_reference]
    exact (boundaryFrameSign_iff_transverseCoefficient_neg t).mpr ht (a * d - b * c)

theorem boundaryFrameSign_matrix_negative :
    ∀ a b c d : ℝ,
      0 < Matrix.det (Matrix.of ![![(-1 : ℝ), 0, 0], ![0, a, c], ![0, b, d]]) ↔
        Matrix.det (Matrix.of ![![1, 0, 0], ![0, a, c], ![0, b, d]]) < 0 := by
  intro a b c d
  rw [det_normalFirst_transverse, det_normalFirst_reference]
  constructor <;> intro h <;> nlinarith

theorem not_boundaryFrameSign_matrix_positive :
    ¬ (∀ a b c d : ℝ,
      0 < Matrix.det (Matrix.of ![![(1 : ℝ), 0, 0], ![0, a, c], ![0, b, d]]) ↔
        Matrix.det (Matrix.of ![![1, 0, 0], ![0, a, c], ![0, b, d]]) < 0) := by
  intro h
  have h1 : 0 < Matrix.det (Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 1]]) := by
    rw [det_normalFirst_transverse]
    norm_num
  have h2 := (h 1 0 0 1).mp h1
  rw [det_normalFirst_reference] at h2
  norm_num at h2

theorem normalFirstOrientation_change_negative_normal
    (e e' : (ℝ × F) ≃ₗ[ℝ] E) (b : Basis (Fin 2) ℝ F) (c : ℝ) (hc : c < 0) (w : F)
    (hn : e' (1, 0) = c • e (1, 0) + e (0, w))
    (ht : ∀ v : F, e' (0, v) = e (0, v)) (o : Orientation ℝ E (Fin 3)) :
    normalFirstOrientation e' b o = -normalFirstOrientation e b o := by
  let r : (ℝ × F) ≃ₗ[ℝ] E := normalFirstReflection.trans e
  have hr1 : r (1, 0) = -e (1, 0) := by
    change e (normalFirstReflection (1, 0)) = -e (1, 0)
    rw [show normalFirstReflection (1, 0) = -((1 : ℝ), (0 : F)) by
      simp [normalFirstReflection], map_neg]
  have hr0 : ∀ v : F, r (0, v) = e (0, v) := by
    intro v
    change e (normalFirstReflection (0, v)) = e (0, v)
    rw [show normalFirstReflection (0, v) = ((0 : ℝ), v) by simp [normalFirstReflection]]
  have hr : e' (1, 0) = (-c) • r (1, 0) + r (0, w) := by
    rw [hn, hr1, hr0, smul_neg, neg_smul, neg_neg]
  have ht' : ∀ v : F, e' (0, v) = r (0, v) := by
    intro v
    rw [ht v, hr0 v]
  calc
    normalFirstOrientation e' b o = normalFirstOrientation r b o :=
      normalFirstOrientation_change_positive_normal r e' b (-c) (by linarith) w hr ht' o
    _ = -normalFirstOrientation e b o := normalFirstOrientation_reflect_normal e b o

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology.Manifold

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

theorem orientation_map_normalFirstOrientation_of_negative_normal
    (eA eC : (ℝ × F) ≃ₗ[ℝ] E) (g : F ≃ₗ[ℝ] F) (b : Basis (Fin 2) ℝ F)
    (c : ℝ) (hc : c < 0) (w : F)
    (hn : eA (1, 0) = c • eC (1, 0) + eC (0, w))
    (ht : ∀ v, eA (0, v) = eC (0, g v)) (o : Orientation ℝ E (Fin 3)) :
    Orientation.map (Fin 2) g (normalFirstOrientation eA b o) =
      -normalFirstOrientation eC b o := by
  let e : (ℝ × F) ≃ₗ[ℝ] E := ((LinearEquiv.refl ℝ ℝ).prodCongr g).trans eC
  have hneg : normalFirstOrientation eA b o = -normalFirstOrientation e b o := by
    apply normalFirstOrientation_change_negative_normal e eA b c hc (g.symm w)
    · simpa only [e, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply, map_zero, g.apply_symm_apply] using hn
    · intro v
      exact ht v
  rw [hneg, Orientation.map_neg]
  congr 1
  rw [show normalFirstOrientation e b o =
      Orientation.map (Fin 2) g.symm (normalFirstOrientation eC b o) from
    normalFirstOrientation_change_boundary eC g b b o]
  exact (Orientation.map (Fin 2) g).apply_symm_apply _

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryFrameOrientationSign.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereCylinderReturnDegree.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Module Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

private theorem normalFirstOrientation_eq_of_map
    {G : Type*} [AddCommGroup G] [Module ℝ G]
    (e : (ℝ × F) ≃ₗ[ℝ] E) (g : E ≃ₗ[ℝ] G) (b : Basis (Fin 2) ℝ F)
    (o : Orientation ℝ E (Fin 3)) (o' : Orientation ℝ G (Fin 3))
    (h : Orientation.map (Fin 3) g o = o') :
    normalFirstOrientation (e.trans g) b o' = normalFirstOrientation e b o := by
  rw [← h]
  exact normalFirstOrientation_map e g b o

private theorem normalFirstOrientation_eq_neg_of_map_neg
    {G : Type*} [AddCommGroup G] [Module ℝ G]
    (e : (ℝ × F) ≃ₗ[ℝ] E) (g : E ≃ₗ[ℝ] G) (b : Basis (Fin 2) ℝ F)
    (o : Orientation ℝ E (Fin 3)) (o' : Orientation ℝ G (Fin 3))
    (h : Orientation.map (Fin 3) g o = -o') :
    normalFirstOrientation (e.trans g) b o' = -normalFirstOrientation e b o := by
  have h' : o' = -(Orientation.map (Fin 3) g o) := by rw [h]; exact (_root_.neg_neg o').symm
  rw [h', normalFirstOrientation_neg, normalFirstOrientation_map]


private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev EC := E2 × ℝ
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private def referenceCylinderOrientation : SmoothOrientation IC (S2 × ℝ) :=
  roundCylinderSmoothOrientation
    (Orientation.reindex ℝ E3 (finCongr (by simp : 3 = Module.finrank ℝ E3))
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
private def basis2 : Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

private def ambientNormalOrientation
    (c : PartialDiffeomorph IC (𝓡 3) (S2 × ℝ) M ∞)
    (o : SmoothOrientation (𝓡 3) M) (p : S2 × ℝ) (hp : p ∈ c.source) :
    Orientation ℝ E2 (Fin 2) :=
  normalFirstOrientation ((LinearEquiv.prodComm ℝ ℝ E2).trans
    ((c.isLocalDiffeomorphAt IC (𝓡 3) ∞ hp).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv) basis2
    (Orientation.reindex ℝ E3 (finCongr (by simp : Module.finrank ℝ E3 = 3)) (o.val (c p)))

private theorem ambientNormalOrientation_eq_of_preserves
    (c : PartialDiffeomorph IC (𝓡 3) (S2 × ℝ) M ∞)
    (o : SmoothOrientation (𝓡 3) M) (p : S2 × ℝ) (hp : p ∈ c.source)
    (h : tangentOrientationEquiv
      ((c.isLocalDiffeomorphAt IC (𝓡 3) ∞ hp).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (referenceCylinderOrientation.val p) = o.val (c p)) :
    ambientNormalOrientation c o p hp =
      (DifferentialGeometry.sphereOrientation 2 (by decide)).orientation p.1 := by
  have hmap := orientation_map_reindex_of_tangentOrientationEquiv _
    (by simp [Module.finrank_prod] : Module.finrank ℝ EC = 3) (by simp : Module.finrank ℝ E3 = 3)
    _ _ h
  exact (normalFirstOrientation_eq_of_map _ _ basis2 _ _ hmap).trans
    (normalFirstOrientation_roundCylinderSmoothOrientation p.1 p.2 basis2)

private theorem ambientNormalOrientation_eq_neg_of_reverses
    (c : PartialDiffeomorph IC (𝓡 3) (S2 × ℝ) M ∞)
    (o : SmoothOrientation (𝓡 3) M) (p : S2 × ℝ) (hp : p ∈ c.source)
    (h : tangentOrientationEquiv
      ((c.isLocalDiffeomorphAt IC (𝓡 3) ∞ hp).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv (referenceCylinderOrientation.val p) = -o.val (c p)) :
    ambientNormalOrientation c o p hp =
      -(DifferentialGeometry.sphereOrientation 2 (by decide)).orientation p.1 := by
  have hmap := orientation_map_reindex_of_tangentOrientationEquiv _
    (by simp [Module.finrank_prod] : Module.finrank ℝ EC = 3) (by simp : Module.finrank ℝ E3 = 3)
    _ _ h
  rw [Orientation.reindex_neg] at hmap
  exact (normalFirstOrientation_eq_neg_of_map_neg _ _ basis2 _ _ hmap).trans
    (congrArg Neg.neg (normalFirstOrientation_roundCylinderSmoothOrientation p.1 p.2 basis2))

private theorem ambientNormalOrientation_map_of_negative_transition
    (a c : PartialDiffeomorph IC (𝓡 3) (S2 × ℝ) M ∞)
    (o : SmoothOrientation (𝓡 3) M) (f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    (r : ℝ) (ha : ∀ z, (z, r) ∈ a.source) (hc : ∀ z, (z, r) ∈ c.source)
    (hseam : ∀ z, a (z, r) = c (f z, r))
    (hneg : ∀ z, deriv (fun t => (c.symm (a (z, t))).2) r < 0) (z : S2) :
    Orientation.map (Fin 2) (f.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
      (ambientNormalOrientation a o (z, r) (ha z)) =
        -ambientNormalOrientation c o (f z, r) (hc (f z)) := by
  let T := a.trans c.symm
  have hsource (w : S2) : (w, r) ∈ T.source := by
    refine ⟨ha w, ?_⟩
    change a (w, r) ∈ c.target
    rw [hseam]
    exact c.map_source' (hc (f w))
  have hsection (w : S2) : T (w, r) = (f w, r) := by
    change c.symm (a (w, r)) = _
    rw [hseam]
    exact c.left_inv' (hc (f w))
  have hT := T.mdifferentiableAt (by simp) (hsource z)
  let DA : EC ≃ₗ[ℝ] E3 := ((a.isLocalDiffeomorphAt IC (𝓡 3) ∞ (ha z)).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv
  let DC : EC ≃ₗ[ℝ] E3 :=
    ((c.isLocalDiffeomorphAt IC (𝓡 3) ∞ (hc (f z))).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv
  let DT : EC →L[ℝ] EC := mfderiv IC IC T (z, r)
  let F : E2 ≃ₗ[ℝ] E2 :=
    (f.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
  have hcomp (v : EC) : DC (DT v) = DA v := by
    have hcT : MDifferentiableAt IC (𝓡 3) c (T (z, r)) := by
      rw [hsection]
      exact c.mdifferentiableAt (by simp) (hc (f z))
    have hder := mfderiv_comp_apply (z, r) hcT hT v
    have hevent : (c ∘ T) =ᶠ[nhds (z, r)] a := by
      filter_upwards [T.open_source.mem_nhds (hsource z)] with y hy
      exact c.right_inv' hy.2
    have heq := hevent.mfderiv_eq (I := IC) (I' := 𝓡 3)
    rw [heq, hsection] at hder
    exact hder.symm
  have ht (v : E2) : DA (v, 0) = DC (F v, 0) := by
    rw [← hcomp]
    exact congrArg DC (mfderiv_horizontal_of_section_eq hT
      (f.contMDiff.mdifferentiableAt (by simp)) hsection v)
  have hd : (DT (0, 1)).2 < 0 := by
    have hh := hneg z
    change deriv (fun t => (T (z, t)).2) r < 0 at hh
    rw [deriv_axial_eq_mfderiv_apply hT] at hh
    exact hh
  have hn : DA (0, 1) = (DT (0, 1)).2 • DC (0, 1) + DC ((DT (0, 1)).1, 0) := by
    rw [← hcomp, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have h := orientation_map_normalFirstOrientation_of_negative_normal
    ((LinearEquiv.prodComm ℝ ℝ E2).trans DA)
    ((LinearEquiv.prodComm ℝ ℝ E2).trans DC) F basis2
    (DT (0, 1)).2 hd (DT (0, 1)).1 hn ht
    (Orientation.reindex ℝ E3 (finCongr (by simp : Module.finrank ℝ E3 = 3))
      (o.val (a (z, r))))
  change Orientation.map (Fin 2) F (ambientNormalOrientation a o (z, r) (ha z)) =
    -normalFirstOrientation ((LinearEquiv.prodComm ℝ ℝ E2).trans DC) basis2
      (Orientation.reindex ℝ E3 (finCongr (by simp : Module.finrank ℝ E3 = 3))
        (o.val (a (z, r)))) at h
  rw [hseam] at h
  exact h

private theorem ambientNormalOrientation_eq_or_eq_neg_on_unit
    (c : PartialDiffeomorph IC (𝓡 3) (S2 × ℝ) M ∞)
    (o : SmoothOrientation (𝓡 3) M) (hc : univ ×ˢ Icc (0 : ℝ) 1 ⊆ c.source) :
    (∀ z t (ht : t ∈ Icc (0 : ℝ) 1),
      ambientNormalOrientation c o (z, t) (hc ⟨mem_univ _, ht⟩) =
        (DifferentialGeometry.sphereOrientation 2 (by decide)).orientation z) ∨
    (∀ z t (ht : t ∈ Icc (0 : ℝ) 1),
      ambientNormalOrientation c o (z, t) (hc ⟨mem_univ _, ht⟩) =
        -(DifferentialGeometry.sphereOrientation 2 (by decide)).orientation z) := by
  have hconnected : IsPreconnected (univ ×ˢ Icc (0 : ℝ) 1 : Set (S2 × ℝ)) := by
    have hrank : 1 < Module.rank ℝ E3 := by
      apply Module.one_lt_rank_of_one_lt_finrank
      norm_num
    let _ : PreconnectedSpace S2 := Subtype.preconnectedSpace (isPreconnected_sphere hrank 0 1)
    exact isPreconnected_univ.prod isPreconnected_Icc
  have hsign :=
    DifferentialGeometry.PartialDiffeomorph.tangentOrientationEquiv_eq_or_eq_neg_of_isPreconnected
    c referenceCylinderOrientation o hconnected hc
  rcases hsign with h | h
  · exact Or.inl (fun z t ht => ambientNormalOrientation_eq_of_preserves c o (z,t) _
        (h _ ⟨mem_univ _, ht⟩))
  · exact Or.inr (fun z t ht => ambientNormalOrientation_eq_neg_of_reverses c o (z,t) _
        (h _ ⟨mem_univ _, ht⟩))

private theorem preservesOrientation_of_normal_orientations
    (f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    (A C : S2 → unitInterval → Orientation ℝ E2 (Fin 2))
    (haN : (∀ z t, A z t = (DifferentialGeometry.sphereOrientation 2 (by decide)).orientation z) ∨
      (∀ z t, A z t = -(DifferentialGeometry.sphereOrientation 2 (by decide)).orientation z))
    (hcN : (∀ z t, C z t = (DifferentialGeometry.sphereOrientation 2 (by decide)).orientation z) ∨
      (∀ z t, C z t = -(DifferentialGeometry.sphereOrientation 2 (by decide)).orientation z))
    (hlow : ∀ z, A z 0 = -C z 0)
    (hupp : ∀ z, Orientation.map (Fin 2)
      (f.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv (A z 1) = -C (f z) 1) :
    f.preservesOrientation (DifferentialGeometry.sphereOrientation 2 (by decide))
      (DifferentialGeometry.sphereOrientation 2 (by decide)) := by
  let so := DifferentialGeometry.sphereOrientation 2 (by decide)
  let z0 : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  rcases haN with haN | haN <;> rcases hcN with hcN | hcN
  · have hb := hlow z0
    rw [haN, hcN] at hb
    exact (Module.Ray.ne_neg_self _ hb).elim
  · intro z
    have hh := hupp z
    rw [haN, hcN] at hh
    exact hh.trans (_root_.neg_neg (so.orientation (f z)))
  · intro z
    have hh := hupp z
    rw [haN, hcN, Orientation.map_neg] at hh
    exact neg_injective hh
  · have hb := hlow z0
    rw [haN, hcN] at hb
    have he := hb.trans (_root_.neg_neg (so.orientation z0))
    exact (Module.Ray.ne_neg_self _ he.symm).elim

private theorem ambientNormalOrientation_lower
    (a c : PartialDiffeomorph IC (𝓡 3) (S2 × ℝ) M ∞)
    (o : SmoothOrientation (𝓡 3) M)
    (ha : ∀ z, (z, (0 : ℝ)) ∈ a.source) (hc : ∀ z, (z, (0 : ℝ)) ∈ c.source)
    (hzero : ∀ z, a (z, 0) = c (z, 0))
    (hneg0 : ∀ z, deriv (fun t => (c.symm (a (z, t))).2) 0 < 0) (z : S2) :
    ambientNormalOrientation a o (z, 0) (ha z) =
      -ambientNormalOrientation c o (z, 0) (hc z) := by
  have h := ambientNormalOrientation_map_of_negative_transition a c o
    (Diffeomorph.refl (𝓡 2) S2 ∞) 0 ha hc hzero hneg0 z
  have hid : ((Diffeomorph.refl (𝓡 2) S2 ∞).mfderivToContinuousLinearEquiv
      (by simp) z).toLinearEquiv = LinearEquiv.refl ℝ E2 := by
    apply LinearEquiv.ext
    intro v
    change mfderiv (𝓡 2) (𝓡 2) (id : S2 → S2) z v = v
    rw [mfderiv_id]
    rfl
  rw [hid] at h
  change Orientation.map (Fin 2) (LinearEquiv.refl ℝ E2)
    (ambientNormalOrientation a o (z, 0) (ha z)) =
      -ambientNormalOrientation c o (z, 0) (hc z) at h
  rw [Orientation.map_refl] at h
  exact h

private theorem preservesOrientation_of_boundary_normal_relations
    (a c : PartialDiffeomorph IC (𝓡 3) (S2 × ℝ) M ∞)
    (o : SmoothOrientation (𝓡 3) M)
    (ha : univ ×ˢ Icc (0 : ℝ) 1 ⊆ a.source)
    (hc : univ ×ˢ Icc (0 : ℝ) 1 ⊆ c.source)
    (f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    (hlow : ∀ z : S2,
      ambientNormalOrientation a o (z, 0) (ha ⟨mem_univ _, by norm_num⟩) =
        -ambientNormalOrientation c o (z, 0) (hc ⟨mem_univ _, by norm_num⟩))
    (hupp : ∀ z : S2,
      Orientation.map (Fin 2) (f.symm.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
        (ambientNormalOrientation a o (z, 1) (ha ⟨mem_univ _, by norm_num⟩)) =
          -ambientNormalOrientation c o (f.symm z, 1) (hc ⟨mem_univ _, by norm_num⟩)) :
    f.symm.preservesOrientation (DifferentialGeometry.sphereOrientation 2 (by decide))
      (DifferentialGeometry.sphereOrientation 2 (by decide)) := by
  let so := DifferentialGeometry.sphereOrientation 2 (by decide)
  have haN := ambientNormalOrientation_eq_or_eq_neg_on_unit a o ha
  have hcN := ambientNormalOrientation_eq_or_eq_neg_on_unit c o hc
  let A : S2 → unitInterval → Orientation ℝ E2 (Fin 2) :=
    fun z t => ambientNormalOrientation a o (z, t.val) (ha ⟨mem_univ _, t.property⟩)
  let C : S2 → unitInterval → Orientation ℝ E2 (Fin 2) :=
    fun z t => ambientNormalOrientation c o (z, t.val) (hc ⟨mem_univ _, t.property⟩)
  have haN' : (∀ z t, A z t = so.orientation z) ∨ (∀ z t, A z t = -so.orientation z) :=
    haN.imp (fun h z t => h z t.val t.property) (fun h z t => h z t.val t.property)
  have hcN' : (∀ z t, C z t = so.orientation z) ∨ (∀ z t, C z t = -so.orientation z) :=
    hcN.imp (fun h z t => h z t.val t.property) (fun h z t => h z t.val t.property)
  exact preservesOrientation_of_normal_orientations f.symm A C haN' hcN' hlow hupp

private theorem preservesOrientation_symm_of_closed_cylinder_return
    (a c : PartialDiffeomorph IC (𝓡 3) (S2 × ℝ) M ∞)
    (o : SmoothOrientation (𝓡 3) M)
    (ha : univ ×ˢ Icc (0 : ℝ) 1 ⊆ a.source)
    (hc : univ ×ˢ Icc (0 : ℝ) 1 ⊆ c.source)
    (hoverlap : (a '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
      (c '' (univ ×ˢ Icc (0 : ℝ) 1)) ⊆
      (c '' (univ ×ˢ ({0} : Set ℝ))) ∪ (c '' (univ ×ˢ ({1} : Set ℝ))))
    (f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    (hzero : ∀ z : S2, a (z, 0) = c (z, 0))
    (hone : ∀ z : S2, a (z, 1) = c (f.symm z, 1)) :
    f.symm.preservesOrientation (DifferentialGeometry.sphereOrientation 2 (by decide))
      (DifferentialGeometry.sphereOrientation 2 (by decide)) := by
  obtain ⟨hneg0,hneg1⟩ :=
    axial_derivative_neg_of_closed_slab_overlap a c ha hc hoverlap f hzero hone
  have hlow (z : S2) :
      ambientNormalOrientation a o (z, 0) (ha ⟨mem_univ _, by norm_num⟩) =
        -ambientNormalOrientation c o (z, 0) (hc ⟨mem_univ _, by norm_num⟩) :=
    ambientNormalOrientation_lower a c o
      (fun z => ha ⟨mem_univ _, by norm_num⟩) (fun z => hc ⟨mem_univ _, by norm_num⟩)
      hzero hneg0 z
  have hupp (z : S2) :
      Orientation.map (Fin 2) (f.symm.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
        (ambientNormalOrientation a o (z, 1) (ha ⟨mem_univ _, by norm_num⟩)) =
          -ambientNormalOrientation c o (f.symm z, 1) (hc ⟨mem_univ _, by norm_num⟩) :=
    ambientNormalOrientation_map_of_negative_transition a c o f.symm 1
      (fun z => ha ⟨mem_univ _, by norm_num⟩) (fun z => hc ⟨mem_univ _, by norm_num⟩)
      hone hneg1 z
  exact preservesOrientation_of_boundary_normal_relations a c o ha hc f hlow hupp

theorem sphereDiffeomorphDegree_eq_one_of_closed_cylinder_return
    (a c : PartialDiffeomorph IC (𝓡 3) (S2 × ℝ) M ∞)
    (o : SmoothOrientation (𝓡 3) M)
    (ha : univ ×ˢ Icc (0 : ℝ) 1 ⊆ a.source)
    (hc : univ ×ˢ Icc (0 : ℝ) 1 ⊆ c.source)
    (hoverlap : (a '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
      (c '' (univ ×ˢ Icc (0 : ℝ) 1)) ⊆
      (c '' (univ ×ˢ ({0} : Set ℝ))) ∪ (c '' (univ ×ˢ ({1} : Set ℝ))))
    (f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    (hzero : ∀ z : S2, a (z, 0) = c (z, 0))
    (hone : ∀ z : S2, a (z, 1) = c (f.symm z, 1)) :
    sphereDiffeomorphDegree f = 1 := by
  have hp := preservesOrientation_symm_of_closed_cylinder_return a c o ha hc hoverlap f hzero hone
  exact sphereDiffeomorphDegree_eq_one_of_preservesOrientation f
    (Diffeomorph.preservesOrientation_symm (f := f.symm)
      (oM := DifferentialGeometry.sphereOrientation 2 (by decide))
      (oN := DifferentialGeometry.sphereOrientation 2 (by decide)) hp)

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereCylinderReturnDegree.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/DoubleCylinderClosing.lean ======
section


noncomputable section

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.DoubleCylinder

private abbrev IC := (𝓡 2).prod 𝓘(ℝ, ℝ)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

theorem exists_mappingTorus_diffeomorph_of_opposite_slabs
    (J : SphereMappingTorusIsotopy)
    (hJ : ContMDiff IC (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
    (hJi : ContMDiff IC (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1))
    (A P : PartialDiffeomorph IC I (SphereTwo × ℝ) M ∞)
    (η κ : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo)
    (hmonodromy : J.target = κ.symm.trans η)
    (hA : univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source)
    (hP : univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source)
    (hzero : ∀ z : SphereTwo, A (z,0) = P (κ z,1))
    (hone : ∀ z : SphereTwo, A (z,1) = P (η z,0))
    (hmeet : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      P '' (univ ×ˢ ({0} : Set ℝ)) ∪ P '' (univ ×ˢ ({1} : Set ℝ)))
    (hcover : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ P '' (univ ×ˢ Icc (0 : ℝ) 1) = univ) :
    ∃ K : (SphereTwo × ℝ) ≃ₘ⟮IC,IC⟯ (SphereTwo × ℝ),
      K '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 ∧
      (∀ z : SphereTwo, K (z,0) = (η.symm z,1)) ∧
      (∀ z : SphereTwo, K (z,1) = (η.symm z,0)) ∧
      (∀ z : SphereTwo, (fun q => A (K q)) =ᶠ[𝓝 (z,0)] (fun q => P (q.1,-q.2))) ∧
      (∀ z : SphereTwo, (fun q => A (K q)) =ᶠ[𝓝 (z,1)] (fun q => P (J.target.symm q.1,2-q.2))) ∧
      let _ := sphereMappingTorusChartedSpace J.flatten
      ∃ D : M ≃ₘ⟮I,IC⟯ SphereMappingTorus J.target,
        (∀ p : Cylinder, D (A (K (p.1,p.2.val))) = bandToMappingTorus J.target p) ∧
        ∀ p : Cylinder, D (P (p.1,p.2.val)) = coreToMappingTorus J.target p := by
  let R : (SphereTwo × ℝ) ≃ₘ⟮IC,IC⟯ (SphereTwo × ℝ) :=
    (η.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).trans
      (Diffeomorph.fiberwiseAffine (fun _ => (1:ℝ)) (fun _ => (-1:ℝ))
        contMDiff_const contMDiff_const (fun _ => by norm_num))
  have hR (q : SphereTwo × ℝ) : R q = (η.symm q.1,1-q.2) := by
    change (η.symm q.1,1 + -1*q.2) = _
    rw [neg_one_mul]
    rfl
  have hRb : R '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [hR]
      exact ⟨mem_univ _,by constructor <;> linarith [hp.2.1,hp.2.2]⟩
    · intro hq
      refine ⟨(η q.1,1-q.2),⟨mem_univ _,by constructor <;> linarith [hq.2.1,hq.2.2]⟩,?_⟩
      rw [hR,η.symm_apply_apply,sub_sub_cancel]
  let a := R.toPartialDiffeomorph.trans A
  have ha : univ ×ˢ Icc (0 : ℝ) 1 ⊆ a.source := by
    intro q hq
    refine ⟨mem_univ _,hA ?_⟩
    change R q ∈ univ ×ˢ Icc (0 : ℝ) 1
    rw [← hRb]
    exact mem_image_of_mem R hq
  have hai : a '' (univ ×ˢ Icc (0 : ℝ) 1) = A '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    calc
      _ = A '' (R '' (univ ×ˢ Icc (0 : ℝ) 1)) := by rw [image_image]; rfl
      _ = _ := by rw [hRb]
  have ha0 (z : SphereTwo) : a (z,0) = P (z,0) := by
    change A (R (z,0)) = _
    rw [hR,sub_zero,hone,η.apply_symm_apply]
  have ha1 (z : SphereTwo) : a (z,1) = P (J.target.symm z,1) := by
    change A (R (z,1)) = _
    rw [hR,sub_self,hzero,hmonodromy]
    rfl
  obtain ⟨G,hGb,hG0,hG1,hGlo,hGhi,hD⟩ := exists_mappingTorus_diffeomorph_of_double_slab J hJ hJi a P ha hP
    ha0 ha1 (by rw [hai]; exact hmeet) (by rw [hai]; exact hcover)
  let K := G.trans R
  refine ⟨K,?_,?_,?_,hGlo,hGhi,?_⟩
  · calc
      _ = R '' (G '' (univ ×ˢ Icc (0 : ℝ) 1)) := by rw [image_image]; rfl
      _ = _ := by rw [hGb,hRb]
  · intro z
    change R (G (z,0)) = _
    rw [hG0,hR,sub_zero]
  · intro z
    change R (G (z,1)) = _
    rw [hG1,hR,sub_self]
  · exact hD

theorem nonempty_diffeomorph_sphereTwoTimesCircle_of_opposite_slabs
    (A P : PartialDiffeomorph IC I (SphereTwo × ℝ) M ∞)
    (η κ : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo)
    (hdegree : Manifold.sphereDiffeomorphDegree (κ.symm.trans η) = 1)
    (hA : univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source)
    (hP : univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source)
    (hzero : ∀ z : SphereTwo, A (z,0) = P (κ z,1))
    (hone : ∀ z : SphereTwo, A (z,1) = P (η z,0))
    (hmeet : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      P '' (univ ×ˢ ({0} : Set ℝ)) ∪ P '' (univ ×ˢ ({1} : Set ℝ)))
    (hcover : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ P '' (univ ×ˢ Icc (0 : ℝ) 1) = univ) :
    Nonempty (M ≃ₘ⟮I,(𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) := by
  obtain ⟨J,hJtarget,hJ,hJi,_,_⟩ := exists_sphereMappingTorusIsotopy_of_degree_one _ hdegree
  obtain ⟨_,_,_,_,_,_,hD⟩ := exists_mappingTorus_diffeomorph_of_opposite_slabs J hJ hJi
    A P η κ hJtarget hA hP hzero hone hmeet hcover
  let _ := sphereMappingTorusChartedSpace J.flatten
  obtain ⟨D,_,_⟩ := hD
  exact ⟨D.trans (sphereMappingTorusDiffeomorphSphereTwoTimesCircle J.flatten)⟩

theorem nonempty_diffeomorph_sphereTwoTimesCircle_of_oriented_opposite_slabs
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (o : Manifold.SmoothOrientation (𝓡 3) M)
    (A P : PartialDiffeomorph IC (𝓡 3) (SphereTwo × ℝ) M ∞)
    (η κ : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo)
    (hA : univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source)
    (hP : univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source)
    (hzero : ∀ z : SphereTwo, A (z,0) = P (κ z,1))
    (hone : ∀ z : SphereTwo, A (z,1) = P (η z,0))
    (hmeet : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      P '' (univ ×ˢ ({0} : Set ℝ)) ∪ P '' (univ ×ˢ ({1} : Set ℝ)))
    (hcover : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ P '' (univ ×ˢ Icc (0 : ℝ) 1) = univ) :
    Nonempty (M ≃ₘ⟮𝓡 3,(𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) := by
  let R : (SphereTwo × ℝ) ≃ₘ⟮IC,IC⟯ (SphereTwo × ℝ) :=
    (η.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).trans
      (Diffeomorph.fiberwiseAffine (fun _ => (1:ℝ)) (fun _ => (-1:ℝ))
        contMDiff_const contMDiff_const (fun _ => by norm_num))
  have hR (q : SphereTwo × ℝ) : R q = (η.symm q.1,1-q.2) := by
    change (η.symm q.1,1 + -1*q.2) = _
    rw [neg_one_mul]
    rfl
  have hRb : R '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [hR]
      exact ⟨mem_univ _,by constructor <;> linarith [hp.2.1,hp.2.2]⟩
    · intro hq
      refine ⟨(η q.1,1-q.2),⟨mem_univ _,by constructor <;> linarith [hq.2.1,hq.2.2]⟩,?_⟩
      rw [hR,η.symm_apply_apply,sub_sub_cancel]
  let a := R.toPartialDiffeomorph.trans A
  have ha : univ ×ˢ Icc (0 : ℝ) 1 ⊆ a.source := by
    intro q hq
    refine ⟨mem_univ _,hA ?_⟩
    change R q ∈ univ ×ˢ Icc (0 : ℝ) 1
    rw [← hRb]
    exact mem_image_of_mem R hq
  have hai : a '' (univ ×ˢ Icc (0 : ℝ) 1) = A '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    calc
      _ = A '' (R '' (univ ×ˢ Icc (0 : ℝ) 1)) := by rw [image_image]; rfl
      _ = _ := by rw [hRb]
  have ha0 (z : SphereTwo) : a (z,0) = P (z,0) := by
    change A (R (z,0)) = _
    rw [hR,sub_zero,hone,η.apply_symm_apply]
  have ha1 (z : SphereTwo) : a (z,1) = P ((κ.symm.trans η).symm z,1) := by
    change A (R (z,1)) = _
    rw [hR,sub_self,hzero]
    rfl
  have hd := Manifold.sphereDiffeomorphDegree_eq_one_of_closed_cylinder_return a P o ha hP
    (by rw [hai]; exact hmeet) (κ.symm.trans η) ha0 ha1
  exact nonempty_diffeomorph_sphereTwoTimesCircle_of_opposite_slabs
    A P η κ hd hA hP hzero hone hmeet hcover

end DifferentialGeometry.Topology.DoubleCylinder
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SelfAttachment/DoubleCylinderClosing.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SphereTwoTimesCircleFactor.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

theorem isSphereTwoTimesCircleFactor_of_diffeomorph
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (f : M.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) :
    isSphereTwoTimesCircleFactor M := by
  let F : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphereTwoTimesCircleLift.Carrier :=
    f.trans sphereTwoTimesCircleModelCopy.equiv
  rcases Diffeomorph.preservesOrientation_or_preservesOrientation_opposite F M.orientation
    sphereTwoTimesCircleLiftOrientation with hf | hf
  · exact ⟨F.trans sphereTwoTimesCircleModelCopy.equiv.symm,
      Diffeomorph.preservesOrientation_trans hf sphereTwoTimesCircleLift_preservesOrientation⟩
  · obtain ⟨ρ, hρ⟩ := sphereTwoTimesCircleOrientationClosure_holds
    have hG := Diffeomorph.preservesOrientation_trans hf
      (Diffeomorph.preservesOrientation_opposite sphereTwoTimesCircleLift_preservesOrientation)
    exact ⟨(F.trans sphereTwoTimesCircleModelCopy.equiv.symm).trans ρ,
      Diffeomorph.preservesOrientation_trans hG hρ⟩

theorem isStandardFactor_of_diffeomorph_sphereTwoTimesCircle
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (f : M.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) :
    isStandardFactor M :=
  isStandardFactor_of_isSphereTwoTimesCircleFactor
    (isSphereTwoTimesCircleFactor_of_diffeomorph M f)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SphereTwoTimesCircleFactor.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SpatialClosedNeckTube.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric I3 M) {eps : ℝ} {p₀ : M}
  (initial : SpatialNeck g eps p₀)

private structure NeckTube where
  map : PartialDiffeomorph IC I3 Cylinder M ∞
  source : univ ×ˢ Icc (0 : ℝ) 1 ⊆ map.source
  lower : ∀ q, map (q, 0) = initial.map (q, -1)
  point : M
  neck : SpatialNeck g eps point
  level : ℝ
  level_bound : |level| ≤ 4
  upperParam : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2
  upper : ∀ q, map (q, 1) = neck.map (upperParam q, level)

private def NeckTube.region (T : NeckTube g initial) : Set M :=
  T.map '' (univ ×ˢ Icc (0 : ℝ) 1)

omit [T2Space M] in
private theorem NeckTube.compact (T : NeckTube g initial) : IsCompact T.region :=
  (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (T.map.contMDiffOn_toFun.continuousOn.mono T.source)

private theorem NeckTube.regular (T : NeckTube g initial) :
    closure (interior T.region) = T.region := by
  apply T.map.toOpenPartialHomeomorph.closure_interior_image_of_subset_source
    T.source _ T.compact.isClosed
  rw [interior_prod_eq, interior_univ, interior_Icc, closure_prod_eq,
    closure_univ, closure_Ioo zero_ne_one]

private theorem NeckTube.frontier (T : NeckTube g initial) :
    _root_.frontier T.region = range (fun q => initial.map (q, -1)) ∪
      range (fun q => T.neck.map (q, T.level)) := by
  have h := T.map.toOpenPartialHomeomorph.image_frontier_of_subset_source
    T.source (isClosed_univ.prod isClosed_Icc) T.compact.isClosed
  change T.map '' _root_.frontier (univ ×ˢ Icc (0 : ℝ) 1) = _root_.frontier T.region at h
  rw [frontier_univ_prod_eq, frontier_Icc zero_le_one] at h
  rw [← h]
  ext x
  constructor
  · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    rcases ht with ht | ht
    · have ht : t = 0 := ht
      subst t
      exact Or.inl ⟨q, (T.lower q).symm⟩
    · have ht : t = 1 := ht
      subst t
      exact Or.inr ⟨T.upperParam q, (T.upper q).symm⟩
  · rintro (⟨q, hq⟩ | ⟨q, hq⟩)
    · exact ⟨(q, 0), ⟨mem_univ _, Or.inl rfl⟩, (T.lower q).trans hq⟩
    · refine ⟨(T.upperParam.symm q, 1), ⟨mem_univ _, Or.inr rfl⟩, ?_⟩
      have hh := T.upper (T.upperParam.symm q)
      exact hh.trans ((congrArg (fun z => T.neck.map (z, T.level))
        (show T.upperParam (T.upperParam.symm q) = q from
          T.upperParam.apply_symm_apply q)).trans hq)

omit [T2Space M] in
private theorem NeckTube.disjoint_ends (T : NeckTube g initial) :
    Disjoint (range (fun q => initial.map (q, -1)))
      (range (fun q => T.neck.map (q, T.level))) := by
  rw [disjoint_left]
  rintro x ⟨q, hq⟩ ⟨r, hr⟩
  have heq : T.map (q, 0) = T.map (T.upperParam.symm r, 1) :=
    (T.lower q).trans (hq.trans (hr.symm.trans ((congrArg
      (fun z => T.neck.map (z, T.level))
        (show r = T.upperParam (T.upperParam.symm r) from
          (T.upperParam.apply_symm_apply r).symm)).trans (T.upper _).symm)))
  have he := T.map.injOn (T.source ⟨mem_univ _, by norm_num⟩)
    (T.source ⟨mem_univ _, by norm_num⟩) heq
  have hh := congrArg Prod.snd he
  norm_num at hh

private def initialNeckTube : NeckTube g initial := by
  let D := DifferentialGeometry.Geometry.Metric.cylinderAxialDiffeomorph
    (I := I2) (M := Sphere 2) (-1) 1 (by norm_num)
  let P := partialDiffeomorphTransMixed D.toPartialDiffeomorph initial.map
  have hp (q : Sphere 2) (t : ℝ) : P (q, t) = initial.map (q, -1 + t) := by
    change initial.map (q, -1 + 1 * t) = _
    rw [one_mul]
  have hlen : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ initial.eps_pos).mpr (initial.eps_small.trans (by norm_num))
  refine ⟨P, ?_, ?_, p₀, initial, 0, by norm_num, Diffeomorph.refl I2 (Sphere 2) ∞, ?_⟩
  · intro z hz
    refine ⟨mem_univ _, ?_⟩
    exact initial.domain ⟨mem_univ _, by
      change -eps⁻¹ < -1 + 1 * z.2 ∧ -1 + 1 * z.2 < eps⁻¹
      constructor <;> linarith [hz.2.1, hz.2.2]⟩
  · intro q
    rw [hp, add_zero]
  · intro q
    rw [hp]
    norm_num

private theorem NeckTube.exists_outward_neck
    (eta : ℝ)
    (hgraph : ∀ eps : ℝ, eps ≤ eta →
      ∀ (g : SmoothRiemannianMetric I3 M) (p₀ p₁ : M)
        (nk₀ : SpatialNeck g eps p₀) (nk₁ : SpatialNeck g eps p₁)
        (u₀ u₁ : Sphere 2) (a b : ℝ), |a| ≤ 4 → |b| ≤ 4 →
        nk₀.map (u₀, a) = nk₁.map (u₁, b) →
        ∃ (η : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2) (h : Sphere 2 → ℝ),
          ContMDiff I2 𝓘(ℝ) ∞ h ∧ (∀ q, |h q - b| < 1 / 10) ∧ h u₁ = b ∧
          (∀ q, (q, h q) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) ∧
          ∀ q, nk₁.map (q, h q) = nk₀.map (η q, a))
    (heps : eps ≤ eta) (allNeck : ∀ x : M, Nonempty (SpatialNeck g eps x))
    (T : NeckTube g initial) :
    ∃ (p : M) (nk : SpatialNeck g eps p) (f : Sphere 2 → ℝ)
      (κ : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2),
      ContMDiff I2 𝓘(ℝ) ∞ f ∧ (∀ q, |f q| < 1 / 10) ∧ f nk.center = 0 ∧
      (∀ q, nk.map (q, f q) = T.map (κ q, 1)) ∧
      _root_.frontier T.region = range (fun q => nk.map (q, f q)) ∪
        range (fun q => initial.map (q, -1)) ∧
      Disjoint (range (fun q => nk.map (q, f q)))
        (range (fun q => initial.map (q, -1))) ∧
      ∃ r > 0, ∀ t, 0 < t → t < r → nk.map (nk.center, t) ∉ T.region := by
  let x := T.neck.map (T.neck.center, T.level)
  obtain ⟨nk₀⟩ := allNeck x
  obtain ⟨η, h, hh, hsmall, hzero, _, heq⟩ :=
    hgraph eps heps g T.point x T.neck nk₀ T.neck.center nk₀.center T.level 0
      T.level_bound (by norm_num) nk₀.center_eq.symm
  simp only [sub_zero] at hsmall
  have hrange : range (fun q => nk₀.map (q, h q)) =
      range (fun q => T.neck.map (q, T.level)) := by
    ext y
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨η q, (heq q).symm.trans hq⟩
    · rintro ⟨q, hq⟩
      refine ⟨η.symm q, (heq _).trans ?_⟩
      exact (congrArg (fun z => T.neck.map (z, T.level))
        (show η (η.symm q) = q from η.apply_symm_apply q)).trans hq
  have hfront : _root_.frontier T.region = range (fun q => nk₀.map (q, h q)) ∪
      range (fun q => initial.map (q, -1)) := by
    rw [hrange, union_comm]
    exact T.frontier
  have hdis : Disjoint (range (fun q => nk₀.map (q, h q)))
      (range (fun q => initial.map (q, -1))) := hrange.symm ▸ T.disjoint_ends.symm
  have hS : IsClosed (range (fun q => initial.map (q, -1))) := by
    apply IsCompact.isClosed
    apply isCompact_range
    have hlen : (1 : ℝ) < eps⁻¹ :=
      (one_lt_inv₀ initial.eps_pos).mpr (initial.eps_small.trans (by norm_num))
    exact initial.map.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const)
      (fun q => initial.domain ⟨mem_univ _, by constructor <;> linarith⟩)
  obtain ⟨nk, f, _, hf, hfsmall, hfzero, hphysical, hout⟩ :=
    nk₀.exists_outward_graph_orientation h hh hsmall hzero T.regular hS hfront hdis
  let κ := η.trans T.upperParam.symm
  have hmap (q : Sphere 2) : nk.map (q, f q) = T.map (κ q, 1) := by
    rw [hphysical, heq, T.upper]
    exact congrArg (fun z => T.neck.map (z, T.level))
      (show η q = T.upperParam (T.upperParam.symm (η q)) from
        (T.upperParam.apply_symm_apply _).symm)
  have hequal : (fun q => nk.map (q, f q)) = (fun q => nk₀.map (q, h q)) := funext hphysical
  refine ⟨x, nk, f, κ, hf, hfsmall, hfzero, hmap, ?_, ?_, hout⟩
  · rw [hequal]
    exact hfront
  · rw [hequal]
    exact hdis

private def NeckTube.ClosedBy (T : NeckTube g initial) : Prop :=
  ∃ (η κ : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2)
    (A : PartialDiffeomorph IC I3 Cylinder M ∞),
    univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source ∧
    (∀ q, A (q, 0) = T.map (κ q, 1)) ∧
    (∀ q, A (q, 1) = initial.map (η q, -1)) ∧
    A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ T.region = _root_.frontier T.region ∧
    T.region ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) = univ

private def NeckTube.Advances (T U : NeckTube g initial) : Prop :=
  T.region ⊆ U.region ∧ ∃ (p : M) (nk : SpatialNeck g eps p),
    nk.map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆ U.region \ T.region

private theorem NeckTube.advance_or_close
    [PreconnectedSpace M]
    (heps : eps ≤ (Classical.choose (exists_spatial_neck_level_graph_tolerance.{u})))
    (hepsstep : eps ≤ (Classical.choose (exists_spatial_neck_advance_or_return_tolerance.{u})))
    (allNeck : ∀ x : M, Nonempty (SpatialNeck g eps x)) (T : NeckTube g initial) :
    NeckTube.ClosedBy g initial T ∨
      ∃ U : NeckTube g initial, NeckTube.Advances g initial T U := by
  have hgraph := (Classical.choose_spec (exists_spatial_neck_level_graph_tolerance.{u})).2
  obtain ⟨p, nk, f, κ, hf, hsmall, hzero, hmap, hfront, hdis, hout⟩ :=
    NeckTube.exists_outward_neck g initial _ (fun e he => hgraph e he M) heps allNeck T
  have hstep := (Classical.choose_spec (exists_spatial_neck_advance_or_return_tolerance.{u})).2
  rcases hstep eps hepsstep M g p p₀ nk initial f hf hsmall hzero T.region (-1)
    (by norm_num) T.regular hfront hdis hout with hadvance | hclose
  · right
    obtain ⟨A, hA, _, hA0, hA1, _, hinter, _, _, hfresh⟩ := hadvance
    have hmatch (q : Sphere 2) : A (q, 0) = T.map (κ q, 1) := (hA0 q).trans (hmap q)
    have hupper_range : range (fun q => nk.map (q, f q)) =
        T.map '' (univ ×ˢ ({1} : Set ℝ)) := by
      ext x
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨(κ q, 1), ⟨mem_univ _, rfl⟩, (hmap q).symm.trans hq⟩
      · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, hq⟩
        have : t = 1 := ht
        subst t
        refine ⟨κ.symm q, (hmap _).trans ?_⟩
        exact (congrArg (fun z => T.map (z, 1))
          (show κ (κ.symm q) = q from κ.apply_symm_apply q)).trans hq
    have hmeet : T.map '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
        A '' (univ ×ˢ Icc (0 : ℝ) 1) = T.map '' (univ ×ˢ ({1} : Set ℝ)) := by
      rw [inter_comm]
      exact hinter.trans hupper_range
    obtain ⟨R, hR, hrange, hlower, hupper, _, _⟩ :=
      DifferentialGeometry.Topology.Manifold.exists_unit_slab_concatenation T.map A κ
        T.source hA hmatch hmeet
    let U : NeckTube g initial :=
      ⟨R, hR, fun q => (hlower q).trans (T.lower q), p, nk, 3,
        by norm_num, κ.symm, fun q => (hupper q).trans (hA1 (κ.symm q))⟩
    have hU : U.region = T.region ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) := hrange
    refine ⟨U, ?_, p, nk, ?_⟩
    · rw [hU]
      exact subset_union_left
    · exact fun x hx => ⟨hU.symm ▸ Or.inr (hfresh hx).1, (hfresh hx).2⟩
  · left
    obtain ⟨η, A, hA, hA0, hA1, _, hinter, hcover⟩ := hclose
    exact ⟨η, κ, A, hA, fun q => (hA0 q).trans (hmap q), hA1, hinter, hcover⟩

private theorem exists_closed_neck_tube
    [PreconnectedSpace M] [CompactSpace M]
    (heps : eps ≤ Classical.choose (exists_spatial_neck_level_graph_tolerance.{u}))
    (hepsstep : eps ≤ Classical.choose (exists_spatial_neck_advance_or_return_tolerance.{u}))
    (hepsrec : eps ≤ 1 / 156000)
    (allNeck : ∀ x : M, Nonempty (SpatialNeck g eps x)) :
    ∃ T : NeckTube g initial, NeckTube.ClosedBy g initial T := by
  classical
  by_contra hclosed
  have hnext (T : NeckTube g initial) : ∃ U, NeckTube.Advances g initial T U := by
    rcases NeckTube.advance_or_close g initial heps hepsstep allNeck T with h | h
    · exact (hclosed ⟨T, h⟩).elim
    · exact h
  choose next hstep using hnext
  let seq : ℕ → NeckTube g initial := fun n => next^[n] (initialNeckTube g initial)
  have hseq (n : ℕ) : seq (n + 1) = next (seq n) := Function.iterate_succ_apply' _ _ _
  have hinc (n : ℕ) : (seq n).region ⊆ (seq (n + 1)).region := by
    rw [hseq]
    exact (hstep (seq n)).1
  have hmono : Monotone (fun n => (seq n).region) := monotone_nat_of_le_succ hinc
  have hfresh (n : ℕ) : ∃ (p : M) (nk : SpatialNeck g eps p),
      nk.map '' (univ ×ˢ Icc (1 : ℝ) 2) ⊆ (seq (n + 1)).region \ (seq n).region := by
    rw [hseq]
    exact (hstep (seq n)).2
  choose p neck hband using hfresh
  exact not_forall_spatial_neck_unit_band_subset_sdiff g isCompact_univ hepsrec p neck
    (fun _ => mem_univ _) (fun n => (seq n).region) hmono hband

theorem exists_spatial_neck_two_cylinders_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [PreconnectedSpace M] [CompactSpace M]
          (g : SmoothRiemannianMetric I3 M) (p : M) (initial : SpatialNeck g eps p),
          (∀ x : M, Nonempty (SpatialNeck g eps x)) →
          ∃ (P A : PartialDiffeomorph IC I3 Cylinder M ∞)
            (η κ : Sphere 2 ≃ₘ⟮I2, I2⟯ Sphere 2),
            univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source ∧
            univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source ∧
            (∀ q, P (q, 0) = initial.map (q, -1)) ∧
            (∀ q, A (q, 0) = P (κ q, 1)) ∧
            (∀ q, A (q, 1) = P (η q, 0)) ∧
            A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ P '' (univ ×ˢ Icc (0 : ℝ) 1) =
              P '' (univ ×ˢ ({0, 1} : Set ℝ)) ∧
            P '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ A '' (univ ×ˢ Icc (0 : ℝ) 1) = univ := by
  let eta₀ := Classical.choose (exists_spatial_neck_level_graph_tolerance.{u})
  let eta₁ := Classical.choose (exists_spatial_neck_advance_or_return_tolerance.{u})
  have h₀ : 0 < eta₀ := (Classical.choose_spec (exists_spatial_neck_level_graph_tolerance.{u})).1
  have h₁ : 0 < eta₁ :=
    (Classical.choose_spec (exists_spatial_neck_advance_or_return_tolerance.{u})).1
  refine ⟨min eta₀ (min eta₁ (1 / 156000)), lt_min h₀ (lt_min h₁ (by norm_num)), ?_⟩
  intro eps heps M _ _ _ _ _ _ g p initial hneck
  obtain ⟨T, η, κ, A, hA, hA0, hA1, hinter, hcover⟩ :=
    exists_closed_neck_tube g initial (heps.trans (min_le_left _ _))
      (heps.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (heps.trans ((min_le_right _ _).trans (min_le_right _ _))) hneck
  refine ⟨T.map, A, η, κ, T.source, hA, T.lower, hA0, ?_, ?_, hcover⟩
  · intro q
    exact (hA1 q).trans (T.lower (η q)).symm
  · have hf := T.map.toOpenPartialHomeomorph.image_frontier_of_subset_source
      T.source (isClosed_univ.prod isClosed_Icc) T.compact.isClosed
    change T.map '' _root_.frontier (univ ×ˢ Icc (0 : ℝ) 1) =
      _root_.frontier T.region at hf
    rw [frontier_univ_prod_eq, frontier_Icc zero_le_one] at hf
    exact hinter.trans hf.symm

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SpatialClosedNeckTube.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/CompactClassification.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.DoubleCylinder
  (nonempty_diffeomorph_sphereTwoTimesCircle_of_oriented_opposite_slabs)

universe u

theorem exists_spatial_neck_sphereTwoTimesCircle_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ eps : ℝ, eps ≤ eta →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
          [IsManifold I3 ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
          (g : SmoothRiemannianMetric I3 M),
          DifferentialGeometry.Topology.Manifold.SmoothOrientation I3 M →
          (∀ x : M, Nonempty (SpatialNeck g eps x)) →
          Nonempty (Diffeomorph I3 ((𝓡 2).prod (𝓡 1)) M
            DifferentialGeometry.Topology.SphereTwoTimesCircle ∞) := by
  obtain ⟨eta, heta, htubes⟩ := exists_spatial_neck_two_cylinders_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M _ _ _ _ _ _ g o hall
  let p : M := Classical.choice inferInstance
  obtain ⟨initial⟩ := hall p
  obtain ⟨P, A, η, κ, hP, hA, hlower, hzero, hone, hmeet, hcover⟩ :=
    htubes eps heps M g p initial hall
  have hboundary : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩
      P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      P '' (univ ×ˢ ({0} : Set ℝ)) ∪ P '' (univ ×ˢ ({1} : Set ℝ)) := by
    rw [hmeet]
    rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    rcases ht with ht | ht
    · have : t = 0 := ht
      subst t
      exact Or.inl ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · have : t = 1 := ht
      subst t
      exact Or.inr ⟨(q, 1), ⟨mem_univ _, rfl⟩, rfl⟩
  exact nonempty_diffeomorph_sphereTwoTimesCircle_of_oriented_opposite_slabs
      o A P η κ hA hP hzero hone hboundary (union_comm _ _ ▸ hcover)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.Topology

open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

theorem exists_spatial_neck_standard_factor_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ M : ConnectedClosedOrientedManifold.{u} 3,
        ∀ g : SmoothRiemannianMetric (𝓡 3) M.Carrier,
          (∀ x : M.Carrier, Nonempty (SpatialNeck g eps x)) → isStandardFactor M := by
  obtain ⟨eta, heta, hprod⟩ := exists_spatial_neck_sphereTwoTimesCircle_tolerance.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps M g hall
  let o : Manifold.SmoothOrientation (𝓡 3) M.Carrier :=
    Manifold.smoothOrientationOfManifoldOrientation (𝓡 3) (by simpa using M.orientation)
  obtain ⟨D⟩ := hprod eps heps M.Carrier g o hall
  exact isStandardFactor_of_diffeomorph_sphereTwoTimesCircle M D

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/CompactClassification.lean ======
