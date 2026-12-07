-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ProjectiveSpace/CylinderHalfTurnFrame.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ThreeFrameOrientation.lean, DifferentialGeometry/Topology/ProjectiveSpace/AntipodalCylinderOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.LinearAlgebra.Basis.Prod
import Submission.DG.Topology.ProjectiveSpace.SphereHalfTurnFrame
import Submission.DG.Topology.Manifold.Orientation.SurfaceFrame
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.Background
import Submission.DG.Topology.VectorField.PartialDiffeomorphLinearization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ProjectiveSpace/CylinderHalfTurnFrame.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Module
open scoped Manifold ContDiff

local notation "S" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "CI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)

private local instance cylinderHalfTurnDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

def cylinderAntipodalProductDiffeomorph : (S × ℝ) ≃ₘ⟮CI, CI⟯ (S × ℝ) :=
  sphereAntipodalDiffeomorph.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)

theorem cylinderAntipodalProduct_mfderiv (p : S × ℝ) (v : TangentSpace CI p) :
    mfderiv CI CI cylinderAntipodalProductDiffeomorph p v =
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipodalDiffeomorph p.1 v.1, v.2) := by
  change mfderiv CI CI (Prod.map sphereAntipodalDiffeomorph id) p v = _
  rw [mfderiv_prodMap
    (sphereAntipodalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    mdifferentiableAt_id, mfderiv_id]
  rfl

def cylinderHalfTurnBasis (t : ℝ) :
    Basis (Fin 3) ℝ (TangentSpace CI (sphereEquator t, (0 : ℝ))) :=
  ((sphereHalfTurnBasis t).prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

private theorem cylinderHalfTurnBasis_zero (t : ℝ) :
    cylinderHalfTurnBasis t 0 = (sphereHalfTurnBasis t 0, 0) := by
  have h : (((sphereHalfTurnBasis t).prod (Basis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv) (Fin.castSucc (0 : Fin 2)) = (sphereHalfTurnBasis t 0, 0) := by
    rw [Basis.reindex_apply, finSumFinEquiv_symm_apply_castSucc]
    exact Prod.ext ((sphereHalfTurnBasis t).prod_apply_inl_fst _ _)
      ((sphereHalfTurnBasis t).prod_apply_inl_snd _ _)
  exact h

private theorem cylinderHalfTurnBasis_one (t : ℝ) :
    cylinderHalfTurnBasis t 1 = (sphereHalfTurnBasis t 1, 0) := by
  have h : (((sphereHalfTurnBasis t).prod (Basis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv) (Fin.castSucc (1 : Fin 2)) = (sphereHalfTurnBasis t 1, 0) := by
    rw [Basis.reindex_apply, finSumFinEquiv_symm_apply_castSucc]
    exact Prod.ext ((sphereHalfTurnBasis t).prod_apply_inl_fst _ _)
      ((sphereHalfTurnBasis t).prod_apply_inl_snd _ _)
  exact h

private theorem cylinderHalfTurnBasis_two (t : ℝ) :
    cylinderHalfTurnBasis t 2 = (0, 1) := by
  have h : (((sphereHalfTurnBasis t).prod (Basis.singleton (Fin 1) ℝ)).reindex
      finSumFinEquiv) (Fin.last 2) = (0, 1) := by
    rw [Basis.reindex_apply, finSumFinEquiv_symm_last]
    exact Prod.ext ((sphereHalfTurnBasis t).prod_apply_inr_fst _ _)
      (((sphereHalfTurnBasis t).prod_apply_inr_snd _ _).trans
        (Basis.singleton_apply (Fin 1) ℝ 0))
  exact h

theorem cylinderHalfTurnBasis_continuous (i : Fin 3) :
    Continuous (fun t : ℝ =>
      (⟨(sphereEquator t, 0), cylinderHalfTurnBasis t i⟩ : TangentBundle CI (S × ℝ))) := by
  have hprod : Continuous (equivTangentBundleProd (𝓡 2) S 𝓘(ℝ, ℝ) ℝ).symm :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))
      (M := S) (M' := ℝ) (n := ∞)).continuous
  have hzero : Continuous (fun t : ℝ =>
      TotalSpace.mk' V (E := TangentSpace (𝓡 2)) (sphereEquator t) 0) :=
    (continuous_zeroSection ℝ (F := V) (E := TangentSpace (𝓡 2))).comp
      sphereEquator_smooth.continuous
  fin_cases i
  · change Continuous (fun t : ℝ =>
      (⟨(sphereEquator t, 0), cylinderHalfTurnBasis t 0⟩ : TangentBundle CI (S × ℝ)))
    convert hprod.comp ((sphereHalfTurnBasis_continuous 0).prodMk
      (continuous_const (y := TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) 0 0))) using 1
    funext t
    exact congrArg (fun v => (⟨(sphereEquator t, 0), v⟩ : TangentBundle CI (S × ℝ)))
      (cylinderHalfTurnBasis_zero t)
  · change Continuous (fun t : ℝ =>
      (⟨(sphereEquator t, 0), cylinderHalfTurnBasis t 1⟩ : TangentBundle CI (S × ℝ)))
    convert hprod.comp ((sphereHalfTurnBasis_continuous 1).prodMk
      (continuous_const (y := TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) 0 0))) using 1
    funext t
    exact congrArg (fun v => (⟨(sphereEquator t, 0), v⟩ : TangentBundle CI (S × ℝ)))
      (cylinderHalfTurnBasis_one t)
  · change Continuous (fun t : ℝ =>
      (⟨(sphereEquator t, 0), cylinderHalfTurnBasis t 2⟩ : TangentBundle CI (S × ℝ)))
    convert hprod.comp (hzero.prodMk
      (continuous_const (y := TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) 0 1))) using 1
    funext t
    exact congrArg (fun v => (⟨(sphereEquator t, 0), v⟩ : TangentBundle CI (S × ℝ)))
      (cylinderHalfTurnBasis_two t)

theorem cylinderHalfTurnBasis_pi_zero :
    cylinderHalfTurnBasis Real.pi 0 =
      mfderiv CI CI cylinderAntipodalProductDiffeomorph (sphereEquator 0, (0 : ℝ))
        (cylinderHalfTurnBasis 0 0) := by
  rw [cylinderAntipodalProduct_mfderiv, cylinderHalfTurnBasis_zero,
    cylinderHalfTurnBasis_zero]
  exact congrArg (fun v : V => (v, (0 : ℝ))) sphereHalfTurnBasis_pi_first

theorem cylinderHalfTurnBasis_pi_one :
    cylinderHalfTurnBasis Real.pi 1 =
      -(mfderiv CI CI cylinderAntipodalProductDiffeomorph (sphereEquator 0, (0 : ℝ))
        (cylinderHalfTurnBasis 0 1)) := by
  rw [cylinderAntipodalProduct_mfderiv, cylinderHalfTurnBasis_one,
    cylinderHalfTurnBasis_one]
  apply Prod.ext
  · exact sphereHalfTurnBasis_pi_second
  · exact (neg_zero : -(0 : ℝ) = 0).symm

theorem cylinderHalfTurnBasis_pi_two :
    cylinderHalfTurnBasis Real.pi 2 =
      mfderiv CI CI cylinderAntipodalProductDiffeomorph (sphereEquator 0, (0 : ℝ))
        (cylinderHalfTurnBasis 0 2) := by
  rw [cylinderAntipodalProduct_mfderiv, cylinderHalfTurnBasis_two,
    cylinderHalfTurnBasis_two]
  apply Prod.ext
  · exact (map_zero (mfderiv (𝓡 2) (𝓡 2) sphereAntipodalDiffeomorph
      (sphereEquator 0))).symm
  · rfl

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Topology/ProjectiveSpace/CylinderHalfTurnFrame.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ThreeFrameOrientation.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Set Module
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff _root_.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

private theorem continuousAt_basis_det {X : Type*} [TopologicalSpace X]
    (A : Basis (Fin 3) ℝ ThreeSpace) (v : X → Fin 3 → ThreeSpace) {a : X}
    (hv : ∀ i, ContinuousAt (fun x => v x i) a) :
    ContinuousAt (fun x => A.det (v x)) a := by
  have hmat : ContinuousAt (fun x => A.toMatrix (v x)) a := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (continuous_apply i).continuousAt.comp
      (A.equivFunL.continuous.continuousAt.comp (hv j))
  simp only [Basis.det_apply]
  exact (continuous_id.matrix_det).continuousAt.comp hmat

theorem three_orientation_isLocallyConstant_frame_agrees
    (o : TangentOrientationSection M) {X : Type*} [TopologicalSpace X]
    (γ : X → M) (hγ : Continuous γ)
    (b : (x : X) → Basis (Fin 3) ℝ (TangentSpace ThreeModel (γ x)))
    (hb : ∀ i : Fin 3, Continuous (fun x =>
      TotalSpace.mk' ThreeSpace (E := TangentSpace ThreeModel) (γ x) (b x i))) :
    IsLocallyConstant (fun x => o.orientation (γ x) = (b x).orientation) := by
  classical
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro a
  let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) (γ a)
  have ha : γ a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let ea := e.linearEquivAt ℝ (γ a) ha
  let A := (b a).map ea
  let v : X → Fin 3 → ThreeSpace := fun x i =>
    (e (TotalSpace.mk' ThreeSpace (E := TangentSpace ThreeModel) (γ x) (b x i))).2
  have hv : ∀ i, ContinuousAt (fun x => v x i) a := by
    intro i
    exact ((e.continuousAt (e.mem_source.mpr ha)).comp (hb i).continuousAt).snd
  have hfa : A.det (v a) = 1 := by
    have hvA : v a = A := by
      funext i
      exact (e.linearEquivAt_apply (R := ℝ) (γ a) ha (b a i)).symm
    rw [hvA, A.det_self]
  have hpos : ∀ᶠ x in 𝓝 a, 0 < A.det (v x) :=
    (continuousAt_basis_det A v hv).eventually (Ioi_mem_nhds (by
      change 0 < A.det (v a)
      rw [hfa]
      exact zero_lt_one))
  obtain ⟨U, hUopen, haU, hU, ho⟩ := o.locally_constant (γ a) (γ a) ha
  have hnear : ∀ᶠ x in 𝓝 a, γ x ∈ U :=
    hγ.continuousAt.preimage_mem_nhds (hUopen.mem_nhds haU)
  filter_upwards [hpos, hnear] with x hx hxU
  let ex := e.linearEquivAt ℝ (γ x) (hU hxU)
  have hvB : v x = (b x).map ex := by
    funext i
    exact (e.linearEquivAt_apply (R := ℝ) (γ x) (hU hxU) (b x i)).symm
  have hAB : A.orientation = ((b x).map ex).orientation :=
    (A.orientation_eq_iff_det_pos _).mpr (hvB ▸ hx)
  have hO : Orientation.map (Fin 3) ex (o.orientation (γ x)) =
      Orientation.map (Fin 3) ea (o.orientation (γ a)) := ho (γ x) hxU
  apply propext
  constructor
  · intro hxO
    apply (Orientation.map (Fin 3) ea).injective
    calc
      Orientation.map (Fin 3) ea (o.orientation (γ a)) =
          Orientation.map (Fin 3) ex (o.orientation (γ x)) := hO.symm
      _ = Orientation.map (Fin 3) ex (b x).orientation := congrArg _ hxO
      _ = ((b x).map ex).orientation := ((b x).orientation_map ex).symm
      _ = A.orientation := hAB.symm
      _ = Orientation.map (Fin 3) ea (b a).orientation := (b a).orientation_map ea
  · intro haO
    apply (Orientation.map (Fin 3) ex).injective
    calc
      Orientation.map (Fin 3) ex (o.orientation (γ x)) =
          Orientation.map (Fin 3) ea (o.orientation (γ a)) := hO
      _ = Orientation.map (Fin 3) ea (b a).orientation := congrArg _ haO
      _ = A.orientation := ((b a).orientation_map ea).symm
      _ = ((b x).map ex).orientation := hAB
      _ = Orientation.map (Fin 3) ex (b x).orientation := (b x).orientation_map ex

theorem three_orientation_frame_orientation_eq_of_loop
    (o : TangentOrientationSection M) {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (γ : X → M) (hγ : Continuous γ)
    (b : (x : X) → Basis (Fin 3) ℝ (TangentSpace ThreeModel (γ x)))
    (hb : ∀ i : Fin 3, Continuous (fun x =>
      TotalSpace.mk' ThreeSpace (E := TangentSpace ThreeModel) (γ x) (b x i)))
    (a z : X) (hloop : γ a = γ z) :
    (b a).orientation = (b z).orientation := by
  have hsign := (three_orientation_isLocallyConstant_frame_agrees o γ hγ b hb).apply_eq_of_preconnectedSpace a z
  have ho : o.orientation (γ a) = o.orientation (γ z) := by rw [hloop]
  by_cases ha : o.orientation (γ a) = (b a).orientation
  · have hz : o.orientation (γ z) = (b z).orientation := (Iff.of_eq hsign).mp ha
    exact ha.symm.trans (ho.trans hz)
  · have hz : o.orientation (γ z) ≠ (b z).orientation := fun hz =>
      ha ((Iff.of_eq hsign).mpr hz)
    have hna := ((b a).orientation_ne_iff_eq_neg (o.orientation (γ a))).mp ha
    have hnz := ((b z).orientation_ne_iff_eq_neg (o.orientation (γ z))).mp hz
    apply neg_injective
    exact hna.symm.trans (ho.trans hnz)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ThreeFrameOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/ProjectiveSpace/AntipodalCylinderOrientation.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Module
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

local notation "S" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "CI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)

private local instance antipodalCylinderDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

private theorem three_orientation_ne_of_middle_vector_neg
    (b₀ b₁ : Basis (Fin 3) ℝ ThreeSpace)
    (hfirst : b₁ 0 = b₀ 0) (hsecond : b₁ 1 = -(b₀ 1))
    (hthird : b₁ 2 = b₀ 2) : b₀.orientation ≠ b₁.orientation := by
  intro horientation
  have hdet : b₀.det b₁ = -1 := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, hfirst, hsecond, hthird]
  have hpos := (b₀.orientation_eq_iff_det_pos b₁).mp horientation
  rw [hdet] at hpos
  norm_num at hpos

theorem not_antipodal_product_localDiffeomorphAt_zero
    (o : TangentOrientationSection M) (q : S × ℝ → M)
    (hq : ∀ y : S, IsLocalDiffeomorphAt CI ThreeModel ∞ q (y, 0))
    (hantipodal : ∀ p : S × ℝ, q (-p.1, p.2) = q p) : False := by
  let γ : ℝ → M := fun t => q (sphereEquator t, 0)
  let B : (t : ℝ) → Basis (Fin 3) ℝ (TangentSpace ThreeModel (γ t)) := fun t =>
    (cylinderHalfTurnBasis t).map
      ((hq (sphereEquator t)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have hB (t : ℝ) (i : Fin 3) : B t i =
      mfderiv CI ThreeModel q (sphereEquator t, 0) (cylinderHalfTurnBasis t i) := rfl
  have hγ : Continuous γ := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hq (sphereEquator t)).contMDiffAt.continuousAt.comp
      (f := fun r : ℝ => (sphereEquator r, (0 : ℝ)))
      (sphereEquator_smooth.continuous.prodMk continuous_const).continuousAt
  have hcontinuous : ∀ i : Fin 3, Continuous (fun t =>
      TotalSpace.mk' ThreeSpace (E := TangentSpace ThreeModel) (γ t) (B t i)) := by
    intro i
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (DifferentialGeometry.VectorField.contMDiffAt_tangentMap
      (p := ⟨(sphereEquator t, 0), cylinderHalfTurnBasis t i⟩)
      (hq (sphereEquator t)).contMDiffAt (m := 0) (by simp)).continuousAt.comp
      (f := fun r : ℝ =>
        (⟨(sphereEquator r, 0), cylinderHalfTurnBasis r i⟩ : TangentBundle CI (S × ℝ)))
      (cylinderHalfTurnBasis_continuous i).continuousAt
  have hloop : γ 0 = γ Real.pi := by
    change q (sphereEquator 0, 0) = q (sphereEquator Real.pi, 0)
    rw [sphereEquator_pi]
    exact (hantipodal (sphereEquator 0, 0)).symm
  have hcomp : q ∘ cylinderAntipodalProductDiffeomorph = q := by
    funext p
    exact hantipodal p
  have hd (y : S) (v : TangentSpace CI (y, (0 : ℝ))) :
      mfderiv CI ThreeModel q (-y, 0)
        (mfderiv CI CI cylinderAntipodalProductDiffeomorph (y, 0) v) =
          mfderiv CI ThreeModel q (y, 0) v := by
    have hc := mfderiv_comp_apply (x := (y, 0))
      ((hq (-y)).mdifferentiableAt (by simp))
      (cylinderAntipodalProductDiffeomorph.contMDiff.mdifferentiableAt (by simp)) v
    rw [hcomp] at hc
    exact hc.symm
  have hfirst : @Eq ThreeSpace (B Real.pi 0) (B 0 0) := by
    rw [hB, cylinderHalfTurnBasis_pi_zero, sphereEquator_pi]
    exact (hd (sphereEquator 0) (cylinderHalfTurnBasis 0 0)).trans (hB 0 0).symm
  have hsecond : @Eq ThreeSpace (B Real.pi 1) (-(B 0 1)) := by
    rw [hB, cylinderHalfTurnBasis_pi_one, sphereEquator_pi]
    let v : TangentSpace CI (-sphereEquator 0, (0 : ℝ)) :=
      mfderiv CI CI cylinderAntipodalProductDiffeomorph (sphereEquator 0, (0 : ℝ))
        (cylinderHalfTurnBasis 0 1)
    change mfderiv CI ThreeModel q (-sphereEquator 0, (0 : ℝ)) (-v) = -(B 0 1)
    rw [map_neg]
    apply congrArg (fun z : ThreeSpace => -z)
    exact (hd (sphereEquator 0) (cylinderHalfTurnBasis 0 1)).trans (hB 0 1).symm
  have hthird : @Eq ThreeSpace (B Real.pi 2) (B 0 2) := by
    rw [hB, cylinderHalfTurnBasis_pi_two, sphereEquator_pi]
    exact (hd (sphereEquator 0) (cylinderHalfTurnBasis 0 2)).trans (hB 0 2).symm
  exact three_orientation_ne_of_middle_vector_neg (B 0) (B Real.pi)
    hfirst hsecond hthird
    (three_orientation_frame_orientation_eq_of_loop o γ hγ B hcontinuous 0 Real.pi hloop)

theorem not_antipodal_product_localDiffeomorph
    (o : TangentOrientationSection M) (q : S × ℝ → M)
    (hq : IsLocalDiffeomorph CI ThreeModel ∞ q)
    (hantipodal : ∀ p : S × ℝ, q (-p.1, p.2) = q p) : False :=
  not_antipodal_product_localDiffeomorphAt_zero o q (fun y => hq (y, 0)) hantipodal

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Topology/ProjectiveSpace/AntipodalCylinderOrientation.lean ======
