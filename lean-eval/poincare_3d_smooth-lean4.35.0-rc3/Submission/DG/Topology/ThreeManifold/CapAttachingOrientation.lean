-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Bundle/Orientation/BasisContinuity.lean, DifferentialGeometry/Bundle/Orientation/FrameTransport.lean, DifferentialGeometry/Topology/ThreeManifold/TubeFrameSign.lean, DifferentialGeometry/Topology/ThreeManifold/CapAttachingOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.Orientation
import Mathlib.Topology.VectorBundle.Basic
import Submission.DG.Topology.ThreeManifold.CutCap
import Submission.DG.Topology.Manifold.Interval.TangentLift
import Submission.DG.Topology.Manifold.ProductOrientationCongruence
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Topology.Manifold.SphereOrientation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Bundle/Orientation/BasisContinuity.lean ======
section


noncomputable section
open scoped Topology

namespace DifferentialGeometry.VectorBundle

variable {n : ℕ} {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X]
attribute [local instance] orientationTopology
local instance basisContinuityDiscreteTopology : DiscreteTopology (Orientation ℝ E (Fin n)) := ⟨rfl⟩

theorem continuous_basis_orientation (hdim : Module.finrank ℝ E = n)
    (b : X → Module.Basis (Fin n) ℝ E) (hb : ∀ i, Continuous (fun x => b x i)) :
    Continuous (fun x => (b x).orientation) := by
  let b₀ := (Module.finBasis ℝ E).reindex (finCongr hdim)
  let A : X → E ≃L[ℝ] E := fun x => (b₀.equiv (b x) (Equiv.refl _)).toContinuousLinearEquiv
  have hA : Continuous (fun x => (A x : E →L[ℝ] E)) := by
    rw [continuous_clm_apply]
    intro v
    have heq (x : X) : A x v = ∑ i, b₀.repr v i • b x i := by
      calc
        A x v = A x (∑ i, b₀.repr v i • b₀ i) := congrArg (A x) (b₀.sum_repr v).symm
        _ = _ := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul]
          congr 1
          change b₀.equiv (b x) (Equiv.refl _) (b₀ i) = b x i
          simp only [Module.Basis.equiv_apply, Equiv.refl_apply]
    change Continuous (fun x => A x v)
    simp_rw [heq]
    exact continuous_finsetSum _ (fun i _ => (hb i).const_smul _)
  have hh := (continuous_orientation_transport hdim A hA).comp
    (continuous_id.prodMk continuous_const : Continuous (fun x : X => (x, b₀.orientation)))
  convert hh using 1
  ext x
  change (b x).orientation = Orientation.map (Fin n) (b₀.equiv (b x) (Equiv.refl _)) b₀.orientation
  rw [← Module.Basis.orientation_map, Module.Basis.map_equiv]
  rfl

end DifferentialGeometry.VectorBundle
end
end
-- ====== end DifferentialGeometry/Bundle/Orientation/BasisContinuity.lean ======

-- ====== begin DifferentialGeometry/Bundle/Orientation/FrameTransport.lean ======
section


noncomputable section
open Bundle Set Filter
open scoped Topology

namespace DifferentialGeometry.VectorBundle

variable {n : ℕ} {B E J X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] orientationTopology
local instance frameTransportDiscreteTopology : DiscreteTopology (Orientation ℝ E (Fin n)) := ⟨rfl⟩

theorem isLocallyConstant_frame_orientation (Z : VectorBundleCore ℝ B E J)
    (hdim : Module.finrank ℝ E = n) (γ : X → B) (hγ : Continuous γ)
    (o : ∀ x, Orientation ℝ (Z.Fiber x) (Fin n))
    (ho : IsCompatibleOrientation (F := E) Z.Fiber o)
    (b : ∀ x, Module.Basis (Fin n) ℝ (Z.Fiber (γ x)))
    (hb : ∀ i, Continuous (fun x => (⟨γ x, b x i⟩ : Z.TotalSpace))) :
    IsLocallyConstant (fun x => (b x).orientation = o (γ x)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨t, ht, U, hUx, hU, p, hp⟩ := ho (γ x)
  let S : Set X := γ ⁻¹' t.baseSet
  have hS : IsOpen S := t.open_baseSet.preimage hγ
  have hxS : x ∈ S := hU (mem_of_mem_nhds hUx)
  let xS : S := ⟨x, hxS⟩
  let c : S → Module.Basis (Fin n) ℝ E := fun y =>
    (b y).map (t.continuousLinearEquivAt ℝ (γ y) y.property).toLinearEquiv
  have hc (i : Fin n) : Continuous (fun y : S => c y i) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hbs : Continuous (fun z : S => (⟨γ z, b z i⟩ : Z.TotalSpace)) :=
      (hb i).comp continuous_subtype_val
    have hsource : (⟨γ y, b y i⟩ : Z.TotalSpace) ∈ t.source :=
      t.mem_source.mpr y.property
    have htcont : ContinuousAt (fun w : Z.TotalSpace => (t w).2) (⟨γ y, b y i⟩ : Z.TotalSpace) :=
      (t.continuousAt hsource).snd
    have hh : ContinuousAt (fun z : S => (t (⟨γ z, b z i⟩ : Z.TotalSpace)).2) y :=
      ContinuousAt.comp (f := fun z : S => (⟨γ z, b z i⟩ : Z.TotalSpace))
        (x := y) htcont (hbs.continuousAt (x := y))
    convert hh using 1
    ext z
    change t.continuousLinearEquivAt ℝ (γ z) z.property (b z i) = _
    rw [t.coe_continuousLinearEquivAt_eq (R := ℝ) z.property]
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ t z.property _
  have hcori := continuous_basis_orientation hdim c hc
  have hsame : ∀ᶠ y in 𝓝 xS, (c y).orientation = (c xS).orientation :=
    hcori.continuousAt.eventually ((isOpen_discrete {(c xS).orientation}).mem_nhds rfl)
  have hnearU : ∀ᶠ y : S in 𝓝 xS, γ y ∈ U :=
    (hγ.comp continuous_subtype_val).continuousAt hUx
  have he (y : S) (hy : γ y ∈ U) :
      ((b y).orientation = o (γ y)) ↔ (c y).orientation = p := by
    rw [show (c y).orientation =
      Orientation.map (Fin n) (t.continuousLinearEquivAt ℝ (γ y) y.property).toLinearEquiv
        (b y).orientation from Module.Basis.orientation_map _ _]
    rw [← hp (γ y) hy]
    exact (Orientation.map (Fin n)
      (t.continuousLinearEquivAt ℝ (γ y) y.property).toLinearEquiv).injective.eq_iff.symm
  have hevent : ∀ᶠ y : S in 𝓝 xS,
      ((b y).orientation = o (γ y)) = ((b x).orientation = o (γ x)) := by
    filter_upwards [hsame, hnearU] with y hy hyU
    apply propext
    rw [he y hyU, he xS (mem_of_mem_nhds hUx), hy]
  have hh := (eventually_nhds_subtype_iff S xS
    (fun y => ((b y).orientation = o (γ y)) = ((b x).orientation = o (γ x)))).mp hevent
  rwa [nhdsWithin_eq_nhds.mpr (hS.mem_nhds hxS)] at hh

theorem frame_orientation_eq_iff [PreconnectedSpace X]
    (Z : VectorBundleCore ℝ B E J) (hdim : Module.finrank ℝ E = n)
    (γ : X → B) (hγ : Continuous γ)
    (o : ∀ x, Orientation ℝ (Z.Fiber x) (Fin n))
    (ho : IsCompatibleOrientation (F := E) Z.Fiber o)
    (b : ∀ x, Module.Basis (Fin n) ℝ (Z.Fiber (γ x)))
    (hb : ∀ i, Continuous (fun x => (⟨γ x, b x i⟩ : Z.TotalSpace))) (x y : X) :
    ((b x).orientation = o (γ x)) ↔ ((b y).orientation = o (γ y)) := by
  exact (isLocallyConstant_frame_orientation Z hdim γ hγ o ho b hb).apply_eq_of_preconnectedSpace
     x y ▸ Iff.rfl

end DifferentialGeometry.VectorBundle
end
end
-- ====== end DifferentialGeometry/Bundle/Orientation/FrameTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/TubeFrameSign.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Manifold Module Bundle Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphericalTubeSystem

universe u

local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "Interval" => Icc (-2 : ℝ) 2
local notation "Tube" => S2 × Interval
local notation "CI" => ModelWithCorners.prod (𝓡 2) (𝓡∂ 1)

local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

def intervalBasis (t : Interval) : Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) t) :=
  (Basis.singleton (Fin 1) ℝ).map
    (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc t).symm.toLinearEquiv

def normalFirstModelBasis (z : S2) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z))
    (t : Interval) : Basis (Fin 3) ℝ (TangentSpace CI (z, t)) :=
  (((intervalBasis t).prod b).reindex finSumFinEquiv).map
    (LinearEquiv.prodComm ℝ (TangentSpace (𝓡∂ 1) t) (TangentSpace (𝓡 2) z))

variable {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)

def tubeDifferential (a : T.Index) (q : Tube) :
    TangentSpace CI q ≃ₗ[ℝ] TangentSpace (𝓡 3) (T.tube a q) :=
  LinearEquiv.ofBijective (mfderiv CI (𝓡 3) (T.tube a) q).toLinearMap
    (DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt
      CI (𝓡 3) (T.tube a) q ((T.smooth a).isImmersion.isImmersionAt q)
      (by change Module.finrank ℝ (E2 × E1) = Module.finrank ℝ E3; simp))

def tubeFrame (a : T.Index) (z : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) (t : Interval) :
    Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (T.tube a (z, t))) :=
  (normalFirstModelBasis z b t).map (tubeDifferential T a (z, t))

theorem tubeFrame_apply (a : T.Index) (z : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) (t : Interval) (i : Fin 3) :
    tubeFrame T a z b t i =
      mfderiv CI (𝓡 3) (T.tube a) (z, t) (normalFirstModelBasis z b t i) := rfl

end DifferentialGeometry.Topology.SphericalTubeSystem

namespace DifferentialGeometry.Topology.SphericalTubeSystem
universe u
local notation "Interval" => Set.Icc (-2 : ℝ) 2
local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
variable {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)

theorem continuous_intervalVector (r : ℝ) :
    Continuous (fun t : Interval =>
      (⟨t, (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc t).symm r⟩ :
        TangentBundle (𝓡∂ 1) Interval)) := by
  exact (DifferentialGeometry.Manifold.Interval.contMDiff_tangentCoordinateIcc_symm.continuous.comp
    (continuous_id.prodMk continuous_const))

end DifferentialGeometry.Topology.SphericalTubeSystem


namespace DifferentialGeometry.Topology.SphericalTubeSystem
universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "Interval" => Set.Icc (-2 : ℝ) 2
local notation "Tube" => S2 × Interval
local notation "CI" => ModelWithCorners.prod (𝓡 2) (𝓡∂ 1)
local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
variable {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)

theorem continuous_productVector (z : S2) (v : TangentSpace (𝓡 2) z) (r : ℝ) :
    Continuous (fun t : Interval =>
      (⟨(z, t), (v, (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc t).symm r)⟩ :
        TangentBundle CI Tube)) := by
  let hpair : Continuous (fun t : Interval =>
      ((⟨z, v⟩ : TangentBundle (𝓡 2) S2),
        (⟨t, (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc t).symm r⟩ :
          TangentBundle (𝓡∂ 1) Interval))) :=
    continuous_const.prodMk (continuous_intervalVector r)
  have he := (contMDiff_equivTangentBundleProd_symm
    (I := 𝓡 2) (I' := 𝓡∂ 1) (M := S2) (M' := Interval) (n := (0 : WithTop ℕ∞))).continuous
  have hc := he.comp hpair
  exact hc.congr (fun t => rfl)

private theorem normalFirstModelBasis_zero (z : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) (t : Interval) :
    normalFirstModelBasis z b t 0 =
      (0, (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc t).symm 1) := by
  erw [normalFirstModelBasis, Basis.map_apply, Basis.reindex_apply]
  change LinearEquiv.prodComm ℝ (TangentSpace (𝓡∂ 1) t) (TangentSpace (𝓡 2) z)
    (((intervalBasis t).prod b) (Sum.inl 0)) = _
  simp [Basis.prod_apply, intervalBasis]
  rfl

private theorem normalFirstModelBasis_succ (z : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) (t : Interval) (i : Fin 2) :
    normalFirstModelBasis z b t i.succ = (b i, 0) := by
  erw [normalFirstModelBasis, Basis.map_apply, Basis.reindex_apply]
  have hidx : (finSumFinEquiv (m := 1) (n := 2)).symm i.succ = Sum.inr i := by
    fin_cases i <;> rfl
  rw [hidx]
  simp [Basis.prod_apply]
  rfl

private theorem continuous_normalFirstModelBasis (z : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) (i : Fin 3) :
    Continuous (fun t : Interval =>
      (⟨(z, t), normalFirstModelBasis z b t i⟩ : TangentBundle CI Tube)) := by
  cases i using Fin.cases with
  | zero =>
    apply (continuous_productVector z 0 1).congr
    intro t
    exact congrArg (fun v : TangentSpace CI (z, t) =>
      (⟨(z, t), v⟩ : TangentBundle CI Tube)) (normalFirstModelBasis_zero z b t).symm
  | succ i =>
    apply (continuous_productVector z (b i) 0).congr
    intro t
    apply congrArg (fun v : TangentSpace CI (z, t) =>
      (⟨(z, t), v⟩ : TangentBundle CI Tube))
    change (b i, (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc t).symm 0) = _
    rw [map_zero]
    exact (normalFirstModelBasis_succ z b t i).symm

theorem continuous_tubeFrame (a : T.Index) (z : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) (i : Fin 3) :
    Continuous (fun t : Interval =>
      (⟨T.tube a (z, t), T.tubeFrame a z b t i⟩ : TangentBundle (𝓡 3) M.Carrier)) := by
  have h := ((T.smooth a).contMDiff.continuous_tangentMap (by simp)).comp
    (continuous_normalFirstModelBasis z b i)
  exact h.congr (fun _ => rfl)


theorem tubeFrame_orientation_eq_iff (a : T.Index) (z : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) (t t' : Interval) :
    (T.tubeFrame a z b t).orientation = M.orientation.orientation (T.tube a (z, t)) ↔
      (T.tubeFrame a z b t').orientation = M.orientation.orientation (T.tube a (z, t')) := by
  let : PreconnectedSpace Interval := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact DifferentialGeometry.VectorBundle.frame_orientation_eq_iff
    (tangentBundleCore (𝓡 3) M.Carrier) (by simp)
    (fun t : Interval => T.tube a (z, t))
    ((T.tube a).continuous.comp (continuous_const.prodMk continuous_id))
    M.orientation.orientation
    (DifferentialGeometry.Topology.Manifold.isCompatibleOrientation_of_manifoldOrientation M.orientation)
    (T.tubeFrame a z b) (T.continuous_tubeFrame a z b) t t'


def boundaryFrame (a : T.Index) (z : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) (side : Bool) :
    Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (T.boundarySphere (a, side) z)) :=
  if side then
    (T.tubeFrame a z b (boundaryLevel side)).unitsSMul (Function.update 1 (0 : Fin 3) (-1))
  else T.tubeFrame a z b (boundaryLevel side)

theorem boundaryFrame_normal (a : T.Index) (z : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) (side : Bool) :
    T.boundaryFrame a z b side 0 =
      mfderiv CI (𝓡 3) (T.tube a) (z, boundaryLevel side)
        (0, (if side then -1 else 1 : ℝ) •
          (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc (boundaryLevel side)).symm 1) := by
  cases side with
  | false =>
    change mfderiv CI (𝓡 3) (T.tube a) (z, boundaryLevel false)
      (normalFirstModelBasis z b (boundaryLevel false) 0) = _
    rw [normalFirstModelBasis_zero]
    simp only [Bool.false_eq_true, ite_false, one_smul]
    rfl
  | true =>
    erw [boundaryFrame, ite_eq_left rfl, Basis.unitsSMul_apply, Function.update_self, Units.neg_smul,
      one_smul, tubeFrame_apply, normalFirstModelBasis_zero]
    simp only [ite_true, neg_smul, one_smul]
    change -(mfderiv CI (𝓡 3) (T.tube a) (z, boundaryLevel true)
      (0, (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc (boundaryLevel true)).symm 1)) = _
    erw [show ((0 : TangentSpace (𝓡 2) z),
        -(DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc (boundaryLevel true)).symm 1) =
      -((0 : TangentSpace (𝓡 2) z),
        (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc (boundaryLevel true)).symm 1) from by simp]
    exact (map_neg (mfderiv CI (𝓡 3) (T.tube a) (z, boundaryLevel true))
      (0, (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc (boundaryLevel true)).symm 1)).symm

theorem boundaryFrame_orientation_opposite (a : T.Index) (z : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) :
    (T.boundaryFrame a z b false).orientation = M.orientation.orientation (T.boundarySphere (a, false) z) ↔
      (T.boundaryFrame a z b true).orientation ≠ M.orientation.orientation (T.boundarySphere (a, true) z) := by
  have htransport := T.tubeFrame_orientation_eq_iff a z b (boundaryLevel false) (boundaryLevel true)
  have hneg : (T.boundaryFrame a z b true).orientation =
      -(T.tubeFrame a z b (boundaryLevel true)).orientation :=
    Basis.orientation_neg_single _ 0
  change (T.tubeFrame a z b (boundaryLevel false)).orientation =
    M.orientation.orientation (T.tube a (z, boundaryLevel false)) ↔ _
  rw [hneg]
  constructor
  · intro hfalse htrue
    have h := htransport.mp hfalse
    have htrue' : -(T.tubeFrame a z b (boundaryLevel true)).orientation =
        M.orientation.orientation (T.tube a (z, boundaryLevel true)) := htrue
    have hbad : -(M.orientation.orientation (T.tube a (z, boundaryLevel true))) =
        M.orientation.orientation (T.tube a (z, boundaryLevel true)) :=
      (congrArg Neg.neg h).symm.trans htrue'
    exact Module.Ray.ne_neg_self _ hbad.symm
  · intro htrue
    apply htransport.mpr
    let : FiniteDimensional ℝ (TangentSpace (𝓡 3) (T.tube a (z, boundaryLevel true))) :=
      inferInstanceAs (FiniteDimensional ℝ E3)
    rcases Orientation.eq_or_eq_neg
      (T.tubeFrame a z b (boundaryLevel true)).orientation
      (M.orientation.orientation (T.tube a (z, boundaryLevel true)))
      (by change Fintype.card (Fin 3) = Module.finrank ℝ E3; simp) with h | h
    · exact h
    · apply False.elim
      apply htrue
      change -(T.tubeFrame a z b (boundaryLevel true)).orientation =
        M.orientation.orientation (T.tube a (z, boundaryLevel true))
      rw [h, neg_neg]



theorem boundaryFrame_zero (a : T.Index) (z : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) (side : Bool) :
    T.boundaryFrame a z b side 0 = T.outwardVector (a, side) z := by
  rw [T.boundaryFrame_normal]
  have ht : (boundaryLevel side).val < 2 := by cases side <;> norm_num [boundaryLevel]
  rw [DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc_symm_apply_of_lt _ ht]
  cases side <;> simp only [outwardVector, Bool.false_eq_true, ite_false, ite_true, one_smul, neg_smul]
  · exact congrArg (mfderiv CI (𝓡 3) (T.tube a) (z, boundaryLevel false))
      (Prod.ext rfl (one_smul ℝ (EuclideanSpace.single 0 (1 : ℝ))))
  · exact congrArg (mfderiv CI (𝓡 3) (T.tube a) (z, boundaryLevel true))
      (Prod.ext rfl (neg_one_smul ℝ (EuclideanSpace.single 0 (1 : ℝ))))


theorem boundaryFrame_succ (a : T.Index) (z : S2)
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) (side : Bool) (i : Fin 2) :
    T.boundaryFrame a z b side i.succ =
      mfderiv (𝓡 2) (𝓡 3) (T.boundarySphere (a, side)) z (b i) := by
  have hchain : mfderiv (𝓡 2) (𝓡 3) (T.boundarySphere (a, side)) z (b i) =
      mfderiv CI (𝓡 3) (T.tube a) (z, boundaryLevel side) (b i, 0) := by
    change mfderiv (𝓡 2) (𝓡 3)
      ((T.tube a) ∘ fun y : S2 => (y, boundaryLevel side)) z (b i) = _
    erw [mfderiv_comp_apply z ((T.smooth a).contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_id.prodMk contMDiff_const :
        ContMDiff (𝓡 2) CI ∞ (fun y : S2 => (y, boundaryLevel side))).mdifferentiableAt (by simp)),
      mfderiv_prod_left]
    rfl
  rw [hchain]
  cases side with
  | false =>
    change mfderiv CI (𝓡 3) (T.tube a) (z, boundaryLevel false)
      (normalFirstModelBasis z b (boundaryLevel false) i.succ) = _
    rw [normalFirstModelBasis_succ]
    rfl
  | true =>
    erw [boundaryFrame, ite_eq_left rfl, Basis.unitsSMul_apply,
      Function.update_of_ne (Fin.succ_ne_zero i), Pi.one_apply, one_smul,
      tubeFrame_apply, normalFirstModelBasis_succ]
    rfl

end DifferentialGeometry.Topology.SphericalTubeSystem
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/TubeFrameSign.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CapAttachingOrientation.lean ======
section


noncomputable section

open Manifold Module
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

private theorem boundaryFrame_attaching_orientation_iff (a : T.Index)
    (side : Bool) (z : S2) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) :
    (T.boundaryFrame a (C.attaching (a, side) z)
      (b.map ((C.attaching (a, side)).mfderivToContinuousLinearEquiv
        (by simp) z).toLinearEquiv) side).orientation =
      M.orientation.orientation (T.boundarySphere (a, side) (C.attaching (a, side) z)) ↔
    if side then b.orientation ≠ (sphereOrientation 2 (by decide)).orientation z
    else b.orientation = (sphereOrientation 2 (by decide)).orientation z := by
  let R := C.attaching (a, side)
  let dR := (R.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
  let B := T.boundaryFrame a (R z) (b.map dR) side
  let f : S2 → M.Carrier := T.boundarySphere (a, side) ∘ R
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 3) (f z)) :=
    inferInstanceAs (FiniteDimensional ℝ E3)
  let o := M.orientation.orientation (f z)
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace (𝓡 3) (f z)) := by
    change Fintype.card (Fin 3) = Module.finrank ℝ E3
    simp
  have hchain (v : TangentSpace (𝓡 2) z) :
      mfderiv (𝓡 2) (𝓡 3) f z v =
        mfderiv (𝓡 2) (𝓡 3) (T.boundarySphere (a, side)) (R z) (dR v) := by
    exact mfderiv_comp_apply z
      (((T.smooth a).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
        (by simp)) (R.contMDiff.mdifferentiableAt (by simp)) v
  have hframe : Fin.cons (T.outwardVector (a, side) (R z))
      (Fin.cons (mfderiv (𝓡 2) (𝓡 3) f z (b 0))
        (Fin.cons (mfderiv (𝓡 2) (𝓡 3) f z (b 1)) ![])) = ⇑B := by
    funext i
    fin_cases i
    · exact (T.boundaryFrame_zero a (R z) (b.map dR) side).symm
    · change mfderiv (𝓡 2) (𝓡 3) f z (b 0) = B 1
      erw [show B 1 = mfderiv (𝓡 2) (𝓡 3) (T.boundarySphere (a, side)) (R z)
        ((b.map dR) 0) from T.boundaryFrame_succ a (R z) (b.map dR) side 0]
      exact hchain (b 0)
    · change mfderiv (𝓡 2) (𝓡 3) f z (b 1) = B 2
      erw [show B 2 = mfderiv (𝓡 2) (𝓡 3) (T.boundarySphere (a, side)) (R z)
        ((b.map dR) 1) from T.boundaryFrame_succ a (R z) (b.map dR) side 1]
      exact hchain (b 1)
  have hsphere : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (Fin.cons z.val
        (Fin.cons (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S2 → E3) z (b 0))
          (Fin.cons (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S2 → E3) z (b 1)) ![]))) =
      sphereOutwardDeterminant 2 z b := by
    apply congrArg (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    funext i
    fin_cases i <;> rfl
  have h := C.boundary_orientation_reversing (a, side) z (b 0) (b 1)
  change (0 < (o.someBasis hcard).det
    (Fin.cons (T.outwardVector (a, side) (R z))
      (Fin.cons (mfderiv (𝓡 2) (𝓡 3) f z (b 0))
        (Fin.cons (mfderiv (𝓡 2) (𝓡 3) f z (b 1)) ![])))) ↔ _ at h
  rw [hframe, hsphere] at h
  have hpos : B.orientation = o ↔ 0 < (o.someBasis hcard).det B := by
    rw [← Basis.orientation_eq_iff_det_pos, Orientation.someBasis_orientation, eq_comm]
  change B.orientation = o ↔ _
  rw [hpos, h]
  cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul, neg_neg_iff_pos]
  · exact (sphereOrientation_characterization 2 (by decide) z b).symm
  · change sphereOutwardDeterminant 2 z b < 0 ↔
      ¬ b.orientation = (sphereOrientation 2 (by decide)).orientation z
    rw [sphereOrientation_characterization]
    exact ⟨fun hneg hpos => (not_lt_of_ge hpos.le) hneg,
      fun hpos => lt_of_le_of_ne (le_of_not_gt hpos) (sphereOutwardDeterminant_ne_zero 2 z b)⟩

private theorem boundaryFrame_attaching_symm_orientation_iff (a : T.Index)
    (side : Bool) (z : S2) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) z)) :
    (T.boundaryFrame a z b side).orientation =
      M.orientation.orientation (T.boundarySphere (a, side) z) ↔
    if side then
      (b.map ((C.attaching (a, side)).symm.mfderivToContinuousLinearEquiv
        (by simp) z).toLinearEquiv).orientation ≠
          (sphereOrientation 2 (by decide)).orientation ((C.attaching (a, side)).symm z)
    else
      (b.map ((C.attaching (a, side)).symm.mfderivToContinuousLinearEquiv
        (by simp) z).toLinearEquiv).orientation =
          (sphereOrientation 2 (by decide)).orientation ((C.attaching (a, side)).symm z) := by
  let R := C.attaching (a, side)
  let dR := (R.mfderivToContinuousLinearEquiv (by simp) (R.symm z)).toLinearEquiv
  let diR := (R.symm.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
  have hmap : (b.map diR).map dR = b := by
    ext i
    change mfderiv (𝓡 2) (𝓡 2) R (R.symm z)
      (mfderiv (𝓡 2) (𝓡 2) R.symm z (b i)) = b i
    have h := mfderiv_comp_apply z (R.mdifferentiable (by simp) (R.symm z))
      (R.symm.mdifferentiable (by simp) z) (b i)
    have heq : (R : S2 → S2) ∘ R.symm = id := funext R.apply_symm_apply
    rw [heq, mfderiv_id] at h
    exact h.symm
  have h := C.boundaryFrame_attaching_orientation_iff a side (R.symm z) (b.map diR)
  change (T.boundaryFrame a (R (R.symm z)) ((b.map diR).map dR) side).orientation = _ ↔ _ at h
  rw [hmap] at h
  change (T.boundaryFrame a (R (R.symm z)) b side).orientation =
      M.orientation.orientation (T.boundarySphere (a, side) (R (R.symm z))) ↔
    if side then (b.map diR).orientation ≠ (sphereOrientation 2 (by decide)).orientation (R.symm z)
    else (b.map diR).orientation = (sphereOrientation 2 (by decide)).orientation (R.symm z) at h
  rw [R.apply_symm_apply] at h
  exact h

theorem attaching_trans_symm_preservesOrientation (a : T.Index) :
    ((C.attaching (a, false)).trans (C.attaching (a, true)).symm).preservesOrientation
      (sphereOrientation 2 (by decide)) (sphereOrientation 2 (by decide)) := by
  intro z
  let R₀ := C.attaching (a, false)
  let R₁ := C.attaching (a, true)
  let R := R₀.trans R₁.symm
  let o := sphereOrientation 2 (by decide)
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) z) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace (𝓡 2) z) := by
    change Fintype.card (Fin 2) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))
    simp
  let b := (o.orientation z).someBasis hcard
  have hb : b.orientation = o.orientation z := Orientation.someBasis_orientation _ _
  let d₀ := (R₀.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
  let d₁ := (R₁.symm.mfderivToContinuousLinearEquiv (by simp) (R₀ z)).toLinearEquiv
  let q := R₀ z
  let bq := b.map d₀
  have hfalse : (T.boundaryFrame a q bq false).orientation =
      M.orientation.orientation (T.boundarySphere (a, false) q) :=
    (C.boundaryFrame_attaching_orientation_iff a false z b).mpr hb
  have htrue : (T.boundaryFrame a q bq true).orientation ≠
      M.orientation.orientation (T.boundarySphere (a, true) q) :=
    (T.boundaryFrame_orientation_opposite a q bq).mp hfalse
  have hc : (bq.map d₁).orientation = o.orientation (R₁.symm q) := by
    by_contra hne
    exact htrue ((C.boundaryFrame_attaching_symm_orientation_iff a true q bq).mpr hne)
  have hcomp : b.map (R.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv =
      bq.map d₁ := by
    ext i
    change mfderiv (𝓡 2) (𝓡 2) (R₁.symm ∘ R₀) z (b i) =
      mfderiv (𝓡 2) (𝓡 2) R₁.symm (R₀ z)
        (mfderiv (𝓡 2) (𝓡 2) R₀ z (b i))
    exact mfderiv_comp_apply z (R₁.symm.mdifferentiable (by simp) (R₀ z))
      (R₀.mdifferentiable (by simp) z) (b i)
  change Orientation.map (Fin 2) (R.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
    (o.orientation z) = o.orientation (R z)
  rw [← hb, ← Basis.orientation_map, hcomp]
  exact hc

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CapAttachingOrientation.lean ======
