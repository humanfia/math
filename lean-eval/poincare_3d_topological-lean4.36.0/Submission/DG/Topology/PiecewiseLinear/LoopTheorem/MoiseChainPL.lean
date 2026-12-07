-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LoopClassReparametrization.lean, DifferentialGeometry/Topology/LoopSpace/CircleDegree.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/EmbeddedDiskBoundaryWord.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SourceNormalSystem.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/MoiseChainPL.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.SingularCell
import Submission.DG.Topology.LoopSpace.HomeomorphismOrientation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.EmbeddedDisk
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.CircleParametrization
import Submission.DG.Topology.PiecewiseLinear.BoundaryInwardPush
import Submission.DG.Topology.PiecewiseLinear.CellMapTriangulation
import Submission.DG.Topology.PiecewiseLinear.RelativeSimplexBoundaryNeighborhood
import Submission.DG.Topology.PiecewiseLinear.SimplicialImageIn
import Submission.DG.Topology.Homotopy.FreeLoopNullhomotopy
import Submission.DG.Topology.PiecewiseLinear.MoiseChain
import Submission.DG.Topology.PiecewiseLinear.DiskFilling
import Submission.DG.Topology.PiecewiseLinear.PolyhedronLocalConnectedness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopClassReparametrization.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

universe u

theorem continuous_affineInterpolate (F : ℝ → ℝ) (hc : Continuous F) (s : ℝ) :
    Continuous (fun t : ℝ => (1 - s) * F t + s * t) :=
  (continuous_const.mul hc).add (continuous_const.mul continuous_id)

theorem affineInterpolate_periodic (F : ℝ → ℝ) (hp : ∀ t, F (t + 1) = F t + 1) (s : ℝ) :
    ∀ t, (1 - s) * F (t + 1) + s * (t + 1) = (1 - s) * F t + s * t + 1 := by
  intro t
  rw [hp]
  ring

theorem freeLoop_comp_affineCircleMap_homotopic {X : Type u} [TopologicalSpace X]
    (γ : freeLoop X) (F : ℝ → ℝ) (hc : Continuous F) (hp : ∀ t, F (t + 1) = F t + 1) :
    (γ.comp (affineCircleMap F hc hp)).Homotopic γ := by
  refine ⟨⟨⟨fun z : unitInterval × loopCircle =>
      γ (affineCircleMap (fun t => (1 - (z.1 : ℝ)) * F t + (z.1 : ℝ) * t)
        (continuous_affineInterpolate F hc _) (affineInterpolate_periodic F hp _) z.2), ?_⟩,
    ?_, ?_⟩⟩
  · apply (unitInterval_to_loopCircle_prod_quotient unitInterval).continuous_iff.mpr
    exact γ.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hc.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))))
  · intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    change γ (((1 - ((0 : unitInterval) : ℝ)) * F t + ((0 : unitInterval) : ℝ) * t : ℝ) :
      loopCircle) = γ ((F t : ℝ) : loopCircle)
    norm_num
  · intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    change γ (((1 - ((1 : unitInterval) : ℝ)) * F t + ((1 : unitInterval) : ℝ) * t : ℝ) :
      loopCircle) = γ ((t : ℝ) : loopCircle)
    norm_num

def negLoopCircle : C(loopCircle, loopCircle) := ⟨fun θ => -θ, continuous_neg⟩

theorem comp_negLoopCircle_zero {X : Type u} [TopologicalSpace X] (γ : freeLoop X) :
    (γ.comp negLoopCircle) 0 = γ 0 := by
  change γ (-(0 : loopCircle)) = γ 0
  rw [neg_zero]

theorem circleToPath_comp_negLoopCircle {X : Type u} [TopologicalSpace X] (γ : freeLoop X) :
    circleToPath (⟨γ.comp negLoopCircle, comp_negLoopCircle_zero γ⟩ :
        basedCircleLoop (γ 0)) =
      (circleToPath (⟨γ, rfl⟩ : basedCircleLoop (γ 0))).symm := by
  ext t
  change γ (-((t : ℝ) : loopCircle)) = γ (((1 - (t : ℝ) : ℝ)) : loopCircle)
  have harith : (1 : ℝ) - (t : ℝ) = -(t : ℝ) + 1 := by ring
  rw [harith, AddCircle.coe_add, AddCircle.coe_period, add_zero, QuotientAddGroup.mk_neg]

theorem conjugacyClass_comp_negLoopCircle {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (γ : freeLoop X) {x : X} (q : Path x (γ 0)) :
    FreeLoop.conjugacyClass (γ.comp negLoopCircle) x =
      ConjClasses.mk (loopRepresentativeAlong q (⟨γ, rfl⟩ : basedCircleLoop (γ 0)))⁻¹ := by
  have hmk := FreeLoop.conjugacyClass_eq_mk_loopRepresentativeAlong q
    (⟨γ.comp negLoopCircle, comp_negLoopCircle_zero γ⟩ : basedCircleLoop (γ 0))
  rw [hmk]
  congr 1
  unfold loopRepresentativeAlong basedCircleFundamentalGroupClass
  rw [circleToPath_comp_negLoopCircle γ, ← map_inv]
  rfl

theorem conjugacyClassMeets_mk_inv_of {G : Type*} [Group G] {g : G} {N : Subgroup G}
    (h : conjugacyClassMeets (ConjClasses.mk g) N) :
    conjugacyClassMeets (ConjClasses.mk g⁻¹) N := by
  obtain ⟨r, hr, hrN⟩ := h
  have hconj : IsConj g r :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hr).symm
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  refine ⟨r⁻¹, ConjClasses.mem_carrier_iff_mk_eq.mpr ?_, N.inv_mem hrN⟩
  refine ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨c⁻¹, ?_⟩)
  rw [← hc]
  group

theorem conjugacyClassMeets_mk_inv_iff {G : Type*} [Group G] (g : G) (N : Subgroup G) :
    conjugacyClassMeets (ConjClasses.mk g⁻¹) N ↔ conjugacyClassMeets (ConjClasses.mk g) N := by
  refine ⟨fun h => ?_, conjugacyClassMeets_mk_inv_of⟩
  have := conjugacyClassMeets_mk_inv_of h
  rwa [inv_inv] at this

theorem loopClassMeets_comp_negLoopCircle_iff {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (γ : freeLoop X) (x : X) (N : Subgroup (FundamentalGroup X x)) :
    loopClassMeets (γ.comp negLoopCircle) x N ↔ loopClassMeets γ x N := by
  have hq : Path x (γ 0) := PathConnectedSpace.somePath x (γ 0)
  have hneg := conjugacyClass_comp_negLoopCircle γ hq
  have hpos := FreeLoop.conjugacyClass_eq_mk_loopRepresentativeAlong hq
    (⟨γ, rfl⟩ : basedCircleLoop (γ 0))
  unfold loopClassMeets
  rw [hneg, hpos]
  exact conjugacyClassMeets_mk_inv_iff _ N

theorem loopClassMeets_comp_circleHomeomorph_iff {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (γ : freeLoop X) (ψ : loopCircle ≃ₜ loopCircle) (x : X)
    (N : Subgroup (FundamentalGroup X x)) :
    loopClassMeets (γ.comp ⟨ψ, ψ.continuous⟩) x N ↔ loopClassMeets γ x N := by
  rcases circleHomeomorph_affineLift_or_neg ψ with ⟨F, hp, -, hψ⟩ | ⟨F, hp, -, hψ⟩
  · have heq : γ.comp ⟨ψ, ψ.continuous⟩ = γ.comp (affineCircleMap F F.continuous hp) := by
      ext θ
      exact congrArg γ (hψ θ)
    unfold loopClassMeets
    rw [heq, FreeLoop.conjugacyClass_eq_of_homotopic
      (freeLoop_comp_affineCircleMap_homotopic γ F F.continuous hp) x]
  · have heq : γ.comp ⟨ψ, ψ.continuous⟩ =
        (γ.comp negLoopCircle).comp (affineCircleMap F F.continuous hp) := by
      ext θ
      exact congrArg γ (hψ θ)
    rw [heq]
    rw [show loopClassMeets ((γ.comp negLoopCircle).comp (affineCircleMap F F.continuous hp))
        x N = loopClassMeets (γ.comp negLoopCircle) x N from by
      unfold loopClassMeets
      rw [FreeLoop.conjugacyClass_eq_of_homotopic
        (freeLoop_comp_affineCircleMap_homotopic (γ.comp negLoopCircle) F F.continuous hp) x]]
    exact loopClassMeets_comp_negLoopCircle_iff γ x N

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopClassReparametrization.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/CircleDegree.lean ======
section


noncomputable section

namespace DifferentialGeometry.Topology

universe u

variable {X : Type u} [TopologicalSpace X]

theorem loopCircle_intCast_eq_zero (n : ℤ) : (((n : ℝ)) : loopCircle) = 0 := by
  refine (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨n, ?_⟩
  simp

theorem loopCircle_coe_add_intCast (t : ℝ) (n : ℤ) :
    ((t + (n : ℝ) : ℝ) : loopCircle) = ((t : ℝ) : loopCircle) := by
  rw [AddCircle.coe_add, loopCircle_intCast_eq_zero, add_zero]

def intShiftCircleMap (f : ℝ → ℝ) (hc : Continuous f) (n : ℤ)
    (hp : ∀ t, f (t + 1) = f t + (n : ℝ)) : C(loopCircle, loopCircle) :=
  periodicLoop (fun t => ((f t : ℝ) : loopCircle))
    (by
      intro t
      change ((f (t + 1) : ℝ) : loopCircle) = ((f t : ℝ) : loopCircle)
      rw [hp, loopCircle_coe_add_intCast])
    ((AddCircle.continuous_mk' (1 : ℝ)).comp hc)

@[simp] theorem intShiftCircleMap_coe (f : ℝ → ℝ) (hc : Continuous f) (n : ℤ)
    (hp : ∀ t, f (t + 1) = f t + (n : ℝ)) (t : ℝ) :
    intShiftCircleMap f hc n hp (t : loopCircle) = ((f t : ℝ) : loopCircle) := rfl

def circlePow (n : ℤ) : C(loopCircle, loopCircle) :=
  intShiftCircleMap (fun t => (n : ℝ) * t) (continuous_const.mul continuous_id) n
    (by intro t; ring)

@[simp] theorem circlePow_coe (n : ℤ) (t : ℝ) :
    circlePow n (t : loopCircle) = (((n : ℝ) * t : ℝ) : loopCircle) := rfl

theorem circlePow_apply_zero (n : ℤ) : circlePow n 0 = 0 := by
  have h : circlePow n (((0 : ℝ) : loopCircle)) = (((n : ℝ) * 0 : ℝ) : loopCircle) := rfl
  rw [mul_zero] at h
  exact h

theorem comp_circlePow_apply_zero (γ : freeLoop X) (n : ℤ) :
    (γ.comp (circlePow n)) 0 = γ 0 := by
  change γ (circlePow n 0) = γ 0
  rw [circlePow_apply_zero]

theorem continuous_intShiftInterpolate (f : ℝ → ℝ) (hc : Continuous f) (n : ℤ) (s : ℝ) :
    Continuous (fun t : ℝ => (1 - s) * f t + s * ((n : ℝ) * t)) :=
  (continuous_const.mul hc).add (continuous_const.mul (continuous_const.mul continuous_id))

theorem intShiftInterpolate_periodic (f : ℝ → ℝ) (n : ℤ)
    (hp : ∀ t, f (t + 1) = f t + (n : ℝ)) (s : ℝ) :
    ∀ t, (1 - s) * f (t + 1) + s * ((n : ℝ) * (t + 1)) =
      (1 - s) * f t + s * ((n : ℝ) * t) + (n : ℝ) := by
  intro t
  rw [hp]
  ring

theorem freeLoop_comp_intShiftCircleMap_homotopic (γ : freeLoop X) (f : ℝ → ℝ)
    (hc : Continuous f) (n : ℤ) (hp : ∀ t, f (t + 1) = f t + (n : ℝ)) :
    (γ.comp (intShiftCircleMap f hc n hp)).Homotopic (γ.comp (circlePow n)) := by
  refine ⟨⟨⟨fun z : unitInterval × loopCircle =>
      γ (intShiftCircleMap (fun t => (1 - (z.1 : ℝ)) * f t + (z.1 : ℝ) * ((n : ℝ) * t))
        (continuous_intShiftInterpolate f hc n _) n
        (intShiftInterpolate_periodic f n hp _) z.2), ?_⟩, ?_, ?_⟩⟩
  · apply (unitInterval_to_loopCircle_prod_quotient unitInterval).continuous_iff.mpr
    exact γ.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hc.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))
  · intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    change γ (((1 - ((0 : unitInterval) : ℝ)) * f t +
      ((0 : unitInterval) : ℝ) * ((n : ℝ) * t) : ℝ) : loopCircle) = γ ((f t : ℝ) : loopCircle)
    norm_num
  · intro θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    change γ (((1 - ((1 : unitInterval) : ℝ)) * f t +
      ((1 : unitInterval) : ℝ) * ((n : ℝ) * t) : ℝ) : loopCircle) =
      γ (((n : ℝ) * t : ℝ) : loopCircle)
    norm_num

theorem freeLoop_comp_homotopic_circlePow (γ : freeLoop X) (ρ : C(loopCircle, loopCircle))
    (f : ℝ → ℝ) (hc : Continuous f) (n : ℤ)
    (hlift : ∀ t : ℝ, ((f t : ℝ) : loopCircle) = ρ ((t : ℝ) : loopCircle))
    (hp : ∀ t : ℝ, f (t + 1) = f t + (n : ℝ)) :
    (γ.comp ρ).Homotopic (γ.comp (circlePow n)) := by
  have hρ : ρ = intShiftCircleMap f hc n hp := by
    ext θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact (hlift t).symm
  rw [hρ]
  exact freeLoop_comp_intShiftCircleMap_homotopic γ f hc n hp

def loopLift (γ : freeLoop X) : C(ℝ, X) :=
  γ.comp ⟨fun t : ℝ => (t : loopCircle), AddCircle.continuous_mk' (1 : ℝ)⟩

theorem loopLift_apply (γ : freeLoop X) (t : ℝ) :
    loopLift γ t = γ ((t : ℝ) : loopCircle) := rfl

theorem loopLift_zero (γ : freeLoop X) : loopLift γ 0 = γ 0 := rfl

theorem loopLift_add_intCast (γ : freeLoop X) (t : ℝ) (n : ℤ) :
    loopLift γ (t + (n : ℝ)) = loopLift γ t := by
  rw [loopLift_apply, loopLift_apply, loopCircle_coe_add_intCast]

theorem loopLift_intCast (γ : freeLoop X) (n : ℤ) : loopLift γ ((n : ℝ)) = γ 0 := by
  have h := loopLift_add_intCast γ 0 n
  rw [zero_add] at h
  rw [h, loopLift_zero]

def realRay (c : ℝ) : Path (0 : ℝ) c where
  toFun t := c * (t : ℝ)
  continuous_toFun := continuous_const.mul continuous_subtype_val
  source' := by simp
  target' := by simp

def shiftedRay (k c : ℝ) : Path k (k + c) where
  toFun t := c * (t : ℝ) + k
  continuous_toFun := (continuous_const.mul continuous_subtype_val).add continuous_const
  source' := by simp
  target' := by simp [add_comm]

def loopAlong (γ : freeLoop X) {a c : ℝ} (u : Path a c) {x y : X}
    (hx : loopLift γ a = x) (hy : loopLift γ c = y) : Path x y :=
  (u.map (loopLift γ).continuous).cast hx.symm hy.symm

theorem loopAlong_apply (γ : freeLoop X) {a c : ℝ} (u : Path a c) {x y : X}
    (hx : loopLift γ a = x) (hy : loopLift γ c = y) (t : unitInterval) :
    loopAlong γ u hx hy t = loopLift γ (u t) := rfl

theorem loopAlong_homotopic (γ : freeLoop X) {a c a' c' : ℝ} (u : Path a c) (v : Path a' c')
    {x y : X} (hx : loopLift γ a = x) (hy : loopLift γ c = y)
    (hx' : loopLift γ a' = x) (hy' : loopLift γ c' = y) (h0 : a = a') (h1 : c = c') :
    (loopAlong γ u hx hy).Homotopic (loopAlong γ v hx' hy') := by
  subst h0
  subst h1
  exact Path.Homotopic.pathCast
    (Path.Homotopic.map (SimplyConnectedSpace.paths_homotopic u v) (loopLift γ)) hx.symm hy.symm

theorem loopAlong_trans (γ : freeLoop X) {a c d : ℝ} (u : Path a c) (v : Path c d) {x y z : X}
    (hx : loopLift γ a = x) (hy : loopLift γ c = y) (hz : loopLift γ d = z) :
    loopAlong γ (u.trans v) hx hz = (loopAlong γ u hx hy).trans (loopAlong γ v hy hz) := by
  change ((u.trans v).map (loopLift γ).continuous).cast hx.symm hz.symm = _
  rw [Path.map_trans]
  exact Path.cast_trans _ _ hx.symm hy.symm hz.symm

def intLoop (γ : freeLoop X) (n : ℤ) : Path (γ 0) (γ 0) :=
  loopAlong γ (realRay ((n : ℝ))) (loopLift_zero γ) (loopLift_intCast γ n)

theorem loopAlong_realRay_intCast (γ : freeLoop X) (n : ℤ) (hx : loopLift γ 0 = γ 0)
    (hy : loopLift γ ((n : ℝ)) = γ 0) : loopAlong γ (realRay ((n : ℝ))) hx hy = intLoop γ n := rfl

theorem intLoop_apply (γ : freeLoop X) (n : ℤ) (t : unitInterval) :
    intLoop γ n t = γ ((((n : ℝ)) * (t : ℝ) : ℝ) : loopCircle) := rfl

theorem intLoop_zero (γ : freeLoop X) : intLoop γ 0 = Path.refl (γ 0) := by
  ext t
  rw [intLoop_apply]
  simp only [Int.cast_zero, zero_mul, Path.refl_apply]
  rfl

theorem intLoop_one (γ : freeLoop X) :
    intLoop γ 1 = circleToPath (⟨γ, rfl⟩ : basedCircleLoop (γ 0)) := by
  ext t
  rw [intLoop_apply]
  simp only [Int.cast_one, one_mul]
  rfl

theorem intLoop_eq_circleToPath_comp_circlePow (γ : freeLoop X) (n : ℤ) :
    intLoop γ n =
      circleToPath (⟨γ.comp (circlePow n), comp_circlePow_apply_zero γ n⟩ :
        basedCircleLoop (γ 0)) := by
  ext t
  rfl

def loopDegreeClass (γ : freeLoop X) (n : ℤ) : FundamentalGroup X (γ 0) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (intLoop γ n))

theorem loopDegreeClass_zero (γ : freeLoop X) : loopDegreeClass γ 0 = 1 := by
  have h : loopDegreeClass γ 0 =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (γ 0))) := by
    unfold loopDegreeClass
    rw [intLoop_zero]
  rw [h, Path.Homotopic.Quotient.mk_refl]
  exact FundamentalGroup.one_def.symm

theorem loopDegreeClass_add (γ : freeLoop X) (j k : ℤ) :
    loopDegreeClass γ (j + k) = loopDegreeClass γ k * loopDegreeClass γ j := by
  have hzero : loopLift γ 0 = γ 0 := loopLift_zero γ
  have hj : loopLift γ ((j : ℝ)) = γ 0 := loopLift_intCast γ j
  have hjk : loopLift γ (((j + k : ℤ) : ℝ)) = γ 0 := loopLift_intCast γ (j + k)
  have hsum : loopLift γ ((j : ℝ) + (k : ℝ)) = γ 0 := by
    have h := loopLift_add_intCast γ ((k : ℝ)) j
    rw [add_comm ((k : ℝ)) ((j : ℝ))] at h
    rw [h]
    exact loopLift_intCast γ k
  have hcast : ((j + k : ℤ) : ℝ) = (j : ℝ) + (k : ℝ) := by push_cast; ring
  have htrans := loopAlong_trans γ (realRay ((j : ℝ))) (shiftedRay ((j : ℝ)) ((k : ℝ)))
    hzero hj hsum
  have hsecond : loopAlong γ (shiftedRay ((j : ℝ)) ((k : ℝ))) hj hsum = intLoop γ k := by
    ext t
    rw [loopAlong_apply]
    change loopLift γ ((k : ℝ) * (t : ℝ) + (j : ℝ)) = intLoop γ k t
    rw [loopLift_add_intCast]
    rfl
  have hhom := loopAlong_homotopic γ (realRay (((j + k : ℤ) : ℝ)))
    ((realRay ((j : ℝ))).trans (shiftedRay ((j : ℝ)) ((k : ℝ)))) hzero hjk hzero hsum rfl hcast
  rw [loopAlong_realRay_intCast γ (j + k) hzero hjk, htrans, hsecond,
    loopAlong_realRay_intCast γ j hzero hj] at hhom
  rw [FundamentalGroup.mul_def]
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (intLoop γ (j + k)) =
    Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (intLoop γ j))
      (Path.Homotopic.Quotient.mk (intLoop γ k))
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact Path.Homotopic.Quotient.eq.mpr hhom

theorem loopDegreeClass_neg_one (γ : freeLoop X) :
    loopDegreeClass γ (-1) = (loopDegreeClass γ 1)⁻¹ := by
  have h := loopDegreeClass_add γ 1 (-1)
  rw [show (1 : ℤ) + (-1) = 0 from by ring, loopDegreeClass_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem loopDegreeClass_eq_zpow (γ : freeLoop X) (n : ℤ) :
    loopDegreeClass γ n = loopDegreeClass γ 1 ^ n := by
  induction n using Int.induction_on with
  | zero => rw [loopDegreeClass_zero, zpow_zero]
  | succ i ih =>
      calc loopDegreeClass γ ((i : ℤ) + 1)
          = loopDegreeClass γ 1 * loopDegreeClass γ (i : ℤ) := loopDegreeClass_add γ i 1
        _ = loopDegreeClass γ 1 ^ (1 : ℤ) * loopDegreeClass γ 1 ^ (i : ℤ) := by
              rw [ih, zpow_one]
        _ = loopDegreeClass γ 1 ^ ((1 : ℤ) + (i : ℤ)) := (zpow_add _ _ _).symm
        _ = loopDegreeClass γ 1 ^ ((i : ℤ) + 1) := by rw [add_comm]
  | pred i ih =>
      calc loopDegreeClass γ (-(i : ℤ) - 1)
          = loopDegreeClass γ ((-(i : ℤ)) + (-1)) := by rw [sub_eq_add_neg]
        _ = loopDegreeClass γ (-1) * loopDegreeClass γ (-(i : ℤ)) :=
              loopDegreeClass_add γ (-(i : ℤ)) (-1)
        _ = loopDegreeClass γ 1 ^ (-1 : ℤ) * loopDegreeClass γ 1 ^ (-(i : ℤ)) := by
              rw [loopDegreeClass_neg_one, ih, zpow_neg_one]
        _ = loopDegreeClass γ 1 ^ ((-1 : ℤ) + -(i : ℤ)) := (zpow_add _ _ _).symm
        _ = loopDegreeClass γ 1 ^ (-(i : ℤ) - 1) := by rw [show (-1 : ℤ) + -(i : ℤ) =
              -(i : ℤ) - 1 from by ring]

theorem basedCircleFundamentalGroupClass_comp_circlePow (γ : freeLoop X) (n : ℤ) :
    basedCircleFundamentalGroupClass
        (⟨γ.comp (circlePow n), comp_circlePow_apply_zero γ n⟩ : basedCircleLoop (γ 0)) =
      basedCircleFundamentalGroupClass (⟨γ, rfl⟩ : basedCircleLoop (γ 0)) ^ n := by
  have hleft : basedCircleFundamentalGroupClass
      (⟨γ.comp (circlePow n), comp_circlePow_apply_zero γ n⟩ : basedCircleLoop (γ 0)) =
      loopDegreeClass γ n := by
    unfold basedCircleFundamentalGroupClass loopDegreeClass
    rw [intLoop_eq_circleToPath_comp_circlePow]
  have hright : basedCircleFundamentalGroupClass (⟨γ, rfl⟩ : basedCircleLoop (γ 0)) =
      loopDegreeClass γ 1 := by
    unfold basedCircleFundamentalGroupClass loopDegreeClass
    rw [intLoop_one]
  rw [hleft, hright]
  exact loopDegreeClass_eq_zpow γ n

theorem isConj_zpow {G : Type*} [Group G] {a b : G} (h : IsConj a b) (n : ℤ) :
    IsConj (a ^ n) (b ^ n) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨c, by rw [← hc, conj_zpow]⟩

theorem FreeLoop.conjugacyClass_comp_circlePow [PathConnectedSpace X] (γ : freeLoop X) (n : ℤ)
    (x : X) :
    FreeLoop.conjugacyClass (γ.comp (circlePow n)) x =
      ConjClasses.mk (FreeLoop.fundamentalGroupRepresentative γ x ^ n) := by
  classical
  have q : Path x (γ 0) := PathConnectedSpace.somePath x (γ 0)
  have hA := FreeLoop.conjugacyClass_eq_mk_loopRepresentativeAlong q
    (⟨γ.comp (circlePow n), comp_circlePow_apply_zero γ n⟩ : basedCircleLoop (γ 0))
  have hB : ConjClasses.mk (FreeLoop.fundamentalGroupRepresentative γ x) =
      ConjClasses.mk (loopRepresentativeAlong q (⟨γ, rfl⟩ : basedCircleLoop (γ 0))) :=
    FreeLoop.conjugacyClass_eq_mk_loopRepresentativeAlong q (⟨γ, rfl⟩ : basedCircleLoop (γ 0))
  have hrep : loopRepresentativeAlong q
      (⟨γ.comp (circlePow n), comp_circlePow_apply_zero γ n⟩ : basedCircleLoop (γ 0)) =
      loopRepresentativeAlong q (⟨γ, rfl⟩ : basedCircleLoop (γ 0)) ^ n := by
    unfold loopRepresentativeAlong
    rw [basedCircleFundamentalGroupClass_comp_circlePow γ n, map_zpow]
  calc FreeLoop.conjugacyClass (γ.comp (circlePow n)) x
      = ConjClasses.mk (loopRepresentativeAlong q
        (⟨γ.comp (circlePow n), comp_circlePow_apply_zero γ n⟩ : basedCircleLoop (γ 0))) := hA
    _ = ConjClasses.mk (loopRepresentativeAlong q (⟨γ, rfl⟩ : basedCircleLoop (γ 0)) ^ n) := by
          rw [hrep]
    _ = ConjClasses.mk (FreeLoop.fundamentalGroupRepresentative γ x ^ n) :=
          ConjClasses.mk_eq_mk_iff_isConj.mpr
            (isConj_zpow (ConjClasses.mk_eq_mk_iff_isConj.mp hB).symm n)

theorem FreeLoop.conjugacyClass_comp_of_lift_intShift [PathConnectedSpace X] (γ : freeLoop X)
    (ρ : C(loopCircle, loopCircle)) (f : ℝ → ℝ) (hc : Continuous f) (n : ℤ)
    (hlift : ∀ t : ℝ, ((f t : ℝ) : loopCircle) = ρ ((t : ℝ) : loopCircle))
    (hp : ∀ t : ℝ, f (t + 1) = f t + (n : ℝ)) (x : X) :
    FreeLoop.conjugacyClass (γ.comp ρ) x =
      ConjClasses.mk (FreeLoop.fundamentalGroupRepresentative γ x ^ n) := by
  rw [FreeLoop.conjugacyClass_eq_of_homotopic
    (freeLoop_comp_homotopic_circlePow γ ρ f hc n hlift hp) x]
  exact FreeLoop.conjugacyClass_comp_circlePow γ n x

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/CircleDegree.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/EmbeddedDiskBoundaryWord.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem EmbeddedDisk.frontier_domain_subset {S : NormalSystem E} (D : EmbeddedDisk S) :
    frontier D.domain ⊆ D.domain :=
  D.isPLBall_domain.isPolyhedron.isClosed.frontier_subset

theorem EmbeddedDisk.isPLSphere_frontier_domain {S : NormalSystem E} (D : EmbeddedDisk S) :
    IsPLSphere 1 (frontier D.domain) :=
  D.isPLBall_domain.isPLSphere_frontier

theorem EmbeddedDisk.nonempty_boundaryParam {S : NormalSystem E} (D : EmbeddedDisk S) :
    Nonempty (loopCircle ≃ₜ frontier D.domain) :=
  nonempty_homeomorph_loopCircle_of_isPLSphere_one D.isPLSphere_frontier_domain

theorem EmbeddedDisk.image_frontier_subset {S : NormalSystem E} (D : EmbeddedDisk S) :
    D.map '' frontier D.domain ⊆ S.boundaryNeighborhood.space := by
  rw [← D.boundary_range]
  rintro _ ⟨θ, rfl⟩
  exact (D.boundaryLoop θ).2

noncomputable def EmbeddedDisk.paramLoop {S : NormalSystem E} (D : EmbeddedDisk S)
    (a : loopCircle ≃ₜ frontier D.domain) : freeLoop S.boundaryNeighborhoodSpace where
  toFun θ := ⟨D.map (a θ), D.image_frontier_subset (mem_image_of_mem D.map (a θ).2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcont : ContinuousOn D.map (frontier D.domain) :=
      D.isPLHomeomorphOn.isPiecewiseAffineOn.continuousOn.mono D.frontier_domain_subset
    exact hcont.comp_continuous (continuous_subtype_val.comp a.continuous) fun θ => (a θ).2

theorem EmbeddedDisk.paramLoop_apply_coe {S : NormalSystem E} (D : EmbeddedDisk S)
    (a : loopCircle ≃ₜ frontier D.domain) (θ : loopCircle) :
    (D.paramLoop a θ : E) = D.map (a θ) := rfl

theorem EmbeddedDisk.paramLoop_range {S : NormalSystem E} (D : EmbeddedDisk S)
    (a : loopCircle ≃ₜ frontier D.domain) :
    range (fun θ => (D.paramLoop a θ : E)) = D.map '' frontier D.domain := by
  have hval : range (fun θ : loopCircle => ((a θ : EuclideanSpace ℝ (Fin 2)))) =
      frontier D.domain := by
    rw [show (fun θ : loopCircle => ((a θ : EuclideanSpace ℝ (Fin 2)))) =
        Subtype.val ∘ (a : loopCircle → frontier D.domain) from rfl,
      range_comp, a.surjective.range_eq, image_univ, Subtype.range_coe]
  rw [show (fun θ => (D.paramLoop a θ : E)) =
      D.map ∘ (fun θ : loopCircle => ((a θ : EuclideanSpace ℝ (Fin 2)))) from rfl,
    range_comp, hval]

theorem EmbeddedDisk.paramLoop_injective {S : NormalSystem E} (D : EmbeddedDisk S)
    (a : loopCircle ≃ₜ frontier D.domain) : Function.Injective (D.paramLoop a) := by
  intro θ η h
  have hval : D.map (a θ) = D.map (a η) := congrArg Subtype.val h
  exact a.injective (Subtype.ext (D.isPLHomeomorphOn.bijOn.injOn
    (D.frontier_domain_subset (a θ).2) (D.frontier_domain_subset (a η).2) hval))

theorem EmbeddedDisk.exists_reparametrization {S : NormalSystem E} (D : EmbeddedDisk S)
    (a : loopCircle ≃ₜ frontier D.domain) :
    ∃ ρ : C(loopCircle, loopCircle), Function.Surjective ρ ∧
      D.boundaryLoop = (D.paramLoop a).comp ρ := by
  classical
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  set g : freeLoop S.boundaryNeighborhoodSpace := D.paramLoop a with hgdef
  have hginj : Function.Injective g := D.paramLoop_injective a
  have hrange : range (fun θ => (g θ : E)) = range (fun θ => (D.boundaryLoop θ : E)) := by
    rw [D.boundary_range, hgdef]
    exact D.paramLoop_range a
  have hmem : ∀ θ, D.boundaryLoop θ ∈ range g := by
    intro θ
    obtain ⟨η, hη⟩ : (D.boundaryLoop θ : E) ∈ range (fun θ => (g θ : E)) := by
      rw [hrange]
      exact ⟨θ, rfl⟩
    exact ⟨η, Subtype.ext hη⟩
  have hmem' : ∀ η, g η ∈ range (fun θ => D.boundaryLoop θ) := by
    intro η
    obtain ⟨θ, hθ⟩ : (g η : E) ∈ range (fun θ => (D.boundaryLoop θ : E)) := by
      rw [← hrange]
      exact ⟨η, rfl⟩
    exact ⟨θ, Subtype.ext hθ⟩
  let e : loopCircle ≃ₜ range g :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective g hginj)
      (Continuous.subtype_mk g.continuous _)
  have hcoe : ∀ θ, ((e θ : range g) : S.boundaryNeighborhoodSpace) = g θ := fun _ => rfl
  refine ⟨⟨fun θ => e.symm ⟨D.boundaryLoop θ, hmem θ⟩,
      e.symm.continuous.comp (Continuous.subtype_mk D.boundaryLoop.continuous _)⟩, ?_, ?_⟩
  · intro η
    obtain ⟨θ, hθ⟩ := hmem' η
    refine ⟨θ, ?_⟩
    have hEq : (⟨D.boundaryLoop θ, hmem θ⟩ : range g) = e η :=
      Subtype.ext (by rw [hcoe]; exact hθ)
    change e.symm ⟨D.boundaryLoop θ, hmem θ⟩ = η
    rw [hEq, e.symm_apply_apply]
  · refine ContinuousMap.ext fun θ => ?_
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨D.boundaryLoop θ, hmem θ⟩)).symm

theorem EmbeddedDisk.not_loopClassMeets_boundaryLoop {S : NormalSystem E}
    [PathConnectedSpace S.boundaryNeighborhoodSpace] (D : EmbeddedDisk S) :
    ¬loopClassMeets D.boundaryLoop S.basepoint S.normalSubgroup := by
  have hclass : FreeLoop.conjugacyClass D.boundaryLoop S.basepoint =
      normalSystemLoopConjugacyClass S.basepoint D.boundaryLoop D.connector :=
    FreeLoop.conjugacyClass_eq_mk_loopRepresentativeAlong D.connector
      (⟨D.boundaryLoop, rfl⟩ : basedCircleLoop (D.boundaryLoop 0))
  intro hmeet
  exact D.loopClass_avoids_normal (hclass ▸ hmeet)

theorem EmbeddedDisk.not_loopClassMeets_paramLoop_of_injective {S : NormalSystem E}
    [PathConnectedSpace S.boundaryNeighborhoodSpace] (D : EmbeddedDisk S)
    (a : loopCircle ≃ₜ frontier D.domain) (hinj : Function.Injective D.boundaryLoop) :
    ¬loopClassMeets (D.paramLoop a) S.basepoint S.normalSubgroup := by
  classical
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have := S.normal
  obtain ⟨ρ, hsurj, hfac⟩ := D.exists_reparametrization a
  have happ : ∀ ζ, D.boundaryLoop ζ = D.paramLoop a (ρ ζ) := by
    intro ζ
    rw [hfac]
    rfl
  have hρinj : Function.Injective ρ := by
    intro θ η h
    exact hinj (by rw [happ θ, happ η, h])
  let ψ : loopCircle ≃ₜ loopCircle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρ ⟨hρinj, hsurj⟩) ρ.continuous
  have hψ : (⟨ψ, ψ.continuous⟩ : C(loopCircle, loopCircle)) = ρ := by
    ext θ
    rfl
  intro hmeet
  refine D.not_loopClassMeets_boundaryLoop ?_
  rw [hfac, ← hψ]
  exact (loopClassMeets_comp_circleHomeomorph_iff (D.paramLoop a) ψ S.basepoint
    S.normalSubgroup).mpr hmeet

theorem EmbeddedDisk.exists_param_boundaryLoop_of_injective {S : NormalSystem E}
    [PathConnectedSpace S.boundaryNeighborhoodSpace] (D : EmbeddedDisk S)
    (hinj : Function.Injective D.boundaryLoop) :
    ∃ (a : loopCircle ≃ₜ frontier D.domain) (γ : freeLoop S.boundaryNeighborhoodSpace),
      (∀ θ, (γ θ : E) = D.map (a θ)) ∧
        range (fun θ => (γ θ : E)) = D.map '' frontier D.domain ∧
        ¬loopClassMeets γ S.basepoint S.normalSubgroup := by
  obtain ⟨a⟩ := D.nonempty_boundaryParam
  exact ⟨a, D.paramLoop a, fun _ => rfl, D.paramLoop_range a,
    D.not_loopClassMeets_paramLoop_of_injective a hinj⟩

theorem intCast_ne_intCast_add_half (i j : ℤ) : (i : ℝ) ≠ (j : ℝ) + 1 / 2 := by
  intro h
  have h2 : ((2 * i : ℤ) : ℝ) = ((2 * j + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h3 : (2 * i : ℤ) = 2 * j + 1 := Int.cast_injective h2
  omega

theorem exists_real_lift_intShift (ρ : C(loopCircle, loopCircle)) :
    ∃ (F : C(ℝ, ℝ)) (n : ℤ),
      (∀ t : ℝ, ((F t : ℝ) : loopCircle) = ρ ((t : ℝ) : loopCircle)) ∧
        ∀ t : ℝ, F (t + 1) = F t + (n : ℝ) := by
  classical
  have hcov : IsCoveringMap (fun t : ℝ => (t : loopCircle)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (ρ ((0 : ℝ) : loopCircle))
  obtain ⟨F, ⟨-, hFlift⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    (ρ.comp ⟨fun t : ℝ => (t : loopCircle), AddCircle.continuous_mk' (1 : ℝ)⟩) 0 c (by
      change ((c : ℝ) : loopCircle) = ρ (((0 : ℝ)) : loopCircle)
      exact hc)
  have hF : ∀ t : ℝ, ((F t : ℝ) : loopCircle) = ρ ((t : ℝ) : loopCircle) :=
    fun t => congrFun hFlift t
  have hshift : ∀ t : ℝ, ∃ j : ℤ, F (t + 1) - F t = (j : ℝ) := by
    intro t
    have hzero : ((F (t + 1) - F t : ℝ) : loopCircle) = 0 := by
      rw [AddCircle.coe_sub, hF, hF, AddCircle.coe_add_period, sub_self]
    obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hzero
    exact ⟨j, by simpa using hj.symm⟩
  choose k hk using hshift
  have hcont : Continuous fun t : ℝ => F (t + 1) - F t :=
    (F.continuous.comp (continuous_id.add continuous_const)).sub F.continuous
  have hconst : ∀ t : ℝ, k t = k 0 := by
    intro t
    by_contra hne
    have hivt := intermediate_value_uIcc (a := t) (b := (0 : ℝ))
      (f := fun s : ℝ => F (s + 1) - F s) hcont.continuousOn
    have hmemx : ∃ x : ℝ, (∃ j : ℤ, x = (j : ℝ) + 1 / 2) ∧
        x ∈ Set.uIcc (F (t + 1) - F t) (F (0 + 1) - F 0) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine ⟨(k t : ℝ) + 1 / 2, ⟨k t, rfl⟩, Set.mem_uIcc.mpr (Or.inl ⟨?_, ?_⟩)⟩
        · rw [hk t]
          linarith
        · rw [hk 0]
          have hle : k t + 1 ≤ k 0 := by omega
          have hcast : ((k t + 1 : ℤ) : ℝ) ≤ ((k 0 : ℤ) : ℝ) := Int.cast_le.mpr hle
          push_cast at hcast
          linarith
      · refine ⟨(k 0 : ℝ) + 1 / 2, ⟨k 0, rfl⟩, Set.mem_uIcc.mpr (Or.inr ⟨?_, ?_⟩)⟩
        · rw [hk 0]
          linarith
        · rw [hk t]
          have hle : k 0 + 1 ≤ k t := by omega
          have hcast : ((k 0 + 1 : ℤ) : ℝ) ≤ ((k t : ℤ) : ℝ) := Int.cast_le.mpr hle
          push_cast at hcast
          linarith
    obtain ⟨x, ⟨j, hj⟩, hx⟩ := hmemx
    obtain ⟨s, -, hs⟩ := hivt hx
    exact intCast_ne_intCast_add_half (k s) j ((hk s).symm.trans (hs.trans hj))
  refine ⟨F, k 0, hF, fun t => ?_⟩
  have ht := hk t
  rw [hconst t] at ht
  linarith

theorem conjugacyClassMeets_mk_iff_mem {G : Type*} [Group G] (g : G) (N : Subgroup G)
    [N.Normal] : conjugacyClassMeets (ConjClasses.mk g) N ↔ g ∈ N := by
  refine ⟨fun h => (conjugacyClassMeets_iff_carrier_subset _ N).mp h
    (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl),
    fun h => ⟨g, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl, h⟩⟩

theorem not_conjugacyClassMeets_of_not_conjugacyClassMeets_zpow {G : Type*} [Group G] (g : G)
    (n : ℤ) (N : Subgroup G) [N.Normal]
    (h : ¬conjugacyClassMeets (ConjClasses.mk (g ^ n)) N) :
    ¬conjugacyClassMeets (ConjClasses.mk g) N := fun hg =>
  h ((conjugacyClassMeets_mk_iff_mem _ N).mpr
    (N.zpow_mem ((conjugacyClassMeets_mk_iff_mem g N).mp hg) n))

theorem EmbeddedDisk.not_loopClassMeets_paramLoop_of_conjugacyClass_eq_zpow
    {S : NormalSystem E} [PathConnectedSpace S.boundaryNeighborhoodSpace] (D : EmbeddedDisk S)
    (a : loopCircle ≃ₜ frontier D.domain) (n : ℤ)
    (hpow : FreeLoop.conjugacyClass D.boundaryLoop S.basepoint =
      ConjClasses.mk (FreeLoop.fundamentalGroupRepresentative (D.paramLoop a) S.basepoint ^ n)) :
    ¬loopClassMeets (D.paramLoop a) S.basepoint S.normalSubgroup := by
  have := S.normal
  have hbase : loopClassMeets (D.paramLoop a) S.basepoint S.normalSubgroup ↔
      FreeLoop.fundamentalGroupRepresentative (D.paramLoop a) S.basepoint ∈ S.normalSubgroup :=
    conjugacyClassMeets_mk_iff_mem _ _
  intro hmeet
  refine D.not_loopClassMeets_boundaryLoop ?_
  change conjugacyClassMeets (FreeLoop.conjugacyClass D.boundaryLoop S.basepoint) S.normalSubgroup
  rw [hpow]
  exact (conjugacyClassMeets_mk_iff_mem _ _).mpr
    (S.normalSubgroup.zpow_mem (hbase.mp hmeet) n)

theorem EmbeddedDisk.exists_reparametrization_intShift {S : NormalSystem E} (D : EmbeddedDisk S)
    (a : loopCircle ≃ₜ frontier D.domain) :
    ∃ (ρ : C(loopCircle, loopCircle)) (F : C(ℝ, ℝ)) (n : ℤ),
      Function.Surjective ρ ∧ D.boundaryLoop = (D.paramLoop a).comp ρ ∧
        (∀ t : ℝ, ((F t : ℝ) : loopCircle) = ρ ((t : ℝ) : loopCircle)) ∧
          ∀ t : ℝ, F (t + 1) = F t + (n : ℝ) := by
  obtain ⟨ρ, hsurj, hfac⟩ := D.exists_reparametrization a
  obtain ⟨F, n, hF, hshift⟩ := exists_real_lift_intShift ρ
  exact ⟨ρ, F, n, hsurj, hfac, hF, hshift⟩

theorem EmbeddedDisk.not_loopClassMeets_paramLoop {S : NormalSystem E}
    [PathConnectedSpace S.boundaryNeighborhoodSpace] (D : EmbeddedDisk S)
    (a : loopCircle ≃ₜ frontier D.domain) :
    ¬loopClassMeets (D.paramLoop a) S.basepoint S.normalSubgroup := by
  obtain ⟨ρ, F, n, -, hfac, hF, hshift⟩ := D.exists_reparametrization_intShift a
  refine D.not_loopClassMeets_paramLoop_of_conjugacyClass_eq_zpow a n ?_
  rw [hfac]
  exact FreeLoop.conjugacyClass_comp_of_lift_intShift (D.paramLoop a) ρ F F.continuous n
    hF hshift S.basepoint

theorem EmbeddedDisk.exists_param_boundaryLoop {S : NormalSystem E}
    [PathConnectedSpace S.boundaryNeighborhoodSpace] (D : EmbeddedDisk S) :
    ∃ (a : loopCircle ≃ₜ frontier D.domain) (γ : freeLoop S.boundaryNeighborhoodSpace),
      (∀ θ, (γ θ : E) = D.map (a θ)) ∧
        range (fun θ => (γ θ : E)) = D.map '' frontier D.domain ∧
        ¬loopClassMeets γ S.basepoint S.normalSubgroup := by
  obtain ⟨a⟩ := D.nonempty_boundaryParam
  exact ⟨a, D.paramLoop a, fun _ => rfl, D.paramLoop_range a, D.not_loopClassMeets_paramLoop a⟩

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/EmbeddedDiskBoundaryWord.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SourceNormalSystem.lean ======
section


open Set Topology

private noncomputable local instance euclideanDecidableEq (N : ℕ) :
    DecidableEq (EuclideanSpace ℝ (Fin N)) := Classical.decEq _

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_simplicialMap_derivedNeighborhood_of_isPiecewiseAffineOn
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P)
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : IsPiecewiseAffineOn f P)
    (hmap : MapsTo f P K.space)
    (hboundary : MapsTo f (frontier P) (boundaryComplex 3 K).space)
    {V : Set E} (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] (f '' frontier P)) :
    ∃ (D : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      (L A C : Geometry.SimplicialComplex ℝ E) (g : EuclideanSpace ℝ (Fin 2) → E)
      (T : DerivedNeighborhoodTriangulation L A),
      D.faces.Finite ∧ L.faces.Finite ∧ D.space = P ∧ IsSubdivision L K ∧
      A.faces ⊆ L.faces ∧ C.faces ⊆ A.faces ∧
      (∀ s ∈ D.faces, s.image g ∈ A.faces) ∧
      A.space = simplicialMap D g '' D.space ∧
      C.space = simplicialMap D g '' frontier P ∧
      EqOn (simplicialMap D g) f (frontier P) ∧
      IsCombinatorialManifoldWithBoundary 3 T.complex ∧
      C.faces ⊆ (boundaryComplex 3 T.complex).faces ∧
      A.space ∩ (boundaryComplex 3 T.complex).space = C.space ∧
      D.space ∩ (simplicialMap D g) ⁻¹' (boundaryComplex 3 T.complex).space = frontier P ∧
      (derivedNeighborhood (boundaryComplex 3 T.complex) C).space ⊆
        (boundaryComplex 3 K).space ∩ V := by
  have hfront : IsPolyhedron (frontier P) := hP.isPLSphere_frontier.isPolyhedron
  have hfrontP : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  obtain ⟨g, hg, hgmap, hgfix, hgpre, -⟩ :=
    hK.exists_isPiecewiseAffineOn_eqOn_preimage_boundary K hP.isPolyhedron hfront
      hfrontP hf hmap hboundary
  obtain ⟨D₀, hD₀fin, hD₀space⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite D₀.faces := hD₀fin.to_subtype
  have hgD : IsPiecewiseAffineOn g D₀.space := hD₀space.symm ▸ hg
  obtain ⟨D, L, hDfin, hLfin, hD, hL, hfaces, hfg⟩ :=
    hgD.exists_isSubdivision_simplicialMap D₀ K (hD₀space.symm ▸ hgmap)
  let _ : Finite D.faces := hDfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  have hDspace : D.space = P := hD.space_eq.trans hD₀space
  have hDball : IsPLBall 2 D.space := hDspace.symm ▸ hP
  have hDfront : frontier P = (boundaryComplex 2 D).space := by
    rw [← hDspace]
    exact frontier_space_eq_boundaryComplex_space hDball.isCombinatorialManifoldWithBoundary
  have hLmanifold := hK.of_isSubdivision hL
  have hid : IsPLHomeomorphOn id K.space L.space := by
    rw [hL.space_eq]
    exact (isPolyhedron_space K).isPLHomeomorphOn_id
  have hLbd : (boundaryComplex 3 L).space = (boundaryComplex 3 K).space := by
    simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn K L hK hid
  have heq : EqOn (simplicialMap D g) g P := hD₀space ▸ hfg
  have hfix : EqOn (simplicialMap D g) f (frontier P) :=
    (heq.mono hfrontP).trans hgfix
  have hproper : D.space ∩ (simplicialMap D g) ⁻¹' (boundaryComplex 3 L).space =
      frontier P := by
    rw [hDspace, hLbd, ← hgpre]
    ext x
    apply and_congr_right
    intro hx
    change simplicialMap D g x ∈ (boundaryComplex 3 K).space ↔
      g x ∈ (boundaryComplex 3 K).space
    rw [heq hx]
  obtain ⟨A, hAfin, hAL, hAfaces, hAspace⟩ :=
    exists_finite_subcomplex_space_eq_image_simplicialMap D L g hfaces
  let B := boundaryComplex 2 D
  let _ : Finite B.faces := (boundaryComplex_faces_finite 2 D).to_subtype
  obtain ⟨C, hCfin, hCL, hCfaces, hCspace⟩ :=
    exists_finite_subcomplex_space_eq_image_simplicialMap B L g
      (fun s hs => hfaces s (boundaryComplex_faces_subset 2 D hs))
  have hCA : C.faces ⊆ A.faces := by
    rw [hCfaces, hAfaces]
    rintro t ⟨s, hs, rfl⟩
    exact ⟨s, boundaryComplex_faces_subset 2 D hs, rfl⟩
  have hCspace' : C.space = simplicialMap D g '' frontier P := by
    rw [hDfront]
    exact hCspace.trans (simplicialMap_eqOn_of_faces_subset D B
      (boundaryComplex_faces_subset 2 D) g).image_eq.symm
  have hCimage : C.space = f '' frontier P := hCspace'.trans hfix.image_eq
  have htrace : A.space ∩ (boundaryComplex 3 L).space = C.space := by
    rw [hAspace, hCspace']
    apply Subset.antisymm
    · rintro y ⟨⟨x, hx, rfl⟩, hxb⟩
      exact ⟨x, hproper.subset ⟨hx, hxb⟩, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨⟨x, hDspace.symm ▸ hfrontP hx, rfl⟩, (hproper.superset hx).2⟩
  have hVC : V ∈ 𝓝ˢ[(boundaryComplex 3 L).space] C.space := by
    rw [hLbd, hCimage]
    exact hV
  obtain ⟨T, hCT, hTV⟩ := hLmanifold.exists_derivedNeighborhoodTriangulation_boundary_mem
    L A C hAL hCA htrace hVC
  have htraceT : A.space ∩ (boundaryComplex 3 T.complex).space = C.space :=
    (T.inter_boundaryComplex_space hLmanifold hAL).trans htrace
  have hproperT : D.space ∩ (simplicialMap D g) ⁻¹'
      (boundaryComplex 3 T.complex).space = frontier P := by
    rw [← hproper]
    ext x
    apply and_congr_right
    intro hx
    exact T.mem_boundaryComplex_iff hLmanifold hAL
      (hAspace.symm ▸ mem_image_of_mem (simplicialMap D g) hx)
  refine ⟨D, L, A, C, g, T, hDfin, hLfin, hDspace, hL, hAL, hCA, ?_, hAspace,
    hCspace', hfix, T.isCombinatorialManifoldWithBoundary hLmanifold, hCT,
    htraceT, hproperT, fun x hx => ⟨hLbd ▸ (hTV hx).1, (hTV hx).2⟩⟩
  intro s hs
  rw [hAfaces]
  exact ⟨s, hs, rfl⟩

open Classical in
theorem exists_normalSystem_of_isPiecewiseAffineOn
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P)
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : IsPiecewiseAffineOn f P)
    (hmap : MapsTo f P K.space)
    (hboundary : MapsTo f (frontier P) (boundaryComplex 3 K).space)
    {V : Set E} (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] (f '' frontier P))
    (e : loopCircle ≃ₜ frontier P) (γ : freeLoop V)
    (hγ : ∀ θ, (γ θ : E) = f (e θ))
    (N : Subgroup (FundamentalGroup V (γ 0))) [N.Normal]
    (havoid : ¬conjugacyClassMeets
      (normalSystemLoopConjugacyClass (γ 0) γ (Path.refl (γ 0))) N) :
    ∃ S : NormalSystem E,
      S.sourceComplex.space = P ∧ IsSubdivision S.ambientComplex K ∧
      EqOn S.singularMap f (frontier P) ∧
      (∀ θ, (S.boundaryParam θ : EuclideanSpace ℝ (Fin 2)) = e θ) ∧
      S.basepoint = S.boundaryLoop 0 ∧
      S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space = frontier P ∧
      S.boundaryNeighborhood.space ⊆ (boundaryComplex 3 K).space ∩ V ∧
      ∃ (β : C(S.boundaryNeighborhoodSpace, V)) (hb : β S.basepoint = γ 0),
        (∀ x, (β x : E) = (x : E)) ∧ β.comp S.boundaryLoop = γ ∧
        S.normalSubgroup = N.comap (FundamentalGroup.mapOfEq β hb) := by
  obtain ⟨D, L, A, C, g, T, hDfin, hLfin, hDspace, hL, hAL, -, hfaces, hAspace,
    hCspace, hfix, hT, hCT, htrace, hproper, hTV⟩ :=
    exists_simplicialMap_derivedNeighborhood_of_isPiecewiseAffineOn
      K hK hP hf hmap hboundary hV
  let _ : Finite D.faces := hDfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  let _ : Finite T.complex.faces := T.finite_faces.to_subtype
  let _ : Finite (boundaryComplex 3 T.complex).faces :=
    (boundaryComplex_faces_finite 3 T.complex).to_subtype
  let B := normalSystemBoundaryNeighborhood T C
  let φ := simplicialMap D g
  let e' : loopCircle ≃ₜ frontier D.space :=
    e.trans (Homeomorph.setCongr (congrArg frontier hDspace.symm))
  have he' (θ : loopCircle) : (e' θ : EuclideanSpace ℝ (Fin 2)) = e θ := rfl
  have hfront : frontier D.space ⊆ D.space := (isPolyhedron_space D).isClosed.frontier_subset
  have hCB : C.space ⊆ B.space := by
    change C.space ⊆ (derivedNeighborhood (boundaryComplex 3 T.complex) C).space
    exact subcomplex_space_subset_derivedNeighborhood hCT
  have hφbd (θ : loopCircle) : φ (e' θ) ∈ B.space := by
    rw [he']
    exact hCB (hCspace.symm ▸ mem_image_of_mem φ (e θ).2)
  let a : C(loopCircle, D.space) :=
    ⟨fun θ => ⟨e' θ, hfront (e' θ).2⟩,
      (continuous_subtype_val.comp e'.continuous).subtype_mk _⟩
  let δ : freeLoop B.space :=
    ⟨fun θ => ⟨φ (e' θ), hφbd θ⟩,
      (((isPiecewiseAffineOn_simplicialMap D g).continuousOn.domRestrict).comp
        a.continuous).subtype_mk _⟩
  let β : C(B.space, V) :=
    ⟨fun x => ⟨x, (hTV x.2).2⟩, continuous_subtype_val.subtype_mk _⟩
  have hβδ : β.comp δ = γ := by
    ext θ
    change φ (e' θ) = (γ θ : E)
    rw [he']
    exact (hfix (e θ).2).trans (hγ θ).symm
  have hb : β (δ 0) = γ 0 := congrArg (fun α : freeLoop V => α 0) hβδ
  let H := N.comap (FundamentalGroup.mapOfEq β hb)
  have havoidMapped (η : freeLoop V) (hη : η = γ) (r : Path (γ 0) (η 0)) :
      ¬conjugacyClassMeets (normalSystemLoopConjugacyClass (γ 0) η r) N := by
    subst η
    have heq : normalSystemLoopConjugacyClass (γ 0) γ r =
        normalSystemLoopConjugacyClass (γ 0) γ (Path.refl (γ 0)) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr
        (loopRepresentativeAlong_isConj r (Path.refl (γ 0)) ⟨γ, rfl⟩)
    rw [heq]
    exact havoid
  have havoid' : ¬conjugacyClassMeets
      (normalSystemLoopConjugacyClass (δ 0) δ (Path.refl (δ 0))) H := by
    intro hmeet
    have hmem := (conjugacyClassMeets_iff_carrier_subset _ H).mp hmeet
      (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)
    change FundamentalGroup.mapOfEq β hb
      (loopRepresentativeAlong (Path.refl (δ 0)) ⟨δ, rfl⟩) ∈ N at hmem
    rw [mapOfEq_loopRepresentativeAlong] at hmem
    exact havoidMapped (β.comp δ) hβδ
      (((Path.refl (δ 0)).map β.continuous).cast hb.symm rfl)
      ⟨_, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl, hmem⟩
  let S : NormalSystem E :=
    { ambientComplex := L
      imageComplex := A
      loopComplex := C
      sourceComplex := D
      finite_ambient := hLfin
      finite_source := hDfin
      source_isPLBall := hDspace.symm ▸ hP
      vertexMap := g
      source_faces_map := hfaces
      image_space := hAspace
      image_faces_subset_ambient := hAL
      neighborhood := T
      isManifold := hT
      loop_space := hCspace.trans (congrArg (φ '' ·) (congrArg frontier hDspace).symm)
      loop_faces_subset_boundary := hCT
      image_inter_boundary := htrace
      basepoint := δ 0
      boundaryLoop := δ
      boundaryParam := e'
      boundaryLoop_eq := fun _ => rfl
      connector := Path.refl _
      normalSubgroup := H
      normal := inferInstance
      loopClass_avoids_normal := havoid' }
  exact ⟨S, hDspace, hL, hfix, he', rfl, hproper, hTV,
    β, hb, fun _ => rfl, hβδ, rfl⟩
namespace NormalSystem

open Classical in
theorem NonsingularCell.exists_isPLHomeomorphOn_boundaryLoop_of_comap
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {S : NormalSystem E} (D : NonsingularCell S)
    (hSK : S.manifoldComplex.space ⊆ K.space)
    (hBK : S.boundaryNeighborhood.space ⊆ (PiecewiseLinear.boundaryComplex 3 K).space)
    {V : Set E} (β : C(S.boundaryNeighborhoodSpace, V))
    (hβ : ∀ x, (β x : E) = (x : E)) {y : V} (hb : β S.basepoint = y)
    (N : Subgroup (FundamentalGroup V y)) [N.Normal]
    (hN : S.normalSubgroup = N.comap (FundamentalGroup.mapOfEq β hb)) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → E) (γ : freeLoop V) (q : Path y (γ 0)),
      IsPLHomeomorphOn f D.sourceComplex.space (f '' D.sourceComplex.space) ∧
      MapsTo f D.sourceComplex.space K.space ∧
      EqOn f (simplicialMap D.sourceComplex D.vertexMap) (frontier D.sourceComplex.space) ∧
      D.sourceComplex.space ∩ f ⁻¹' (PiecewiseLinear.boundaryComplex 3 K).space =
        frontier D.sourceComplex.space ∧
      f '' D.sourceComplex.space ∩ (PiecewiseLinear.boundaryComplex 3 K).space =
        f '' frontier D.sourceComplex.space ∧
      range (fun θ => (γ θ : E)) = f '' frontier D.sourceComplex.space ∧
      ¬conjugacyClassMeets (normalSystemLoopConjugacyClass y γ q) N := by
  let A := D.embeddedDisk
  obtain ⟨γ, r, hrange, havoid⟩ := A.exists_boundaryLoop_of_comap β hβ hb N hN
  have hpre := A.preimage_boundaryComplex_eq K hK hSK hBK
  have hinter : A.map '' A.domain ∩ (PiecewiseLinear.boundaryComplex 3 K).space =
      A.map '' frontier A.domain := by
    rw [← image_inter_preimage, hpre]
  exact ⟨A.map, γ, r, A.isPLHomeomorphOn, A.mapsTo.mono_right hSK,
    D.embeddedDisk_eqOn_boundary, hpre, hinter, hrange, havoid⟩

end NormalSystem
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SourceNormalSystem.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/MoiseChainPL.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

section LoopClass

variable {X : Type u} [TopologicalSpace X]

theorem conjugacyClassMeets_bot_iff_nullhomotopic {x : X} (γ : freeLoop X) (q : Path x (γ 0)) :
    conjugacyClassMeets (normalSystemLoopConjugacyClass x γ q)
        (⊥ : Subgroup (FundamentalGroup X x)) ↔ γ.Nullhomotopic := by
  classical
  have hmem := NormalSystem.conjugacyClassMeets_mk_iff_mem
    (loopRepresentativeAlong q (⟨γ, rfl⟩ : basedCircleLoop (γ 0)))
    (⊥ : Subgroup (FundamentalGroup X x))
  rw [show normalSystemLoopConjugacyClass x γ q =
      ConjClasses.mk (loopRepresentativeAlong q (⟨γ, rfl⟩ : basedCircleLoop (γ 0))) from rfl,
    hmem, Subgroup.mem_bot]
  have hchange : loopRepresentativeAlong q (⟨γ, rfl⟩ : basedCircleLoop (γ 0)) =
      fundamentalGroupChangeBasepoint q
        (basedCircleFundamentalGroupClass (⟨γ, rfl⟩ : basedCircleLoop (γ 0))) := rfl
  rw [hchange, (fundamentalGroupChangeBasepoint q).map_eq_one_iff]
  have hpath : (pathToCircle (circleToPath (⟨γ, rfl⟩ : basedCircleLoop (γ 0)))) = γ :=
    congrArg Subtype.val ((basedPathCircleHomeomorph (γ 0)).apply_symm_apply ⟨γ, rfl⟩)
  constructor
  · intro h
    have hhom : (circleToPath (⟨γ, rfl⟩ : basedCircleLoop (γ 0))).Homotopic (Path.refl (γ 0)) :=
      Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath h)
    have := (pathToCircle_nullhomotopic_iff
      (circleToPath (⟨γ, rfl⟩ : basedCircleLoop (γ 0)))).mpr hhom
    rwa [hpath] at this
  · intro h
    rw [← hpath] at h
    exact CategoryTheory.End.ext (Path.Homotopic.Quotient.eq.mpr
      ((pathToCircle_nullhomotopic_iff (circleToPath (⟨γ, rfl⟩ : basedCircleLoop (γ 0)))).mp h))

theorem nullhomotopic_freeLoop_of_inclusion_nullhomotopic {Y : Type v} [TopologicalSpace Y]
    {A : Set Y} {W : Set Y} (hAW : A ⊆ W)
    (hnull : (⟨Set.inclusion hAW, continuous_inclusion hAW⟩ : C(A, W)).Nullhomotopic)
    (γ : freeLoop W) (hγ : ∀ θ, (γ θ : Y) ∈ A) :
    γ.Nullhomotopic := by
  have hfac : γ = (⟨Set.inclusion hAW, continuous_inclusion hAW⟩ : C(A, W)).comp
      (⟨fun θ => ⟨(γ θ : Y), hγ θ⟩,
        (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩ : C(loopCircle, A)) := by
    ext θ
    rfl
  rw [hfac]
  exact hnull.comp_left _

end LoopClass

section Subcomplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convexHull_carrierFace_subset_of_mem_subcomplex
    {K B : Geometry.SimplicialComplex ℝ E} (hBK : B.faces ⊆ K.faces) {y : E} (hy : y ∈ B.space) :
    convexHull ℝ ((carrierFace K y : Finset E) : Set E) ⊆ B.space := by
  classical
  obtain ⟨s, hs, hys⟩ := B.mem_space_iff.mp hy
  have hyK : y ∈ K.space := space_mono_of_faces_subset hBK hy
  have hsub : carrierFace K y ⊆ s := carrierFace_subset hyK (hBK hs) hys
  exact (convexHull_mono (Finset.coe_subset.mpr hsub)).trans (B.convexHull_subset_space hs)

theorem convexHull_carrierFace_subset_connectedComponentIn
    {K B : Geometry.SimplicialComplex ℝ E} (hBK : B.faces ⊆ K.faces) {y : E} (hy : y ∈ B.space) :
    convexHull ℝ ((carrierFace K y : Finset E) : Set E) ⊆ connectedComponentIn B.space y := by
  have hyK : y ∈ K.space := space_mono_of_faces_subset hBK hy
  exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn
    (mem_convexHull_carrierFace hyK)
    (convexHull_carrierFace_subset_of_mem_subcomplex hBK hy)

theorem connectedComponentComplex_space_eq_connectedComponentIn
    (B : Geometry.SimplicialComplex ℝ E) (c : ConnectedComponents B.space) {y : E}
    (hy : y ∈ (connectedComponentComplex B c).space) :
    (connectedComponentComplex B c).space = connectedComponentIn B.space y := by
  rw [connectedComponentComplex_space] at hy ⊢
  obtain ⟨p, hp, rfl⟩ := hy
  rw [← hp, ← connectedComponentComplex_space, connectedComponentComplex_mk,
    restrict_connectedComponentIn_space]

theorem exists_isOpen_inter_eq_connectedComponentComplex_space
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces] (c : ConnectedComponents B.space) :
    ∃ O : Set E, IsOpen O ∧ O ∩ B.space = (connectedComponentComplex B c).space := by
  classical
  let _ : LocallyConnectedSpace B.space := locallyConnectedSpace_space B
  have hopen : IsOpen (ConnectedComponents.mk ⁻¹' {c}) := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp hopen
  refine ⟨O, hO, ?_⟩
  rw [connectedComponentComplex_space, ← hOeq]
  ext z
  constructor
  · rintro ⟨hzO, hzB⟩
    exact ⟨⟨z, hzB⟩, hzO, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp, p.2⟩

end Subcomplex

section Extension

variable {Q : Type v} [TopologicalSpace Q]

theorem exists_continuousMap_extension_of_nullhomotopic_complex {s : Set ℂ}
    (hc : Convex ℝ s) (hs : IsClosed s) (hb : Bornology.IsBounded s)
    (hi : (interior s).Nonempty) (f : C(frontier s, Q)) (hf : f.Nullhomotopic) :
    ∃ F : C(s, Q), ∀ z : frontier s, F ⟨z.val, hs.frontier_subset z.property⟩ = f z := by
  obtain ⟨e, -, he, heB⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hb
  rw [hs.closure_eq] at he
  have hboundary (z : Circle) : e.symm z.val ∈ frontier s := by
    have hz : z.val ∈ e '' frontier s := by rw [heB]; exact z.property
    obtain ⟨w, hw, hew⟩ := hz
    simpa only [← hew, e.symm_apply_apply] using hw
  let c : C(loopCircle, frontier s) :=
    ⟨fun θ => ⟨e.symm (AddCircle.toCircle θ : ℂ), hboundary (AddCircle.toCircle θ)⟩,
      (e.symm.continuous.comp
        (continuous_subtype_val.comp AddCircle.continuous_toCircle)).subtype_mk _⟩
  obtain ⟨u, hu⟩ := exists_continuous_disk_of_nullhomotopic (hf.comp_left c)
  have hbody (z : s) : e z.val ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [← he]
    exact ⟨z.val, z.property, rfl⟩
  let F : C(s, Q) := ⟨fun z => u ⟨e z.val, hbody z⟩,
    u.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  refine ⟨F, ?_⟩
  intro z
  let a : Circle := ⟨e z.val, by
    change e z.val ∈ Metric.sphere (0 : ℂ) 1
    rw [← heB]
    exact ⟨z.val, z.property, rfl⟩⟩
  let θ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm a
  have hθ : AddCircle.toCircle θ = a := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).apply_symm_apply a
  have hd : (⟨e z.val, hbody ⟨z.val, hs.frontier_subset z.property⟩⟩ : closedDisk) =
      diskBoundary θ :=
    Subtype.ext (congrArg (fun w : Circle => (w : ℂ)) hθ).symm
  change u ⟨e z.val, hbody ⟨z.val, hs.frontier_subset z.property⟩⟩ = f z
  rw [hd]
  refine (congrArg (fun g : freeLoop Q => g θ) hu).trans ?_
  change f (c θ) = f z
  refine congrArg f (Subtype.ext ?_)
  change e.symm (AddCircle.toCircle θ : ℂ) = z.val
  rw [hθ]
  exact e.symm_apply_apply z.val

theorem exists_continuousMap_extension_of_nullhomotopic
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsCompact P) (hc : Convex ℝ P)
    (hi : (interior P).Nonempty) (f : C(frontier P, Q)) (hf : f.Nullhomotopic) :
    ∃ F : C(P, Q), ∀ z : frontier P, F ⟨z.val, hP.isClosed.frontier_subset z.property⟩ = f z := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans
      Complex.equivRealProdCLM.symm
  have hfront : e '' frontier P = frontier (e '' P) := e.toHomeomorph.image_frontier P
  have hbd : ∀ z ∈ frontier (e '' P), e.symm z ∈ frontier P := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hfront.symm.subset hz
    simpa only [e.symm_apply_apply] using hw
  let j : C(frontier (e '' P), frontier P) :=
    ⟨fun z => ⟨e.symm z, hbd z z.property⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨F, hF⟩ := exists_continuousMap_extension_of_nullhomotopic_complex
    (hc.linear_image e.toLinearMap) (hP.image e.continuous).isClosed
    (hP.image e.continuous).isBounded
    (e.toHomeomorph.image_interior P ▸ hi.image e) (f.comp j) (hf.comp_left j)
  refine ⟨⟨fun z => F ⟨e z, mem_image_of_mem e z.property⟩,
    F.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk _)⟩, fun z => ?_⟩
  have hz : e z ∈ frontier (e '' P) := hfront.subset (mem_image_of_mem e z.property)
  exact (hF ⟨e z, hz⟩).trans (congrArg f (Subtype.ext (e.symm_apply_apply z)))

theorem exists_continuousOn_mapsTo_of_nullhomotopic {E : Type*} [NormedAddCommGroup E]
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P) (hc : Convex ℝ P)
    {W : Set E} (b : C(frontier P, W)) (hb : b.Nullhomotopic) :
    ∃ v : EuclideanSpace ℝ (Fin 2) → E, ContinuousOn v P ∧ MapsTo v P W ∧
      ∀ z : frontier P, v z = (b z : E) := by
  classical
  have hbd : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  obtain ⟨F, hF⟩ := exists_continuousMap_extension_of_nullhomotopic
    hP.isPolyhedron.isCompact hc hP.interior_nonempty b hb
  let v : EuclideanSpace ℝ (Fin 2) → E := fun z => if hz : z ∈ P then (F ⟨z, hz⟩ : E) else 0
  have hv : ∀ z : P, v z = (F z : E) := by
    intro z
    simp only [v, dite_eq_left z.property]
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp F.continuous).congr fun z => (hv z).symm
  · intro z hz
    rw [hv ⟨z, hz⟩]
    exact (F ⟨z, hz⟩).property
  · intro z
    rw [hv ⟨z, hbd z.property⟩]
    exact congrArg (fun w : W => (w : E)) (hF z)

end Extension

section Filling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem exists_isPiecewiseAffineOn_mapsTo_carrierFace
    (D : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) [Finite D.faces]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {v : EuclideanSpace ℝ (Fin 2) → E} (hv : ContinuousOn v D.space)
    (hmap : MapsTo v D.space K.space) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → E, IsPiecewiseAffineOn g D.space ∧
      MapsTo g D.space K.space ∧
      ∀ x ∈ D.space, g x ∈ convexHull ℝ ((carrierFace K (v x) : Finset E) : Set E) := by
  obtain ⟨D', φ, hD', hD'fin, hφ, hclose⟩ :=
    exists_isSubdivision_simplicialApproximation D K hv hmap
  let _ : Finite D'.faces := hD'fin.to_subtype
  have hspace : D'.space = D.space := hD'.space_eq
  refine ⟨simplicialMap D' φ, ?_, ?_, hclose⟩
  · rw [← hspace]
    exact isPiecewiseAffineOn_simplicialMap D' φ
  · rw [← hspace]
    exact simplicialMap_mapsTo D' K φ hφ

open Classical in
theorem exists_isPiecewiseAffineOn_fill_of_nullhomotopic
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (B : Geometry.SimplicialComplex ℝ E) (hBK : B.faces ⊆ K.faces)
    {V : Set E} (hVB : V ⊆ B.space) (hVK : V ⊆ K.space)
    (hVcomp : ∀ y ∈ V, connectedComponentIn B.space y = V) (γ : freeLoop V)
    (hnull : ((⟨Set.inclusion hVK, continuous_inclusion hVK⟩ :
      C(V, K.space)).comp γ).Nullhomotopic) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → E)
      (a : loopCircle ≃ₜ frontier P) (δ : freeLoop V),
      IsPLBall 2 P ∧ IsPiecewiseAffineOn f P ∧ MapsTo f P K.space ∧
        MapsTo f (frontier P) V ∧ (∀ θ, (δ θ : E) = f (a θ)) ∧ δ.Homotopic γ := by
  obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := 1) (by simp) (0 : EuclideanSpace ℝ (Fin 2)) Filter.univ_mem
  set P := convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) with hPdef
  have hP : IsPLBall 2 P := isPLBall_convexHull_of_affineIndependent T hT hcard
  have hconv : Convex ℝ P := convex_convexHull ℝ _
  have hfrontP : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  obtain ⟨a⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hP.isPLSphere_frontier
  set bK : C(frontier P, K.space) :=
    ((⟨Set.inclusion hVK, continuous_inclusion hVK⟩ : C(V, K.space)).comp γ).comp
      (a.symm : C(frontier P, loopCircle)) with hbKdef
  obtain ⟨v, hvcont, hvmap, hvbd⟩ := exists_continuousOn_mapsTo_of_nullhomotopic hP hconv bK
    (hnull.comp_left (a.symm : C(frontier P, loopCircle)))
  have hvval : ∀ θ : loopCircle, v (a θ) = (γ θ : E) := by
    intro θ
    rw [hvbd (a θ)]
    change ((γ (a.symm (a θ)) : V) : E) = (γ θ : E)
    rw [a.symm_apply_apply]
  obtain ⟨D, hDfin, hDspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite D.faces := hDfin.to_subtype
  obtain ⟨g, hg, hgmap, hclose⟩ := exists_isPiecewiseAffineOn_mapsTo_carrierFace D K
    (hDspace.symm ▸ hvcont) (hDspace.symm ▸ hvmap)
  rw [hDspace] at hg hgmap hclose
  have hcarrier : ∀ θ : loopCircle,
      convexHull ℝ ((carrierFace K (v (a θ)) : Finset E) : Set E) ⊆ V := by
    intro θ
    have hmemV : v (a θ) ∈ V := by
      rw [hvval θ]
      exact (γ θ).property
    have := convexHull_carrierFace_subset_connectedComponentIn hBK (hVB hmemV)
    rwa [hVcomp _ hmemV] at this
  have hgV : ∀ θ : loopCircle, g (a θ) ∈ V :=
    fun θ => hcarrier θ (hclose _ (hfrontP (a θ).property))
  have hgfront : MapsTo g (frontier P) V := by
    intro z hz
    obtain ⟨θ, hθ⟩ := a.surjective ⟨z, hz⟩
    have : g (a θ) ∈ V := hgV θ
    rwa [show ((a θ : EuclideanSpace ℝ (Fin 2))) = z from congrArg Subtype.val hθ] at this
  have hgcont : Continuous fun θ : loopCircle => g (a θ) :=
    (hg.continuousOn.mono hfrontP).comp_continuous
      (continuous_subtype_val.comp a.continuous) fun θ => (a θ).property
  refine ⟨P, g, a, ⟨fun θ => ⟨g (a θ), hgV θ⟩, hgcont.subtype_mk _⟩, hP, hg, hgmap, hgfront,
    fun _ => rfl, ?_⟩
  have hmem : ∀ p : unitInterval × loopCircle,
      (1 - (p.1 : ℝ)) • g (a p.2) + (p.1 : ℝ) • ((γ p.2 : E)) ∈ V := by
    intro p
    refine hcarrier p.2 ((convex_convexHull ℝ _) (hclose _ (hfrontP (a p.2).property)) ?_
      (by linarith [p.1.2.2]) p.1.2.1 (by ring))
    rw [← hvval p.2]
    exact mem_convexHull_carrierFace (hvmap (hfrontP (a p.2).property))
  exact ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • g (a p.2) + (p.1 : ℝ) • ((γ p.2 : E)), hmem p⟩
           continuous_toFun := by
             refine Continuous.subtype_mk ?_ _
             exact ((continuous_const.sub
               (continuous_subtype_val.comp continuous_fst)).smul
                 (hgcont.comp continuous_snd)).add
               ((continuous_subtype_val.comp continuous_fst).smul
                 ((continuous_subtype_val.comp γ.continuous).comp continuous_snd))
           map_zero_left := by
             intro θ
             apply Subtype.ext
             simp
           map_one_left := by
             intro θ
             apply Subtype.ext
             simp }⟩

end Filling

section ReadBack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_polyhedralDisk_of_embeddedDisk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {S : NormalSystem E} (A : NormalSystem.EmbeddedDisk S)
    (hSK : S.manifoldComplex.space ⊆ K.space)
    (hBK : S.boundaryNeighborhood.space ⊆ (boundaryComplex 3 K).space)
    {V : Set E} (β : C(S.boundaryNeighborhoodSpace, V)) (hβ : ∀ x, (β x : E) = (x : E))
    {y : V} (hb : β S.basepoint = y)
    (hN : S.normalSubgroup = (⊥ : Subgroup (FundamentalGroup V y)).comap
      (FundamentalGroup.mapOfEq β hb)) :
    ∃ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ K.space ∧
      Δ ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2 ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ V,
        ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
          C(r '' stdSimplexBoundary 2, V)).Nullhomotopic := by
  obtain ⟨γ, q, hrange, havoid⟩ :=
    A.exists_boundaryLoop_of_comap β hβ hb (⊥ : Subgroup (FundamentalGroup V y)) hN
  have hpre := A.preimage_boundaryComplex_eq K hK hSK hBK
  obtain ⟨p, hp⟩ := A.isPLBall_domain
  have hfront : (A.map ∘ p) '' stdSimplexBoundary 2 = A.map '' frontier A.domain := by
    rw [image_comp, hp.image_stdSimplexBoundary_eq_frontier]
  have hinter : A.map '' A.domain ∩ (boundaryComplex 3 K).space = A.map '' frontier A.domain := by
    rw [← image_inter_preimage, hpre]
  have hbsub : (A.map ∘ p) '' stdSimplexBoundary 2 ⊆ V := by
    rw [hfront, ← hrange]
    rintro _ ⟨θ, rfl⟩
    exact (γ θ).property
  refine ⟨A.map '' A.domain, A.map ∘ p, hp.trans A.isPLHomeomorphOn,
    (A.mapsTo.mono_right hSK).image_subset, hinter.trans hfront.symm, hbsub, ?_⟩
  intro hnull
  refine havoid ((conjugacyClassMeets_bot_iff_nullhomotopic γ q).mpr ?_)
  refine nullhomotopic_freeLoop_of_inclusion_nullhomotopic hbsub hnull γ fun θ => ?_
  rw [hfront, ← hrange]
  exact ⟨θ, rfl⟩

end ReadBack

section Assembly

def Moise251PL : Prop :=
  ∀ {N : ℕ} (S : NormalSystem (EuclideanSpace ℝ (Fin N))),
    Nonempty (NormalSystem.EmbeddedDisk S)

def Moise251PLGeneral : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E), Nonempty (NormalSystem.EmbeddedDisk S)

theorem Moise251PLGeneral.toMoise251PL (h : Moise251PLGeneral) : Moise251PL :=
  fun S => h S

open Classical in
theorem exists_polyhedralDisk_of_normalSystemDisk {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdisk : ∀ S : NormalSystem E,
      S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
        frontier S.sourceComplex.space → Nonempty (NormalSystem.EmbeddedDisk S))
    (K : Geometry.SimplicialComplex ℝ E) (hKfin : Finite K.faces)
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (c : ConnectedComponents (boundaryComplex 3 K).space)
    (hsub : (connectedComponentComplex (boundaryComplex 3 K) c).space ⊆ K.space)
    (γ : freeLoop (connectedComponentComplex (boundaryComplex 3 K) c).space)
    (hnull : IsNullHomotopic ((⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
      C((connectedComponentComplex (boundaryComplex 3 K) c).space, K.space)).comp γ))
    (hess : ¬ IsNullHomotopic γ) :
    ∃ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧
      Δ ⊆ K.space ∧
      Δ ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2 ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆
          (connectedComponentComplex (boundaryComplex 3 K) c).space,
        ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
          C(r '' stdSimplexBoundary 2,
            (connectedComponentComplex (boundaryComplex 3 K) c).space)).Nullhomotopic := by
  let _ : Finite K.faces := hKfin
  have hVB : (connectedComponentComplex (boundaryComplex 3 K) c).space ⊆
      (boundaryComplex 3 K).space :=
    space_mono_of_faces_subset (restrict_faces_subset (boundaryComplex 3 K) _)
  have hVcomp : ∀ z ∈ (connectedComponentComplex (boundaryComplex 3 K) c).space,
      connectedComponentIn (boundaryComplex 3 K).space z =
        (connectedComponentComplex (boundaryComplex 3 K) c).space := fun z hz =>
    (connectedComponentComplex_space_eq_connectedComponentIn (boundaryComplex 3 K) c hz).symm
  obtain ⟨P, f, a, δ, hP, hf, hfmap, hfbd, hδ, hhom⟩ :=
    exists_isPiecewiseAffineOn_fill_of_nullhomotopic K (boundaryComplex 3 K)
      (boundaryComplex_faces_subset 3 K) hVB hsub hVcomp γ hnull
  have hδess : ¬ δ.Nullhomotopic := fun hd =>
    hess (show γ.Nullhomotopic from FreeLoop.nullhomotopic_of_homotopic hhom hd)
  obtain ⟨O, hO, hOV⟩ :=
    exists_isOpen_inter_eq_connectedComponentComplex_space (boundaryComplex 3 K) c
  have hnbhd : (connectedComponentComplex (boundaryComplex 3 K) c).space ∈
      𝓝ˢ[(boundaryComplex 3 K).space] (f '' frontier P) := by
    refine mem_nhdsSetWithin.mpr ⟨O, hO, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hOV.symm.subset (hfbd hz)).1
    · exact hOV.subset
  obtain ⟨S, hsource, hsubdiv, -, -, -, hproperS, hSB, β, hbase, hβ, -, hNcomap⟩ :=
    exists_normalSystem_of_isPiecewiseAffineOn K hK hP hf hfmap (hfbd.mono_right hVB) hnbhd a δ hδ
      (⊥ : Subgroup (FundamentalGroup
        (connectedComponentComplex (boundaryComplex 3 K) c).space (δ 0)))
      (fun hmeet => hδess ((conjugacyClassMeets_bot_iff_nullhomotopic δ _).mp hmeet))
  have hSK : S.manifoldComplex.space ⊆ K.space := by
    rw [S.manifold_space]
    exact (derivedNeighborhood_space_subset S.ambientComplex S.imageComplex).trans
      hsubdiv.space_eq.subset
  have hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space := hproperS.trans (congrArg frontier hsource.symm)
  exact exists_polyhedralDisk_of_embeddedDisk K hK (Classical.choice (hdisk S hproper)) hSK
    (fun z hz => (hSB hz).1) β hβ hbase hNcomap

theorem moise252_of_normalSystemDiskOfProper
    (hdisk : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (S : NormalSystem E),
      S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
        frontier S.sourceComplex.space → Nonempty (NormalSystem.EmbeddedDisk S)) :
    Moise252 := by
  intro E _ _ _ K hKfin hK _ c hsub γ hnull hess
  exact exists_polyhedralDisk_of_normalSystemDisk (fun S hp => hdisk S hp) K hKfin hK c hsub γ
    hnull hess

theorem moise252_of_moise251PLGeneral (h251 : Moise251PLGeneral) : Moise252 := by
  intro E _ _ _ K hKfin hK _ c hsub γ hnull hess
  exact exists_polyhedralDisk_of_normalSystemDisk (fun S _ => h251 S) K hKfin hK c hsub γ hnull
    hess

theorem normalSystemDisk_of_moise251PL (h251 : Moise251PL) (N : ℕ) :
    ∀ S : NormalSystem (EuclideanSpace ℝ (Fin N)), Nonempty (NormalSystem.EmbeddedDisk S) :=
  fun S => h251 S

theorem moise252_of_moise251PL (h251 : Moise251PL)
    (htransport : Moise251PL → Moise251PLGeneral) : Moise252 :=
  moise252_of_moise251PLGeneral (htransport h251)

end Assembly

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/MoiseChainPL.lean ======
