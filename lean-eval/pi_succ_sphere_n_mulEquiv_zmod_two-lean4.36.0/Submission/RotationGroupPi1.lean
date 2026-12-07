import Mathlib
import Submission.QuatSpin
import Submission.QuatSurj
import Submission.PiLow
import Submission.GroupOfOrderTwo
import Submission.SimplyConnectedCover

/-!
# `π₁(SO(3)) ≅ ℤ/2` via the quaternion double cover

The double cover `spinToSO : SpinOne →* SO(3)` is a quotient covering map with group
`spinToSO.ker ≅ ℤ/2`, and `SpinOne ≃ₜ S³` is simply connected, so
Mathlib's `IsQuotientCoveringMap.fundamentalGroupEquiv` computes the fundamental group.

Main declarations:

* `Submission.spinOneHomeo : SpinOne ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`;
* `Submission.instSimplyConnectedSpinOne : SimplyConnectedSpace SpinOne`;
* `Submission.isQuotientCoveringMap_spinToSO`;
* `Submission.pi1SO3MulEquiv` and the payoff `Submission.pi1_SO3`:
  `π₁(SO(3), 1) ≃* Multiplicative (ZMod 2)`;
* the generator: `Submission.rzPath` (the loop `t ↦ R_z(2πt)` of rotations about the
  `z`-axis) is not nullhomotopic (`Submission.rzPath_nontrivial`), while its square is
  (`Submission.rzPath_sq_nullhomotopic`).
-/

noncomputable section

open Quaternion Metric Topology
open scoped Matrix

namespace Submission

/-! ## `SpinOne` is homeomorphic to `S³ ⊆ ℝ⁴`, hence simply connected -/

/-- The unit quaternions are homeomorphic to the round 3-sphere in `ℝ⁴`. -/
def spinOneHomeo : SpinOne ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Quaternion.linearIsometryEquivTuple.toHomeomorph.subtype fun q => by
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.norm_map]

instance instSimplyConnectedSpinOne : SimplyConnectedSpace SpinOne :=
  haveI : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    sphere_simplyConnected 3 (by norm_num)
  spinOneHomeo.toHomotopyEquiv.simplyConnectedSpace

/-! ## The covering structure -/

theorem isQuotientMap_spinToSO : Topology.IsQuotientMap (⇑spinToSO) :=
  (continuous_spinToSO.isClosedMap).isQuotientMap continuous_spinToSO spinToSO_surjective

theorem ker_carrier_eq : (spinToSO.ker : Set SpinOne) = {1, -1} := by
  ext q
  rw [SetLike.mem_coe, spinToSO_mem_ker_iff]
  simp

/-- The double cover `SpinOne → SO(3)` is a quotient covering map for the deck group
`ker spinToSO = {±1}`. -/
theorem isQuotientCoveringMap_spinToSO :
    IsQuotientCoveringMap (⇑spinToSO) spinToSO.ker := by
  apply isQuotientMap_spinToSO.isQuotientCoveringMap_of_subgroup
  · rw [ker_carrier_eq]
    exact ((Set.finite_singleton (-1 : SpinOne)).insert 1).isDiscrete
  · intro e₁ e₂
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact eq_comm

/-! ## The deck group is `ℤ/2` -/

/-- `-1` as an element of the kernel of `spinToSO`. -/
def negOneKer : spinToSO.ker :=
  ⟨-1, (spinToSO_mem_ker_iff _).mpr (Or.inr rfl)⟩

theorem ker_elem_cases (x : spinToSO.ker) : x = 1 ∨ x = negOneKer := by
  rcases (spinToSO_mem_ker_iff (x : SpinOne)).mp x.2 with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h

theorem one_ne_negOneKer : (1 : spinToSO.ker) ≠ negOneKer := by
  intro h
  have h2 := congr_arg (fun t : spinToSO.ker => (((t : SpinOne) : ℍ)).re) h
  have h3 : (1 : ℝ) = -1 := by
    simpa [negOneKer, show ((-1 : SpinOne) : ℍ) = -(1 : ℍ) from rfl] using h2
  norm_num at h3

/-- The deck transformation group is cyclic of order two. -/
def kerMulEquivZMod2 : spinToSO.ker ≃* Multiplicative (ZMod 2) :=
  (zmodMulEquivOfGenerator
    (g := negOneKer)
    (fun x => by
      rcases ker_elem_cases x with rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _)
    (by
      rw [Nat.card_eq_two_iff]
      refine ⟨1, negOneKer, one_ne_negOneKer, ?_⟩
      rw [Set.eq_univ_iff_forall]
      intro x
      rcases ker_elem_cases x with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl)).symm

/-! ## The payoff: `π₁(SO(3)) ≅ ℤ/2` -/

theorem spinToSO_one_mem_fiber : (1 : SpinOne) ∈ (⇑spinToSO) ⁻¹' {(1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)} := by
  simp [Set.mem_preimage, map_one]

theorem spinToSO_negone_mem_fiber :
    (-1 : SpinOne) ∈ (⇑spinToSO) ⁻¹' {(1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)} := by
  simp [Set.mem_preimage, spinToSO_neg_one]

/-- The simply connected double cover identifies the underlying set of
`π₁(SO(3))` with a two-point fiber.  This cardinality formulation works with
the covering API in the benchmark's pinned Mathlib revision. -/
theorem natCard_fundamentalGroup_SO3 :
    Nat.card
        (FundamentalGroup
          (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1) = 2 := by
  let e : (⇑spinToSO) ⁻¹'
      ({(1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)} : Set _) :=
    ⟨(1 : SpinOne), spinToSO_one_mem_fiber⟩
  calc
    Nat.card
          (FundamentalGroup
            (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1) =
        Nat.card
          ((⇑spinToSO) ⁻¹'
            ({(1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)} : Set _)) := by
      exact Nat.card_congr <| by
        simpa only [map_one] using
          (Submission.SimplyConnectedCover.fundamentalGroupEquivFiber
            isQuotientCoveringMap_spinToSO.isCoveringMap
            (1 : SpinOne))
    _ = Nat.card spinToSO.ker :=
      Nat.card_congr
        (isQuotientCoveringMap_spinToSO.fiberEquivGroup e)
    _ = Nat.card (Multiplicative (ZMod 2)) :=
      Nat.card_congr kerMulEquivZMod2.toEquiv
    _ = 2 := by simp

/-- The fundamental group of `SO(3)` at the identity is `ℤ/2`. -/
def pi1SO3MulEquiv :
    FundamentalGroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1 ≃*
      Multiplicative (ZMod 2) :=
  Classical.choice <|
    Submission.GroupOfOrderTwo.nonempty_mulEquiv_zmod_two_of_natCard_eq_two
      natCard_fundamentalGroup_SO3

/-- `π₁(SO(3), 1) ≃* ℤ/2`. -/
theorem pi1_SO3 :
    Nonempty (FundamentalGroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1 ≃*
      Multiplicative (ZMod 2)) :=
  ⟨pi1SO3MulEquiv⟩

/-- Every element of `π₁(SO(3))` has order dividing two. -/
theorem pi1_SO3_mul_self
    (g : FundamentalGroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1) : g * g = 1 := by
  apply pi1SO3MulEquiv.injective
  rw [map_mul, map_one]
  have h : ∀ x : Multiplicative (ZMod 2), x * x = 1 := by decide
  exact h _

/-! ## The generator: the loop of rotations about the `z`-axis -/

/-- The quaternion `k`, with its type pinned to `ℍ` (raw `⟨_,_,_,_⟩` literals live at
`QuaternionAlgebra ℝ (-1) 0 (-1)`, which confuses unification in compound terms). -/
def quatK : ℍ := ⟨0, 0, 0, 1⟩

@[simp] theorem quatK_re : quatK.re = 0 := rfl
@[simp] theorem quatK_imI : quatK.imI = 0 := rfl
@[simp] theorem quatK_imJ : quatK.imJ = 0 := rfl
@[simp] theorem quatK_imK : quatK.imK = 1 := rfl

/-- The path `t ↦ cos (πt) + sin (πt) k` in the unit quaternions, from `1` to `-1`. -/
def spinPath : Path (1 : SpinOne) (-1 : SpinOne) where
  toFun t := ⟨⟨Real.cos (Real.pi * t), 0, 0, Real.sin (Real.pi * t)⟩,
    mem_sphere_of_normSq (by
      rw [Quaternion.normSq_def']
      norm_num)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h : (fun t : unitInterval => (⟨Real.cos (Real.pi * t), 0, 0,
          Real.sin (Real.pi * t)⟩ : ℍ)) =
        fun t : unitInterval => ((Real.cos (Real.pi * t) : ℝ) : ℍ) +
          ((Real.sin (Real.pi * t) : ℝ) : ℍ) * quatK := by
      funext t
      ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul]
    rw [h]
    have hc : Continuous fun t : unitInterval => Real.cos (Real.pi * t) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
    have hs : Continuous fun t : unitInterval => Real.sin (Real.pi * t) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
    exact ((Quaternion.continuous_coe.comp hc).add
      (((Quaternion.continuous_coe.comp hs)).mul continuous_const))
  source' := Subtype.ext <| by ext <;> simp
  target' := Subtype.ext <| by
    rw [show ((-1 : SpinOne) : ℍ) = -(1 : ℍ) from rfl]
    ext <;> simp [Real.cos_pi, Real.sin_pi]

/-- The rotation about the `z`-axis by angle `θ`. -/
def rzMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

theorem rotMatrix_half (s : ℝ) :
    rotMatrix (⟨Real.cos s, 0, 0, Real.sin s⟩ : ℍ) = rzMatrix (2 * s) := by
  have h1 : Real.cos s ^ 2 - Real.sin s ^ 2 = Real.cos (2 * s) := by
    rw [Real.cos_two_mul]
    linear_combination -Real.sin_sq_add_cos_sq s
  have h2 : 2 * (Real.cos s * Real.sin s) = Real.sin (2 * s) := by
    rw [Real.sin_two_mul]; ring
  have h2' : 2 * (Real.sin s * Real.cos s) = Real.sin (2 * s) := by
    rw [Real.sin_two_mul]; ring
  have h3 : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := by
    linear_combination Real.sin_sq_add_cos_sq s
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrix, rzMatrix] <;>
    linarith [h1, h2, h2', h3]

theorem rzMatrix_mem (θ : ℝ) :
    rzMatrix θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hn : normSq (⟨Real.cos (θ / 2), 0, 0, Real.sin (θ / 2)⟩ : ℍ) = 1 := by
    rw [Quaternion.normSq_def']
    norm_num
  have h := rotMatrix_mem_specialOrthogonalGroup hn
  rwa [rotMatrix_half, show 2 * (θ / 2) = θ by ring] at h

theorem rzMatrix_zero : rzMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rzMatrix, Matrix.one_apply]

theorem rzMatrix_two_pi : rzMatrix (2 * Real.pi) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rzMatrix, Real.cos_two_pi, Real.sin_two_pi, Matrix.one_apply]

/-- The full-turn loop of rotations about the `z`-axis: `t ↦ R_z(2πt)`, a loop at `1`
in `SO(3)`. -/
def rzPath : Path (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1 where
  toFun t := ⟨rzMatrix (2 * Real.pi * t), rzMatrix_mem _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    have hc : Continuous fun t : unitInterval => Real.cos (2 * Real.pi * t) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
    have hs : Continuous fun t : unitInterval => Real.sin (2 * Real.pi * t) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
    fin_cases i <;> fin_cases j <;>
      simp only [rzMatrix, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.head_fin_const, Matrix.of_apply,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    · exact hc
    · exact hs.neg
    · exact continuous_const
    · exact hs
    · exact hc
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  source' := Subtype.ext <| by
    show rzMatrix (2 * Real.pi * ((0 : unitInterval) : ℝ)) = 1
    norm_num [rzMatrix_zero]
  target' := Subtype.ext <| by
    show rzMatrix (2 * Real.pi * ((1 : unitInterval) : ℝ)) = 1
    norm_num [rzMatrix_two_pi]

/-- Under the double cover, `spinPath` is a lift of the loop `rzPath`. -/
theorem map_spinPath_eq_rzPath :
    (spinPath.map continuous_spinToSO).cast (map_one spinToSO).symm spinToSO_neg_one.symm =
      rzPath := by
  apply Path.ext
  funext t
  apply Subtype.ext
  show rotMatrix (⟨Real.cos (Real.pi * t), 0, 0, Real.sin (Real.pi * t)⟩ : ℍ) =
    rzMatrix (2 * Real.pi * t)
  rw [rotMatrix_half, show (2 : ℝ) * (Real.pi * t) = 2 * Real.pi * t by ring]

/-- The monodromy of the `z`-axis loop moves the fiber point `1` to `-1`:
the lift of `rzPath` starting at `1` ends at `-1`. -/
theorem monodromy_rzPath :
    (isQuotientCoveringMap_spinToSO.isCoveringMap).monodromy
        (Path.Homotopic.Quotient.mk rzPath)
        ⟨(1 : SpinOne), spinToSO_one_mem_fiber⟩ =
      ⟨(-1 : SpinOne), spinToSO_negone_mem_fiber⟩ := by
  let cov := isQuotientCoveringMap_spinToSO.isCoveringMap
  let e : (⇑spinToSO) ⁻¹'
      ({(1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)} : Set _) :=
    ⟨(1 : SpinOne), spinToSO_one_mem_fiber⟩
  let e' : (⇑spinToSO) ⁻¹'
      ({(1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)} : Set _) :=
    ⟨(-1 : SpinOne), spinToSO_negone_mem_fiber⟩
  let δ : Path
      (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1 :=
    (spinPath.map continuous_spinToSO).cast
      (map_one spinToSO).symm spinToSO_neg_one.symm
  have hδ : δ = rzPath := map_spinPath_eq_rzPath
  change cov.monodromy (Path.Homotopic.Quotient.mk rzPath) e = e'
  rw [← hδ]
  apply Subtype.ext
  change
    cov.liftPath δ (1 : SpinOne)
        (δ.source.trans e.property.symm) 1 = -1
  have hlift :
      cov.liftPath δ (1 : SpinOne)
          (δ.source.trans e.property.symm) = spinPath.toContinuousMap := by
    symm
    apply (cov.eq_liftPath_iff' (δ.source.trans e.property.symm)).mpr
    constructor
    · rfl
    · exact spinPath.source
  rw [hlift]
  exact spinPath.target

/-- **The generator of `π₁(SO(3))`**: the loop `t ↦ R_z(2πt)` of rotations about the
`z`-axis is homotopically nontrivial. -/
theorem rzPath_nontrivial :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk rzPath) ≠
      (1 : FundamentalGroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1) := by
  intro h
  let cov := isQuotientCoveringMap_spinToSO.isCoveringMap
  let e : (⇑spinToSO) ⁻¹'
      ({(1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)} : Set _) :=
    ⟨(1 : SpinOne), spinToSO_one_mem_fiber⟩
  have h1 : cov.monodromy
      (Path.Homotopic.Quotient.mk rzPath) e = e := by
    have h' := congrArg FundamentalGroup.toPath h
    change
      (Path.Homotopic.Quotient.mk rzPath :
          Path.Homotopic.Quotient
            (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1) =
        Path.Homotopic.Quotient.refl 1 at h'
    rw [h']
    exact congrFun cov.monodromy_refl e
  rw [monodromy_rzPath] at h1
  have h2 := congr_arg (fun t : (⇑spinToSO) ⁻¹' {(1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)} =>
    (((t : SpinOne)) : ℍ).re) h1
  simp [e, show ((-1 : SpinOne) : ℍ) = -(1 : ℍ) from rfl] at h2
  norm_num at h2

/-- The square of the `z`-axis loop is nullhomotopic. -/
theorem rzPath_sq_nullhomotopic : Path.Homotopic (rzPath.trans rzPath) (Path.refl 1) := by
  have h := pi1_SO3_mul_self
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk rzPath))
  change
    FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (rzPath.trans rzPath)) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (Path.refl 1)) at h
  have h' := congrArg FundamentalGroup.toPath h
  change
    Path.Homotopic.Quotient.mk (rzPath.trans rzPath) =
      Path.Homotopic.Quotient.mk (Path.refl 1) at h'
  exact Quotient.exact h'

end Submission
