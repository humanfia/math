import Mathlib
import Submission.AmbientAffineConjugation
import Submission.CanonicalRoundOrbitUnknotting

/-!
# A concrete adjacent swap of canonical round-orbit slots

Canonical round circles lie in the `(0,1)`-plane and their centers are spaced
four units apart on the second coordinate axis.  In positive reduced
dimension there is one spare coordinate.  A half-turn in the `(2,3)`-plane,
localized in a radius-three affine chart about the midpoint of two adjacent
slots, exchanges those two circles while preserving their circle parameter.

This is the local geometric generator needed to realize a nontrivial slot
permutation.  It replaces the false requirement that a sign- and
frame-preserving ledger matching also preserve the arbitrary numerical slot
labels literally.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace CanonicalRoundOrbitAdjacentSlotSwap

abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin (m + 3))

/-! ## A coordinate chart carrying the first plane to the spare plane -/

/-- The coordinate permutation `(0 2)(1 3)`. -/
def coordinatePerm (m : ℕ) (hm : 0 < m) : Equiv.Perm (Fin (m + 3)) :=
  (Equiv.swap (0 : Fin (m + 3)) (⟨2, by omega⟩)).trans
    (Equiv.swap (1 : Fin (m + 3)) (⟨3, by omega⟩))

/-- The linearly isometric coordinate permutation `(0 2)(1 3)`. -/
def coordinateCLE (m : ℕ) (hm : 0 < m) : Ambient m ≃L[ℝ] Ambient m :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (coordinatePerm m hm)).toContinuousLinearEquiv

/-- Fourth coordinate vector, available exactly under `0 < m`. -/
def e₃ (m : ℕ) (hm : 0 < m) : Ambient m :=
  EuclideanSpace.single ⟨3, by omega⟩ 1

theorem coordinatePerm_zero (m : ℕ) (hm : 0 < m) :
    coordinatePerm m hm (0 : Fin (m + 3)) = ⟨2, by omega⟩ := by
  rw [coordinatePerm, Equiv.trans_apply, Equiv.swap_apply_left]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  · intro h
    have hv := congrArg Fin.val h
    norm_num at hv

theorem coordinatePerm_one (m : ℕ) (hm : 0 < m) :
    coordinatePerm m hm (1 : Fin (m + 3)) = ⟨3, by omega⟩ := by
  rw [coordinatePerm, Equiv.trans_apply]
  have h10 : (1 : Fin (m + 3)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  have h12 : (1 : Fin (m + 3)) ≠ ⟨2, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  rw [Equiv.swap_apply_of_ne_of_ne h10 h12, Equiv.swap_apply_left]

theorem coordinatePerm_two (m : ℕ) (hm : 0 < m) :
    coordinatePerm m hm (⟨2, by omega⟩ : Fin (m + 3)) = 0 := by
  rw [coordinatePerm, Equiv.trans_apply, Equiv.swap_apply_right]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  · intro h
    have hv := congrArg Fin.val h
    norm_num at hv

theorem coordinatePerm_three (m : ℕ) (hm : 0 < m) :
    coordinatePerm m hm (⟨3, by omega⟩ : Fin (m + 3)) = 1 := by
  rw [coordinatePerm, Equiv.trans_apply]
  have h30 : (⟨3, by omega⟩ : Fin (m + 3)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  have h32 : (⟨3, by omega⟩ : Fin (m + 3)) ≠ ⟨2, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv
  rw [Equiv.swap_apply_of_ne_of_ne h30 h32, Equiv.swap_apply_right]

theorem coordinateCLE_single (m : ℕ) (hm : 0 < m)
    (i : Fin (m + 3)) (a : ℝ) :
    coordinateCLE m hm (EuclideanSpace.single i a) =
      EuclideanSpace.single (coordinatePerm m hm i) a := by
  exact LinearIsometryEquiv.piLpCongrLeft_single (p := 2) (𝕜 := ℝ)
    (E := ℝ) (coordinatePerm m hm) i a

theorem coordinateCLE_norm (m : ℕ) (hm : 0 < m) (x : Ambient m) :
    ‖coordinateCLE m hm x‖ = ‖x‖ := by
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (coordinatePerm m hm)).norm_map x

theorem coordinateCLE_symm_norm (m : ℕ) (hm : 0 < m) (x : Ambient m) :
    ‖(coordinateCLE m hm).symm x‖ = ‖x‖ := by
  have h := coordinateCLE_norm m hm ((coordinateCLE m hm).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem coordinateCLE_e₀ (m : ℕ) (hm : 0 < m) :
    coordinateCLE m hm (CanonicalRoundOrbit.e₀ (n := m + 2) (by omega)) =
      CanonicalRoundOrbit.e₂ (n := m + 2) (by omega) := by
  simpa [CanonicalRoundOrbit.e₀, CanonicalRoundOrbit.e₂,
    coordinatePerm_zero] using
      coordinateCLE_single m hm (0 : Fin (m + 3)) 1

theorem coordinateCLE_e₁ (m : ℕ) (hm : 0 < m) :
    coordinateCLE m hm (CanonicalRoundOrbit.e₁ (n := m + 2) (by omega)) =
      e₃ m hm := by
  simpa [CanonicalRoundOrbit.e₁, e₃, coordinatePerm_one] using
    coordinateCLE_single m hm (1 : Fin (m + 3)) 1

theorem coordinateCLE_e₂ (m : ℕ) (hm : 0 < m) :
    coordinateCLE m hm (CanonicalRoundOrbit.e₂ (n := m + 2) (by omega)) =
      CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) := by
  simpa [CanonicalRoundOrbit.e₀, CanonicalRoundOrbit.e₂,
    coordinatePerm_two] using
      coordinateCLE_single m hm (⟨2, by omega⟩ : Fin (m + 3)) 1

theorem coordinateCLE_e₃ (m : ℕ) (hm : 0 < m) :
    coordinateCLE m hm (e₃ m hm) =
      CanonicalRoundOrbit.e₁ (n := m + 2) (by omega) := by
  simpa [CanonicalRoundOrbit.e₁, e₃, coordinatePerm_three] using
    coordinateCLE_single m hm (⟨3, by omega⟩ : Fin (m + 3)) 1

/-! ## Radius and half-turn calculations in the chart -/

theorem localRadialSq_eq_norm_sq (m : ℕ) (x : Ambient m) :
    SmoothAmbientIsotopy.localRadialSq (m := m + 1) x = ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by
    rw [EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖x i‖)]
    simp only [Real.norm_eq_abs, sq_abs]
  have hsum : (∑ i : Fin (m + 3), (x i) ^ 2) =
      x 0 ^ 2 + x 1 ^ 2 +
        ∑ i : Fin (m + 1), x i.succ.succ ^ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one]
    ring
  rw [hnorm, hsum]
  unfold SmoothAmbientIsotopy.localRadialSq
  rfl

theorem axisCircle_norm_sq (m : ℕ) (hm : 0 < m)
    (a c s : ℝ) (hunit : c ^ 2 + s ^ 2 = 1) :
    ‖c • CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) +
        s • CanonicalRoundOrbit.e₁ (n := m + 2) (by omega) +
        a • CanonicalRoundOrbit.e₂ (n := m + 2) (by omega)‖ ^ 2 =
      1 + a ^ 2 := by
  rw [← localRadialSq_eq_norm_sq m]
  unfold SmoothAmbientIsotopy.localRadialSq
  simp [CanonicalRoundOrbit.e₀, CanonicalRoundOrbit.e₁,
    CanonicalRoundOrbit.e₂, hunit]
  have h1 : ∀ i : Fin (m + 1),
      i.succ.succ ≠ (1 : Fin (m + 3)) := by
    intro i h
    have hv := congrArg Fin.val h
    simp at hv
  have h2 : ∀ i : Fin (m + 1),
      i.succ.succ = (⟨2, by omega⟩ : Fin (m + 3)) ↔ i = 0 := by
    intro i
    constructor
    · intro h
      apply Fin.ext
      have hv := congrArg Fin.val h
      simp at hv ⊢
      omega
    · intro h
      subst i
      apply Fin.ext
      simp
  simp_rw [ite_eq_right (h1 _), h2]
  simp

theorem rotate_pi_axisCircle (m : ℕ) (hm : 0 < m) (a c s : ℝ) :
    SO2FrameGauge.rotate Real.pi
      (a • CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) +
        c • CanonicalRoundOrbit.e₂ (n := m + 2) (by omega) +
        s • e₃ m hm) =
      (-a) • CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) +
        c • CanonicalRoundOrbit.e₂ (n := m + 2) (by omega) +
        s • e₃ m hm := by
  ext j
  by_cases hj0 : j = 0
  · subst j
    simp [CanonicalRoundOrbit.e₀, CanonicalRoundOrbit.e₂, e₃,
      SO2FrameGauge.rotate_apply_zero, Real.cos_pi, Real.sin_pi]
  · by_cases hj1 : j = 1
    · subst j
      simp [CanonicalRoundOrbit.e₀, CanonicalRoundOrbit.e₂, e₃,
        SO2FrameGauge.rotate_apply_one, Real.cos_pi, Real.sin_pi]
    · rw [SO2FrameGauge.rotate_apply_other _ _ hj0 hj1]
      simp [CanonicalRoundOrbit.e₀, hj0]

/-- Radius-three chart carrying the rotating first plane to coordinates
`(2,3)`. -/
def swapChart (m : ℕ) (hm : 0 < m) : Ambient m ≃L[ℝ] Ambient m :=
  (coordinateCLE m hm).trans
    (SmoothAmbientIsotopy.dilationCLE 3 (by norm_num))

theorem swapChart_symm_apply (m : ℕ) (hm : 0 < m) (x : Ambient m) :
    (swapChart m hm).symm x = (coordinateCLE m hm).symm
      ((SmoothAmbientIsotopy.dilationCLE 3 (by norm_num)).symm x) := rfl

theorem swapChart_circle_mem_inner (m : ℕ) (hm : 0 < m)
    (a c s : ℝ) (ha : a ^ 2 = 4) (hunit : c ^ 2 + s ^ 2 = 1) :
    SmoothAmbientIsotopy.localRadialSq (m := m + 1)
      ((swapChart m hm).symm
        (c • CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) +
          s • CanonicalRoundOrbit.e₁ (n := m + 2) (by omega) +
          a • CanonicalRoundOrbit.e₂ (n := m + 2) (by omega))) ≤ 1 := by
  rw [localRadialSq_eq_norm_sq, swapChart_symm_apply,
    coordinateCLE_symm_norm,
    SmoothAmbientIsotopy.dilationCLE_symm_apply, norm_smul,
    Real.norm_eq_abs, abs_inv]
  have hv := axisCircle_norm_sq m hm a c s hunit
  rw [ha] at hv
  norm_num at hv ⊢
  nlinarith

/-- A unit-circle point whose center-axis offset has square at least `18`
lies outside the support of the radius-three chart. -/
theorem swapChart_circle_mem_outer (m : ℕ) (hm : 0 < m)
    (a c s : ℝ) (ha : 18 ≤ a ^ 2) (hunit : c ^ 2 + s ^ 2 = 1) :
    2 ≤ SmoothAmbientIsotopy.localRadialSq (m := m + 1)
      ((swapChart m hm).symm
        (c • CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) +
          s • CanonicalRoundOrbit.e₁ (n := m + 2) (by omega) +
          a • CanonicalRoundOrbit.e₂ (n := m + 2) (by omega))) := by
  rw [localRadialSq_eq_norm_sq, swapChart_symm_apply,
    coordinateCLE_symm_norm,
    SmoothAmbientIsotopy.dilationCLE_symm_apply, norm_smul,
    Real.norm_eq_abs, abs_inv]
  have hv := axisCircle_norm_sq m hm a c s hunit
  norm_num at hv ⊢
  nlinarith

theorem swapChart_rotate_pi (m : ℕ) (hm : 0 < m) (a c s : ℝ) :
    swapChart m hm (SO2FrameGauge.rotate Real.pi
      ((swapChart m hm).symm
        (c • CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) +
          s • CanonicalRoundOrbit.e₁ (n := m + 2) (by omega) +
          a • CanonicalRoundOrbit.e₂ (n := m + 2) (by omega)))) =
      c • CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) +
        s • CanonicalRoundOrbit.e₁ (n := m + 2) (by omega) +
        (-a) • CanonicalRoundOrbit.e₂ (n := m + 2) (by omega) := by
  rw [swapChart_symm_apply]
  simp only [swapChart, ContinuousLinearEquiv.trans_apply,
    map_add, map_smul, SmoothAmbientIsotopy.dilationCLE_apply,
    SmoothAmbientIsotopy.dilationCLE_symm_apply]
  rw [show (coordinateCLE m hm).symm
      (CanonicalRoundOrbit.e₀ (n := m + 2) (by omega)) =
        CanonicalRoundOrbit.e₂ (n := m + 2) (by omega) by
      rw [← coordinateCLE_e₂ m hm,
        ContinuousLinearEquiv.symm_apply_apply]]
  rw [show (coordinateCLE m hm).symm
      (CanonicalRoundOrbit.e₁ (n := m + 2) (by omega)) = e₃ m hm by
      rw [← coordinateCLE_e₃ m hm,
        ContinuousLinearEquiv.symm_apply_apply]]
  rw [show (coordinateCLE m hm).symm
      (CanonicalRoundOrbit.e₂ (n := m + 2) (by omega)) =
        CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) by
      rw [← coordinateCLE_e₀ m hm,
        ContinuousLinearEquiv.symm_apply_apply]]
  rw [show (3 : ℝ)⁻¹ = 1 / 3 by norm_num]
  rw [show c • (1 / 3 : ℝ) •
          CanonicalRoundOrbit.e₂ (n := m + 2) (by omega) +
        s • (1 / 3 : ℝ) • e₃ m hm +
        a • (1 / 3 : ℝ) •
          CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) =
      (a / 3) • CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) +
        (c / 3) • CanonicalRoundOrbit.e₂ (n := m + 2) (by omega) +
        (s / 3) • e₃ m hm by module]
  rw [rotate_pi_axisCircle m hm (a / 3) (c / 3) (s / 3)]
  simp only [map_add, map_smul]
  rw [coordinateCLE_e₀, coordinateCLE_e₂, coordinateCLE_e₃]
  module

/-! ## The adjacent slot move -/

variable {m : ℕ} {X : FramedLevelSet (m + 2)}

/-- A point on numerical canonical slot `k`, with arbitrary unit-circle
Cartesian coordinates. -/
def slotPoint (X : FramedLevelSet (m + 2)) (k : ℕ) (c s : ℝ) : Ambient m :=
  (X.fiberBoundingRadius + 3 + 4 * k : ℝ) •
      CanonicalRoundOrbit.e₂ (n := m + 2) (by omega) +
    c • CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) +
    s • CanonicalRoundOrbit.e₁ (n := m + 2) (by omega)

/-- Midpoint of numerical slots `k` and `k+1`. -/
def midpoint (X : FramedLevelSet (m + 2)) (k : ℕ) : Ambient m :=
  (X.fiberBoundingRadius + 3 + 4 * k + 2 : ℝ) •
    CanonicalRoundOrbit.e₂ (n := m + 2) (by omega)

/-- Local half-turn which exchanges numerical slots `k` and `k+1`. -/
def adjacentMove (X : FramedLevelSet (m + 2)) (hm : 0 < m) (k : ℕ) :
    SmoothAmbientIsotopy (m + 2) :=
  SmoothAmbientIsotopy.affineLocalizedPlaneRotation
    Real.pi (swapChart m hm) (midpoint X k)

theorem slotPoint_sub_midpoint_left (X : FramedLevelSet (m + 2))
    (k : ℕ) (c s : ℝ) :
    slotPoint X k c s - midpoint X k =
      c • CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) +
        s • CanonicalRoundOrbit.e₁ (n := m + 2) (by omega) +
        (-2 : ℝ) • CanonicalRoundOrbit.e₂ (n := m + 2) (by omega) := by
  unfold slotPoint midpoint
  module

theorem slotPoint_sub_midpoint_right (X : FramedLevelSet (m + 2))
    (k : ℕ) (c s : ℝ) :
    slotPoint X (k + 1) c s - midpoint X k =
      c • CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) +
        s • CanonicalRoundOrbit.e₁ (n := m + 2) (by omega) +
        (2 : ℝ) • CanonicalRoundOrbit.e₂ (n := m + 2) (by omega) := by
  unfold slotPoint midpoint
  module

theorem slotPoint_sub_midpoint (X : FramedLevelSet (m + 2))
    (k l : ℕ) (c s : ℝ) :
    slotPoint X l c s - midpoint X k =
      c • CanonicalRoundOrbit.e₀ (n := m + 2) (by omega) +
        s • CanonicalRoundOrbit.e₁ (n := m + 2) (by omega) +
        (4 * (l : ℝ) - 4 * (k : ℝ) - 2) •
          CanonicalRoundOrbit.e₂ (n := m + 2) (by omega) := by
  unfold slotPoint midpoint
  module

theorem adjacentMove_slotPoint_left (X : FramedLevelSet (m + 2))
    (hm : 0 < m) (k : ℕ) (c s : ℝ) (hunit : c ^ 2 + s ^ 2 = 1) :
    (adjacentMove X hm k).forward 1 (slotPoint X k c s) =
      slotPoint X (k + 1) c s := by
  rw [adjacentMove,
    SmoothAmbientIsotopy.affineLocalizedPlaneRotation_endpoint_of_le_one]
  · rw [slotPoint_sub_midpoint_left,
      swapChart_rotate_pi m hm (-2) c s]
    unfold slotPoint midpoint
    module
  · rw [slotPoint_sub_midpoint_left]
    exact swapChart_circle_mem_inner m hm (-2) c s (by norm_num) hunit

theorem adjacentMove_slotPoint_right (X : FramedLevelSet (m + 2))
    (hm : 0 < m) (k : ℕ) (c s : ℝ) (hunit : c ^ 2 + s ^ 2 = 1) :
    (adjacentMove X hm k).forward 1 (slotPoint X (k + 1) c s) =
      slotPoint X k c s := by
  rw [adjacentMove,
    SmoothAmbientIsotopy.affineLocalizedPlaneRotation_endpoint_of_le_one]
  · rw [slotPoint_sub_midpoint_right,
      swapChart_rotate_pi m hm 2 c s]
    unfold slotPoint midpoint
    module
  · rw [slotPoint_sub_midpoint_right]
    exact swapChart_circle_mem_inner m hm 2 c s (by norm_num) hunit

/-- The adjacent swap is stationary on every slot strictly to the left of the
two exchanged slots. -/
theorem adjacentMove_slotPoint_fixed_of_left
    (X : FramedLevelSet (m + 2)) (hm : 0 < m)
    (k l : ℕ) (hl : l + 1 ≤ k) (c s : ℝ)
    (hunit : c ^ 2 + s ^ 2 = 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (adjacentMove X hm k).forward t (slotPoint X l c s) =
      slotPoint X l c s := by
  apply (SmoothAmbientIsotopy.affineLocalizedPlaneRotation_fixedOn
    (m := m + 1) Real.pi (swapChart m hm) (midpoint X k))
      t ht (slotPoint X l c s)
  change 2 ≤ SmoothAmbientIsotopy.localRadialSq
    ((swapChart m hm).symm (slotPoint X l c s - midpoint X k))
  rw [slotPoint_sub_midpoint]
  apply swapChart_circle_mem_outer m hm _ c s _ hunit
  have hlR : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hl
  nlinarith [sq_nonneg (4 * (l : ℝ) - 4 * (k : ℝ) - 2 + 6)]

/-- The adjacent swap is stationary on every slot strictly to the right of
the two exchanged slots. -/
theorem adjacentMove_slotPoint_fixed_of_right
    (X : FramedLevelSet (m + 2)) (hm : 0 < m)
    (k l : ℕ) (hl : k + 2 ≤ l) (c s : ℝ)
    (hunit : c ^ 2 + s ^ 2 = 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (adjacentMove X hm k).forward t (slotPoint X l c s) =
      slotPoint X l c s := by
  apply (SmoothAmbientIsotopy.affineLocalizedPlaneRotation_fixedOn
    (m := m + 1) Real.pi (swapChart m hm) (midpoint X k))
      t ht (slotPoint X l c s)
  change 2 ≤ SmoothAmbientIsotopy.localRadialSq
    ((swapChart m hm).symm (slotPoint X l c s - midpoint X k))
  rw [slotPoint_sub_midpoint]
  apply swapChart_circle_mem_outer m hm _ c s _ hunit
  have hlR : (k : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast hl
  nlinarith [sq_nonneg (4 * (l : ℝ) - 4 * (k : ℝ) - 2 - 6)]

private theorem addCircleCartesian_sq (a : AddCircle (1 : ℝ)) :
    (addCircleCartesian a).1 ^ 2 + (addCircleCartesian a).2 ^ 2 = 1 := by
  let z : ℂ := (AddCircle.homeomorphCircle one_ne_zero a : Circle)
  have hz : ‖z‖ = 1 := by
    simpa [z, Submonoid.unitSphere] using
      (AddCircle.homeomorphCircle one_ne_zero a : Circle).property
  have hs := Complex.sq_norm z
  rw [hz, one_pow, Complex.normSq_apply] at hs
  simp [addCircleCartesian, z, pow_two, hs]

theorem circlePoint_eq_slotPoint (V : TamedField X)
    (O : V.OrbitIndex) (a : AddCircle (1 : ℝ)) :
    CanonicalRoundOrbit.circlePoint V (by omega) O a =
      slotPoint X (V.orbitSlot O) (addCircleCartesian a).1
        (addCircleCartesian a).2 := by
  rfl

/-- The adjacent move sends a component in slot `k` exactly to a component in
slot `k+1`, preserving its circle parameter. -/
theorem adjacentMove_circlePoint_left (V : TamedField X) (hm : 0 < m)
    (k : ℕ) (O P : V.OrbitIndex)
    (hO : (V.orbitSlot O : ℕ) = k)
    (hP : (V.orbitSlot P : ℕ) = k + 1)
    (a : AddCircle (1 : ℝ)) :
    (adjacentMove X hm k).forward 1
        (CanonicalRoundOrbit.circlePoint V (by omega) O a) =
      CanonicalRoundOrbit.circlePoint V (by omega) P a := by
  rw [circlePoint_eq_slotPoint, circlePoint_eq_slotPoint, hO, hP]
  exact adjacentMove_slotPoint_left X hm k _ _ (addCircleCartesian_sq a)

/-- The same move sends the right adjacent component back to the left slot. -/
theorem adjacentMove_circlePoint_right (V : TamedField X) (hm : 0 < m)
    (k : ℕ) (O P : V.OrbitIndex)
    (hO : (V.orbitSlot O : ℕ) = k)
    (hP : (V.orbitSlot P : ℕ) = k + 1)
    (a : AddCircle (1 : ℝ)) :
    (adjacentMove X hm k).forward 1
        (CanonicalRoundOrbit.circlePoint V (by omega) P a) =
      CanonicalRoundOrbit.circlePoint V (by omega) O a := by
  rw [circlePoint_eq_slotPoint, circlePoint_eq_slotPoint, hO, hP]
  exact adjacentMove_slotPoint_right X hm k _ _ (addCircleCartesian_sq a)

/-- Every canonical component outside the two adjacent numerical slots is
fixed pointwise throughout the local isotopy. -/
theorem adjacentMove_fixedOn_target_of_slot_ne
    (V : TamedField X) (hm : 0 < m) (k : ℕ) (Q : V.OrbitIndex)
    (hQleft : (V.orbitSlot Q : ℕ) ≠ k)
    (hQright : (V.orbitSlot Q : ℕ) ≠ k + 1) :
    (adjacentMove X hm k).FixedOn
      (CanonicalRoundOrbit.target V (by omega) Q) := by
  intro t ht x hx
  obtain ⟨a, rfl⟩ := hx
  rw [circlePoint_eq_slotPoint]
  have hcases : (V.orbitSlot Q : ℕ) + 1 ≤ k ∨
      k + 2 ≤ (V.orbitSlot Q : ℕ) := by
    omega
  rcases hcases with hleft | hright
  · exact adjacentMove_slotPoint_fixed_of_left X hm k
      (V.orbitSlot Q) hleft _ _ (addCircleCartesian_sq a) t ht
  · exact adjacentMove_slotPoint_fixed_of_right X hm k
      (V.orbitSlot Q) hright _ _ (addCircleCartesian_sq a) t ht

/-- Set-level form: the local half-turn exchanges the left adjacent canonical
circle with the right one. -/
theorem adjacentMove_target_left (V : TamedField X) (hm : 0 < m)
    (k : ℕ) (O P : V.OrbitIndex)
    (hO : (V.orbitSlot O : ℕ) = k)
    (hP : (V.orbitSlot P : ℕ) = k + 1) :
    (adjacentMove X hm k).forward 1 ''
        CanonicalRoundOrbit.target V (by omega) O =
      CanonicalRoundOrbit.target V (by omega) P := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (adjacentMove_circlePoint_left V hm k O P hO hP a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨CanonicalRoundOrbit.circlePoint V (by omega) O a,
      ⟨a, rfl⟩, adjacentMove_circlePoint_left V hm k O P hO hP a⟩

/-- Set-level reverse exchange of the right adjacent canonical circle. -/
theorem adjacentMove_target_right (V : TamedField X) (hm : 0 < m)
    (k : ℕ) (O P : V.OrbitIndex)
    (hO : (V.orbitSlot O : ℕ) = k)
    (hP : (V.orbitSlot P : ℕ) = k + 1) :
    (adjacentMove X hm k).forward 1 ''
        CanonicalRoundOrbit.target V (by omega) P =
      CanonicalRoundOrbit.target V (by omega) O := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (adjacentMove_circlePoint_right V hm k O P hO hP a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨CanonicalRoundOrbit.circlePoint V (by omega) P a,
      ⟨a, rfl⟩, adjacentMove_circlePoint_right V hm k O P hO hP a⟩

end CanonicalRoundOrbitAdjacentSlotSwap
end Submission
