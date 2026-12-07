import Submission.Lib.HS304TestTopology.ClosePairs
import Submission.Lib.HS304TestTopology.ContractibleBasis

/-!
Adapted from: here:o028

# A product test for homotopy of character classes

The sphere times a closed ball can replace the common-hemisphere test. Its
two maps to the sphere are the first projection and normalized addition.
Small consecutive stages factor through these maps. The test has an actual
contractible open neighborhood basis, without a boundary-chart calculation.
-/

namespace Submission.Lib.HS304TestTopology

open Set Metric

noncomputable abbrev SphereDisk (E : Type*) [NormedAddCommGroup E] :=
  Metric.sphere (0 : E) 1 × Metric.closedBall (0 : E) (1 / 2 : ℝ)

def sphereDiskFst {E : Type*} [NormedAddCommGroup E] :
    C(SphereDisk E, Metric.sphere (0 : E) 1) :=
  ⟨Prod.fst, continuous_fst⟩

def sphereDiskVector {E : Type*} [NormedAddCommGroup E] : C(SphereDisk E, E) :=
  ⟨fun z => (z.1 : E) + (z.2 : E),
    (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)⟩

/-- The addition vector stays within half a unit of the first sphere point. -/
theorem sphereDiskVector_close {E : Type*} [NormedAddCommGroup E] (z : SphereDisk E) :
    ‖sphereDiskVector z - (sphereDiskFst z : E)‖ ≤ 1 / 2 := by
  simpa only [sphereDiskVector, sphereDiskFst, ContinuousMap.coe_mk,
    add_sub_cancel_left] using mem_closedBall_zero_iff.mp z.2.property

theorem sphereDiskVector_ne_zero {E : Type*} [NormedAddCommGroup E] (z : SphereDisk E) :
    sphereDiskVector z ≠ 0 := by
  intro hz
  have h := sphereDiskVector_close z
  rw [hz, zero_sub, norm_neg,
    mem_sphere_zero_iff_norm.mp (sphereDiskFst z).property] at h
  norm_num at h

noncomputable def sphereDiskSnd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C(SphereDisk E, Metric.sphere (0 : E) 1) :=
  Submission.Lib.HS304Averaging.normalizeMap sphereDiskVector sphereDiskVector_ne_zero

/-- The two maps from the product test are homotopic by normalized interpolation. -/
theorem sphereDisk_maps_homotopic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (sphereDiskFst (E := E)).Homotopic sphereDiskSnd := by
  apply ContinuousMap.HomotopicRel.homotopic (S := ∅)
  exact Submission.Lib.HS304Averaging.normalizeMap_homotopyRel
    sphereDiskFst sphereDiskVector
    (fun z => (sphereDiskVector_close z).trans_lt (by norm_num))
    sphereDiskVector_ne_zero ∅ (by simp)

/-- Two sufficiently close sphere maps factor through the product test. -/
noncomputable def sphereDiskPair {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] (f g : C(Y, Metric.sphere (0 : E) 1))
    (hfg : ∀ y, dist (f y) (g y) ≤ 1 / 2) : C(Y, SphereDisk E) where
  toFun y := (f y, ⟨(g y : E) - (f y : E), by
    rw [mem_closedBall_zero_iff]
    simpa only [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hfg y⟩)
  continuous_toFun := f.continuous.prodMk
    (((continuous_subtype_val.comp g.continuous).sub
      (continuous_subtype_val.comp f.continuous)).subtype_mk _)

theorem sphereDiskFst_comp_pair {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] (f g : C(Y, Metric.sphere (0 : E) 1))
    (hfg : ∀ y, dist (f y) (g y) ≤ 1 / 2) :
    sphereDiskFst.comp (sphereDiskPair f g hfg) = f := rfl

theorem sphereDiskSnd_comp_pair {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : C(Y, Metric.sphere (0 : E) 1))
    (hfg : ∀ y, dist (f y) (g y) ≤ 1 / 2) :
    sphereDiskSnd.comp (sphereDiskPair f g hfg) = g := by
  ext y
  have hvec : sphereDiskVector (sphereDiskPair f g hfg y) = (g y : E) := by
    change (f y : E) + ((g y : E) - (f y : E)) = (g y : E)
    abel
  change (‖sphereDiskVector (sphereDiskPair f g hfg y)‖⁻¹ : ℝ) •
    sphereDiskVector (sphereDiskPair f g hfg y) = (g y : E)
  rw [hvec, mem_sphere_zero_iff_norm.mp (g y).property, inv_one, one_smul]

/-- The product test has the actual open contractible neighborhoods used
by integral germ localization. -/
theorem sphereDisk_hasContractibleOpenBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : HasContractibleOpenBasis (SphereDisk E) :=
  sphere_closedBall_hasContractibleOpenBasis (0 : E) (1 / 2)

/-- Its underlying space is compact in finite dimension. -/
theorem sphereDisk_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : IsCompact (univ : Set (SphereDisk E)) :=
  isCompact_univ

/-- Comparing the two maps from all product tests suffices for homotopy
invariance on any compact source. -/
theorem homotopy_invariant_of_disk_tests {Y E A : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : C(Y, Metric.sphere (0 : E) 1) → A)
    (hcompare : ∀ h : C(Y, SphereDisk E),
      v (sphereDiskFst.comp h) = v (sphereDiskSnd.comp h))
    {f g : C(Y, Metric.sphere (0 : E) 1)} (hfg : f.Homotopic g) : v f = v g := by
  obtain ⟨H⟩ := hfg
  obtain ⟨N, hN, s, hs0, hs1, hsclose⟩ :=
    exists_uniform_subdivision H.toContinuousMap (1 / 2) (by norm_num)
  let stage (i : Fin (N + 1)) : C(Y, Metric.sphere (0 : E) 1) := H.curry (s i)
  have hstep (i : Fin N) : v (stage i.castSucc) = v (stage i.succ) := by
    have hnear : ∀ y, dist (stage i.castSucc y) (stage i.succ y) ≤ 1 / 2 :=
      fun y => (hsclose i y).le
    have h := hcompare (sphereDiskPair (stage i.castSucc) (stage i.succ) hnear)
    rw [sphereDiskFst_comp_pair (stage i.castSucc) (stage i.succ) hnear,
      sphereDiskSnd_comp_pair (stage i.castSucc) (stage i.succ) hnear] at h
    exact h
  have hall (i : Fin (N + 1)) : v (stage 0) = v (stage i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i hi => exact hi.trans (hstep i)
  simpa only [stage, hs0, hs1, ContinuousMap.Homotopy.curry_zero,
    ContinuousMap.Homotopy.curry_one] using hall (Fin.last N)

end Submission.Lib.HS304TestTopology
