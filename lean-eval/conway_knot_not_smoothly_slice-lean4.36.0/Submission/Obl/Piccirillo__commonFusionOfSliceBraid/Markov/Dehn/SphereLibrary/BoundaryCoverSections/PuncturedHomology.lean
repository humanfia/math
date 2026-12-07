-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/BoundaryCoverSections/PuncturedHomology.lean.
-- Adapted from: here:o022
module
public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology3
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.TerminalRadial
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.ExcisionBasic
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.FillingChains
import all Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.LocalFillingAlgebra

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology

section
open CategoryTheory Mathoverflow1973 Set Function
namespace Newman.Cyclic.Relative
variable {X : Type} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.homology_zero_subsingleton, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:51-67, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- If the inclusion of `U` is surjective on `H₀`, then `H₀(X, U) = 0`. -/
theorem homology_zero_subsingleton (U : Set X)
    (h : Surjective (SingularMayerVietoris.singularHomologyMap (subtypeMap U) 0)) :
    Subsingleton (homology U 0) := by
  have hsurj : Surjective (toRelative U 0) :=
    SingularMayerVietoris.homologyLinearMap_second_zero_surjective (sequence_shortExact U)
  have hzero : ∀ c, toRelative U 0 c = 0 := by
    intro c
    have hc : c ∈ LinearMap.ker (toRelative U 0) := by
      rw [toRelative_ker]
      exact LinearMap.mem_range.mpr (h c)
    exact hc
  constructor
  intro a b
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  rw [hzero, hzero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.homology_one_subsingleton, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:69-91, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- If `X` is contractible and the inclusion of `U` is injective on `H₀`, then
`H₁(X, U) = 0`. -/
theorem homology_one_subsingleton [ContractibleSpace X] (U : Set X)
    (h : Injective (SingularMayerVietoris.singularHomologyMap (subtypeMap U) 0)) :
    Subsingleton (homology U 1) := by
  have hX := PeriodTorusHigherHomology.contractible_homology_subsingleton X 1 one_ne_zero
  have hz : ∀ a : homology U 1, a = 0 := by
    intro a
    have h1 : boundary U 0 a = 0 := by
      have hmem : boundary U 0 a ∈
          LinearMap.ker (SingularMayerVietoris.singularHomologyMap (subtypeMap U) 0) := by
        rw [← boundary_range]
        exact LinearMap.mem_range_self _ a
      rw [LinearMap.mem_ker] at hmem
      exact h (hmem.trans (map_zero _).symm)
    have h2 : a ∈ LinearMap.range (toRelative U (0 + 1)) := by
      rw [toRelative_range]
      exact h1
    obtain ⟨b, rfl⟩ := h2
    rw [Subsingleton.elim b 0, map_zero]
  constructor
  intro a b
  rw [hz a, hz b]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.subtypeMap_zero_bijective, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:93-103, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- For a path-connected subspace of a path-connected space, the inclusion is bijective on
`H₀`. -/
theorem subtypeMap_zero_bijective [PathConnectedSpace X] (U : Set X) [PathConnectedSpace U] :
    Bijective (SingularMayerVietoris.singularHomologyMap (subtypeMap U) 0) := by
  rw [← (PeriodTorusHigherHomology.connectedHomologyZeroEquiv X).bijective.of_comp_iff']
  have h : (PeriodTorusHigherHomology.connectedHomologyZeroEquiv X) ∘
      (SingularMayerVietoris.singularHomologyMap (subtypeMap U) 0) =
      PeriodTorusHigherHomology.connectedHomologyZeroEquiv U :=
    funext (PeriodTorusHigherHomology.connectedHomologyZeroEquiv_natural (subtypeMap U))
  rw [h]
  exact LinearEquiv.bijective _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.homology_low_subsingleton, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:105-113, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- Relative homology of a contractible space vanishes in degrees `0` and `1` when the
inclusion of the subspace is bijective on `H₀`. -/
theorem homology_low_subsingleton [ContractibleSpace X] (U : Set X)
    (h : Bijective (SingularMayerVietoris.singularHomologyMap (subtypeMap U) 0)) {n : ℕ}
    (hn : n ≤ 1) : Subsingleton (homology U n) := by
  rcases n with _ | _ | n
  · exact homology_zero_subsingleton U h.2
  · exact homology_one_subsingleton U h.1
  · omega

end Newman.Cyclic.Relative
end

section
open CategoryTheory Mathoverflow1973 Set Function
namespace Newman.Cyclic.Relative

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.norm_sub_pos_of_mem_compl, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:121-123, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
private theorem norm_sub_pos_of_mem_compl {E : Type} [NormedAddCommGroup E] {x : E}
    (y : ({x}ᶜ : Set E)) : 0 < ‖(y : E) - x‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr y.2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.radialCoeff, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:125-129, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- The coefficient of the straight-line blend at time `t` between the identity and the radial
projection to the sphere of radius `R` about `x`. -/
private def radialCoeff {E : Type} [NormedAddCommGroup E] (x : E) (R : ℝ) (t : ℝ) (y : E) :
    ℝ :=
  (1 - t) + t * (R / ‖y - x‖)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.radialCoeff_pos, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:131-139, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
private theorem radialCoeff_pos {E : Type} [NormedAddCommGroup E] {x : E} {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : E} (hy : y ≠ x) : 0 < radialCoeff x R t y := by
  have hd : 0 < R / ‖y - x‖ := div_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  unfold radialCoeff
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]
    linarith
  · have := mul_nonneg ht.1 hd.le
    linarith

end Newman.Cyclic.Relative
end

section
open CategoryTheory Mathoverflow1973 Set Function
namespace Newman.Cyclic.Relative
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.radialBlend_ne, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:143-150, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
private theorem radialBlend_ne {x : E} {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {y : E} (hy : y ≠ x) : x + radialCoeff x R t y • (y - x) ≠ x := by
  intro h
  have h' : radialCoeff x R t y • (y - x) = 0 := by
    simpa using h
  rcases smul_eq_zero.mp h' with h0 | h0
  · exact (radialCoeff_pos hR ht hy).ne' h0
  · exact hy (sub_eq_zero.mp h0)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.radialBlend_not_mem, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:152-184, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- The blend never enters a convex set `K ∋ x` lying in the open ball of radius `R` about `x`,
when it starts outside `K`: if the blend coefficient is at least one, the starting point lies
on the segment from `x` to the blended point; otherwise the blended point is at distance at
least `R` from `x`. -/
private theorem radialBlend_not_mem {K : Set E} (hK : Convex ℝ K) {x : E} (hx : x ∈ K) {R : ℝ}
    (hKR : K ⊆ Metric.ball x R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : E} (hy : y ∉ K) :
    x + radialCoeff x R t y • (y - x) ∉ K := by
  intro hz
  have hyx : y ≠ x := fun h => hy (h ▸ hx)
  have hd : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hR : 0 < R := by
    have h := hKR hx
    rwa [Metric.mem_ball, dist_self] at h
  have hc := radialCoeff_pos hR ht hyx
  by_cases hdR : ‖y - x‖ < R
  · have hc1 : 1 ≤ radialCoeff x R t y := by
      have h1 : 1 < R / ‖y - x‖ := (one_lt_div hd).mpr hdR
      unfold radialCoeff
      nlinarith [ht.1]
    apply hy
    have hmem := hK.add_smul_sub_mem hx hz (t := (radialCoeff x R t y)⁻¹)
      ⟨inv_nonneg.mpr hc.le, inv_le_one_of_one_le₀ hc1⟩
    convert hmem using 1
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, add_sub_cancel]
  · have hRd : R ≤ ‖y - x‖ := not_lt.mp hdR
    have hzR := hKR hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc] at hzR
    have heq : radialCoeff x R t y * ‖y - x‖ = (1 - t) * ‖y - x‖ + t * R := by
      unfold radialCoeff
      field_simp
    have : (1 - t) * R ≤ (1 - t) * ‖y - x‖ := mul_le_mul_of_nonneg_left hRd (by linarith [ht.2])
    linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.continuous_radialBlend, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:186-196, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
private theorem continuous_radialBlend (x : E) (R : ℝ) :
    Continuous (fun q : unitInterval × ({x}ᶜ : Set E) =>
      x + radialCoeff x R (q.1 : ℝ) (q.2 : E) • ((q.2 : E) - x)) := by
  have ht : Continuous (fun q : unitInterval × ({x}ᶜ : Set E) => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun q : unitInterval × ({x}ᶜ : Set E) => (q.2 : E) - x) :=
    (continuous_subtype_val.comp continuous_snd).sub continuous_const
  refine continuous_const.add (Continuous.smul ?_ hy)
  unfold radialCoeff
  exact (continuous_const.sub ht).add (ht.mul (continuous_const.div hy.norm
    (fun q => (norm_sub_pos_of_mem_compl q.2).ne')))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.radialRetract_not_mem, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:198-212, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- The end of the blend lies on the sphere of radius `R` about `x`, so it avoids every set
inside the open ball of radius `R`. -/
private theorem radialRetract_not_mem {K : Set E} {x : E} {R : ℝ}
    (hKR : K ⊆ Metric.ball x R) {y : E} (hy : y ≠ x) :
    x + radialCoeff x R 1 y • (y - x) ∉ K := by
  intro hz
  have h := hKR hz
  have hd : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] at h
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) h
  have hc : radialCoeff x R 1 y = R / ‖y - x‖ := by
    unfold radialCoeff
    ring
  rw [norm_smul, Real.norm_eq_abs, hc, abs_of_pos (div_pos hR hd), div_mul_cancel₀ _ hd.ne'] at h
  exact lt_irrefl _ h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.radialRetract, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:214-222, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- Radial projection of the punctured space onto the sphere of radius `R` about `x`, landing
outside every `K` inside the open ball of radius `R`. -/
private def radialRetract {K : Set E} {x : E} {R : ℝ} (hKR : K ⊆ Metric.ball x R) :
    C(({x}ᶜ : Set E), (Kᶜ : Set E)) where
  toFun y := ⟨x + radialCoeff x R 1 (y : E) • ((y : E) - x), radialRetract_not_mem hKR y.2⟩
  continuous_toFun :=
    ((continuous_radialBlend x R).comp
      ((continuous_const : Continuous fun _ : ({x}ᶜ : Set E) => (1 : unitInterval)).prodMk
        continuous_id)).subtype_mk _

end Newman.Cyclic.Relative
end

section
open CategoryTheory Mathoverflow1973 Set Function
namespace Newman.Cyclic.Relative
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set E} {x : E} {R : ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.radialHomotopyPunctured, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:226-239, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- The radial deformation of the punctured space onto the sphere of radius `R`. -/
private def radialHomotopyPunctured (hR : 0 < R) (hKR : K ⊆ Metric.ball x R)
    (hf : MapsTo (ContinuousMap.id E) Kᶜ {x}ᶜ) :
    (ContinuousMap.id ({x}ᶜ : Set E)).Homotopy
      ((restrict (ContinuousMap.id E) Kᶜ {x}ᶜ hf).comp (radialRetract hKR)) where
  toFun q := ⟨x + radialCoeff x R (q.1 : ℝ) (q.2 : E) • ((q.2 : E) - x),
    radialBlend_ne hR q.1.2 q.2.2⟩
  continuous_toFun := (continuous_radialBlend x R).subtype_mk _
  map_zero_left y := by
    apply Subtype.ext
    simp [radialCoeff]
  map_one_left y := by
    apply Subtype.ext
    simp [radialRetract, restrict]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.radialHomotopyCompl, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:241-255, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- The same radial deformation, which preserves the complement of a convex `K ∋ x`. -/
private def radialHomotopyCompl (hK : Convex ℝ K) (hx : x ∈ K) (hKR : K ⊆ Metric.ball x R)
    (hf : MapsTo (ContinuousMap.id E) Kᶜ {x}ᶜ) :
    (ContinuousMap.id (Kᶜ : Set E)).Homotopy
      ((radialRetract hKR).comp (restrict (ContinuousMap.id E) Kᶜ {x}ᶜ hf)) where
  toFun q := ⟨x + radialCoeff x R (q.1 : ℝ) (q.2 : E) • ((q.2 : E) - x),
    radialBlend_not_mem hK hx hKR q.1.2 q.2.2⟩
  continuous_toFun := ((continuous_radialBlend x R).comp
    (continuous_id.prodMap (restrict (ContinuousMap.id E) Kᶜ {x}ᶜ hf).continuous)).subtype_mk _
  map_zero_left y := by
    apply Subtype.ext
    simp [radialCoeff]
  map_one_left y := by
    apply Subtype.ext
    simp [radialRetract, restrict]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.compl_inclusion_bijective, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:257-266, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- For a bounded convex `K ∋ x`, the inclusion `Kᶜ → {x}ᶜ` is a homotopy equivalence, hence
bijective on singular homology. -/
theorem compl_inclusion_bijective (hK : Convex ℝ K) (hKb : Bornology.IsBounded K) (hx : x ∈ K)
    (hf : MapsTo (ContinuousMap.id E) Kᶜ {x}ᶜ) (n : ℕ) :
    Bijective (SingularMayerVietoris.singularHomologyMap
      (restrict (ContinuousMap.id E) Kᶜ {x}ᶜ hf) n) := by
  obtain ⟨R, hR, hKR⟩ := hKb.subset_ball_lt 0 x
  exact (PeriodTorusHigherHomology.homotopyInverseHomologyEquiv _ (radialRetract hKR)
    ⟨(radialHomotopyCompl hK hx hKR hf).symm⟩ ⟨(radialHomotopyPunctured hR hKR hf).symm⟩
    n).bijective

end Newman.Cyclic.Relative
end

section
open CategoryTheory Mathoverflow1973 Set Function
namespace Newman.Cyclic.Relative

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.compl_singleton_pathConnectedSpace, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:270-277, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- Three-space minus a point is path-connected. -/
theorem compl_singleton_pathConnectedSpace (x : EuclideanSpace ℝ (Fin 3)) :
    PathConnectedSpace ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank h x)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.point_subtypeMap_zero_bijective, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:279-283, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
theorem point_subtypeMap_zero_bijective (x : EuclideanSpace ℝ (Fin 3)) :
    Bijective (SingularMayerVietoris.singularHomologyMap
      (subtypeMap ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) 0) := by
  have := compl_singleton_pathConnectedSpace x
  exact subtypeMap_zero_bijective _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.point_homology_subsingleton, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:285-300, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- Local homology of three-space vanishes outside degree three. -/
theorem point_homology_subsingleton (x : EuclideanSpace ℝ (Fin 3)) {n : ℕ} (hn : n ≠ 3) :
    Subsingleton (homology ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) n) := by
  rcases n with _ | _ | m
  · exact homology_low_subsingleton _ (point_subtypeMap_zero_bijective x) (Nat.zero_le 1)
  · exact homology_low_subsingleton _ (point_subtypeMap_zero_bijective x) le_rfl
  · -- `H_{m+2}(ℝ³, ℝ³ ∖ x) ≅ H_{m+1}(ℝ³ ∖ x) ≅ H_{m+1}(S²) = 0` since `m + 1 ≠ 2`
    have hm : m + 1 ≠ 1 + 1 := by omega
    have hs := SphereHomology.unitSphere_homology_subsingleton 1 (m + 1) (Nat.succ_ne_zero m) hm
    let e := (boundaryEquiv ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) (m + 1)
      (Nat.succ_pos m)).trans
      ((PeriodTorusHigherHomology.homeomorphHomologyEquiv (punctureCenter x) (m + 1)).trans
        (PeriodTorusHigherHomology.homotopyEquivHomologyEquiv
          (PuncturedRadial.sphereHomotopyEquiv (N := EuclideanSpace ℝ (Fin 3)) 1
            zero_lt_one) (m + 1)).symm)
    exact e.injective.subsingleton

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_newman.Cyclic.Relative.convex_toPoint_bijective, obligation o001, Submission/Obl/hs_newman/Cyclic/ConvexLocal.lean:302-341, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s root branch, commit b89cee2, ConvexLocal.lean.
--     (`LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3`); the homology of spheres is
--     `SphereHomology.unitSphere_homology_subsingleton`
--     (`LeanPool.HopfProblem.HomologyTheory.SphereHomology3`).
/-- **Convex excision to a point.** For compact convex `K ∋ x`, restriction
`H(ℝ³ | K) → H(ℝ³ | x)` is bijective in every degree. -/
theorem convex_toPoint_bijective {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K)
    (hKc : IsCompact K) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ K) (n : ℕ) :
    Bijective (toPoint hx n : homology (Kᶜ : Set (EuclideanSpace ℝ (Fin 3))) n →ₗ[ℤ]
      homology ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) n) := by
  have hf : MapsTo (ContinuousMap.id (EuclideanSpace ℝ (Fin 3))) Kᶜ {x}ᶜ :=
    fun _ hy => compl_subset_compl.mpr (singleton_subset_iff.mpr hx) hy
  have hS := compl_inclusion_bijective hK hKc.isBounded hx hf
  -- degrees `0` and `1`: both sides vanish
  have hlow : ∀ {k : ℕ}, k ≤ 1 → Bijective (toPoint hx k) := by
    intro k hk
    have hKbij : Bijective (SingularMayerVietoris.singularHomologyMap
        (subtypeMap (Kᶜ : Set (EuclideanSpace ℝ (Fin 3)))) 0) := by
      have hcomp : subtypeMap (Kᶜ : Set (EuclideanSpace ℝ (Fin 3))) =
          (subtypeMap ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))).comp
            (restrict (ContinuousMap.id _) Kᶜ {x}ᶜ hf) := rfl
      rw [hcomp, PeriodTorusHigherHomology.singularHomologyMap_comp]
      exact (point_subtypeMap_zero_bijective x).comp (hS 0)
    have h1 := homology_low_subsingleton (Kᶜ : Set (EuclideanSpace ℝ (Fin 3))) hKbij hk
    have h2 := homology_low_subsingleton ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
      (point_subtypeMap_zero_bijective x) hk
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  rcases n with _ | _ | m
  · exact hlow (Nat.zero_le 1)
  · exact hlow le_rfl
  · -- degree `m + 2`: compare the boundary isomorphisms onto `H_{m+1}` of the complements
    have hnat := boundary_naturality (ContinuousMap.id _) Kᶜ {x}ᶜ hf (m + 1)
    have hbK := boundary_bijective (Kᶜ : Set (EuclideanSpace ℝ (Fin 3))) (m + 1)
      (Nat.succ_pos m)
    have hbx := boundary_bijective ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) (m + 1)
      (Nat.succ_pos m)
    rw [← hbx.of_comp_iff']
    have h : (boundary ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) (m + 1)) ∘
        (toPoint hx (m + 1 + 1)) =
        (SingularMayerVietoris.singularHomologyMap
          (restrict (ContinuousMap.id _) Kᶜ {x}ᶜ hf) (m + 1)) ∘ (boundary Kᶜ (m + 1)) :=
      funext fun a => (LinearMap.congr_fun hnat a).symm
    rw [h]
    exact (hS (m + 1)).comp hbK

end Newman.Cyclic.Relative
end

section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open Mathoverflow1973
namespace OpenPair

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.submoduleModule, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:19-20, lib 73afa41051ce.
local instance submoduleModule {M : Type} [AddCommGroup M] [Module ℤ M]
    (p : Submodule ℤ M) : Module ℤ p := p.module

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.quotientModule, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:21-22, lib 73afa41051ce.
local instance quotientModule {M : Type} [AddCommGroup M] [Module ℤ M]
    (p : Submodule ℤ M) : Module ℤ (M ⧸ p) := Submodule.Quotient.module p

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.basis_quotient_projective, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:24-37, lib 73afa41051ce.
theorem basis_quotient_projective {M ι : Type} [AddCommGroup M] [Module ℤ M]
    (b : Module.Basis ι ℤ M) (s : Set ι) :
    Projective (ModuleCat.of ℤ (M ⧸ Submodule.span ℤ (b '' s))) := by
  classical
  let q := Submodule.span ℤ (b '' sᶜ)
  have h : IsCompl (Submodule.span ℤ (b '' s)) q :=
    b.linearIndependent.isCompl_span_image b.span_eq (isCompl_compl)
  have he : q = Submodule.span ℤ (range (fun i : ↥(sᶜ) => b i.val)) := by
    simp only [q, image_eq_range]
  have hq : Projective (ModuleCat.of ℤ q) :=
    ModuleCat.projective_of_free ((Module.Basis.span
      (b.linearIndependent.comp _ Subtype.val_injective)).map (LinearEquiv.ofEq _ _ he.symm))
  exact Projective.of_iso
    (Submodule.quotientEquivOfIsCompl _ q h).symm.toModuleIso hq

end OpenPair
end

section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open Mathoverflow1973
namespace OpenPair
open Newman.Cyclic.Relative

attribute [local instance] submoduleModule quotientModule

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.mvQuot_projective, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:41-59, lib 73afa41051ce.
private theorem mvQuot_projective {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    Projective ((mvQuot U V).X n) := by
  let p := SingularMayerVietoris.smallChainSubmodule U V n
  let s : Set (FirstHurewicz.SingularSimplex X n) :=
    {σ | range σ ⊆ U ∨ range σ ⊆ V}
  have he : p = Submodule.span ℤ (FirstHurewicz.chainBasis X n '' s) := by
    change SingularMayerVietoris.smallChainSubmodule U V n = _
    rw [SingularMayerVietoris.smallChainSubmodule_eq_span]
    simp only [FirstHurewicz.chainBasis_apply]
    rfl
  have hp : Projective (ModuleCat.of ℤ ((chains X).X n ⧸ p)) := by
    rw [he]
    exact basis_quotient_projective (FirstHurewicz.chainBasis X n) s
  let e : (mvQuot U V).X n ≅ ModuleCat.of ℤ ((chains X).X n ⧸ p) :=
    (asIso (cokernelComparison (SingularMayerVietoris.smallInclusion U V)
      (HomologicalComplex.eval (ModuleCat ℤ) (.down ℕ) n))).symm ≪≫
      ModuleCat.cokernelIsoRangeQuotient ((SingularMayerVietoris.smallInclusion U V).f n) ≪≫
        (Submodule.quotEquivOfEq _ p (by exact Submodule.range_subtype p)).toModuleIso
  exact Projective.of_iso e.symm hp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.additive_shortExact, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:61-71, lib 73afa41051ce.
/-- Additive functors preserve short exact sequences split in each chain degree. -/
theorem additive_shortExact (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive]
    (S : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)) (hS : S.ShortExact)
    [∀ n, Projective (S.X₃.X n)] :
    (S.map (F.mapHomologicalComplex (.down ℕ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have hn := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n
  have : Projective (S.map (HomologicalComplex.eval (ModuleCat.{0} ℤ)
      (.down ℕ) n)).X₃ := inferInstanceAs (Projective (S.X₃.X n))
  exact (hn.splittingOfProjective.map F).shortExact

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.integral_complex_projective, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:73-76, lib 73afa41051ce.
theorem integral_complex_projective {X : Type} [TopologicalSpace X] (U : Set X) (n : ℕ) :
    Projective ((complex U).X n) :=
  Projective.of_iso (HomologicalComplex.eval (ModuleCat.{0} ℤ) (.down ℕ) n |>.mapIso
    (Integral.comparison U)).symm (pairChain_projective _ _ n)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.additive_biprod_ext, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:78-89, lib 73afa41051ce.
/-- Joint detection by the two biproduct projections survives any additive functor. -/
theorem additive_biprod_ext {C : Type*} [Category* C] [Preadditive C]
    (F : C ⥤ ModuleCat.{0} ℤ) [F.Additive] (K L : C) [HasBinaryBiproduct K L]
    (z : F.obj (K ⊞ L))
    (h₁ : F.map (biprod.fst : K ⊞ L ⟶ K) z = 0)
    (h₂ : F.map (biprod.snd : K ⊞ L ⟶ L) z = 0) : z = 0 := by
  have h := congrArg (fun f => F.map f z) (biprod.total (X := K) (Y := L))
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp, F.map_id] at h
  change F.map biprod.inl (F.map biprod.fst z) +
    F.map biprod.inr (F.map biprod.snd z) = z at h
  rw [h₁, h₂, map_zero, map_zero, zero_add] at h
  exact h.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.tensor_mv_injective, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:91-125, lib 73afa41051ce.
/-- Relative Mayer--Vietoris after an arbitrary additive coefficient functor. -/
private theorem tensor_mv_injective {X : Type} [TopologicalSpace X]
    (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ)
    (hsub : Subsingleton (((F.mapHomologicalComplex (.down ℕ)).obj
      (complex (U ∪ V))).homology (n + 1)))
    (a : ((F.mapHomologicalComplex (.down ℕ)).obj (complex (U ∩ V))).homology n)
    (haU : HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℕ)).map
      (resL U V)) n a = 0)
    (haV : HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.down ℕ)).map
      (resR U V)) n a = 0) : a = 0 := by
  let G := F.mapHomologicalComplex (.down ℕ)
  let H := G ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (.down ℕ) n
  have (i : ℕ) : Projective ((mvQuot U V).X i) := mvQuot_projective U V i
  have (i : ℕ) : Projective ((complex (U ∪ V)).X i) := integral_complex_projective _ i
  have hE := additive_shortExact F (mvSeq U V) (mvSeq_shortExact U V)
  have hker : HomologicalComplex.homologyMap ((mvSeq U V).map G).f n a = 0 := by
    apply additive_biprod_ext H (complex U) (complex V)
    · change (H.map (biprod.lift (resL U V) (-resR U V)) ≫ H.map biprod.fst) a = 0
      rw [← H.map_comp, biprod.lift_fst]
      exact haU
    · change (H.map (biprod.lift (resL U V) (-resR U V)) ≫ H.map biprod.snd) a = 0
      rw [← H.map_comp, biprod.lift_snd, Functor.map_neg]
      change -(HomologicalComplex.homologyMap (G.map (resR U V)) n a) = 0
      rw [haV, neg_zero]
  have hrel : (ComplexShape.down ℕ).Rel (n + 1) n := by simp
  obtain ⟨b, rfl⟩ : a ∈ LinearMap.range (hE.δ (n + 1) n hrel).hom := by
    rw [(hE.homology_exact₁ (n + 1) n hrel).moduleCat_range_eq_ker]
    exact hker
  have : QuasiIso (mvCompare U V) := mvCompare_quasiIso U V hU hV
  have : QuasiIso (G.map (mvCompare U V)) := additive_map_quasiIso F _
  have hb : b = 0 := (ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (G.map (mvCompare U V)) (n + 1))).injective
      (hsub.elim _ _)
  rw [hb, map_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.tensorComparison, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:128-132, lib 73afa41051ce.
/-- Comparison of tensoring the accepted integral relative complex with the
native simplicial-pair complex. -/
def tensorComparison (A : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X]
    (U : Set X) : (coefficientChains A).obj (complex U) ≅ (pair U).chainComplex A :=
  (coefficientChains A).mapIso (Integral.comparison U) ≪≫ relativeCoefficientIso A (pair U)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.tensorComparison_natural, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:134-141, lib 73afa41051ce.
theorem tensorComparison_natural (A : ModuleCat.{0} ℤ)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) :
    (coefficientChains A).map (map f U V hf) ≫ (tensorComparison A V).hom =
      (tensorComparison A U).hom ≫ SSetPair.chainComplexMap (pairMap f U V hf) A := by
  dsimp only [tensorComparison, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Functor.map_comp, Integral.comparison_natural,
    Functor.map_comp, Category.assoc, relativeCoefficientIso_natural, ← Category.assoc]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.tensorHomologyComparison, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:143-146, lib 73afa41051ce.
def tensorHomologyComparison (A : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X]
    (U : Set X) (n : ℕ) : ((coefficientChains A).obj (complex U)).homology n ≃ₗ[ℤ]
      relativeHomology A U n :=
  ((homologyFunctor (ModuleCat.{0} ℤ) (.down ℕ) n).mapIso (tensorComparison A U)).toLinearEquiv

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.tensorHomologyComparison_restrict, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:148-158, lib 73afa41051ce.
theorem tensorHomologyComparison_restrict (A : ModuleCat.{0} ℤ)
    {X : Type} [TopologicalSpace X] {U V : Set X} (h : U ⊆ V) (n : ℕ)
    (a : ((coefficientChains A).obj (complex U)).homology n) :
    tensorHomologyComparison A V n
      (HomologicalComplex.homologyMap ((coefficientChains A).map
        (map (ContinuousMap.id X) U V h)) n a) =
      restrictHomology A h n (tensorHomologyComparison A U n a) := by
  have hn := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (tensorComparison_natural A (ContinuousMap.id X) U V h)
  simp only [HomologicalComplex.homologyMap_comp] at hn
  exact congrArg (fun f => f a) hn

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.mv_injective, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/MayerVietoris.lean:160-187, lib 73afa41051ce.
/-- Mayer--Vietoris detects a relative class whenever the next homology of the
union is zero. Coefficients are arbitrary abelian groups. -/
theorem mv_injective (A : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (n : ℕ)
    (hsub : Subsingleton (relativeHomology A (U ∪ V) (n + 1)))
    (a : relativeHomology A (U ∩ V) n)
    (haU : restrictHomology A inter_subset_left n a = 0)
    (haV : restrictHomology A inter_subset_right n a = 0) : a = 0 := by
  let b := (tensorHomologyComparison A (U ∩ V) n).symm a
  have hb : tensorHomologyComparison A (U ∩ V) n b = a := LinearEquiv.apply_symm_apply _ _
  have hs : Subsingleton (((coefficientChains A).obj (complex (U ∪ V))).homology (n + 1)) :=
    (tensorHomologyComparison A (U ∪ V) (n + 1)).injective.subsingleton
  have hz : b = 0 := tensor_mv_injective (coefficientFunctor A) hU hV n hs b
    (by
      apply (tensorHomologyComparison A U n).injective
      rw [map_zero]
      change tensorHomologyComparison A U n
        (HomologicalComplex.homologyMap ((coefficientChains A).map
          (map (ContinuousMap.id X) (U ∩ V) U inter_subset_left)) n b) = 0
      rw [tensorHomologyComparison_restrict, hb, haU])
    (by
      apply (tensorHomologyComparison A V n).injective
      rw [map_zero]
      change tensorHomologyComparison A V n
        (HomologicalComplex.homologyMap ((coefficientChains A).map
          (map (ContinuousMap.id X) (U ∩ V) V inter_subset_right)) n b) = 0
      rw [tensorHomologyComparison_restrict, hb, haV])
  rw [← hb, hz, map_zero]

end OpenPair
end

section
open CategoryTheory CategoryTheory.Limits Set Function Topology
namespace ProperCurveTopLocalVanishing
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.relativeMap_comp, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Transport.lean:20-26, lib 73afa41051ce.
theorem relativeMap_comp (A : ModuleCat.{0} ℤ) (f : C(X, Y)) (g : C(Y, Z))
    (U : Set X) (V : Set Y) (W : Set Z) (hf : MapsTo f U V) (hg : MapsTo g V W) (n : ℕ) :
    (relativeMap A g V W hg n).comp (relativeMap A f U V hf n) =
      relativeMap A (g.comp f) U W (hg.comp hf) n := by
  change (SSetPair.homologyMap (pairMap f U V hf) A n ≫
    SSetPair.homologyMap (pairMap g V W hg) A n).hom = _
  rw [← SSetPair.homologyMap_comp, pairMap_comp]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.pairHomeomorph, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Transport.lean:30-45, lib 73afa41051ce.
/- The pair-homeomorphism adapter comes from this tree's o265/x0490,
   commit ff66b54, PairTopology.lean. -/
def pairHomeomorph (e : X ≃ₜ Y) (U : Set X) (V : Set Y)
    (h : ∀ x, x ∈ U ↔ e x ∈ V) : pair U ≅ pair V where
  hom := pairMap e U V (fun x hx => (h x).mp hx)
  inv := pairMap e.symm V U (fun y hy => (h (e.symm y)).mpr (by simpa using hy))
  hom_inv_id := by
    erw [pairMap_comp]
    have he : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
      ext x
      exact e.symm_apply_apply x
    simp only [he, pairMap_id]
  inv_hom_id := by
    erw [pairMap_comp]
    have he : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
      ext x
      exact e.apply_symm_apply x
    simp only [he, pairMap_id]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.embedding_complement_mapsTo, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Transport.lean:47-50, lib 73afa41051ce.
theorem embedding_complement_mapsTo (i : C(X, Y)) (hi : IsOpenEmbedding i) (K : Set X) :
    MapsTo i Kᶜ (i '' K)ᶜ := by
  intro x hx
  simpa only [mem_compl_iff, hi.injective.mem_set_image] using hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.openEmbedding_support_bijective, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Transport.lean:52-79, lib 73afa41051ce.
/-- An open embedding preserves relative homology supported on a closed image. -/
theorem openEmbedding_support_bijective (A : ModuleCat.{0} ℤ)
    (i : C(X, Y)) (hi : IsOpenEmbedding i) (K : Set X) (hK : IsClosed (i '' K)) (n : ℕ) :
    Bijective (relativeMap A i Kᶜ (i '' K)ᶜ (embedding_complement_mapsTo i hi K) n) := by
  let e := hi.isEmbedding.toHomeomorph
  have hpair : ∀ x, x ∈ Kᶜ ↔ e x ∈ (Subtype.val ⁻¹' (i '' K)ᶜ : Set (range i)) := by
    intro x
    change x ∉ K ↔ i x ∉ i '' K
    rw [hi.injective.mem_set_image]
  have hcover : (i '' K)ᶜ ∪ range i = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ i '' K
    · exact Or.inr (image_subset_range i K hy)
    · exact Or.inl hy
  have he : Bijective (relativeMap A (e : C(X, range i)) Kᶜ
      (Subtype.val ⁻¹' (i '' K)ᶜ) (fun x hx => (hpair x).mp hx) n) :=
    ConcreteCategory.bijective_of_isIso
      ((SSetPair.homologyFunctor A n).mapIso (pairHomeomorph e _ _ hpair)).hom
  have hE := excision_bijective A (i '' K)ᶜ (range i)
    hK.isOpen_compl hi.isOpen_range hcover n
  have hcomp := hE.comp he
  change Bijective ((relativeMap A (ContinuousMap.subtypeVal (range i))
    (Subtype.val ⁻¹' (i '' K)ᶜ) (i '' K)ᶜ (fun _ h => h) n).comp
      (relativeMap A (e : C(X, range i)) Kᶜ (Subtype.val ⁻¹' (i '' K)ᶜ)
        (fun x hx => (hpair x).mp hx) n)) at hcomp
  erw [relativeMap_comp] at hcomp
  exact hcomp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.openEmbedding_point_bijective, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Transport.lean:81-91, lib 73afa41051ce.
/-- The corresponding map on local homology is an isomorphism. -/
theorem openEmbedding_point_bijective [T1Space Y] (A : ModuleCat.{0} ℤ)
    (i : C(X, Y)) (hi : IsOpenEmbedding i) (x : X) (n : ℕ) :
    Bijective (relativeMap A i ({x}ᶜ) ({i x}ᶜ)
      (fun y hy hiy => hy (hi.injective hiy)) n) := by
  have h := openEmbedding_support_bijective A i hi {x}
    (by simpa only [image_singleton] using (isClosed_singleton : IsClosed ({i x} : Set Y))) n
  generalize_proofs hm at h
  revert hm
  rw [image_singleton]
  exact fun _ h => h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_proper_curve_top_local_vanishing.pointRestriction_bijective_iff, obligation o292, Submission/Obl/hs_proper_curve_top_local_vanishing/Transport.lean:93-111, lib 73afa41051ce.
/-- Bijectivity of restriction to a point is unchanged by an open embedding. -/
theorem pointRestriction_bijective_iff [T1Space Y] (A : ModuleCat.{0} ℤ)
    (i : C(X, Y)) (hi : IsOpenEmbedding i) {K : Set X} (hK : IsClosed (i '' K))
    {x : X} (hx : x ∈ K) (n : ℕ) :
    Bijective (pointRestriction A hx n) ↔
      Bijective (pointRestriction A (mem_image_of_mem i hx) n) := by
  let F := relativeMap A i Kᶜ (i '' K)ᶜ (embedding_complement_mapsTo i hi K) n
  let P := relativeMap A i ({x}ᶜ) ({i x}ᶜ)
    (fun y hy hiy => hy (hi.injective hiy)) n
  have hF : Bijective F := openEmbedding_support_bijective A i hi K hK n
  have hP : Bijective P := openEmbedding_point_bijective A i hi x n
  have hnat : P ∘ pointRestriction A hx n =
      pointRestriction A (mem_image_of_mem i hx) n ∘ F := by
    change (P.comp (pointRestriction A hx n) : _ → _) =
      ((pointRestriction A (mem_image_of_mem i hx) n).comp F : _ → _)
    unfold P F pointRestriction restrictHomology
    erw [relativeMap_comp, relativeMap_comp]
    rfl
  rw [← hP.of_comp_iff', hnat, hF.of_comp_iff]

end ProperCurveTopLocalVanishing
end

section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
namespace OpenPair

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.Space, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/LocalThree.lean:21-21, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, LocalThree.lean.
abbrev Space := EuclideanSpace ℝ (Fin 3)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.convex_point_bijective, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/LocalThree.lean:23-38, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, LocalThree.lean.
theorem convex_point_bijective (A : ModuleCat.{0} ℤ) {K : Set Space}
    (hK : Convex ℝ K) (hKc : IsCompact K) {x : Space} (hx : x ∈ K) (n : ℕ) :
    Bijective (pointRestriction A hx n) := by
  let f := pairMap (ContinuousMap.id Space) Kᶜ ({x}ᶜ)
    (compl_subset_compl.mpr (singleton_subset_iff.mpr hx))
  have : QuasiIso (Newman.Cyclic.Relative.map (ContinuousMap.id Space) Kᶜ ({x}ᶜ)
      (compl_subset_compl.mpr (singleton_subset_iff.mpr hx))) := by
    constructor
    intro i
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (Newman.Cyclic.Relative.convex_toPoint_bijective hK hKc hx i)
  have : QuasiIso (SSetPair.chainComplexMap f (ModuleCat.of ℤ ℤ)) :=
    Integral.pairMap_quasiIso _ _ _ _
  have := relative_quasiIso_change_coefficients f A
  exact ConcreteCategory.bijective_of_isIso (SSetPair.homologyMap f A n)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.integralPointHomologyIso, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/LocalThree.lean:40-44, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, LocalThree.lean.
/-- The integral local homology module, in singular-pair coordinates. -/
def integralPointHomologyIso (x : Space) (n : ℕ) :
    Newman.Cyclic.Relative.homology ({x}ᶜ : Set Space) n ≅
      relativeHomology (ModuleCat.of ℤ ℤ) ({x}ᶜ : Set Space) n :=
  (homologyFunctor (ModuleCat.{0} ℤ) (.down ℕ) n).mapIso (Integral.comparison _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.integralPoint_isZero, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/LocalThree.lean:46-51, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, LocalThree.lean.
theorem integralPoint_isZero (x : Space) {n : ℕ} (hn : n ≠ 3) :
    IsZero (relativeHomology (ModuleCat.of ℤ ℤ) ({x}ᶜ : Set Space) n) := by
  have := Newman.Cyclic.Relative.point_homology_subsingleton x hn
  have hz : IsZero (Newman.Cyclic.Relative.homology ({x}ᶜ : Set Space) n) :=
    ModuleCat.isZero_iff_subsingleton.mpr this
  exact hz.of_iso (integralPointHomologyIso x n).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.integralPoint_projective, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/LocalThree.lean:53-60, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, LocalThree.lean.
theorem integralPoint_projective (x : Space) (n : ℕ) :
    Projective (relativeHomology (ModuleCat.of ℤ ℤ) ({x}ᶜ : Set Space) n) := by
  by_cases hn : n = 3
  · subst n
    exact Projective.of_iso
      ((Newman.Cyclic.Relative.pointEquiv 1 x).symm.toModuleIso ≪≫
        integralPointHomologyIso x 3) inferInstance
  · exact (integralPoint_isZero x hn).projective

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.additive_homology_isZero, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/LocalThree.lean:62-77, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, LocalThree.lean.
/-- A zero homology module remains zero after an additive functor when all
integral homology modules, as well as all chain modules, are projective. -/
theorem additive_homology_isZero (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [F.Additive]
    (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    [∀ n, Projective (K.X n)] [∀ n, Projective (K.homology n)]
    (n : ℕ) (hz : IsZero (K.homology n)) :
    IsZero (((F.mapHomologicalComplex (.down ℕ)).obj K).homology n) := by
  let M := F.mapHomologicalComplex (.down ℕ)
  let D := DyadicCubicalAlexanderDuality.formalComplex K
  let f := DyadicCubicalAlexanderDuality.formalComparison K
  have : QuasiIso f := DyadicCubicalAlexanderDuality.formalComparison_quasiIso K
  have : QuasiIso (M.map f) := additive_map_quasiIso F f
  have e : (M.obj D).homology n ≅ F.obj (K.homology n) :=
    DyadicCubicalAlexanderDuality.homologyIsoOfZeroDifferentials (M.obj D) n
      (by intro i j; exact F.map_zero _ _)
  exact ((F.map_isZero hz).of_iso e).of_iso (isoOfQuasiIsoAt (M.map f) n).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.point_homology_isZero, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/LocalThree.lean:79-90, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, LocalThree.lean.
/-- Local homology of three-space vanishes outside degree three for any coefficients. -/
theorem point_homology_isZero (A : ModuleCat.{0} ℤ) (x : Space) {n : ℕ} (hn : n ≠ 3) :
    IsZero (relativeHomology A ({x}ᶜ : Set Space) n) := by
  let P := pair ({x}ᶜ : Set Space)
  have (i : ℕ) : Projective ((P.chainComplex (ModuleCat.of ℤ ℤ)).X i) :=
    pairChain_projective P _ i
  have (i : ℕ) : Projective ((P.chainComplex (ModuleCat.of ℤ ℤ)).homology i) :=
    integralPoint_projective x i
  have hz := additive_homology_isZero (coefficientFunctor A)
    (P.chainComplex (ModuleCat.of ℤ ℤ)) n (integralPoint_isZero x hn)
  exact hz.of_iso ((homologyFunctor (ModuleCat.{0} ℤ) (.down ℕ) n).mapIso
    (relativeCoefficientIso A P)).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_open_pair_top_local_detection.point_homology_subsingleton, obligation o293, Submission/Obl/hs_open_pair_top_local_detection/LocalThree.lean:92-94, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree’s o265 session x0490, commit ff66b54ea772, LocalThree.lean.
theorem point_homology_subsingleton (A : ModuleCat.{0} ℤ) (x : Space) {n : ℕ}
    (hn : n ≠ 3) : Subsingleton (relativeHomology A ({x}ᶜ : Set Space) n) :=
  ModuleCat.isZero_iff_subsingleton.mp (point_homology_isZero A x hn)

end OpenPair
end

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.BoundaryCoverSections.BoundaryHomology
end
