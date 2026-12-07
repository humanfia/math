-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/Attachment/RadialCollarDifferential.lean, DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CuttingCollarDifferential.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Submission.DG.Topology.Manifold.Attachment.RadialCollarOrientation
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreCollarSmooth
import Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.OriginalTubularEmbedding
import Submission.DG.Topology.Manifold.OpenSubtype

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/Attachment/RadialCollarDifferential.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold.Attachment

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev IR := (𝓡 2).prod (𝓡∂ 1)
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

theorem mfderiv_radialCollarOrientationMap {L B : ℝ} (hB : 0 < B)
    (q : S2 × Ico (0 : ℝ) B)
    (v : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin 1)) :
    let := halfClosedIntervalChartedSpace hB
    mfderiv IR (𝓡 3) (radialCollarOrientationMap L B) q (v, t) =
      (L + q.2.val) • mvfderiv (I := (𝓡 2)) (Subtype.val : S2 → E3) q.1 v +
        (mvfderiv (I := (𝓡∂ 1)) (Subtype.val : Ico (0 : ℝ) B → ℝ) q.2 t : ℝ) • q.1.val := by
  let := halfClosedIntervalChartedSpace hB
  let := halfClosedInterval_isManifold hB
  let a : S2 × Ico (0 : ℝ) B → ℝ := fun q => L + q.2.val
  let g : S2 × Ico (0 : ℝ) B → E3 := fun q => q.1.val
  have hs := (isSmoothEmbedding_halfClosedInterval_inclusion hB).contMDiff
  have ha : MDifferentiableAt IR 𝓘(ℝ) a q :=
    (contMDiff_const.add (hs.comp contMDiff_snd)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt IR (𝓡 3) g q :=
    ((contMDiff_coe_sphere (m := ∞)).comp contMDiff_fst).mdifferentiableAt (by simp)
  have h := congrArg (fun D => D (v, t)) (mvfderiv_smul ha hg)
  change mfderiv IR (𝓡 3) (fun q => a q • g q) q (v, t) =
    a q • mvfderiv (I := IR) g q (v, t) + (mvfderiv (I := IR) a q (v, t)) • g q at h
  change mfderiv IR (𝓡 3) (fun q => a q • g q) q (v, t) = _
  rw [h]
  have hga : mvfderiv (I := IR) g q (v, t) =
      mvfderiv (I := (𝓡 2)) (Subtype.val : S2 → E3) q.1 v := by
    change mfderiv IR (𝓡 3) ((Subtype.val : S2 → E3) ∘ Prod.fst) q (v, t) = _
    erw [mfderiv_comp_apply q ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
      mdifferentiableAt_fst, mfderiv_fst]
    rfl
  have haa : mvfderiv (I := IR) a q (v, t) =
      mvfderiv (I := (𝓡∂ 1)) (Subtype.val : Ico (0 : ℝ) B → ℝ) q.2 t := by
    change mfderiv IR 𝓘(ℝ) (fun p : S2 × Ico (0 : ℝ) B => L + p.2.val) q (v, t) = _
    change mfderiv IR 𝓘(ℝ) (fun p : S2 × Ico (0 : ℝ) B => L + p.2.val) q (v, t) =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Ico (0 : ℝ) B → ℝ) q.2 t
    erw [mfderiv_add mdifferentiableAt_const ((hs.comp contMDiff_snd).mdifferentiableAt (by simp)),
      mfderiv_const, zero_add]
    erw [mfderiv_comp_apply q (hs.mdifferentiableAt (by simp)) mdifferentiableAt_snd, mfderiv_snd]
    rfl
  rw [hga, haa]

end DifferentialGeometry.Topology.Manifold.Attachment

end

end

section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold.Attachment

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

theorem mfderiv_sphere_linear_isometry_coe
    (A : E3 ≃ₗᵢ[ℝ] E3) (a : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    (ha : ∀ z, (a z : E3) = A z) (z : S2) (v : E2) :
    mvfderiv (I := (𝓡 2)) (Subtype.val : S2 → E3) (a z)
        (mfderiv (𝓡 2) (𝓡 2) a z v) =
      A (mvfderiv (I := (𝓡 2)) (Subtype.val : S2 → E3) z v) := by
  have heq : (Subtype.val : S2 → E3) ∘ a = A ∘ (Subtype.val : S2 → E3) := funext ha
  have hc : MDifferentiableAt (𝓡 2) (𝓡 3) (Subtype.val : S2 → E3) (a z) :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply z hc (a.contMDiff.mdifferentiableAt (by simp)) v
  rw [heq] at h
  have hc' : MDifferentiableAt (𝓡 2) (𝓡 3) (Subtype.val : S2 → E3) z :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  erw [mfderiv_comp_apply z ((A.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)) hc',
    mfderiv_eq_fderiv, A.toContinuousLinearEquiv.fderiv] at h
  exact h.symm

theorem radialCollar_mfderiv_normal {L B : ℝ} (hB : 0 < B) (z : S2) (ν : E1) :
    letI := halfClosedIntervalChartedSpace hB
    let q : S2 × Ico (0 : ℝ) B := (z, ⟨0, le_rfl, hB⟩)
    mvfderiv (I := (𝓡∂ 1)) (Subtype.val : Ico (0 : ℝ) B → ℝ) q.2 ν = 1 →
      mfderiv IR (𝓡 3) (radialCollarOrientationMap L B) q (0, ν) = (z : E3) := by
  let := halfClosedIntervalChartedSpace hB
  intro q hν
  erw [mfderiv_radialCollarOrientationMap hB q 0 ν, map_zero, smul_zero, zero_add, hν, one_smul]

theorem radialCollar_mfderiv_tangent {L B : ℝ} (hB : 0 < B)
    (A : E3 ≃ₗᵢ[ℝ] E3) (a : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    (ha : ∀ z, (a z : E3) = A z) (z : S2) (v : E2) :
    letI := halfClosedIntervalChartedSpace hB
    let q : S2 × Ico (0 : ℝ) B := (a z, ⟨0, le_rfl, hB⟩)
    mfderiv IR (𝓡 3) (radialCollarOrientationMap L B) q
      (mfderiv (𝓡 2) (𝓡 2) a z v, (0 : E1)) =
        L • A (mvfderiv (I := (𝓡 2)) (Subtype.val : S2 → E3) z v) := by
  let := halfClosedIntervalChartedSpace hB
  intro q
  erw [mfderiv_radialCollarOrientationMap hB q _ 0, map_zero, zero_smul, add_zero]
  change (L + 0) • _ = _
  rw [add_zero, mfderiv_sphere_linear_isometry_coe A a ha z v]
  rfl

end DifferentialGeometry.Topology.Manifold.Attachment

end

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Attachment/RadialCollarDifferential.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CuttingCollarDifferential.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Function Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev IR := (𝓡 2).prod (𝓡∂ 1)
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

theorem mfderiv_cuttingCollarCylinderMap {δ : ℝ} (hδ : 0 < δ) (b : Bool)
    (q : S2 × Ico (0 : ℝ) (cuttingCollarWidth δ))
    (v : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin 1)) :
    let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos hδ)
    mfderiv IR IC (cuttingCollarCylinderMap hδ b) q (v, t) =
      (v, cuttingSign b * mvfderiv (I := (𝓡∂ 1))
        (Subtype.val : Ico (0 : ℝ) (cuttingCollarWidth δ) → ℝ) q.2 t) := by
  let := halfClosedIntervalChartedSpace (cuttingCollarWidth_pos hδ)
  let := halfClosedInterval_isManifold (cuttingCollarWidth_pos hδ)
  dsimp only
  erw [← DifferentialGeometry.mfderiv_subtypeVal_comp (I := IR) (J := IC)
    (cuttingCollarCylinderMap hδ b) q]
  change mfderiv IR IC
    (fun p : S2 × Ico (0 : ℝ) (cuttingCollarWidth δ) =>
      (p.1, cuttingSign b + cuttingSign b * p.2.val)) q (v, t) = _
  let g : Ico (0 : ℝ) (cuttingCollarWidth δ) → ℝ :=
    fun s => cuttingSign b + cuttingSign b * s.val
  have hs := (isSmoothEmbedding_halfClosedInterval_inclusion (cuttingCollarWidth_pos hδ)).contMDiff
  have hg : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) g q.2 :=
    (contMDiff_const.add (contMDiff_const.mul hs)).mdifferentiableAt (by simp)
  change mfderiv IR IC (Prod.map (id : S2 → S2) g) q (v, t) = _
  rw [mfderiv_prodMap mdifferentiableAt_id hg, mfderiv_id]
  change (v, mfderiv (𝓡∂ 1) 𝓘(ℝ) g q.2 t) = _
  congr 1
  have hm := congrArg (fun D => D t)
    (mvfderiv_mul (x := q.2) (mdifferentiableAt_const (c := cuttingSign b)) (hs.mdifferentiableAt (by simp)))
  change mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s : Ico (0 : ℝ) (cuttingCollarWidth δ) => cuttingSign b * s.val) q.2 t =
    cuttingSign b * mvfderiv (I := (𝓡∂ 1)) (Subtype.val : Ico (0 : ℝ) (cuttingCollarWidth δ) → ℝ) q.2 t +
      q.2.val * mvfderiv (I := (𝓡∂ 1)) (fun _ : Ico (0 : ℝ) (cuttingCollarWidth δ) => cuttingSign b) q.2 t at hm
  erw [mvfderiv_const, zero_apply, mul_zero, add_zero] at hm
  change mfderiv (𝓡∂ 1) 𝓘(ℝ)
    (fun s : Ico (0 : ℝ) (cuttingCollarWidth δ) => cuttingSign b + cuttingSign b * s.val) q.2 t = _
  erw [mfderiv_add mdifferentiableAt_const ((contMDiff_const.mul hs).mdifferentiableAt (by simp)),
    mfderiv_const, zero_add]
  exact hm


open private originalTubularDomainMap from
  Submission.DG.Topology.ThreeManifold.Surgery.FiniteCap.OriginalTubularEmbedding

private local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

theorem mfderiv_originalTubularMap
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (f : bufferedCylinder δ → M)
    (hs : ContMDiff IC I ∞ f) (q : S2 × Icc (-2 : ℝ) 2)
    (q₀ : bufferedCylinder δ) (hq₀ : q₀.val = (q.1, q.2.val))
    (v : EuclideanSpace ℝ (Fin 2)) (t : EuclideanSpace ℝ (Fin 1)) :
    mfderiv IR I (originalTubularMap hδ hδ1 f) q (v, t) =
      mfderiv IC I f q₀
        (v, mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (-2 : ℝ) 2 → ℝ) q.2 t) := by
  let j := originalTubularDomainMap hδ hδ1
  have hj : IsSmoothEmbedding IR IC ∞ j :=
    isSmoothEmbedding_intoOpen IR IC (bufferedCylinder δ) j
      ((IsSmoothEmbedding.id : IsSmoothEmbedding (𝓡 2) (𝓡 2) ∞ (id : S2 → S2)).prodMap
        (isSmoothEmbedding_subtypeVal_Icc (x := (-2 : ℝ)) (y := 2)))
  have heq : j q = q₀ := Subtype.ext hq₀.symm
  change mfderiv IR I (f ∘ j) q (v, t) = _
  erw [mfderiv_comp_apply q (hs.mdifferentiableAt (by simp))
    (hj.contMDiff.mdifferentiableAt (by simp))]
  have hD : mfderiv IR IC j q (v, t) =
      (v, mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (-2 : ℝ) 2 → ℝ) q.2 t) := by
    erw [← DifferentialGeometry.mfderiv_subtypeVal_comp (I := IR) (J := IC) j q]
    change mfderiv IR IC (Prod.map (id : S2 → S2)
      (Subtype.val : Icc (-2 : ℝ) 2 → ℝ)) q (v, t) = _
    erw [mfderiv_prodMap mdifferentiableAt_id
      ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)), mfderiv_id]
    rfl
  rw [hD, heq]
  rfl

end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/Surgery/FiniteCap/CuttingCollarDifferential.lean ======
