/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MixedSelectedMeshProfile.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit
d0db9c033091c297f2c2d84711a88e0052aebd62, SelectedMeshProfile.lean and
MeshDenseHomogeneity.lean. The construction here uses x0483's ONE mixed
initial family, retaining separate scalar children as well as physical
tuples. All mathematics and code were developed in this workspace.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ChartedCriticalInput
import Submission.Obl.br3_selected_profile_affine_block_laws.MixedMeshRealHomogeneity
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshScalarHomogeneity
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshPhysicalProfileLimits
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedMeshPath

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Filter Set MeasureTheory PhysicalProfile
open scoped Topology FiniteApertureMesh
open Submission.Lib.BR3RateModel

namespace PhysicalProfile

noncomputable def criticalNormal {γ β m : ℝ} (F : CriticalInput γ β m) (l : ℕ)
    (j : Fin (F.seq.data l).m) : ℝ := boundedUnitSlope ((F.seq.data l).r j)

end PhysicalProfile

/-- A concrete critical profile selected AFTER simultaneous physical
and independent scalar homogeneity. The same original laws support the
matched path, time profile and all physical-profile limits. -/
structure MixedSelectedMeshProfile (γ β m : ℝ) where
  initial : CriticalInput γ β m
  initialChart : ∀ n i j, 0 < (initial.seq.data n).p i j →
    |((initial.seq.data n).r j).im| ≤ |((initial.seq.data n).r j).re|
  depths : ℕ → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m}
  depths_dense : DenseRange depths
  scalarDepths : ℕ → ℝ
  scalarDepths_zero : scalarDepths 0 = 0
  scalarDepths_dense : DenseRange scalarDepths
  selection : HomogeneousCriticalSelection initial.seq (mixedTestCapacity depths scalarDepths)
    (mixedParentObservation initial.seq (criticalNormal initial) depths)
    (mixedChildObservation initial.seq (criticalNormal initial) depths scalarDepths)
  meshes : CriticalDyadicMeshes (homogeneousCriticalInput initial selection)
  limits : DyadicShapeTimeLimits meshes
  path : ScalarShapePath limits.shape
  b : ℝ → ℝ
  bK : NNReal
  b_lipschitz : LipschitzWith bK b
  b_eq : EqOn path.b b (Ioc 0 1)
  matched : ∀ u ∈ Ioc (0 : ℝ) 1, path.a u - path.b u = m * u
  range : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ b u ∧ b u + (1 + m) * u ≤ 1 + m
  derivative : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
    0 ≤ -deriv b u ∧ -deriv b u ≤ 1 + m ∧ 0 < deriv limits.time u ∧ deriv limits.time u ≤ 1
  physical : MeshPhysicalProfileLimits limits

namespace MixedSelectedMeshProfile

variable {γ β m : ℝ} (A : MixedSelectedMeshProfile γ β m)

noncomputable abbrev input : CriticalInput γ β m := homogeneousCriticalInput A.initial A.selection

theorem chart : ∀ n i j, 0 < (A.input.seq.data n).p i j →
    |((A.input.seq.data n).r j).im| ≤ |((A.input.seq.data n).r j).re| :=
  homogeneousCriticalInput_chart A.initial A.selection A.initialChart

noncomputable abbrev sample (l : ℕ) := A.meshes.mesh (A.limits.shape.index (A.physical.index l))

noncomputable abbrev initialIndex (l : ℕ) : ℕ :=
  A.selection.index (A.meshes.index (A.limits.shape.index (A.physical.index l)))

noncomputable abbrev precision (l : ℕ) : ℝ := A.initial.seq.ρ (A.initialIndex l)

end MixedSelectedMeshProfile

/-- The frozen criticality hypotheses construct the whole mixed profile;
no homogeneous family, matched path, or entropy limit is an input. -/
theorem exists_mixed_selected_mesh_profile {γ β m : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hcritical : ∀ δ : ℝ, 0 < δ → ¬ FiniteBound γ (β - δ) m)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E) :
    Nonempty (MixedSelectedMeshProfile γ β m) := by
  obtain ⟨F, hchart⟩ := exists_critical_input_in_unit_chart hm (Hbase m hm.le) Hcritical Hbelow
  obtain ⟨D, hD⟩ := exists_dense_physical_depths m
  obtain ⟨E, hE0, hE⟩ := exists_dense_scalar_depths
  obtain ⟨H⟩ := exists_mixedCriticalSelection F.seq (criticalNormal F) D E hm.le (Hbase m hm.le)
    (fun _ _ => boundedUnitSlope_abs _)
  obtain ⟨S, R, Q, b, hb, heq, hmatch, hrange, hderiv⟩ :=
    exists_matched_mesh_path (homogeneousCriticalInput F H) hγ hγ1 hβ hm Hbase Hbelow
  obtain ⟨P⟩ := exists_mesh_physical_profile_limits R
  exact ⟨{
    initial := F
    initialChart := hchart
    depths := D
    depths_dense := hD
    scalarDepths := E
    scalarDepths_zero := hE0
    scalarDepths_dense := hE
    selection := H
    meshes := S
    limits := R
    path := Q
    b := b
    bK := ⟨1 + m, by linarith only [hm]⟩
    b_lipschitz := hb
    b_eq := heq
    matched := hmatch
    range := hrange
    derivative := hderiv
    physical := P }⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
