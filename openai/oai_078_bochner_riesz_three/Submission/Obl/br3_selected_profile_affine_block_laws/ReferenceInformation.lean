/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ReferenceInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 2cc909a2784f1fc0eb6d9171ffb7fd49bfd2b3a0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ReferenceInformation.lean. Written in this workspace by x0559; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ReferenceKernel
import Submission.Obl.br3_selected_profile_affine_block_laws.SupportPartitions
import Submission.Obl.br3_selected_profile_affine_block_laws.KernelReferences
import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge
import Submission.Lib.BR3PacketAssembly.ResampledInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped KernelReference Classical

namespace KernelReference

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (R : KernelReference p)

noncomputable def baseAlphabet : Finset R.baseType := univ.image R.base

abbrev BaseLabel := ↥R.baseAlphabet

noncomputable def baseCode (o : R.old) : R.BaseLabel :=
  ⟨R.base o, mem_image_of_mem _ (mem_univ o)⟩

theorem baseCode_eq_iff (o o' : R.old) : R.baseCode o = R.baseCode o' ↔ R.base o = R.base o' := by
  constructor
  · exact congrArg Subtype.val
  · intro h
    exact Subtype.ext h

theorem baseCode_mass (b : R.BaseLabel) :
    fiberMass R.oldLaw R.baseCode b = fiberMass R.oldLaw R.base b.val := by
  unfold fiberMass
  apply sum_congr rfl
  intro o _
  have he : R.baseCode o = b ↔ R.base o = b.val := Subtype.ext_iff
  simp only [he]

theorem one_le_density (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) : 1 ≤ R.density := by
  have hh := sum_le_sum (s := univ) fun z _ => R.domination z
  change (∑ z, Obs.push p R.project z) ≤ ∑ z, R.density * R.referenceLaw z at hh
  rw [Obs.sum_push, hp1, ← mul_sum, R.referenceLaw_prob, mul_one] at hh
  exact hh

theorem project_old_positive (hp : ∀ ω, 0 ≤ p ω) (ω : Ω) (hω : 0 < p ω) :
    0 < R.oldLaw (R.project ω).1 := by
  have hpush : 0 < Obs.push p R.project (R.project ω) :=
    hω.trans_le (le_fiberMass p R.project hp ω)
  have hprod : 0 < R.density * R.referenceLaw (R.project ω) :=
    hpush.trans_le (R.domination (R.project ω))
  have href : 0 < R.referenceLaw (R.project ω) := by
    by_contra! hle
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos R.density_nonneg hle)) hprod
  exact (adjoinedKernelLaw_spec R.oldLaw R.base R.kernel R.old_nonneg
    R.kernel_nonneg R.kernel_row).2.2.2.2 _ _ href |>.1

/-- The stored original product reference controls conditional dependence
on the current, arbitrarily extended and conditioned sample law. -/
theorem dependence_le_log {Label : Type} [Fintype Label] [DecidableEq Label]
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (X : R.old → Label) :
    Obs.condMutInf p (fun ω => X (R.project ω).1) (fun ω => (R.project ω).2)
      (fun ω => R.baseCode (R.project ω).1) ≤ Real.log R.density := by
  classical
  letI : MeasurableSpace R.old := ⊤
  letI : MeasurableSingletonClass R.old := ⟨fun _ => trivial⟩
  letI : MeasurableSpace R.incoming := ⊤
  letI : MeasurableSingletonClass R.incoming := ⟨fun _ => trivial⟩
  letI : MeasurableSpace R.BaseLabel := ⊤
  letI : MeasurableSingletonClass R.BaseLabel := ⟨fun _ => trivial⟩
  letI : MeasurableSpace Label := ⊤
  letI : MeasurableSingletonClass Label := ⟨fun _ => trivial⟩
  let q := Obs.push p R.project
  have hq : ∀ z, 0 ≤ q z := Obs.push_nonneg hp R.project
  have hq1 : ∑ z, q z = 1 := (Obs.sum_push p R.project).trans hp1
  have hrow (b : R.BaseLabel) : (∑ d, R.kernel b.val d) = fiberMass R.oldLaw R.baseCode b :=
    (R.kernel_row b.val).trans (R.baseCode_mass b).symm
  have hdom (z : R.old × R.incoming) : q z ≤ R.density *
      ReferenceKernel.joint R.oldLaw R.baseCode (fun b d => R.kernel b.val d) z := by
    have hh := R.domination z
    simpa only [ReferenceKernel.joint, adjoinedKernelLaw, R.baseCode_mass, baseCode] using hh
  have hh := ReferenceKernel.joint_information_le_log R.oldLaw R.baseCode
    (fun b d => R.kernel b.val d) R.old_nonneg (fun b d => R.kernel_nonneg b.val d)
    hrow R.old_prob X q hq hq1 (lt_of_lt_of_le zero_lt_one (R.one_le_density hp hp1)) hdom
  rw [information_tableMeasure_eq_obs q hq hq1] at hh
  simpa only [q, Obs.condMutInf, Obs.ent_push] using hh

end KernelReference

namespace KernelPairReference

variable {Ω : Type} [Fintype Ω] {n : ℕ} {p : Ω → ℝ}
  {particle : Ω → Fin n} {rawTime : Ω → ℝ} {N : ℕ}
  {Left Right : Type} [Fintype Right] [DecidableEq Left] [DecidableEq Right]
  {earlier : Ω → Left} {later : Ω → Right}
  (R : KernelPairReference p particle rawTime N earlier later)

/-- Every pair of retained observations has vanishing conditional
dependence over its original particle and original time prefix, with the
exact density cost of the stored reference. -/
theorem dependence_le_log (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    Obs.condMutInf p earlier later (fun ω => (particle ω, dyadicTimeCell N (rawTime ω))) ≤
      Real.log R.density := by
  classical
  let K := R.toKernelReference
  have hraw := K.dependence_le_log hp hp1 R.oldLabel
  have hproc := (obs_condMutInf_comp_right_le hp hp1
    (fun ω => R.oldLabel (R.project ω).1) (fun ω => (R.project ω).2)
    (fun ω => K.baseCode (R.project ω).1) R.incomingLabel).trans hraw
  rw [Obs.condMutInf_comm] at hproc
  have hleft : SamePositivePartition p earlier (fun ω => R.incomingLabel (R.project ω).2) := by
    intro ω ω' hω hω'
    rw [R.earlier_eq ω hω, R.earlier_eq ω' hω']
  have hright : SamePositivePartition p later (fun ω => R.oldLabel (R.project ω).1) := by
    intro ω ω' hω hω'
    rw [R.later_eq ω hω, R.later_eq ω' hω']
  have hbase : SamePositivePartition p (fun ω => (particle ω, dyadicTimeCell N (rawTime ω)))
      (fun ω => K.baseCode (R.project ω).1) := by
    intro ω ω' hω hω'
    dsimp only
    rw [K.baseCode_eq_iff]
    rw [R.particle_eq ω hω, R.particle_eq ω' hω', R.time_eq ω hω, R.time_eq ω' hω']
    exact (R.base_partition _ _ (K.project_old_positive hp ω' hω')
      (K.project_old_positive hp ω hω)).symm
  rw [obs_condMutInf_congr_positive_partitions hp earlier _ later _ _ _ hleft hright hbase]
  exact hproc

end KernelPairReference

end Submission.Obl.br3_selected_profile_affine_block_laws
