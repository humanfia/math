import Submission.Obl.br3_selected_profile_affine_block_laws.SelectedPhysicalHomogeneity
import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshOriginalProcess

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set PhysicalProfile
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Topology Classical FiniteApertureMesh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace DyadicShapeTimeLimits

variable {γ β m : ℝ} {F : CriticalInput γ β m} {S : CriticalDyadicMeshes F}
    (R : DyadicShapeTimeLimits S)

noncomputable abbrev originalLabelAt (u : ℝ) (l : ℕ) :=
  finiteGridTag (matchedLabelGrid (R.precisionAt l) m u (R.timeAt l) (R.normalAt l))

noncomputable abbrev zeroDataAt (u : ℝ) (l : ℕ) :=
  finiteGridTag (dataDepthGrid (R.precisionAt l) (fun _ : Fin 4 => 0)
    (matchedPrefixData (R.precisionAt l) m u (R.timeAt l) (R.normalAt l)
      (R.VAt l ∘ R.particleAt l) (R.AAt l ∘ R.particleAt l)))

theorem timeAt_abs_le_one (l : ℕ) (ω : (R.meshAt l).Ω) : |R.timeAt l ω| ≤ 1 := by
  obtain ⟨h0, h1⟩ := ((F.seq.data (S.index (R.shape.index l))).time ((R.meshAt l).source ω).2).1
  exact abs_le.mpr ⟨by linarith only [h0], h1⟩

/-- The zero-data-depth part of any original physical observation has
uniform bounded entropy, independent of the original particle alphabet. -/
theorem zeroDataAt_entropy_bound (u : ℝ) (l : ℕ) :
    Obs.ent (R.meshAt l).p (R.zeroDataAt u l) ≤ 4 * (Real.log 2 + Real.log 17) := by
  let data := matchedPrefixData (R.precisionAt l) m u (R.timeAt l) (R.normalAt l)
    (R.VAt l ∘ R.particleAt l) (R.AAt l ∘ R.particleAt l)
  have hdata (ω : (R.meshAt l).Ω) (j : Fin 4) : |data ω j| ≤ (8 : ℕ) := by
    have hc : |scalarDepthRepresentative (R.precisionAt l) u (R.timeAt l ω)| ≤ 1 := by
      simpa only [Nat.cast_one] using scalarDepthRepresentative_abs_le_nat
        (R.precisionAt l) u (R.timeAt l ω) 1
        (by simpa only [Nat.cast_one] using R.timeAt_abs_le_one l ω)
    have hr : |scalarDepthRepresentative (R.precisionAt l) (m * u) (R.normalAt l ω)| ≤ 1 := by
      simpa only [Nat.cast_one] using scalarDepthRepresentative_abs_le_nat
        (R.precisionAt l) (m * u) (R.normalAt l ω) 1
        (by simpa only [Nat.cast_one] using (R.meshAt l).originalSlope_abs ω)
    have hb := particleFrame_abs_le hc hr
      ((F.seq.data (S.index (R.shape.index l))).norm (R.particleAt l ω)).1
      ((F.seq.data (S.index (R.shape.index l))).norm (R.particleAt l ω)).2 j
    simpa only [data, matchedPrefixData, Function.comp_apply, Nat.cast_ofNat,
      show (4 : ℝ) * 2 = 8 by norm_num] using hb
  have hc := dataDepthGrid_log_card_bound (R.precisionAt_pos l) (R.precisionAt_lt_one l).le
    (B := 0) le_rfl (fun _ : Fin 4 => 0) (fun _ => le_rfl) data 8 hdata
  have heq : Obs.ent (R.meshAt l).p (R.zeroDataAt u l) =
      Obs.ent (R.meshAt l).p (dataDepthGrid (R.precisionAt l) (fun _ : Fin 4 => 0) data) := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [zeroDataAt, finiteGridTag, Subtype.mk.injEq, data]
  rw [heq]
  exact (Obs.ent_le_log_card (R.meshAt l).nonneg (R.meshAt l).prob _).trans
    (by simpa only [Nat.cast_ofNat, zero_mul, zero_add, Nat.reduceMul, Nat.reduceAdd] using hc)

theorem zeroDataAt_entropy_tendsto (u : ℝ) :
    Tendsto (fun l => Obs.ent (R.meshAt l).p (R.zeroDataAt u l) /
      Real.log (1 / R.precisionAt l)) atTop (𝓝 (0 : ℝ)) := by
  apply squeeze_zero (fun l => div_nonneg
    (Obs.ent_nonneg (R.meshAt l).nonneg (R.meshAt l).prob _) 
    (Real.log_pos ((one_lt_div (R.precisionAt_pos l)).mpr (R.precisionAt_lt_one l))).le)
    (fun l => div_le_div_of_nonneg_right (R.zeroDataAt_entropy_bound u l)
      (Real.log_pos ((one_lt_div (R.precisionAt_pos l)).mpr (R.precisionAt_lt_one l))).le)
    (show Tendsto (fun l => (4 * (Real.log 2 + Real.log 17)) / Real.log (1 / R.precisionAt l))
      atTop (𝓝 (0 : ℝ)) from tendsto_const_nhds.div_atTop
        (Submission.Lib.BR3DepthProfiles.log_precision_tendsto R.precisionAt_pos R.precisionAt_tendsto))

end DyadicShapeTimeLimits

namespace PhysicalProfile

theorem zero_depths_admissible {m u : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) :
    matchedDepthAdmissible m (fun _ : Fin 4 => 0) u := by
  refine ⟨hu, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;>
    linarith only [hu, mul_nonneg hm hu]

end PhysicalProfile

namespace MixedSelectedMeshProfile

variable {γ β m : ℝ} (A : MixedSelectedMeshProfile γ β m)

/-- The initially selected physical tuples already homogenize joint
time/normal labels between any two fixed depths over a physical parent.
Only bounded zero-depth data are discarded. -/
theorem exists_joint_label_homogeneity (hm : 0 ≤ m) {v a b : ℝ}
    (L : Fin 4 → ℝ) (hadm : matchedDepthAdmissible m L v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ α : ℝ, Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
      (fun l ω => (A.limits.physicalAt v L l ω, A.limits.originalLabelAt a l ω))
      (A.limits.originalLabelAt b) α := by
  have hp : Fin.snoc L v ∈ matchedProfileDomain m := by
    simpa only [matchedProfileDomain, Set.mem_setOf_eq, depthTimeSplit_snoc] using hadm
  have hp0 (u : ℝ) (hu : 0 ≤ u) : Fin.snoc (fun _ : Fin 4 => 0) u ∈ matchedProfileDomain m := by
    simpa only [matchedProfileDomain, Set.mem_setOf_eq, depthTimeSplit_snoc] using
      zero_depths_admissible hm hu
  let Qp : Fin 2 → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m} :=
    ![⟨Fin.snoc L v, hp⟩, ⟨Fin.snoc (fun _ => 0) a, hp0 a ha⟩]
  let Qc : Fin 1 → {z : Fin 5 → ℝ // z ∈ matchedProfileDomain m} :=
    fun _ => ⟨Fin.snoc (fun _ => 0) b, hp0 b hb⟩
  obtain ⟨α, _hcenters, H⟩ := SelectedMixedMeshProfile.physical_homogeneity A hm false Qp Qc
  have Hraw : Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
      (fun l ω => (A.limits.physicalAt v L l ω,
        A.limits.physicalAt a (fun _ => 0) l ω))
      (A.limits.physicalAt b (fun _ => 0)) α := by
    refine homogeneous_congr_partitions _ _ _ _ _ _ ?_ ?_ H
    · intro l ω ω'
      simp only [physicalParentAt, Bool.false_eq_true, ite_false, Prod.mk.injEq,
        true_and, physicalTupleAt_eq_iff_raw, DyadicShapeTimeLimits.physicalAt,
        physicalGridObservation_eq_iff_raw, Fin.forall_fin_two, Qp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_last, Fin.snoc_castSucc]
    · intro l ω ω'
      simp only [physicalTupleAt_eq_iff_raw, DyadicShapeTimeLimits.physicalAt,
        physicalGridObservation_eq_iff_raw, Fin.forall_fin_one, Qc,
        Fin.snoc_last, Fin.snoc_castSucc]
  have Hswap : Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
      (fun l ω => (A.limits.physicalAt v L l ω,
        A.limits.physicalAt a (fun _ => 0) l ω))
      (fun l ω => (A.limits.originalLabelAt b l ω, A.limits.zeroDataAt b l ω)) α := by
    refine homogeneous_congr_partitions _ _ _ _ _ _ (fun _ _ _ => Iff.rfl) ?_ Hraw
    intro l ω ω'
    simp only [DyadicShapeTimeLimits.physicalAt, physicalGridObservation,
      DyadicShapeTimeLimits.originalLabelAt, DyadicShapeTimeLimits.zeroDataAt, Prod.mk.injEq]
    tauto
  have Hchild := homogeneous_forget_extra_child A.limits.precisionAt
    (fun l => (A.limits.meshAt l).p) _ (A.limits.originalLabelAt b) (A.limits.zeroDataAt b)
    (fun l => (A.limits.meshAt l).nonneg) (fun l => (A.limits.meshAt l).prob)
    A.limits.precisionAt_pos A.limits.precisionAt_lt_one Hswap
    (by simpa only [obs_ent_canonical] using A.limits.zeroDataAt_entropy_tendsto b)
  refine ⟨α, homogeneous_same_child_of_bounded_parent_recovery A.limits.precisionAt
    A.limits.precisionAt_pos A.limits.precisionAt_lt_one A.limits.precisionAt_tendsto
    (fun l => (A.limits.meshAt l).p) (fun l => (A.limits.meshAt l).nonneg)
    (fun l => (A.limits.meshAt l).prob) _ _ (A.limits.originalLabelAt b) Hchild
    (C := 4 * (Real.log 2 + Real.log 17)) ?_⟩
  apply Eventually.of_forall
  intro l
  have hbds := obs_parent_forget_data_bounds (A.limits.meshAt l).p (A.limits.meshAt l).nonneg
    (A.limits.meshAt l).prob (A.limits.physicalAt v L l)
    (A.limits.zeroDataAt a l) (A.limits.originalLabelAt a l)
  have hsum := add_le_add (le_of_eq hbds.1)
    (hbds.2.trans (A.limits.zeroDataAt_entropy_bound a l))
  simpa only [DyadicShapeTimeLimits.physicalAt, physicalGridObservation,
    DyadicShapeTimeLimits.zeroDataAt, DyadicShapeTimeLimits.originalLabelAt,
    obs_condEnt_canonical, zero_add] using hsum

end MixedSelectedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
