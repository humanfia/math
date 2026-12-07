import Submission.Obl.br3_selected_profile_affine_block_laws.AffineExtractionLabels
import Submission.Obl.br3_selected_profile_affine_block_laws.MeshParameterEntropy

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Set PhysicalProfile
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Topology Classical FiniteApertureMesh

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace PhysicalProfile

/-- Equality of the actual joint label is equality of both original
scalar prefixes, including their integer dyadic rounding. -/
theorem original_joint_label_eq_iff {Ω : Type*} [Fintype Ω]
    (ε m a : ℝ) (time normal : Ω → ℝ) (ω ω' : Ω) :
    finiteGridTag (matchedLabelGrid ε m a time normal) ω' =
      finiteGridTag (matchedLabelGrid ε m a time normal) ω ↔
      scalarDepthBin ε a (time ω') = scalarDepthBin ε a (time ω) ∧
      scalarDepthBin ε (m * a) (normal ω') = scalarDepthBin ε (m * a) (normal ω) := by
  simp only [finiteGridTag, Subtype.mk.injEq, matchedLabelGrid, dataDepthGrid,
    funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Conditioning on an earlier joint label and an even coarser physical
cell retains the time increment, up to the normal prediction cost. -/
theorem joint_label_time_lower {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    {ε m v a b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 ≤ m) (hva : v ≤ a)
    (L : Fin 4 → ℝ) (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) :
    Obs.condEnt p (fun ω => scalarDepthBin ε b (time ω))
        (fun ω => (particle ω, scalarDepthBin ε a (time ω))) -
      Obs.condEnt p (fun ω => scalarDepthBin ε (m * a) (normal ω))
        (fun ω => (particle ω, scalarDepthBin ε a (time ω))) ≤
      Obs.condEnt p (finiteGridTag (matchedLabelGrid ε m b time normal))
        (fun ω => (physicalGridObservation ε m v L time normal particle V A ω,
          finiteGridTag (matchedLabelGrid ε m a time normal) ω)) := by
  let coarse := fun ω => (physicalGridObservation ε m v L time normal particle V A ω,
    finiteGridTag (matchedLabelGrid ε m a time normal) ω)
  let fine := fun ω => (particle ω,
    physicalGridObservation ε m a (fun _ => 0) time normal particle V A ω)
  let child := fun ω => scalarDepthBin ε b (time ω)
  have h0 := (scalar_condEnt_particle_physical_parent_bounds p hp hp1 ε m a (fun _ => 0)
    time normal particle V A child).1
  have h1 : Obs.condEnt p child fine ≤ Obs.condEnt p child coarse := by
    apply obs_condEnt_le_of_base_factor p hp hp1 child coarse fine
    intro ω ω' h
    have he := (particle_physicalGrid_eq_iff ε m a (fun _ => 0)
      time normal particle V A ω ω').mp h
    have hc := scalarDepthBin_nesting hε hε1 hva he.2.1
    have hr := scalarDepthBin_nesting hε hε1 (mul_le_mul_of_nonneg_left hva hm) he.2.2
    have hcell := (particle_physicalGrid_eq_iff ε m v L time normal particle V A ω ω').mpr
      ⟨he.1, hc, hr⟩
    exact Prod.ext (congrArg Prod.snd hcell)
      ((original_joint_label_eq_iff ε m a time normal ω ω').mpr he.2)
  have h2 : Obs.condEnt p child coarse ≤
      Obs.condEnt p (finiteGridTag (matchedLabelGrid ε m b time normal)) coarse := by
    have he := Obs.ent_le_of_factor hp
      (fun ω => (finiteGridTag (matchedLabelGrid ε m b time normal) ω, coarse ω))
      (fun ω => (child ω, coarse ω)) (fun ω ω' h => by
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨((original_joint_label_eq_iff ε m b time normal ω ω').mp h.1).1, h.2⟩)
    unfold Obs.condEnt
    simpa only [obs_ent_canonical] using sub_le_sub_right he (Obs.ent p coarse)
  exact h0.trans (h1.trans h2)

end PhysicalProfile

namespace MixedSelectedMeshProfile

variable {γ β m : ℝ} (A : MixedSelectedMeshProfile γ β m)

/-- The joint parameter child inherits the increment of the already
selected original time profile. No new law selection is used. -/
theorem joint_label_lower_of_limit
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    {v a b α : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hva : v ≤ a) (hab : a ≤ b)
    (L : Fin 4 → ℝ)
    (H : Tendsto (fun l => Obs.condEnt (A.limits.meshAt l).p
      (A.limits.originalLabelAt b l)
      (fun ω => (A.limits.physicalAt v L l ω, A.limits.originalLabelAt a l ω)) /
        Real.log (1 / A.limits.precisionAt l)) atTop (𝓝 α)) :
    A.limits.time b - A.limits.time a ≤ α := by
  have hp := A.path.real_normal_prediction hγ hγ1 hβ hm Hbase Hbelow A.chart A.b
    A.b_lipschitz A.b_eq A.matched ha
  have ht := A.limits.time_prefix_increment_tendsto hab
  have hleft : Tendsto (fun l =>
      Obs.condEnt (A.limits.meshAt l).p (A.limits.scalarBinAt false b l)
        (fun ω => (A.limits.particleAt l ω, A.limits.scalarBinAt false a l ω)) /
          Real.log (1 / A.limits.precisionAt l) -
      Obs.condEnt (A.limits.meshAt l).p (A.limits.scalarBinAt true (m * a) l)
        (fun ω => (A.limits.particleAt l ω, A.limits.scalarBinAt false a l ω)) /
          Real.log (1 / A.limits.precisionAt l)) atTop
        (𝓝 (A.limits.time b - A.limits.time a)) := by
    simpa only [sub_zero] using ht.sub hp
  apply le_of_tendsto_of_tendsto hleft H
  apply Eventually.of_forall
  intro l
  have hh := div_le_div_of_nonneg_right
    (joint_label_time_lower (b := b) (A.limits.meshAt l).p (A.limits.meshAt l).nonneg
      (A.limits.meshAt l).prob (A.limits.precisionAt_pos l)
      (A.limits.precisionAt_lt_one l).le hm.le hva L
      (A.limits.timeAt l) (A.limits.normalAt l) (A.limits.particleAt l)
      (A.limits.VAt l) (A.limits.AAt l))
    (Real.log_pos ((one_lt_div (A.limits.precisionAt_pos l)).mpr
      (A.limits.precisionAt_lt_one l))).le
  simpa only [DyadicShapeTimeLimits.scalarBinAt, Bool.false_eq_true, ite_false, ite_true,
    DyadicShapeTimeLimits.physicalAt, DyadicShapeTimeLimits.originalLabelAt,
    sub_div, obs_condEnt_canonical] using! hh

/-- Joint original-label homogeneity with its quantitative time lower
bound, on the same selected laws and over the same physical coarse cell. -/
theorem exists_joint_label_center_lower
    (hγ : 0 < γ) (hγ1 : γ < 1) (hβ : 0 ≤ β) (hm : 0 < m)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E)
    (Hbelow : ∀ E : ℝ, 0 ≤ E → E < m → ∃ δ : ℝ, 0 < δ ∧ FiniteBound γ (β - δ) E)
    {v a b : ℝ} (L : Fin 4 → ℝ) (hadm : matchedDepthAdmissible m L v)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hva : v ≤ a) (hab : a ≤ b) :
    ∃ α : ℝ, Homogeneous A.limits.precisionAt (fun l => (A.limits.meshAt l).p)
      (fun l ω => (A.limits.physicalAt v L l ω, A.limits.originalLabelAt a l ω))
      (A.limits.originalLabelAt b) α ∧ A.limits.time b - A.limits.time a ≤ α := by
  obtain ⟨α, H⟩ := A.exists_joint_label_homogeneity hm.le L hadm ha.1.le (ha.1.le.trans hab)
  refine ⟨α, H, A.joint_label_lower_of_limit hγ hγ1 hβ hm Hbase Hbelow ha hva hab L ?_⟩
  have Hmean := homogeneous_obs_condEnt_tendsto _ _ (fun l => (A.limits.meshAt l).nonneg) _ _ H
  simpa only [obs_condEnt_canonical] using Hmean

end MixedSelectedMeshProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
