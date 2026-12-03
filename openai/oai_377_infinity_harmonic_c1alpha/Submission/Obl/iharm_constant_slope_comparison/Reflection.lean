import Submission.Obl.iharm_constant_slope_comparison.Frame

open Filter
open scoped Topology

namespace Submission.Obl.iharm_constant_slope_comparison

open Submission.Seed.IHarm Submission.Lib.IHarmTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def timeReflection : (E × ℝ) ≃L[ℝ] E × ℝ where
  toFun z := (z.1, -z.2)
  invFun z := (z.1, -z.2)
  map_add' z w := by ext <;> simp [add_comm]
  map_smul' c z := by ext <;> simp
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

lemma timeReflection_apply (z : E × ℝ) :
    timeReflection z = (z.1, -z.2) := rfl

lemma timeReflection_symm_apply (z : E × ℝ) :
    (timeReflection (E := E)).symm z = (z.1, -z.2) := rfl

lemma timeReflection_direction (L : (E × ℝ) →L[ℝ] ℝ) :
    timeReflection.symm (spaceTimeDirection
      (-(L.comp timeReflection.symm.toContinuousLinearMap))) =
      -spaceTimeDirection L := by
  have hL : (-(L.comp timeReflection.symm.toContinuousLinearMap)).comp
      (ContinuousLinearMap.inl ℝ E ℝ) =
      -(L.comp (ContinuousLinearMap.inl ℝ E ℝ)) := by
    ext h
    simp [timeReflection_symm_apply]
  change ((InnerProductSpace.toDual ℝ E).symm
    ((-(L.comp timeReflection.symm.toContinuousLinearMap)).comp
      (ContinuousLinearMap.inl ℝ E ℝ)), -(1 : ℝ)) = _
  rw [hL, map_neg]
  rfl

set_option maxHeartbeats 800000 in
lemma admissible_time_reverse_neg {C0 : ℝ} {v : E × ℝ → ℝ}
    (hv : Admissible C0 v) : Admissible C0 (fun z : E × ℝ => -v (z.1, -z.2)) := by
  have hneg : IsDirSubsolution (fun L => spaceTimeDirection (-L)) Set.univ
      (fun z => -v z) := by
    apply dirSubsolution_neg_iff.mpr
    intro z _ φ hφ heq hlower
    exact (hv.2.1 z φ hφ heq).2 hlower
  have hsub : IsDirSubsolution spaceTimeDirection Set.univ v := by
    intro z _ φ hφ heq hupper
    exact (hv.2.1 z φ hφ heq).1 hupper
  have hsub' := dirSubsolution_affine_pullback hneg (timeReflection (E := E)) 0
  have hneg' := dirSubsolution_affine_pullback hsub (timeReflection (E := E)) 0
  have hdir (L : (E × ℝ) →L[ℝ] ℝ) :
      timeReflection.symm (spaceTimeDirection
        (L.comp timeReflection.symm.toContinuousLinearMap)) =
      -spaceTimeDirection (-L) := by
    simpa only [ContinuousLinearMap.neg_comp, neg_neg] using
      timeReflection_direction (-L)
  simp only [add_zero, Set.preimage_univ, timeReflection_direction] at hsub'
  simp only [add_zero, Set.preimage_univ, hdir] at hneg'
  have hs : IsDirSubsolution spaceTimeDirection Set.univ
      (fun z : E × ℝ => -v (z.1, -z.2)) := by
    apply (dirSubsolution_smul_direction_iff (ξ := spaceTimeDirection (E := E))
      (fun _ => (-1 : ℝ)) (fun _ => by norm_num)).mp
    simpa only [neg_one_smul, timeReflection_apply] using hsub'
  have hn : IsDirSubsolution (fun L => spaceTimeDirection (-L)) Set.univ
      (fun z : E × ℝ => v (z.1, -z.2)) := by
    apply (dirSubsolution_smul_direction_iff (ξ := fun L : (E × ℝ) →L[ℝ] ℝ => spaceTimeDirection (-L))
      (fun _ => (-1 : ℝ)) (fun _ => by norm_num)).mp
    simpa only [neg_one_smul, timeReflection_apply] using hneg'
  refine ⟨(hv.1.comp (by fun_prop)).neg, ?_, ?_⟩
  · intro z φ hφ heq
    refine ⟨hs z (Set.mem_univ z) φ hφ heq, ?_⟩
    have hn' : IsDirSubsolution (fun L => spaceTimeDirection (-L)) Set.univ
        (fun z => -(-v (z.1, -z.2))) := by
      simpa only [neg_neg] using hn
    exact (dirSubsolution_neg_iff.mp hn') z (Set.mem_univ z) φ hφ heq
  · intro x t r hr
    obtain ⟨p, a, hp⟩ := hv.2.2 x (-t) r hr
    refine ⟨-p, a, ?_⟩
    intro h ℓ hℓ hh
    have hbound := hp h (-ℓ) (by simpa only [abs_neg] using hℓ) (by
      simpa only [neg_smul, smul_neg] using hh)
    have heq : -t + -ℓ = -(t + ℓ) := by ring
    rw [heq] at hbound
    change |-v (x + h, -(t + ℓ)) - -v (x, -t) - inner ℝ (-p) h -
      (a - ‖-p‖ ^ 2 / 2) * ℓ| ≤ C0 * r
    calc
      _ = |-(v (x + h, -(t + ℓ)) - v (x, -t) - inner ℝ p h -
          (a - ‖p‖ ^ 2 / 2) * (-ℓ))| := by
        congr 1
        simp only [inner_neg_left, norm_neg]
        ring
      _ ≤ _ := by simpa only [abs_neg] using hbound

lemma HasLogGrowth.time_reverse_neg {v : E × ℝ → ℝ} (hv : HasLogGrowth v) :
    HasLogGrowth (fun z : E × ℝ => -v (z.1, -z.2)) := by
  obtain ⟨C, hC, hg⟩ := hv
  refine ⟨C, hC, ?_⟩
  intro K hK x t hx ht
  simpa only [abs_neg] using hg K hK x (-t) hx (by simpa only [abs_neg] using ht)

end Submission.Obl.iharm_constant_slope_comparison
