-- Adapted from: here:o150
import Mathlib

open Set Filter Topology

namespace Submission.Lib.CylinderReflection

namespace CylinderStrips

variable {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]

/-- Place the n-th closed strip, identifying its right boundary with the left
boundary of the next strip by the given change of coordinates. -/
noncomputable def place (d : M ≃ₜ M) (n : ℤ) : C(M × unitInterval,M × ℝ) :=
  ⟨fun p => ((d ^ (-n)) p.1, (n : ℝ) + p.2.val), by fun_prop⟩

theorem seam (d : M ≃ₜ M) (n : ℤ) (x : M) :
    place d (n+1) (d x,0) = place d n (x,1) := by
  apply Prod.ext
  · change (d ^ (-(n+1))) (d x) = (d ^ (-n)) x
    rw [← Homeomorph.mul_apply,← zpow_add_one]
    congr 2
    omega
  · simp [place]

theorem covers (d : M ≃ₜ M) (z : M × ℝ) : ∃ n p, place d n p = z := by
  let n := ⌊z.2⌋
  let u : unitInterval := ⟨Int.fract z.2,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  refine ⟨n,((d ^ (-n)).symm z.1,u),Prod.ext ?_ ?_⟩
  · exact (d ^ (-n)).apply_symm_apply _
  · change (n:ℝ) + Int.fract z.2 = z.2
    change (⌊z.2⌋ : ℝ) + (z.2 - ⌊z.2⌋) = z.2
    abel

/-- Continuous maps on the closed strips paste along their boundary values.
No isotopy assumption on the gluing homeomorphism is needed. -/
theorem paste (d : M ≃ₜ M) (G : ℤ → C(M × unitInterval,B))
    (agree : ∀ n x, G (n+1) (d x,0) = G n (x,1)) :
    ∃ F : C(M × ℝ,B), ∀ n p, F (place d n p) = G n p := by
  let F (z : M × ℝ) : B :=
    G ⌊z.2⌋ ((d ^ (-⌊z.2⌋)).symm z.1,
      ⟨Int.fract z.2,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
  have early (n : ℤ) (m : M) (u : unitInterval) (small : u.val < 1) :
      F (place d n (m,u)) = G n (m,u) := by
    have floor : ⌊(n:ℝ) + u.val⌋ = n := by
      rw [Int.floor_intCast_add,Int.floor_eq_zero_iff.mpr ⟨u.2.1,small⟩,add_zero]
    have fr : Int.fract ((n:ℝ) + u.val) = u.val := by
      change (n:ℝ) + u.val - ↑⌊(n:ℝ) + u.val⌋ = u.val
      rw [floor]
      abel
    dsimp only [F,place,ContinuousMap.coe_mk]
    simp only [floor,Homeomorph.symm_apply_apply]
    congr 2
    exact Subtype.ext fr
  have onStrip (n : ℤ) (p : M × unitInterval) : F (place d n p) = G n p := by
    rcases p with ⟨m,u⟩
    by_cases last : u = 1
    · subst u
      rw [← seam,← agree]
      exact early _ _ _ zero_lt_one
    · exact early n m u (lt_of_le_of_ne u.2.2 (fun h => last (Subtype.ext h)))
  let S (n : ℤ) : Set (M × ℝ) := Prod.snd ⁻¹' Icc (n:ℝ) (n+1)
  have lf : LocallyFinite S :=
    (locallyFinite_Icc_of_tendsto (tendsto_intCast_atTop_atTop (R := ℝ))
      ((tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_add (tendsto_const_nhds (x := (1:ℝ))))).preimage_continuous continuous_snd
  have cov : ⋃ n, S n = univ := eq_univ_of_forall fun z =>
    mem_iUnion.mpr ⟨⌊z.2⌋,Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  refine ⟨⟨F,lf.continuous cov (fun _ => isClosed_Icc.preimage continuous_snd) (fun n => ?_)⟩,onStrip⟩
  let coord (z : S n) : M × unitInterval :=
    ((d ^ (-n)).symm z.val.1,⟨z.val.2 - n,sub_nonneg.mpr z.2.1, by linarith [z.2.2]⟩)
  have hc : Continuous coord := by
    dsimp only [coord]
    fun_prop
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine ((G n).continuous.comp hc).congr fun z => ?_
  change G n (coord z) = F z.val
  rw [← onStrip]
  congr 1
  apply Prod.ext
  · exact (d ^ (-n)).apply_symm_apply _
  · change (n:ℝ) + (z.val.2 - n) = z.val.2
    abel

end CylinderStrips

end Submission.Lib.CylinderReflection
