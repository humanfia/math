-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/CylinderModel/RadialControl.lean.
-- Adapted from this LOT tree, o014/x0025 at 8c24416, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RadialControl.lean.
import Mathlib

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel

open Set Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The image of each vector lies a bounded distance from a positive
multiple of itself, with the multiples bounded above and away from zero. -/
def RadialControl (f : E → E) : Prop :=
  ∃ m M D : ℝ, 0 < m ∧ ∀ x, ∃ a : ℝ, m ≤ a ∧ a ≤ M ∧ ‖f x - a • x‖ ≤ D

theorem RadialControl.of_bounded {f : E → E} {D : ℝ} (hf : ∀ x, ‖f x-x‖ ≤ D) : RadialControl f :=
  ⟨1,1,D,one_pos,fun x => ⟨1,le_rfl,le_rfl,by simpa using hf x⟩⟩

theorem RadialControl.comp {f g : E → E} (hg : RadialControl g) (hf : RadialControl f) :
    RadialControl (g ∘ f) := by
  obtain ⟨m,M,D,hm,hf⟩ := hf
  obtain ⟨n,N,B,hn,hg⟩ := hg
  have hD : 0 ≤ D := by obtain ⟨a,_,_,h⟩ := hf 0; exact (norm_nonneg _).trans h
  refine ⟨n*m,N*M,B+N*D,mul_pos hn hm,fun x => ?_⟩
  obtain ⟨a,ma,aM,ha⟩ := hf x
  obtain ⟨b,nb,bN,hb⟩ := hg (f x)
  have ap := (hm.trans_le ma).le
  have bp := (hn.trans_le nb).le
  refine ⟨b*a,mul_le_mul nb ma hm.le bp,mul_le_mul bN aM ap (bp.trans bN),?_⟩
  have eq : g (f x) - (b*a)•x = (g (f x)-b•f x) + b•(f x-a•x) := by
    rw [smul_sub,smul_smul]; abel
  rw [comp_apply,eq]
  apply (norm_add_le ..).trans (add_le_add hb _)
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg bp] using
    (mul_le_mul bN ha (norm_nonneg _) (bp.trans bN))

theorem RadialControl.symm {f : E ≃ₜ E} (hf : RadialControl f) : RadialControl f.symm := by
  obtain ⟨m,M,D,hm,hf⟩ := hf
  have hM : 0 < M := by obtain ⟨a,ma,aM,_⟩ := hf 0; exact (hm.trans_le ma).trans_le aM
  refine ⟨M⁻¹,m⁻¹,m⁻¹*D,inv_pos.mpr hM,fun y => ?_⟩
  obtain ⟨a,ma,aM,h⟩ := hf (f.symm y)
  rw [f.apply_symm_apply] at h
  have ha := hm.trans_le ma
  have eq : f.symm y-a⁻¹•y = a⁻¹ • (a•f.symm y-y) := by simp [smul_sub,smul_smul,ha.ne']
  refine ⟨a⁻¹,inv_anti₀ ha aM,inv_anti₀ hm ma,?_⟩
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha.le),norm_sub_rev]
  exact mul_le_mul (inv_anti₀ hm ma) h (norm_nonneg _) (inv_nonneg.mpr hm.le)

end Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel
