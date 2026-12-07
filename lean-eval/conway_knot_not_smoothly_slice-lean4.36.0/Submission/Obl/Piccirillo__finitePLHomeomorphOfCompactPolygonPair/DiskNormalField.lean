import Mathlib

open Set Function Metric Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transport a nonzero section of the images of a continuous family of linear
projections along a homotopy with compact parameter space. -/
theorem transport_projected_section {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (P : unitInterval × X → E →L[ℝ] E) (cp : Continuous P)
    (idem : ∀ u v, P u (P u v) = P u v)
    (initial : ∃ f : X → E, Continuous f ∧ ∀ x, f x ≠ 0 ∧ P (0,x) (f x) = f x) :
    ∃ f : X → E, Continuous f ∧ ∀ x, f x ≠ 0 ∧ P (1,x) (f x) = f x := by
  obtain ⟨δ,pos,close⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous cp) 1 one_pos
  let t := Icc.addNSMul (zero_le_one : (0:ℝ) ≤ 1) (δ/2)
  have mono : Monotone t := Icc.monotone_addNSMul _ (half_pos pos).le
  have start : t 0 = 0 := Subtype.ext (Icc.addNSMul_zero ..)
  have step (i : ℕ) (x : X) : ‖P (t (i+1),x) - P (t i,x)‖ < 1 := by
    apply lt_of_eq_of_lt (dist_eq_norm ..).symm
    apply close
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
    exact (Icc.abs_sub_addNSMul_le _ (half_pos pos).le i ⟨mono (Nat.le_succ i),le_rfl⟩).trans_lt
      (half_lt_self pos)
  have sections (i : ℕ) : ∃ f : X → E, Continuous f ∧ ∀ x, f x ≠ 0 ∧ P (t i,x) (f x) = f x := by
    induction i with
    | zero => simpa only [start] using initial
    | succ i ih =>
      obtain ⟨f,cf,hf⟩ := ih
      refine ⟨fun x => P (t (i+1),x) (f x),?_,fun x => ⟨?_,idem ..⟩⟩
      · exact (cp.comp (continuous_const.prodMk continuous_id)).clm_apply cf
      · intro hz
        have bound := (P (t (i+1),x) - P (t i,x)).le_opNorm (f x)
        change P (t (i+1),x) (f x) = 0 at hz
        rw [sub_apply,hz,(hf x).2,zero_sub,norm_neg] at bound
        exact (not_lt_of_ge bound) (by simpa using mul_lt_mul_of_pos_right (step i x) (norm_pos_iff.mpr (hf x).1))
  obtain ⟨n,hn⟩ := Icc.addNSMul_eq_right (zero_le_one : (0:ℝ) ≤ 1) (half_pos pos)
  have finish : t n = 1 := Subtype.ext (hn n le_rfl)
  simpa only [finish] using sections n

/-- The image lines of continuous projections on the closed disk admit one
continuous choice of nonzero vectors, by transport along radii. -/
theorem continuous_disk_normal (P : ↥(closedBall (0:ℂ) 1) → E →L[ℝ] E) (cp : Continuous P)
    (idem : ∀ z v, P z (P z v) = P z v)
    (nonzero : ∃ v, P ⟨0,by simp⟩ v ≠ 0) :
    ∃ f : ↥(closedBall (0:ℂ) 1) → E, Continuous f ∧ ∀ z, f z ≠ 0 ∧ P z (f z) = f z := by
  let D := closedBall (0:ℂ) 1
  let contract (u : unitInterval × ↥D) : D := ⟨(u.1:ℝ) • (u.2:ℂ),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg u.1.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) u.1.2.2).trans (mem_closedBall_zero_iff.mp u.2.2)⟩
  have cc : Continuous contract := by
    dsimp [contract]
    fun_prop
  have start (z : D) : contract (0,z) = ⟨0,by simp [D]⟩ := Subtype.ext (zero_smul ..)
  have finish (z : D) : contract (1,z) = z := Subtype.ext (one_smul ..)
  obtain ⟨v,hv⟩ := nonzero
  have ini : ∃ f : D → E, Continuous f ∧ ∀ z, f z ≠ 0 ∧ P (contract (0,z)) (f z) = f z := by
    refine ⟨fun _ => P ⟨0,by simp⟩ v,continuous_const,fun z => ⟨hv,?_⟩⟩
    rw [start,idem]
  simpa only [comp_apply,finish] using transport_projected_section (P ∘ contract) (cp.comp cc)
    (fun u => idem (contract u)) ini

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
