import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.TorusPages
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.FreeLoops

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Function Set LeanEval.KnotTheory
open Lib.BraidedSurface Lib.RibbonSurface Lib.RibbonBoundary Lib.DiskMeridians

noncomputable section

theorem phase_add_int (t : ℝ) (k : ℤ) : phase (t+k) = phase t :=
  (phase_eq_iff _ _).mpr ⟨k, rfl⟩

private theorem injective_tubePoint (t : ℝ) : Injective (tubePoint (phase t)) := by
  intro z w e
  have hn : phase t ≠ 0 := norm_pos_iff.mp ((phase_norm t).trans_gt zero_lt_one)
  have hor : (phase t).re ≠ 0 ∨ (phase t).im ≠ 0 := by
    by_contra! h
    exact hn (Complex.ext h.1 h.2)
  apply Complex.ext
  · rcases hor with hr | hi
    · have eq := congrArg (fun v : R3 => v 0) e
      change (2+z.re)*(phase t).re = (2+w.re)*(phase t).re at eq
      linarith [mul_right_cancel₀ hr eq]
    · have eq := congrArg (fun v : R3 => v 1) e
      change (2+z.re)*(phase t).im = (2+w.re)*(phase t).im at eq
      linarith [mul_right_cancel₀ hi eq]
  · exact congrArg (fun v : R3 => v 2) e

namespace RimClocks

variable {d n : ℕ} {P : Projection d n} (A : RimClocks P) {q : Plane → ℂ}

/-- A single lift of the actual rim, parametrized by real base angle. -/
def track (hq : FiberEmbedding P q) (l : A.Label) : C(ℝ,R3) where
  toFun t := tubePoint (phase t) (q (A.source l t))
  continuous_toFun := tubePoint_continuous.comp
    (((continuous_subtype_val.comp phaseCircle_continuous).congr coe_phaseCircle).prodMk
      (hq.1.continuous.comp (A.source_continuous l)))

theorem track_injective (hq : FiberEmbedding P q) (t : ℝ) :
    Injective fun l => A.track hq l t :=
  (injective_tubePoint t).comp (A.coordinates_injective hq t)

theorem track_periodic (hq : FiberEmbedding P q) (l : A.Label) :
    Periodic (A.track hq l) (A.degree l.1 : ℝ) := by
  rcases l with ⟨i,j⟩
  intro t
  change tubePoint (phase (t + (A.degree i : ℝ))) _ = tubePoint (phase t) _
  rw [(phase_eq_iff _ _).mpr ⟨A.degree i, by push_cast; rfl⟩]
  apply congrArg (tubePoint (phase t))
  apply congrArg q
  apply (rimParameter_eq_iff i _ _).mpr
  refine ⟨1, (A.clock i).injective ?_⟩
  simp only [Int.cast_one, A.shift, OrderIso.apply_symm_apply]
  ring

theorem track_firstReturn (hq : FiberEmbedding P q) (l : A.Label) (j : ℕ)
    (hj : 0 < j) (hlt : j < A.degree l.1) : A.track hq l j ≠ A.track hq l 0 := by
  rcases l with ⟨i,b⟩
  intro h
  have hp : phase j = phase 0 := (phase_eq_iff _ _).mpr ⟨j, by simp⟩
  change tubePoint (phase j) _ = tubePoint (phase 0) _ at h
  rw [hp] at h
  have hq' := injective_tubePoint 0 h
  have hbase := ((A.source_mem ⟨i,b⟩ j).2.trans hp).trans (A.source_mem ⟨i,b⟩ 0).2.symm
  have hs := hq.2.2.1 (A.source_mem ⟨i,b⟩ j).1 (A.source_mem ⟨i,b⟩ 0).1 (Prod.ext hbase hq')
  obtain ⟨k,hk⟩ := (rimParameter_eq_iff i _ _).mp hs
  have he := congrArg (A.clock i) hk
  rw [drift_int (A.shift i), OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at he
  have hr : (j : ℝ) = (k : ℝ) * A.degree i := by linarith only [he]
  have hz : (j : ℤ) = k * A.degree i := by exact_mod_cast hr
  have hd : A.degree i ∣ j := Int.natCast_dvd_natCast.mp ⟨k, hz.trans (mul_comm ..)⟩
  exact hlt.not_ge (Nat.le_of_dvd hj hd)

end RimClocks

/-- A continuous lift through a finite disjoint listing agrees with one listed
track on the whole real line. -/
theorem track_eq_of_mem_range {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    (f : ι → C(ℝ,X)) (hf : ∀ t, Injective fun i => f i t) (s : C(ℝ,X))
    (hs : ∀ t, s t ∈ range (fun i => f i t)) : ∃ i, s = f i := by
  classical
  obtain ⟨i,hi⟩ := hs 0
  let E (j : ι) := {t | s t = f j t}
  have hc (j : ι) : IsClosed (E j) := isClosed_eq s.continuous (f j).continuous
  have hcompl : (E i)ᶜ = ⋃ j : {j : ι // j ≠ i}, E j.val := by
    ext t
    constructor
    · intro h
      obtain ⟨j,hj⟩ := hs t
      have hji : j ≠ i := fun he => h (he ▸ hj.symm)
      exact mem_iUnion.mpr ⟨⟨j,hji⟩,hj.symm⟩
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      intro ht
      exact j.property (hf t (hj.symm.trans ht))
  have hcl : IsClopen (E i) := by
    refine ⟨hc i, ?_⟩
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun j => hc j.val
  have hall := hcl.eq_univ ⟨0,hi.symm⟩
  exact ⟨i,ContinuousMap.ext fun t => (hall ▸ mem_univ t : t ∈ E i)⟩

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
