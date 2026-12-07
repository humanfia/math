-- From this LOT tree, o064/x0166 at 150d5db, FreeNegativePair.lean.
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.PairRetraction
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.MorseLocalPair
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.RealCell

/-! Deform the quadratic critical sublevel to its negative coordinates, relative to the punctured orbit. -/

noncomputable section
namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.MorseCongruence

open Set Topology OrbitExcision

variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (Z : Type*) [TopologicalSpace Z]

theorem negative_pair (Q : V → ℝ) (e : V ≃L[ℝ] E × F)
    (hq : ∀ x, Q x = ‖(e x).2‖^2 - ‖(e x).1‖^2) (k : ℕ) :
    Same (sub Z Q 0) (sub Z Q 0 \ core Z 0) univ (RealCell.exitSet E (∅ : Set Z)) (k+1) := by
  let p : C(V × Z,E × Z) := ⟨fun v => ((e v.1).1,v.2),
    (continuous_fst.comp (e.continuous.comp continuous_fst)).prodMk continuous_snd⟩
  let i : C(E × Z,V × Z) := ⟨fun a => (e.symm (a.1,0),a.2),
    (e.symm.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd⟩
  have sub_iff (x : V) : Q x ≤ 0 ↔ ‖(e x).2‖ ≤ ‖(e x).1‖ := by
    rw [hq,sub_nonpos,sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have zero (v : V) (hv : Q v ≤ 0) (ha : (e v).1 = 0) : v = 0 := by
    have h := (sub_iff v).mp hv
    rw [ha,norm_zero,norm_le_zero_iff] at h
    apply e.injective
    rw [map_zero]
    exact Prod.ext ha h
  have hi (a : E × Z) : i a ∈ sub Z Q 0 := (sub_iff _).mpr (by simp [i])
  have hp (x : V × Z) (hx : x ∈ sub Z Q 0 \ core Z 0) : p x ∈ RealCell.exitSet E (∅ : Set Z) :=
    Or.inl fun hz => hx.2 (zero _ hx.1 hz)
  let H : (ContinuousMap.id (V × Z)).Homotopy (i.comp p) := {
    toFun tw := (e.symm ((e tw.2.1).1,(1-tw.1.val) • (e tw.2.1).2),tw.2.2)
    continuous_toFun := by fun_prop
    map_zero_left x := by simp
    map_one_left x := by simp [p,i] }
  have hneg (t : unitInterval) (x : V × Z) : (e (H (t,x)).1).1 = (e x.1).1 := by
    change (e (e.symm _)).1 = _
    rw [e.apply_symm_apply]
  have hstay (t : unitInterval) (x : V × Z) (hx : x ∈ sub Z Q 0) : H (t,x) ∈ sub Z Q 0 := by
    apply (sub_iff _).mpr
    change ‖(e (e.symm _)).2‖ ≤ ‖(e (e.symm _)).1‖
    rw [e.apply_symm_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.property.1)).trans ((sub_iff _).mp hx)
  refine OrbitExcision.retraction p i (fun _ _ => trivial) hp (fun a _ => hi a) ?_ ?_ H hstay ?_ k
  · rintro a (ha|ha)
    · refine ⟨hi a,fun hc => ha ?_⟩
      change e.symm (a.1,0) = 0 at hc
      have hh := congrArg (fun v => (e v).1) hc
      simpa using hh
    · exact ha.elim
  · ext x <;> simp [p,i]
  · intro t x hx
    refine ⟨hstay t x hx.1,fun hc => hx.2 (zero _ hx.1 ?_)⟩
    have hz := hneg t x
    change (H (t,x)).1 = 0 at hc
    simpa only [hc,map_zero,Prod.fst_zero] using hz.symm

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.MorseCongruence
