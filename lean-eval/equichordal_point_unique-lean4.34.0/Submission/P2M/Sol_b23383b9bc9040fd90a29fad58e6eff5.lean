import Submission.P2M.Context_16a004840873460194b759739a84d1dd
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_equiv_projectivization
                                                                                 

open Geometry.Equichordal

theorem _root_.P2M_Sol_b23383b9bc9040fd90a29fad58e6eff5.solution (n : ℕ) :
    Continuous (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} =>
      projectivizeVector n v.val v.property) ∧
    Function.Surjective (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} =>
      projectivizeVector n v.val v.property) ∧
    (∀ (v w : Fin (n + 1) → ℂ) (hv : v ≠ 0) (hw : w ≠ 0),
      projectivizeVector n v hv = projectivizeVector n w hw ↔
        ∃ c : ℂ, c ≠ 0 ∧ w = c • v) := by
  obtain ⟨e, he, -⟩ := complexProjective_equiv_projectivization n
  refine ⟨?_, ?_, ?_⟩
  · change Continuous ((Quotient.mk (unitComplexOrbitRel n)) ∘
      (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} => unitNormalize n v.val v.property))
    apply continuous_quot_mk.comp
    apply Continuous.subtype_mk
    exact ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).inv₀
      (fun v => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr v.property))).smul
      continuous_subtype_val
  · intro p
    refine ⟨⟨(e p).rep, (e p).rep_nonzero⟩, e.injective ?_⟩
    rw [he, Projectivization.mk_rep]
  · intro v w hv hw
    constructor
    · intro h
      have heq := congrArg e h.symm
      rw [he, he] at heq
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ w v hw hv).mp heq
      exact ⟨c, Units.ne_zero c, hc.symm⟩
    · rintro ⟨c, hc, hwv⟩
      apply e.injective
      rw [he, he]
      exact ((Projectivization.mk_eq_mk_iff ℂ w v hw hv).mpr
        ⟨Units.mk0 c hc, hwv.symm⟩).symm

