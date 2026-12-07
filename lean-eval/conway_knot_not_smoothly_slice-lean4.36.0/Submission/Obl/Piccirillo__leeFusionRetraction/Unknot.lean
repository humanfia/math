import Submission.Lib.LeeMovieRank

namespace Submission.Obl.Piccirillo__leeFusionRetraction

open Submission.Lib Module
open RibbonPresentation LeeMovieRank

/-- With just one allowed enhancement, the evaluation rank is the dimension of its column. -/
private theorem one_column {ι : Type} [Fintype ι] (deg : ι → ℤ) (rows : Matrix Bool ι ℚ)
    (dual : Bool) (k : ℤ) (i : ι)
    (cutoff : ∀ j, ((if dual then -deg j else deg j) < k) ↔ j ≠ i)
    (nonzero : (fun o => rows o i) ≠ 0) : filteredRank deg rows ⊤ dual k = 1 := by
  classical
  let Low := {j : ι // (if dual then -deg j else deg j) < k}
  let proj := LinearMap.funLeft ℚ ℚ (Subtype.val : Low → ι)
  have hker : proj.ker = ℚ ∙ Pi.single i 1 := by
    apply le_antisymm
    · intro x hx
      refine Submodule.mem_span_singleton.mpr ⟨x i, ?_⟩
      ext j
      by_cases h : j = i
      · simp [h]
      · have hzero : x j = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨j, (cutoff j).mpr h⟩
        simp [Pi.single_eq_of_ne h, hzero]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      funext j
      exact Pi.single_eq_of_ne ((cutoff _).mp j.property) _
  change finrank ℚ ((⊤ ⊓ proj.ker).map rows.mulVecLin) = 1
  rw [top_inf_eq, hker, Submodule.map_span, Set.image_singleton]
  change finrank ℚ (ℚ ∙ (rows.mulVec (Pi.single i 1))) = 1
  rw [Matrix.mulVec_single_one]
  exact finrank_span_singleton nonzero

private theorem circle_rank (dual : Bool) :
    rank KnotEnd.unknot.diagram dual (if dual then 0 else 1) = 1 := by
  let label (s : Bool) := fun _ : Fin 1 => s
  have hlabel (l : Fin 1 → Bool) : l = label (l 0) := by
    funext k
    rw [Subsingleton.elim k (0 : Fin 1)]
  change filteredRank (fun l : Fin 1 → Bool => (1 : ℤ) - 2 * (Nat.card {i : Fin 1 // l i = true} : ℤ))
    (fun o l => character o l) ⊤ dual (if dual then 0 else 1) = 1
  apply one_column _ _ _ _ (label dual)
  · intro j
    rw [hlabel j]
    generalize j 0 = b
    cases dual <;> cases b <;> simp [label, funext_iff]
  · intro hz
    have h := congrFun hz false
    simp [character, label] at h

theorem unknot_endpoint_ranks :
    rank KnotEnd.unknot.diagram false 1 = finrank ℚ LeeFiltered.unknotHigh ∧
    rank KnotEnd.unknot.diagram true 0 = finrank ℚ ((ℚ × ℚ) ⧸ LeeFiltered.unknotHigh) := by
  have hdim := Submodule.finrank_quotient_add_finrank LeeFiltered.unknotHigh
  rw [LeeFiltered.finrank_unknotHigh, Module.finrank_prod, CommSemiring.finrank_self] at hdim
  have hf : rank KnotEnd.unknot.diagram false 1 = 1 := circle_rank false
  have hd : rank KnotEnd.unknot.diagram true 0 = 1 := circle_rank true
  rw [hf, hd, LeeFiltered.finrank_unknotHigh]
  omega

end Submission.Obl.Piccirillo__leeFusionRetraction
