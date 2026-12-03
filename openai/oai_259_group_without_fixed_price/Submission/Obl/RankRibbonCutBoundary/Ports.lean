import Submission.Obl.RankRibbonCutBoundary.Model

namespace Submission.Obl.RankRibbonCutBoundary

/-- Advance once around the boundary carrying a dart. -/
def boundaryRotation {K : ℕ} (b : Option (Fin K) → ℕ) :
    Equiv.Perm (Boundary K b) :=
  Equiv.sigmaCongrRight (fun v => finRotate (b v))

/-- The boundary darts have finite names with the prescribed port lists. -/
theorem boundaryPorts (K : ℕ) (b : Option (Fin K) → ℕ)
    (hb : ∀ v, 0 < b v) :
    ∃ (d : ℕ) (r : Boundary K b ≃ Fin d)
      (q : Fin d → Option (Fin K)) (p : Option (Fin K) → List (Fin d))
      (ρ : Equiv.Perm (Fin d)),
      (∀ v, (p v).Nodup ∧ 0 < (p v).length ∧
        (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v) ∧
      (∀ v, p v = List.ofFn (fun j : Fin (b v) => r ⟨v, j⟩)) ∧
      (∀ v j, ρ (r ⟨v, j⟩) = r ⟨v, finRotate (b v) j⟩) := by
  classical
  let d := Fintype.card (Boundary K b)
  let r : Boundary K b ≃ Fin d := Fintype.equivFin _
  let q : Fin d → Option (Fin K) := fun i => (r.symm i).1
  let p : Option (Fin K) → List (Fin d) :=
    fun v => List.ofFn (fun j : Fin (b v) => r ⟨v, j⟩)
  let ρ : Equiv.Perm (Fin d) :=
    r.symm.trans ((boundaryRotation b).trans r)
  have hρ (v : Option (Fin K)) (j : Fin (b v)) :
      ρ (r ⟨v, j⟩) = r ⟨v, finRotate (b v) j⟩ := by
    simp [ρ, boundaryRotation]
  refine ⟨d, r, q, p, ρ, ?_, fun _ => rfl, hρ⟩
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.nodup_ofFn.mpr
    intro i j hij
    exact eq_of_heq (Sigma.mk.inj_iff.mp (r.injective hij)).2
  · simpa [p] using hb v
  · apply List.ext_getElem
    · simp [p]
    · intro j hj hj'
      have hjb : j < b v := by simpa [p] using hj
      simp only [p, List.getElem_rotate, List.length_ofFn,
        List.getElem_ofFn, List.getElem_map, hρ]
      apply congrArg (fun t : Fin (b v) => r ⟨v, t⟩)
      apply Fin.ext
      rw [finRotate_apply]
      simp [Fin.val_add, Nat.add_mod]
  · intro i
    constructor
    · intro hi
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hi
      rw [← hj]
      simp [q]
    · intro hi
      apply List.mem_ofFn.mpr
      have hv : (r.symm i).1 = v := hi
      subst v
      exact ⟨(r.symm i).2, r.apply_symm_apply i⟩

end Submission.Obl.RankRibbonCutBoundary
