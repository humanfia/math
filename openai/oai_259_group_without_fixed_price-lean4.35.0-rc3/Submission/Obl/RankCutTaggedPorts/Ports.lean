import Mathlib

namespace Submission.Obl.RankCutTaggedPorts

/-- The increasing enumeration of a finite fiber has `finRotate` as its successor. -/
theorem rotate_ofFn {A : Type*} {n : ℕ} (f : Fin n → A) :
    (List.ofFn f).rotate 1 = List.ofFn (fun j => f (finRotate n j)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hin : i < n := by simpa using hi
  let j : Fin n := ⟨i, hin⟩
  let : NeZero n := j.neZero
  simp only [List.getElem_rotate, List.length_ofFn, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp [finRotate_apply, Fin.val_add]

/-- Any enumeration of dependent boundary positions induces the required port cycles. -/
theorem ports_of_equiv {V : Type*} (b : V → ℕ) (hb : ∀ v, 0 < b v)
    {d : ℕ} (r : (Σ v, Fin (b v)) ≃ Fin d) :
    ∃ (q : Fin d → V) (p : V → List (Fin d)) (ρ : Equiv.Perm (Fin d)),
      (∀ v, (p v).Nodup ∧ 0 < (p v).length ∧
        (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v) ∧
      (∀ v, p v = List.ofFn (fun j : Fin (b v) => r ⟨v, j⟩)) ∧
      ∀ (v : V) (j : Fin (b v)), ρ (r ⟨v, j⟩) = r ⟨v, finRotate (b v) j⟩ := by
  classical
  let q : Fin d → V := fun i => (r.symm i).1
  let p : V → List (Fin d) := fun v => List.ofFn (fun j : Fin (b v) => r ⟨v, j⟩)
  let ρ : Equiv.Perm (Fin d) :=
    r.permCongr (Equiv.sigmaCongrRight fun v => finRotate (b v))
  have hρ (v : V) (j : Fin (b v)) :
      ρ (r ⟨v, j⟩) = r ⟨v, finRotate (b v) j⟩ := by
    simp [ρ]
  refine ⟨q, p, ρ, ?_, fun _ => rfl, hρ⟩
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.nodup_ofFn.mpr
    intro j k h
    exact Sigma.mk.inj_iff.mp (r.injective h) |>.2 |> eq_of_heq
  · simpa [p] using hb v
  · change (List.ofFn (fun j : Fin (b v) => r ⟨v, j⟩)).rotate 1 = _
    rw [rotate_ofFn, List.map_ofFn]
    congr 1
    funext j
    exact (hρ v j).symm
  · intro i
    simp only [p, List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩
      simp [q]
    · intro hi
      change (r.symm i).1 = v at hi
      rcases hri : r.symm i with ⟨w, j⟩
      rw [hri] at hi
      change w = v at hi
      subst w
      exact ⟨j, (congrArg r hri).symm.trans (r.apply_symm_apply i)⟩

end Submission.Obl.RankCutTaggedPorts
