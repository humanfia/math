import Mathlib
import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Lib.LeeFiltered
import Submission.Lib.SparseLeePairing
import Submission.Obl.Piccirillo__leeHomologyOfSparsePairing.Vectors

/-! A passing certificate gives two cycle classes and two functionals on homology.
Their evaluation matrix is the integer pairing matrix, viewed over the rationals. -/

namespace Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

open Submission.Lib BraidLee SparseLeePairing LeeFiltered

private theorem preimage_in_span {M : Type*} [AddCommGroup M] [Module ℚ M]
    (F : M →ₗ[ℚ] (Fin 2 → ℚ)) (x y : M)
    (h : F x 0 * F y 1 ≠ F y 0 * F x 1) (w : Fin 2 → ℚ) :
    ∃ r s : ℚ, F (r • x + s • y) = w := by
  let D := F x 0 * F y 1 - F y 0 * F x 1
  have hd : D ≠ 0 := sub_ne_zero.mpr h
  refine ⟨(w 0 * F y 1 - w 1 * F y 0) / D, (F x 0 * w 1 - F x 1 * w 0) / D, ?_⟩
  funext i
  fin_cases i <;> simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    field_simp [hd] <;> dsimp [D] <;> ring

private theorem descend (b : KnotBraid) (c : Certificate) (hd : detTest c)
    (z₀ : Verified b c.lowDual false c.z₀) (z₁ : Verified b c.lowDual false c.z₁)
    (f₀ : Verified b c.lowDual true c.f₀) (f₁ : Verified b c.lowDual true c.f₁) :
    ∃ F : homology b →ₗ[ℚ] (Fin 2 → ℚ), Function.Surjective F ∧
      (filteredHomology b).map F = (if c.lowDual then ⊥ else ⊤) := by
  let E : LeeFiltered.Chain b 0 →ₗ[ℚ] (Fin 2 → ℚ) := LinearMap.pi ![row b c.f₀, row b c.f₁]
  have hB : boundaries b ≤ E.ker := by
    intro v hv
    funext i
    fin_cases i
    · exact f₀.kill_boundaries hv
    · exact f₁.kill_boundaries hv
  let F := ((boundaries b).liftQ E hB).comp (homology b).subtype
  let x : homology b := ⟨(boundaries b).mkQ (vector b c.z₀), _, z₀.cycle, rfl⟩
  let y : homology b := ⟨(boundaries b).mkQ (vector b c.z₁), _, z₁.cycle, rfl⟩
  have hdet : F x 0 * F y 1 ≠ F y 0 * F x 1 := by
    change row b c.f₀ (vector b c.z₀) * row b c.f₁ (vector b c.z₁) ≠
      row b c.f₀ (vector b c.z₁) * row b c.f₁ (vector b c.z₀)
    rw [z₀.pair, z₁.pair, z₁.pair, z₀.pair]
    exact_mod_cast hd
  refine ⟨F, fun w => ?_, ?_⟩
  · obtain ⟨r,s,h⟩ := preimage_in_span F x y hdet w
    exact ⟨r • x + s • y, h⟩
  · cases e : c.lowDual
    · simp only [Bool.false_eq_true, ite_false]
      have hx : x ∈ filteredHomology b := ⟨_, ⟨(e ▸ z₀).high_cycle, z₀.cycle⟩, rfl⟩
      have hy : y ∈ filteredHomology b := ⟨_, ⟨(e ▸ z₁).high_cycle, z₁.cycle⟩, rfl⟩
      apply top_unique
      intro w _
      obtain ⟨r,s,h⟩ := preimage_in_span F x y hdet w
      exact ⟨_, (filteredHomology b).add_mem ((filteredHomology b).smul_mem r hx)
        ((filteredHomology b).smul_mem s hy), h⟩
    · simp only [ite_true]
      apply le_antisymm _ bot_le
      rintro _ ⟨u,hu,rfl⟩
      obtain ⟨v,⟨hv,_⟩,he⟩ := hu
      change (boundaries b).mkQ v = u.val at he
      change (boundaries b).liftQ E hB u.val = 0
      rw [← he]
      change E v = 0
      funext i
      fin_cases i
      · exact (show Verified b true true c.f₀ from e ▸ f₀).kill_high hv
      · exact (show Verified b true true c.f₁ from e ▸ f₁).kill_high hv

end Submission.Obl.Piccirillo__leeHomologyOfSparsePairing

open Submission.Lib SparseLeePairing Submission.Obl.Piccirillo__leeHomologyOfSparsePairing in
theorem Submission.Piccirillo.leeHomologyOfSparsePairing : ∀ (b : Submission.Lib.BraidLee.KnotBraid) (c : Submission.Lib.SparseLeePairing.Certificate), Submission.Lib.SparseLeePairing.check b c = true → ∃ F : Submission.Lib.LeeFiltered.homology b →ₗ[ℚ] (Fin 2 → ℚ), Function.Surjective F ∧ (Submission.Lib.LeeFiltered.filteredHomology b).map F = (if c.lowDual then ⊥ else ⊤) := by
  intro b c hc
  obtain ⟨hd,t,cover,hz₀,hz₁,hf₀,hf₁⟩ := check_spec hc
  have verify {v : Chain} {d : Bool} (h : checkChain b t c.lowDual d v = true)
      (incl : v ⊆ c.z₀ ++ c.z₁ ++ c.f₀ ++ c.f₁) : Verified b c.lowDual d v :=
    verified_of_checkChain (cover.mono incl) h
  apply descend b c hd (verify hz₀ ?_) (verify hz₁ ?_) (verify hf₀ ?_) (verify hf₁ ?_)
  all_goals intro x hx; simp [hx]
