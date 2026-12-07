import Submission.Obl.Piccirillo__rankOneOfSliceBraid.EndpointRanks

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank Module
open scoped Classical

noncomputable section

/-- A single surviving chain generator whose orientation evaluation is nonzero
gives a one-dimensional filtered image. -/
private theorem filteredRank_single {I : Type} [Fintype I] (q : I → ℤ)
    (R : Matrix Bool I ℚ) (dual : Bool) (k : ℤ) (a : I)
    (hlow : ∀ i, (if dual then -q i else q i) < k ↔ i ≠ a) (ha : R false a ≠ 0) :
    filteredRank q R ⊤ dual k = 1 := by
  let S (i : I) := (if dual then -q i else q i) < k
  let f : ℚ →ₗ[ℚ] (I → ℚ) := LinearMap.single ℚ (fun _ : I => ℚ) a
  have hS : (restrictCoordinates S).ker = f.range := by
    ext v
    constructor
    · intro hv
      change restrictCoordinates S v = 0 at hv
      refine ⟨v a, ?_⟩
      funext i
      by_cases hi : i = a
      · subst i
        simp [f]
      · have h := congrFun hv (⟨i,(hlow i).mpr hi⟩ : Subtype S)
        change v i = 0 at h
        simp [f, Pi.single_eq_of_ne hi, h]
    · rintro ⟨v,rfl⟩
      change restrictCoordinates S (f v) = 0
      ext i
      change Pi.single (M := fun _ : I => ℚ) a v i.val = 0
      exact Pi.single_eq_of_ne ((hlow _).mp i.property) _
  have hinj : Function.Injective (R.mulVecLin.comp f) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v he
    have h := congrFun he false
    change (∑ i : I, R false i * Pi.single (M := fun _ : I => ℚ) a v i) = 0 at h
    simpa [Pi.single_apply, mul_ite, ha] using h
  change finrank ℚ ((⊤ ⊓ (restrictCoordinates S).ker : Submodule ℚ _).map R.mulVecLin) = 1
  rw [top_inf_eq, hS, ← LinearMap.range_comp, LinearMap.finrank_range_of_inj hinj,
    CommSemiring.finrank_self]

/-- The crossingless circle has one ordinary generator above filtration one and
one dual generator above filtration zero. -/
theorem unknot_endpoint_rank (dual : Bool) :
    rank KnotEnd.unknot.diagram dual (if dual then 0 else 1) = 1 := by
  let q (l : Fin 1 → Bool) : ℤ := 1 - 2 * (Nat.card {i : Fin 1 // l i = true} : ℤ)
  let R : Matrix Bool (Fin 1 → Bool) ℚ := fun o l => character o l
  change filteredRank q R ⊤ dual (if dual then 0 else 1) = 1
  have cf : q (fun _ => false) = 1 := by
    simp [q, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have ct : q (fun _ => true) = -1 := by
    simp [q, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply filteredRank_single q R dual _ (fun _ => dual)
  · intro i
    have hi : i = fun _ => i 0 := funext fun j => congrArg i (Subsingleton.elim j 0)
    rw [hi]
    cases dual <;> cases hx : i 0 <;> simp [cf, ct, funext_iff]
  · simp [R, character]

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid
