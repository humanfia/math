import Submission.Lib.RibbonPresentation

namespace Submission.Obl.Piccirillo__leeFusionRetraction

open Module

section LinearAlgebra

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

/-- A retraction respecting one subspace is equivalent to the two dimension bounds
on the subspace and its quotient. -/
theorem filtered_retraction_iff (P : Submodule K V) (Q : Submodule K W) :
    (∃ (f : V →ₗ[K] W) (g : W →ₗ[K] V),
      Function.LeftInverse g f ∧ P.map f ≤ Q ∧ Q.map g ≤ P) ↔
      finrank K P ≤ finrank K Q ∧ finrank K (V ⧸ P) ≤ finrank K (W ⧸ Q) := by
  constructor
  · rintro ⟨f, g, hgf, hf, hg⟩
    have hsub := (Submodule.map_le_iff_le_comap).mp hf
    have hquot := (Submodule.map_le_iff_le_comap).mp hg
    refine ⟨LinearMap.finrank_le_finrank_of_injective
      (f := f.restrict hsub) (fun x y h => Subtype.ext (hgf.injective (congrArg Subtype.val h))), ?_⟩
    let F := P.mapQ Q f hsub
    let G := Q.mapQ P g hquot
    have h : Function.LeftInverse G F := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ v => exact congrArg P.mkQ (hgf v)
    exact LinearMap.finrank_le_finrank_of_injective h.injective
  · rintro ⟨hp, hq⟩
    obtain ⟨P', hP⟩ := P.exists_isCompl
    obtain ⟨Q', hQ⟩ := Q.exists_isCompl
    rw [(P.quotientEquivOfIsCompl P' hP).finrank_eq,
      (Q.quotientEquivOfIsCompl Q' hQ).finrank_eq] at hq
    obtain ⟨a, ha⟩ := (finrank_le_iff_exists_linearMap).mp hp
    obtain ⟨b, hb⟩ := (finrank_le_iff_exists_linearMap).mp hq
    let e := P.prodEquivOfIsCompl P' hP
    let d := Q.prodEquivOfIsCompl Q' hQ
    let f := d.toLinearMap ∘ₗ a.prodMap b ∘ₗ e.symm.toLinearMap
    let g := e.toLinearMap ∘ₗ a.leftInverse.prodMap b.leftInverse ∘ₗ d.symm.toLinearMap
    refine ⟨f, g, ?_, ?_, ?_⟩
    · intro v
      obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
      simp [f, g, LinearMap.prodMap_apply, LinearMap.leftInverse_apply_of_inj
        (LinearMap.ker_eq_bot.mpr ha), LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hb)]
    · rintro z ⟨v, hv, rfl⟩
      let x : P := ⟨v, hv⟩
      change d (a.prodMap b (e.symm (x : V))) ∈ Q
      simp [e, d, LinearMap.prodMap_apply]
    · rintro z ⟨v, hv, rfl⟩
      let x : Q := ⟨v, hv⟩
      change e (a.leftInverse.prodMap b.leftInverse (d.symm (x : W))) ∈ P
      simp [d, e, LinearMap.prodMap_apply]

end LinearAlgebra

end Submission.Obl.Piccirillo__leeFusionRetraction
