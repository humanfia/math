import Mathlib
import Submission.Obl.hs304_factorial_rank_one_colimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits

noncomputable section

namespace Submission.Obl.hs304_odd_doldkan_integral_rational_homology_equiv

/-- The coefficient sequence with successive multipliers `2, 3, 4, ...`. -/
def factorialDiagram : ℕ ⥤ AddCommGrpCat.{0} :=
  Functor.ofSequence (X := fun _ => AddCommGrpCat.of ℤ)
    (fun k => (k + 2) • 𝟙 (AddCommGrpCat.of ℤ))

abbrev factorialColimit : AddCommGrpCat.{0} := colimit factorialDiagram

abbrev factorialStep (k : ℕ) : ℤ →ₗ[ℤ] ℤ :=
  ((k + 2) • 𝟙 (AddCommGrpCat.of ℤ)).hom.toIntLinearMap

abbrev factorialStage (k : ℕ) : ℤ →ₗ[ℤ] factorialColimit :=
  (colimit.ι factorialDiagram k).hom.toIntLinearMap

lemma factorialStage_compatible (k : ℕ) :
    (factorialStage (k + 1)).comp (factorialStep k) = factorialStage k := by
  apply LinearMap.ext
  intro x
  change (((k + 2) • 𝟙 (AddCommGrpCat.of ℤ)) ≫
    colimit.ι factorialDiagram (k + 1)) x = (colimit.ι factorialDiagram k) x
  have h := colimit.w factorialDiagram (homOfLE (Nat.le_succ k))
  rw [factorialDiagram, Functor.ofSequence_map_homOfLE_succ] at h
  exact ConcreteCategory.congr_hom h x

lemma factorialStage_universal (P : Type) [AddCommGroup P] [hP : Module ℤ P]
    (g : ℕ → ℤ →ₗ[ℤ] P)
    (hg : ∀ k, (g (k + 1)).comp (factorialStep k) = g k) :
    ∃! L : factorialColimit →ₗ[ℤ] P,
      ∀ k, L.comp (factorialStage k) = g k := by
  have hmodule : hP = AddCommGroup.toIntModule P := Subsingleton.elim _ _
  subst hP
  let c : Cocone factorialDiagram :=
    { pt := AddCommGrpCat.of P
      ι := NatTrans.ofSequence
        (fun k => AddCommGrpCat.ofHom (g k).toAddMonoidHom)
        (fun k => by
          simp only [Functor.const_obj_map]
          apply AddCommGrpCat.ext
          intro x
          change (g (k + 1))
            ((factorialDiagram.map (homOfLE (Nat.le_succ k))) x) = g k x
          simp only [factorialDiagram, Functor.ofSequence_map_homOfLE_succ]
          change (g (k + 1)) ((k + 2) • x) = g k x
          exact LinearMap.congr_fun (hg k) x) }
  refine ⟨(colimit.desc factorialDiagram c).hom.toIntLinearMap, ?_, ?_⟩
  · intro k
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom (colimit.ι_desc c k) x
  · intro L hL
    have h : AddCommGrpCat.ofHom L.toAddMonoidHom = colimit.desc factorialDiagram c := by
      apply colimit.hom_ext
      intro k
      rw [colimit.ι_desc]
      apply AddCommGrpCat.ext
      intro x
      exact LinearMap.congr_fun (hL k) x
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom h x

/-- The coefficient colimit is rational, by the accepted rank-one colimit theorem. -/
theorem factorialColimit_equiv :
    Nonempty (factorialColimit ≃ₗ[ℤ] ℚ) := by
  apply (Submission.hs304_factorial_rank_one_colimit ℤ factorialColimit
    factorialStep factorialStage factorialStage_compatible factorialStage_universal
    (LinearEquiv.refl ℤ ℤ) ?_).1
  intro k x
  change (k + 2) • x = ((k + 2 : ℕ) : ℤ) * x
  exact nsmul_eq_mul _ _

end Submission.Obl.hs304_odd_doldkan_integral_rational_homology_equiv
