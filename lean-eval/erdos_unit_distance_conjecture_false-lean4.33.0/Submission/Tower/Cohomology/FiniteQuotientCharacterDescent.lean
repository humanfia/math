import Submission.Tower.Cohomology.LocallyConstantHOne
import Submission.Tower.Cohomology.LocallyConstantGroupPullback
import Submission.Tower.Cohomology.ProfiniteCochainDescent

/-!
# Finite-quotient descent of locally constant characters

Every locally constant additive character of a profinite group factors
through a finite quotient.  The factorization is retained as an equality
under the checked cochain pullback map.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Submission.Tower.FiniteQuotientCharacterDescent

open LocallyConstantCochains
open LocallyConstantHOne
open LocallyConstantGroupPullback
open ProfiniteCochainDescent

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Type) [AddCommGroup A]

/-- Pullback of locally constant characters along a continuous group
homomorphism. -/
def characterPullback
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) :
    Character H A →ₗ[ℤ] Character G A where
  toFun χ :=
    ⟨cochainPullback G H A f hf 1 χ.cochain, by
      change d G A 1 (cochainPullback G H A f hf 1 χ.cochain) = 0
      have hcomm :=
        LinearMap.congr_fun (cochainPullback_comm_d G H A f hf 1) χ.cochain
      simp only [LinearMap.comp_apply] at hcomm
      rw [χ.cocycle] at hcomm
      simpa using hcomm⟩
  map_add' _ _ := by
    apply Subtype.ext
    rfl
  map_smul' _ _ := by
    apply Subtype.ext
    rfl

/-- The homomorphism to an open-normal quotient. -/
def quotientHom (N : OpenNormalSubgroup G) :
    G →* G ⧸ (N : Subgroup G) :=
  QuotientGroup.mk' (N : Subgroup G)

theorem continuous_quotientHom (N : OpenNormalSubgroup G) :
    Continuous (quotientHom G N) :=
  QuotientGroup.continuous_mk

/-- A character together with its factor through one finite quotient. -/
structure Descent (χ : Character G A) where
  N : OpenNormalSubgroup G
  quotientCharacter : Character (G ⧸ (N : Subgroup G)) A
  pullback_character :
    characterPullback G A (G ⧸ (N : Subgroup G))
        (quotientHom G N) (continuous_quotientHom G N)
        quotientCharacter = χ

/-- Every locally constant character factors through a finite quotient. -/
theorem exists_descent (χ : Character G A) : Nonempty (Descent G A χ) := by
  classical
  let χfun : LocallyConstant G A :=
    { toFun := fun g => χ.cochain ![g]
      isLocallyConstant :=
        χ.cochain.isLocallyConstant.comp_continuous (by fun_prop) }
  let shift : G × G → G := fun ga => ga.1 * ga.2
  have hshift : Continuous shift := continuous_fst.mul continuous_snd
  obtain ⟨N, hN⟩ :=
    exists_openNormal_invariant_locallyConstant G χfun shift hshift
      (by simp [shift])
  let Q := G ⧸ (N : Subgroup G)
  letI : Finite Q :=
    Subgroup.quotient_finite_of_isOpen (N : Subgroup G) N.isOpen
  letI : IsClosed (N : Set G) := N.toOpenSubgroup.isClosed
  letI : T1Space Q := QuotientGroup.instT1Space
  letI : DiscreteTopology Q := Finite.instDiscreteTopology
  let sec : Q → G := Quotient.out
  have hsec (q : Q) : (sec q : Q) = q := QuotientGroup.out_eq' q
  let χbarFun : Q → A := fun q => χfun (sec q)
  have hpull (g : G) :
      χbarFun (QuotientGroup.mk g : Q) = χfun g := by
    let a : G := g⁻¹ * sec (QuotientGroup.mk g : Q)
    have ha : a ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      simp [a, hsec]
    have hga : g * a = sec (QuotientGroup.mk g : Q) := by simp [a]
    simpa only [χbarFun, shift, hga] using hN g a ha
  have hmul (q r : Q) : χbarFun (q * r) = χbarFun q + χbarFun r := by
    refine Quotient.inductionOn' q ?_
    intro g
    refine Quotient.inductionOn' r ?_
    intro h
    simp only [← QuotientGroup.mk_mul (N : Subgroup G), hpull]
    change χ.cochain ![g * h] = χ.cochain ![g] + χ.cochain ![h]
    exact χ.map_mul g h
  let χbarCochain : Cochain Q A 1 :=
    { toFun := fun q => χbarFun (q 0)
      isLocallyConstant := IsLocallyConstant.of_discrete _ }
  have hχbarCocycle : d Q A 1 χbarCochain = 0 := by
    apply Cochain.ext
    intro q
    rw [show q = ![q 0, q 1] by
      ext i
      fin_cases i <;> rfl]
    rw [d_one_apply]
    change χbarFun (q 1) - χbarFun (q 0 * q 1) + χbarFun (q 0) = 0
    rw [hmul]
    abel
  let χbar : Character Q A := ⟨χbarCochain, hχbarCocycle⟩
  have hpullCharacter :
      characterPullback G A Q (quotientHom G N)
          (continuous_quotientHom G N) χbar = χ := by
    apply Subtype.ext
    apply Cochain.ext
    intro g
    rw [show g = ![g 0] by
      ext i
      fin_cases i
      rfl]
    change χbarFun (QuotientGroup.mk (g 0) : Q) = χfun (g 0)
    exact hpull (g 0)
  exact ⟨⟨N, χbar, hpullCharacter⟩⟩

/-- The quotient attached to a character descent is finite. -/
theorem quotient_finite {χ : Character G A} (D : Descent G A χ) :
    Finite (G ⧸ (D.N : Subgroup G)) :=
  Subgroup.quotient_finite_of_isOpen (D.N : Subgroup G) D.N.isOpen

end Submission.Tower.FiniteQuotientCharacterDescent
