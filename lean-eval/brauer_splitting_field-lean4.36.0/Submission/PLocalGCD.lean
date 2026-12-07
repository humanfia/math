import Submission.PLocalMarks
import Submission.IsotypicMultiplicity
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Submission.Helpers

open scoped MonoidAlgebra TensorProduct

noncomputable section

section MonomialRestrictionMultiplicity

variable {G H U V : Type}
variable [Group G] [Fintype G] [Group H] [Fintype H]
variable [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Fintype G] [Fintype H] [FiniteDimensional ℂ U]
  [FiniteDimensional ℂ V] in
/-- A monomial irreducible of a subgroup realizes its restriction
multiplicity as one of the ambient Brauer-atom multiplicities. -/
theorem exists_brauerAtom_multiplicity_eq_restriction
    (rho : Representation ℂ G V)
    (inclusion : H →* G) (hinclusion : Function.Injective inclusion)
    (eta : Representation ℂ H U)
    (hmono : Representation.IsMonomial eta) :
    ∃ a : BrauerAtom G,
      brauerMultiplicity rho a =
        Module.finrank ℂ
          (eta.IntertwiningMap (rho.comp inclusion)) := by
  rcases hmono with
    ⟨K, instGroupK, inner, chi, hinner, ⟨eeta⟩⟩
  letI : Group K := instGroupK
  have hcomposite :
      Function.Injective (inclusion.comp inner) :=
    hinclusion.comp hinner
  let einduced :
      (Representation.ind (inclusion.comp inner)
          (scalarRepresentation chi)).Equiv
        (Representation.ind inclusion eta) :=
    (indTransEquiv inner inclusion
      (scalarRepresentation chi)).trans
        (indEquiv inclusion eeta)
  have hmonomialInd :
      Representation.IsMonomial
        (Representation.ind inclusion eta) :=
    ⟨K, instGroupK, inclusion.comp inner, chi, hcomposite,
      ⟨einduced⟩⟩
  obtain ⟨a, ⟨ea⟩⟩ :=
    exists_brauerAtom_equiv_of_isMonomial
      (Representation.ind inclusion eta) hmonomialInd
  refine ⟨a, ?_⟩
  unfold brauerMultiplicity
  calc
    Module.finrank ℂ
        (a.representation.IntertwiningMap rho) =
        Module.finrank ℂ
          ((Representation.ind inclusion eta).IntertwiningMap rho) :=
      (intertwiningMapSourceEquiv rho ea).finrank_eq
    _ = Module.finrank ℂ
          (eta.IntertwiningMap (rho.comp inclusion)) :=
      finrank_ind_intertwining_eq_finrank_res
        inclusion eta rho

end MonomialRestrictionMultiplicity

section IntertwiningDimensions

variable {G A B : Type}
variable [Group G] [Fintype G]
variable [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]

/-- Over the complex numbers, the dimensions of the two intertwining
spaces between finite-group representations agree. -/
theorem finrank_intertwiningMap_comm
    (rho : Representation ℂ G A)
    (sigma : Representation ℂ G B) :
    Module.finrank ℂ (rho.IntertwiningMap sigma) =
      Module.finrank ℂ (sigma.IntertwiningMap rho) := by
  classical
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hrs :=
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      rho sigma
  have hsr :=
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      sigma rho
  have hsum :
      ∑ g : G, sigma.character g * rho.character g⁻¹ =
        ∑ g : G, rho.character g * sigma.character g⁻¹ := by
    calc
      ∑ g : G, sigma.character g * rho.character g⁻¹ =
          ∑ g : G,
            sigma.character g⁻¹ * rho.character (g⁻¹)⁻¹ := by
        exact
          (Equiv.sum_comp (Equiv.inv G)
            (fun g : G =>
              sigma.character g * rho.character g⁻¹)).symm
      _ = ∑ g : G, rho.character g * sigma.character g⁻¹ := by
        apply Finset.sum_congr rfl
        intro g _hg
        rw [inv_inv, mul_comm]
  have hcast :
      (Module.finrank ℂ (rho.IntertwiningMap sigma) : ℂ) =
        Module.finrank ℂ (sigma.IntertwiningMap rho) := by
    calc
      (Module.finrank ℂ (rho.IntertwiningMap sigma) : ℂ) =
          (Nat.card G : ℂ)⁻¹ *
            ∑ g : G,
              sigma.character g * rho.character g⁻¹ :=
        hrs.symm
      _ = (Nat.card G : ℂ)⁻¹ *
            ∑ g : G,
              rho.character g * sigma.character g⁻¹ := by
        rw [hsum]
      _ = (Module.finrank ℂ
            (sigma.IntertwiningMap rho) : ℂ) :=
        hsr
  exact_mod_cast hcast

/-- Scaling the target character scales every intertwining dimension by
the same natural number. -/
theorem finrank_intertwiningMap_of_target_character_nsmul
    {C : Type} [AddCommGroup C] [Module ℂ C]
    [FiniteDimensional ℂ C]
    (rho : Representation ℂ G A)
    (sigma : Representation ℂ G B)
    (eta : Representation ℂ G C) (m : ℕ)
    (hchar : sigma.character = m • eta.character) :
    Module.finrank ℂ (rho.IntertwiningMap sigma) =
      m * Module.finrank ℂ (rho.IntertwiningMap eta) := by
  classical
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsigma :=
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      rho sigma
  have heta :=
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      rho eta
  have hcast :
      (Module.finrank ℂ (rho.IntertwiningMap sigma) : ℂ) =
        m * Module.finrank ℂ (rho.IntertwiningMap eta) := by
    calc
      (Module.finrank ℂ (rho.IntertwiningMap sigma) : ℂ) =
          (Nat.card G : ℂ)⁻¹ *
            ∑ g : G,
              sigma.character g * rho.character g⁻¹ :=
        hsigma.symm
      _ = (Nat.card G : ℂ)⁻¹ *
            ∑ g : G,
              ((m : ℂ) * eta.character g) *
                rho.character g⁻¹ := by
        rw [hchar]
        simp only [Pi.smul_apply, nsmul_eq_mul]
      _ = (m : ℂ) *
            ((Nat.card G : ℂ)⁻¹ *
              ∑ g : G,
                eta.character g * rho.character g⁻¹) := by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        ring
      _ = (m : ℂ) *
            Module.finrank ℂ (rho.IntertwiningMap eta) := by
        rw [heta]
  exact_mod_cast hcast

/-- The endomorphism dimension of an isotypic representation with character
`m • eta.character` is `m²`. -/
theorem finrank_intertwiningMap_self_of_character_nsmul
    {C : Type} [AddCommGroup C] [Module ℂ C]
    [FiniteDimensional ℂ C]
    (sigma : Representation ℂ G B)
    (eta : Representation ℂ G C)
    [Representation.IsIrreducible eta]
    (m : ℕ)
    (hchar : sigma.character = m • eta.character) :
    Module.finrank ℂ (sigma.IntertwiningMap sigma) = m * m := by
  calc
    Module.finrank ℂ (sigma.IntertwiningMap sigma) =
        m * Module.finrank ℂ (sigma.IntertwiningMap eta) :=
      finrank_intertwiningMap_of_target_character_nsmul
        sigma sigma eta m hchar
    _ = m * Module.finrank ℂ (eta.IntertwiningMap sigma) := by
      rw [finrank_intertwiningMap_comm sigma eta]
    _ = m *
        (m * Module.finrank ℂ (eta.IntertwiningMap eta)) := by
      rw [finrank_intertwiningMap_of_target_character_nsmul
        eta sigma eta m hchar]
    _ = m * m := by
      rw [Representation.IsIrreducible.finrank_intertwiningMap_self]
      simp

end IntertwiningDimensions

section SemisimpleDivisibility

variable {p : ℕ}
variable {G U : Type} [Group G] [Fintype G]
variable [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- If every irreducible multiplicity in a complex representation is
divisible by `p`, then its equivariant endomorphism dimension is divisible
by `p²`. -/
theorem prime_sq_dvd_finrank_intertwiningMap_self
    (tau : Representation ℂ G U)
    (hdiv :
      ∀ {A : Type} [AddCommGroup A] [Module ℂ A]
        [FiniteDimensional ℂ A]
        (eta : Representation ℂ G A)
        [Representation.IsIrreducible eta],
        p ∣ Module.finrank ℂ (eta.IntertwiningMap tau)) :
    p ^ 2 ∣
      Module.finrank ℂ (tau.IntertwiningMap tau) := by
  classical
  induction hUdim : Module.finrank ℂ U using Nat.strong_induction_on
      generalizing U with
  | ind n ih =>
      by_cases hn : n = 0
      · have hUzero : Module.finrank ℂ U = 0 :=
          hUdim.trans hn
        letI : Subsingleton U :=
          Module.finrank_zero_iff.mp hUzero
        letI : Subsingleton (tau.IntertwiningMap tau) :=
          ⟨fun f g => by
            apply Representation.IntertwiningMap.ext
            apply LinearMap.ext
            intro x
            rw [show x = 0 from Subsingleton.elim _ _]
            simp⟩
        have hEndZero :
            Module.finrank ℂ (tau.IntertwiningMap tau) = 0 := by
          apply Module.finrank_zero_of_subsingleton
        rw [hEndZero]
        exact dvd_zero _
      · have hUpos : 0 < Module.finrank ℂ U := by
          rw [hUdim]
          omega
        letI : Nontrivial U :=
          Module.finrank_pos_iff.mp hUpos
        letI : NeZero (Nat.card G : ℂ) :=
          ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
        letI : tau.IsSemisimpleRepresentation := by
          infer_instance
        letI : IsSemisimpleModule ℂ[G] tau.asModule :=
          (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
            tau).mp inferInstance
        letI : Nontrivial tau.asModule :=
          tau.asModuleEquiv.toEquiv.nontrivial
        obtain ⟨S, hS⟩ :=
          IsSemisimpleModule.exists_simple_submodule ℂ[G] tau.asModule
        letI : IsSimpleModule ℂ[G] S := hS
        let eta : Representation ℂ G S :=
          Representation.ofModule' S
        letI : eta.IsIrreducible := by
          rw [Representation.irreducible_iff_isSimpleModule_asModule]
          let e : eta.asModule ≃ₗ[ℂ[G]] S :=
            { toFun := eta.asModuleEquiv
              invFun := eta.asModuleEquiv.symm
              left_inv := eta.asModuleEquiv.symm_apply_apply
              right_inv := eta.asModuleEquiv.apply_symm_apply
              map_add' := eta.asModuleEquiv.map_add
              map_smul' := by
                intro r x
                rw [eta.asModuleEquiv_map_smul]
                change eta.asAlgebraHom r (eta.asModuleEquiv x) =
                  r • eta.asModuleEquiv x
                simp [eta, Representation.asAlgebraHom,
                  Representation.ofModule'] }
          exact IsSimpleModule.congr e
        letI : Nontrivial S :=
          IsSimpleModule.nontrivial ℂ[G] S
        let incl : eta.IntertwiningMap tau :=
          { toLinearMap :=
              tau.asModuleEquiv.toLinearMap.comp
                (S.subtype.restrictScalars ℂ)
            isIntertwining' g := by
              ext v
              change tau.asModuleEquiv (S.subtype (eta g v)) =
                tau g (tau.asModuleEquiv (S.subtype v))
              change tau.asModuleEquiv
                (S.subtype ((MonoidAlgebra.of ℂ G g) • v)) = _
              rw [S.subtype.map_smul, tau.asModuleEquiv_map_smul,
                Representation.asAlgebraHom_of] }
        have hincl_injective : Function.Injective incl := by
          intro x y hxy
          apply S.injective_subtype
          apply tau.asModuleEquiv.injective
          simpa [incl] using hxy
        letI : FiniteDimensional ℂ S :=
          FiniteDimensional.of_injective
            incl.toLinearMap hincl_injective
        have hincl_ne : incl ≠ 0 := by
          have hlinear : incl.toLinearMap ≠ 0 :=
            LinearMap.ne_zero_of_injective hincl_injective
          intro hzero
          apply hlinear
          simpa [incl] using
            congrArg
              Representation.IntertwiningMap.toLinearMap hzero
        let m : ℕ :=
          Module.finrank ℂ (eta.IntertwiningMap tau)
        have hmpos : 0 < m := by
          exact Module.finrank_pos_iff_exists_ne_zero.mpr
            ⟨incl, hincl_ne⟩
        have hp_m : p ∣ m :=
          hdiv eta
        let q : Module.End ℂ U :=
          complexCharacterOperator eta tau
        have hq :
            ∀ g, (tau g).comp q = q.comp (tau g) :=
          complexCharacterOperator_commutes eta tau
        let Q : Subrepresentation tau := {
          toSubmodule := LinearMap.range q
          apply_mem_toSubmodule := by
            intro g _x hx
            rcases hx with ⟨x, rfl⟩
            refine ⟨tau g x, ?_⟩
            exact
              (LinearMap.congr_fun (hq g) x).symm }
        obtain ⟨RT, hRT⟩ :=
          exists_isCompl Q
        let eProd :
            (Q.toRepresentation.prod RT.toRepresentation).Equiv tau :=
          Subrepresentation.prodEquivOfIsCompl Q RT hRT
        have hcharQ :
            Q.toRepresentation.character =
              m • eta.character := by
          have hchar :=
            character_complexCharacterRange eta tau
          rw [finrank_intertwiningMap_comm tau eta] at hchar
          exact hchar
        have hQdim :
            Module.finrank ℂ Q.toSubmodule =
              m * Module.finrank ℂ S := by
          have hone := congrFun hcharQ 1
          have hone' :
              (Module.finrank ℂ Q.toSubmodule : ℂ) =
                (m * Module.finrank ℂ S : ℕ) := by
            simpa only [Representation.char_one, Pi.smul_apply,
              nsmul_eq_mul, Nat.cast_mul] using hone
          exact_mod_cast hone'
        have hQpos :
            0 < Module.finrank ℂ Q.toSubmodule := by
          rw [hQdim]
          exact Nat.mul_pos hmpos
            (Module.finrank_pos_iff.mpr inferInstance)
        have hdimSum :
            Module.finrank ℂ Q.toSubmodule +
                Module.finrank ℂ RT.toSubmodule =
              Module.finrank ℂ U :=
          Subrepresentation.finrank_add_finrank_eq Q RT hRT
        have hmeasure :
            Module.finrank ℂ RT.toSubmodule < n := by
          rw [← hUdim]
          omega
        have hmultQ
            {A : Type} [AddCommGroup A] [Module ℂ A]
            [FiniteDimensional ℂ A]
            (zeta : Representation ℂ G A) :
            Module.finrank ℂ
                (zeta.IntertwiningMap Q.toRepresentation) =
              m * Module.finrank ℂ
                (zeta.IntertwiningMap eta) :=
          finrank_intertwiningMap_of_target_character_nsmul
            zeta Q.toRepresentation eta m hcharQ
        have hp_multQ
            {A : Type} [AddCommGroup A] [Module ℂ A]
            [FiniteDimensional ℂ A]
            (zeta : Representation ℂ G A) :
            p ∣ Module.finrank ℂ
                (zeta.IntertwiningMap Q.toRepresentation) := by
          rw [hmultQ zeta]
          exact dvd_mul_of_dvd_left hp_m _
        have hmultSplit
            {A : Type} [AddCommGroup A] [Module ℂ A]
            [FiniteDimensional ℂ A]
            (zeta : Representation ℂ G A) :
            Module.finrank ℂ
                (zeta.IntertwiningMap tau) =
              Module.finrank ℂ
                  (zeta.IntertwiningMap Q.toRepresentation) +
                Module.finrank ℂ
                  (zeta.IntertwiningMap RT.toRepresentation) := by
          calc
            Module.finrank ℂ
                (zeta.IntertwiningMap tau) =
                Module.finrank ℂ
                  (zeta.IntertwiningMap
                    (Q.toRepresentation.prod
                      RT.toRepresentation)) :=
              (intertwiningMapTargetEquiv zeta eProd).finrank_eq.symm
            _ = _ := by
              rw [LinearEquiv.finrank_eq
                (intertwiningMapProdEquiv zeta
                  Q.toRepresentation RT.toRepresentation),
                Module.finrank_prod]
        have hp_multRT :
            ∀ {A : Type} [AddCommGroup A] [Module ℂ A]
              [FiniteDimensional ℂ A]
              (zeta : Representation ℂ G A)
              [Representation.IsIrreducible zeta],
              p ∣ Module.finrank ℂ
                (zeta.IntertwiningMap RT.toRepresentation) := by
          intro A instAddA instModuleA instFDA zeta instIrred
          have hpTau := hdiv zeta
          have hpQ := hp_multQ zeta
          have hsplit := hmultSplit zeta
          apply (Nat.dvd_add_iff_left hpQ).mpr
          rw [Nat.add_comm, ← hsplit]
          exact hpTau
        have hpEndRT :
            p ^ 2 ∣ Module.finrank ℂ
              (RT.toRepresentation.IntertwiningMap
                RT.toRepresentation) :=
          ih (Module.finrank ℂ RT.toSubmodule) hmeasure
            RT.toRepresentation hp_multRT rfl
        have hmEtaRT :
            Module.finrank ℂ
              (eta.IntertwiningMap RT.toRepresentation) = 0 := by
          have hsplit := hmultSplit eta
          have hmQ :
              Module.finrank ℂ
                  (eta.IntertwiningMap Q.toRepresentation) =
                m := by
            rw [hmultQ eta,
              Representation.IsIrreducible.finrank_intertwiningMap_self]
            simp
          have hmdef :
              Module.finrank ℂ (eta.IntertwiningMap tau) = m :=
            rfl
          rw [hmdef, hmQ] at hsplit
          omega
        have hQR :
            Module.finrank ℂ
              (Q.toRepresentation.IntertwiningMap
                RT.toRepresentation) = 0 := by
          rw [finrank_intertwiningMap_comm
            Q.toRepresentation RT.toRepresentation,
            hmultQ RT.toRepresentation,
            finrank_intertwiningMap_comm RT.toRepresentation eta,
            hmEtaRT]
          simp
        have hRQ :
            Module.finrank ℂ
              (RT.toRepresentation.IntertwiningMap
                Q.toRepresentation) = 0 := by
          rw [hmultQ RT.toRepresentation,
            finrank_intertwiningMap_comm RT.toRepresentation eta,
            hmEtaRT]
          simp
        have hEndQ :
            Module.finrank ℂ
                (Q.toRepresentation.IntertwiningMap
                  Q.toRepresentation) =
              m * m :=
          finrank_intertwiningMap_self_of_character_nsmul
            Q.toRepresentation eta m hcharQ
        have hEndProd :
            Module.finrank ℂ
                ((Q.toRepresentation.prod RT.toRepresentation).IntertwiningMap
                  (Q.toRepresentation.prod RT.toRepresentation)) =
              Module.finrank ℂ
                  (Q.toRepresentation.IntertwiningMap
                    Q.toRepresentation) +
                Module.finrank ℂ
                  (Q.toRepresentation.IntertwiningMap
                    RT.toRepresentation) +
                Module.finrank ℂ
                  (RT.toRepresentation.IntertwiningMap
                    Q.toRepresentation) +
                Module.finrank ℂ
                  (RT.toRepresentation.IntertwiningMap
                    RT.toRepresentation) := by
          rw [LinearEquiv.finrank_eq
              (intertwiningMapSourceProdEquiv
                Q.toRepresentation RT.toRepresentation
                (Q.toRepresentation.prod RT.toRepresentation)),
            Module.finrank_prod,
            LinearEquiv.finrank_eq
              (intertwiningMapProdEquiv Q.toRepresentation
                Q.toRepresentation RT.toRepresentation),
            LinearEquiv.finrank_eq
              (intertwiningMapProdEquiv RT.toRepresentation
                Q.toRepresentation RT.toRepresentation),
            Module.finrank_prod, Module.finrank_prod]
          omega
        have hEndTau :
            Module.finrank ℂ (tau.IntertwiningMap tau) =
              Module.finrank ℂ
                ((Q.toRepresentation.prod RT.toRepresentation).IntertwiningMap
                  (Q.toRepresentation.prod RT.toRepresentation)) := by
          calc
            Module.finrank ℂ (tau.IntertwiningMap tau) =
                Module.finrank ℂ
                  ((Q.toRepresentation.prod RT.toRepresentation).IntertwiningMap
                    tau) :=
              (intertwiningMapSourceEquiv tau eProd).finrank_eq.symm
            _ = Module.finrank ℂ
                  ((Q.toRepresentation.prod RT.toRepresentation).IntertwiningMap
                    (Q.toRepresentation.prod RT.toRepresentation)) :=
              (intertwiningMapTargetEquiv
                (Q.toRepresentation.prod RT.toRepresentation)
                eProd).finrank_eq.symm
        obtain ⟨km, hkm⟩ := hp_m
        obtain ⟨kR, hkR⟩ := hpEndRT
        refine ⟨km * km + kR, ?_⟩
        rw [hEndTau, hEndProd, hEndQ, hQR, hRQ, hkm, hkR]
        simp only [add_zero]
        simp only [pow_two]
        ring

end SemisimpleDivisibility

section HereditaryRestrictionDivisibility

variable {p : ℕ}
variable {G H V : Type}
variable [Group G] [Fintype G] [Group H] [Fintype H]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Fintype G] [FiniteDimensional ℂ V] in
/-- Divisibility of all ambient Brauer multiplicities forces divisibility
of every irreducible multiplicity after restriction to a subgroup with the
hereditary cyclic-normal-step property. -/
theorem prime_dvd_irreducible_restriction_multiplicity
    (rho : Representation ℂ G V)
    (hglobal : ∀ a : BrauerAtom G,
      p ∣ brauerMultiplicity rho a)
    (inclusion : H →* G)
    (hinclusion : Function.Injective inclusion)
    (hH : HasHereditaryCyclicNormalQuotientSteps H)
    {A : Type} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A]
    (eta : Representation ℂ H A)
    [Representation.IsIrreducible eta] :
    p ∣ Module.finrank ℂ
      (eta.IntertwiningMap (rho.comp inclusion)) := by
  obtain ⟨a, ha⟩ :=
    exists_brauerAtom_multiplicity_eq_restriction
      rho inclusion hinclusion eta
        (isMonomial_of_hereditary_cyclic_normal_steps eta hH)
  rw [← ha]
  exact hglobal a

omit [Fintype G] in
/-- Under the same ambient hypothesis, the equivariant endomorphism
dimension of the restricted representation is divisible by `p²`. -/
theorem prime_sq_dvd_restriction_end
    (rho : Representation ℂ G V)
    (hglobal : ∀ a : BrauerAtom G,
      p ∣ brauerMultiplicity rho a)
    (inclusion : H →* G)
    (hinclusion : Function.Injective inclusion)
    (hH : HasHereditaryCyclicNormalQuotientSteps H) :
    p ^ 2 ∣ Module.finrank ℂ
      (Representation.IntertwiningMap
        (rho.comp inclusion : Representation ℂ H V)
        (rho.comp inclusion : Representation ℂ H V)) := by
  apply prime_sq_dvd_finrank_intertwiningMap_self
  intro A instAddA instModuleA instFDA eta instIrred
  exact
    prime_dvd_irreducible_restriction_multiplicity
      rho hglobal inclusion hinclusion hH eta

end HereditaryRestrictionDivisibility

section PLocalPermutationSet

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [Fintype G]

/-- The disjoint union of the chosen local coset spaces, with each space
repeated according to the standard natural lift of its modular
coefficient. -/
noncomputable abbrev PLocalPermutationPoint (p : ℕ) (G : Type)
    [Fact p.Prime] [Group G] [Fintype G] : Type :=
  Σ c : PRegularCyclicClass p G,
    Fin (pLocalMarkCoefficients c).val ×
      RightCoset (pLocalData c).subgroup

noncomputable instance :
    Fintype (PLocalPermutationPoint p G) := by
  classical
  unfold PLocalPermutationPoint
  infer_instance

/-- The ambient group acts within each selected local coset component. -/
noncomputable def pLocalPermutationPointSmul
    (g : G) (x : PLocalPermutationPoint p G) :
    PLocalPermutationPoint p G :=
  ⟨x.1, (x.2.1, g • x.2.2)⟩

noncomputable instance :
    SMul G (PLocalPermutationPoint p G) :=
  ⟨pLocalPermutationPointSmul⟩

@[simp]
theorem smul_pLocalPermutationPoint_mk
    (g : G) (c : PRegularCyclicClass p G)
    (i : Fin (pLocalMarkCoefficients c).val)
    (q : RightCoset (pLocalData c).subgroup) :
    g • (⟨c, (i, q)⟩ : PLocalPermutationPoint p G) =
      ⟨c, (i, g • q)⟩ :=
  rfl

noncomputable instance :
    MulAction G (PLocalPermutationPoint p G) where
  one_smul x := by
    rcases x with ⟨c, ⟨i, q⟩⟩
    simp
  mul_smul g h x := by
    rcases x with ⟨c, ⟨i, q⟩⟩
    simp [mul_smul]

/-- Fixed points of the lifted local set split componentwise. -/
noncomputable def pLocalPermutationFixedEquiv
    (g : G) :
    Function.fixedPoints
        (g • · : PLocalPermutationPoint p G →
          PLocalPermutationPoint p G) ≃
      Σ c : PRegularCyclicClass p G,
        Fin (pLocalMarkCoefficients c).val ×
          Function.fixedPoints
            (g • · :
              RightCoset (pLocalData c).subgroup →
                RightCoset (pLocalData c).subgroup) where
  toFun x := by
    rcases x with ⟨⟨c, ⟨i, q⟩⟩, hx⟩
    refine ⟨c, (i, ⟨q, ?_⟩)⟩
    change g • q = q
    change
      g • (⟨c, (i, q)⟩ : PLocalPermutationPoint p G) =
        ⟨c, (i, q)⟩ at hx
    rw [smul_pLocalPermutationPoint_mk] at hx
    have hpair :
        HEq (i, g • q) (i, q) :=
      (Sigma.mk.inj_iff.mp hx).2
    exact congrArg Prod.snd (eq_of_heq hpair)
  invFun x := by
    rcases x with ⟨c, ⟨i, ⟨q, hq⟩⟩⟩
    refine ⟨⟨c, (i, q)⟩, ?_⟩
    change
      g • (⟨c, (i, q)⟩ : PLocalPermutationPoint p G) =
        ⟨c, (i, q)⟩
    rw [smul_pLocalPermutationPoint_mk]
    exact congrArg
      (fun q' : RightCoset (pLocalData c).subgroup =>
        (⟨c, (i, q')⟩ : PLocalPermutationPoint p G))
      hq
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    rcases x with ⟨c, ⟨i, q⟩⟩
    rfl

/-- The fixed-point count of the lifted local set is the corresponding
natural linear combination of local coset marks. -/
theorem pLocalPermutation_fixedPointCard
    (g : G) :
    Nat.card
        (Function.fixedPoints
          (g • · : PLocalPermutationPoint p G →
            PLocalPermutationPoint p G)) =
      ∑ c : PRegularCyclicClass p G,
        (pLocalMarkCoefficients c).val *
          cosetMark (pLocalData c).subgroup g := by
  rw [Nat.card_congr
    (pLocalPermutationFixedEquiv (p := p) (G := G) g)]
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro c _hc
  rw [Nat.card_prod, Nat.card_fin]
  rfl

/-- The fixed-point count of the lifted local set is congruent to one
modulo `p`. -/
theorem pLocalPermutation_fixedPointCard_modEq_one
    (g : G) :
    Nat.card
        (Function.fixedPoints
          (g • · : PLocalPermutationPoint p G →
            PLocalPermutationPoint p G)) ≡
      1 [MOD p] := by
  rw [pLocalPermutation_fixedPointCard]
  apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
  simp only [Nat.cast_one]
  calc
    ((∑ c : PRegularCyclicClass p G,
        (pLocalMarkCoefficients c).val *
          cosetMark (pLocalData c).subgroup g : ℕ) :
        ZMod p) =
        ∑ c : PRegularCyclicClass p G,
          ((pLocalMarkCoefficients c).val : ZMod p) *
            (cosetMark (pLocalData c).subgroup g :
              ZMod p) := by
      push_cast
      rfl
    _ = ∑ c : PRegularCyclicClass p G,
          pLocalMarkCoefficients c *
            (cosetMark (pLocalData c).subgroup g :
              ZMod p) := by
      apply Finset.sum_congr rfl
      intro c _hc
      rw [ZMod.natCast_zmod_val]
    _ = 1 := by
      simpa only [Nat.cast_one] using
        (pLocalMarkRelation (p := p) (G := G) g)

/-- The lifted local fixed-point count depends only on the generated cyclic
subgroup. -/
theorem pLocalPermutation_fixedPointCard_eq_of_zpowers_eq
    {g h : G} (hpow : Subgroup.zpowers g = Subgroup.zpowers h) :
    Nat.card
        (Function.fixedPoints
          (g • · : PLocalPermutationPoint p G →
            PLocalPermutationPoint p G)) =
      Nat.card
        (Function.fixedPoints
          (h • · : PLocalPermutationPoint p G →
            PLocalPermutationPoint p G)) := by
  rw [pLocalPermutation_fixedPointCard,
    pLocalPermutation_fixedPointCard]
  apply Finset.sum_congr rfl
  intro c _hc
  rw [cosetMark_eq_of_zpowers_eq _ hpow]

/-- The lifted local fixed-point count is invariant under conjugacy. -/
theorem pLocalPermutation_fixedPointCard_conjugate
    (x g : G) :
    Nat.card
        (Function.fixedPoints
          ((x * g * x⁻¹) • · :
            PLocalPermutationPoint p G →
              PLocalPermutationPoint p G)) =
      Nat.card
        (Function.fixedPoints
          (g • · : PLocalPermutationPoint p G →
            PLocalPermutationPoint p G)) := by
  rw [pLocalPermutation_fixedPointCard,
    pLocalPermutation_fixedPointCard]
  apply Finset.sum_congr rfl
  intro c _hc
  rw [cosetMark_conjugate]

/-- Conjugating by a representative embeds the stabilizer of a right coset
back into the defining subgroup. -/
noncomputable def rightCosetStabilizerToSubgroup
    (H : Subgroup G) (q : RightCoset H) :
    MulAction.stabilizer G q →* H where
  toFun s := by
    let a : G := Quotient.out q
    refine ⟨a * s.1 * a⁻¹, ?_⟩
    have hs : s.1 • q = q := s.2
    have hs' :
        RightCoset.mk H (a * s.1⁻¹) =
          RightCoset.mk H a := by
      change s.1 • RightCoset.mk H a =
        RightCoset.mk H a
      calc
        s.1 • RightCoset.mk H a =
            s.1 • q :=
          congrArg (s.1 • ·) (Quotient.out_eq' q)
        _ = q := hs
        _ = RightCoset.mk H a :=
          (Quotient.out_eq' q).symm
    have hrel :
        (a * s.1⁻¹) * a⁻¹ ∈ H := by
      exact
        (QuotientGroup.rightRel_apply).mp
          (Quotient.exact' hs'.symm)
    have hinv := H.inv_mem hrel
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using hinv
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' s t := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    group

omit [Fintype G] in
theorem rightCosetStabilizerToSubgroup_injective
    (H : Subgroup G) (q : RightCoset H) :
    Function.Injective
      (rightCosetStabilizerToSubgroup H q) := by
  intro s t hst
  apply Subtype.ext
  let a : G := Quotient.out q
  have hval :
      a * s.1 * a⁻¹ = a * t.1 * a⁻¹ :=
    congrArg Subtype.val hst
  calc
    s.1 = a⁻¹ * (a * s.1 * a⁻¹) * a := by group
    _ = a⁻¹ * (a * t.1 * a⁻¹) * a := by rw [hval]
    _ = t.1 := by group

/-- A point stabilizer of the lifted local set inherits the hereditary
cyclic-normal-step property from its selected local subgroup. -/
theorem pLocalPermutationPoint_stabilizer_hereditary
    (x : PLocalPermutationPoint p G) :
    HasHereditaryCyclicNormalQuotientSteps
      (MulAction.stabilizer G x) := by
  classical
  rcases x with ⟨c, ⟨i, q⟩⟩
  letI : Fintype (pLocalData c).subgroup :=
    Fintype.ofFinite _
  let forget :
      MulAction.stabilizer G
          (⟨c, (i, q)⟩ : PLocalPermutationPoint p G) →*
        MulAction.stabilizer G q := {
    toFun := fun s => ⟨s.1, by
      have hs : s.1 •
          (⟨c, (i, q)⟩ : PLocalPermutationPoint p G) =
            ⟨c, (i, q)⟩ :=
        s.2
      rw [smul_pLocalPermutationPoint_mk] at hs
      have hpair :
          HEq (i, s.1 • q) (i, q) :=
        (Sigma.mk.inj_iff.mp hs).2
      exact congrArg Prod.snd (eq_of_heq hpair)⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hforget : Function.Injective forget := by
    intro s t hst
    apply Subtype.ext
    have hval :
        ((forget s : MulAction.stabilizer G q) : G) =
          ((forget t : MulAction.stabilizer G q) : G) :=
      congrArg
        (fun z : MulAction.stabilizer G q => (z : G)) hst
    exact hval
  have hcomposite :
      Function.Injective
        ((rightCosetStabilizerToSubgroup
          (pLocalData c).subgroup q).comp forget) :=
    (rightCosetStabilizerToSubgroup_injective
      (pLocalData c).subgroup q).comp hforget
  exact
    ((pLocalData c).cyclicByPWitness
      |>.hereditary_cyclic_normal_steps).of_injective
        ((rightCosetStabilizerToSubgroup
          (pLocalData c).subgroup q).comp forget)
        hcomposite

end PLocalPermutationSet

section PLocalPermutationPowers

variable {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [Fintype G]

/-- The `k`-fold Cartesian power of the lifted local permutation set. -/
abbrev PLocalPermutationPower (p : ℕ) (G : Type)
    [Fact p.Prime] [Group G] [Fintype G] (k : ℕ) : Type :=
  Fin k → PLocalPermutationPoint p G

noncomputable instance (k : ℕ) :
    Fintype (PLocalPermutationPower p G k) := by
  classical
  infer_instance

/-- Fixed points in a Cartesian power are functions into the fixed points
of one factor. -/
noncomputable def pLocalPermutationPowerFixedEquiv
    (k : ℕ) (g : G) :
    Function.fixedPoints
        (g • · : PLocalPermutationPower p G k →
          PLocalPermutationPower p G k) ≃
      (Fin k →
        Function.fixedPoints
          (g • · : PLocalPermutationPoint p G →
            PLocalPermutationPoint p G)) where
  toFun x := fun i =>
    ⟨x.1 i, congrFun x.2 i⟩
  invFun x :=
    ⟨fun i => (x i).1, funext fun i => (x i).2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    rfl
  right_inv x := by
    funext i
    apply Subtype.ext
    rfl

/-- Fixed-point counts turn Cartesian powers into ordinary powers. -/
theorem pLocalPermutationPower_fixedPointCard
    (k : ℕ) (g : G) :
    Nat.card
        (Function.fixedPoints
          (g • · : PLocalPermutationPower p G k →
            PLocalPermutationPower p G k)) =
      Nat.card
          (Function.fixedPoints
            (g • · : PLocalPermutationPoint p G →
              PLocalPermutationPoint p G)) ^ k := by
  rw [Nat.card_congr
    (pLocalPermutationPowerFixedEquiv
      (p := p) (G := G) k g),
    Nat.card_fun, Nat.card_fin]

/-- Every Cartesian power still has fixed-point count one modulo `p`. -/
theorem pLocalPermutationPower_fixedPointCard_modEq_one
    (k : ℕ) (g : G) :
    Nat.card
        (Function.fixedPoints
          (g • · : PLocalPermutationPower p G k →
            PLocalPermutationPower p G k)) ≡
      1 [MOD p] := by
  rw [pLocalPermutationPower_fixedPointCard]
  simpa using
    (pLocalPermutation_fixedPointCard_modEq_one
      (p := p) (G := G) g).pow k

/-- A stabilizer in a positive Cartesian power embeds in a stabilizer of
one coordinate and hence has hereditary cyclic-normal steps. -/
theorem pLocalPermutationPower_stabilizer_hereditary
    {k : ℕ} (hk : 0 < k)
    (x : PLocalPermutationPower p G k) :
    HasHereditaryCyclicNormalQuotientSteps
      (MulAction.stabilizer G x) := by
  classical
  letI : Fintype (MulAction.stabilizer G x) :=
    Fintype.ofFinite _
  let i : Fin k := ⟨0, hk⟩
  letI : Fintype (MulAction.stabilizer G (x i)) :=
    Fintype.ofFinite _
  let evaluate :
      MulAction.stabilizer G x →*
        MulAction.stabilizer G (x i) := {
    toFun := fun s =>
      ⟨s.1, congrFun s.2 i⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hevaluate : Function.Injective evaluate := by
    intro s t hst
    apply Subtype.ext
    have hval :
        ((evaluate s : MulAction.stabilizer G (x i)) : G) =
          ((evaluate t : MulAction.stabilizer G (x i)) : G) :=
      congrArg
        (fun z : MulAction.stabilizer G (x i) => (z : G))
        hst
    exact hval
  exact
    (pLocalPermutationPoint_stabilizer_hereditary
      (p := p) (G := G) (x i)).of_injective
        evaluate hevaluate

end PLocalPermutationPowers

section OrbitFixedPoints

variable {G X : Type} [Group G]
variable [MulAction G X] [Fintype X]

/-- An equivariant equivalence restricts to an equivalence on the fixed
points of any group element. -/
def fixedPointsEquivOfEquivariant
    {Y : Type} [MulAction G Y]
    (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (g : G) :
    Function.fixedPoints (g • · : X → X) ≃
      Function.fixedPoints (g • · : Y → Y) where
  toFun x :=
    ⟨e x.1, by
      change g • e x.1 = e x.1
      calc
        g • e x.1 = e (g • x.1) := (he g x.1).symm
        _ = e x.1 := congrArg e x.2⟩
  invFun y :=
    ⟨e.symm y.1, by
      change g • e.symm y.1 = e.symm y.1
      apply e.injective
      calc
        e (g • e.symm y.1) =
            g • e (e.symm y.1) := he g _
        _ = g • y.1 := by rw [e.apply_symm_apply]
        _ = y.1 := y.2
        _ = e (e.symm y.1) :=
          (e.apply_symm_apply y.1).symm⟩
  left_inv x := by
    apply Subtype.ext
    exact e.symm_apply_apply x.1
  right_inv y := by
    apply Subtype.ext
    exact e.apply_symm_apply y.1

omit [Fintype X] in
/-- The standard orbit/quotient-stabilizer equivalence is equivariant. -/
theorem orbitEquivQuotientStabilizer_smul
    (b : X) (g : G) (x : MulAction.orbit G b) :
    MulAction.orbitEquivQuotientStabilizer G b (g • x) =
      g • MulAction.orbitEquivQuotientStabilizer G b x := by
  apply
    (MulAction.orbitEquivQuotientStabilizer G b).symm.injective
  rw [(MulAction.orbitEquivQuotientStabilizer G b).symm_apply_apply]
  apply Subtype.ext
  change
    g • x.1 =
      MulAction.ofQuotientStabilizer G b
        (g •
          MulAction.orbitEquivQuotientStabilizer G b x)
  rw [MulAction.ofQuotientStabilizer_smul]
  congr 1
  exact (congrArg Subtype.val
    ((MulAction.orbitEquivQuotientStabilizer G b).symm_apply_apply x)).symm

/-- A fiber of the orbit-quotient map on fixed points is the fixed-point
set inside that orbit. -/
def fixedPointOrbitFiberEquiv
    (g : G) (ω : MulAction.orbitRel.Quotient G X) :
    {z : Function.fixedPoints (g • · : X → X) //
      Quotient.mk'' z.1 = ω} ≃
      Function.fixedPoints
        (g • · :
          MulAction.orbitRel.Quotient.orbit ω →
            MulAction.orbitRel.Quotient.orbit ω) where
  toFun z :=
    ⟨⟨z.1.1,
      MulAction.orbitRel.Quotient.mem_orbit.mpr z.2⟩,
      by
        apply Subtype.ext
        exact z.1.2⟩
  invFun z :=
    ⟨⟨z.1.1, by
        exact congrArg Subtype.val z.2⟩,
      MulAction.orbitRel.Quotient.mem_orbit.mp z.1.2⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- Fixed points in one orbit agree with fixed cosets of the stabilizer of
the chosen orbit representative. -/
noncomputable def orbitFixedEquivQuotientStabilizer
    (g : G) (ω : MulAction.orbitRel.Quotient G X) :
    Function.fixedPoints
        (g • · :
          MulAction.orbitRel.Quotient.orbit ω →
            MulAction.orbitRel.Quotient.orbit ω) ≃
      Function.fixedPoints
        (g • · :
          G ⧸ MulAction.stabilizer G ω.out →
            G ⧸ MulAction.stabilizer G ω.out) := by
  let eOrbit :
      MulAction.orbitRel.Quotient.orbit ω ≃
        MulAction.orbit G ω.out :=
    Set.equivOfEq
      (MulAction.orbitRel.Quotient.orbit_eq_orbit_out
        ω Quotient.out_eq')
  let e :
      MulAction.orbitRel.Quotient.orbit ω ≃
        G ⧸ MulAction.stabilizer G ω.out :=
    eOrbit.trans
      (MulAction.orbitEquivQuotientStabilizer G ω.out)
  apply fixedPointsEquivOfEquivariant e
  intro h x
  change
    MulAction.orbitEquivQuotientStabilizer G ω.out
        (eOrbit (h • x)) =
      h •
        MulAction.orbitEquivQuotientStabilizer G ω.out
          (eOrbit x)
  have heOrbit : eOrbit (h • x) = h • eOrbit x := by
    apply Subtype.ext
    rfl
  rw [heOrbit]
  exact orbitEquivQuotientStabilizer_smul
    ω.out h (eOrbit x)

noncomputable local instance :
    Fintype (MulAction.orbitRel.Quotient G X) :=
  Fintype.ofFinite _

/-- The fixed-point count of a finite `G`-set is the sum of the coset marks
of its orbit stabilizers. -/
theorem fixedPointCard_eq_sum_orbit_cosetMark
    (g : G) :
    Nat.card (Function.fixedPoints (g • · : X → X)) =
      ∑ ω : MulAction.orbitRel.Quotient G X,
        cosetMark (MulAction.stabilizer G ω.out) g := by
  classical
  let Ω := MulAction.orbitRel.Quotient G X
  let f :
      Function.fixedPoints (g • · : X → X) → Ω :=
    fun z => Quotient.mk'' z.1
  calc
    Nat.card (Function.fixedPoints (g • · : X → X)) =
        Nat.card (Σ ω : Ω, {z //
          f z = ω}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ ω : Ω, Nat.card {z //
          f z = ω} := by
      rw [Nat.card_sigma]
    _ = ∑ ω : Ω,
          Nat.card
            (Function.fixedPoints
              (g • · :
                MulAction.orbitRel.Quotient.orbit ω →
                  MulAction.orbitRel.Quotient.orbit ω)) := by
      apply Finset.sum_congr rfl
      intro ω _hω
      exact Nat.card_congr
        (fixedPointOrbitFiberEquiv (G := G) g ω)
    _ = ∑ ω : Ω,
          Nat.card
            (Function.fixedPoints
              (g • · :
                G ⧸ MulAction.stabilizer G ω.out →
                  G ⧸ MulAction.stabilizer G ω.out)) := by
      apply Finset.sum_congr rfl
      intro ω _hω
      exact Nat.card_congr
        (orbitFixedEquivQuotientStabilizer
          (G := G) g ω)
    _ = ∑ ω : Ω,
          cosetMark (MulAction.stabilizer G ω.out) g := by
      apply Finset.sum_congr rfl
      intro ω _hω
      exact
        (cosetMark_eq_leftCoset_fixedPoints_ncard
          (MulAction.stabilizer G ω.out) g).symm

end OrbitFixedPoints

/-
section CharacterSumMultiplicity

variable {G V U : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- Intertwining multiplicity is additive when the source character is a
finite sum of characters. -/
theorem finrank_intertwiningMap_eq_sum_of_source_characters
    {ι : Type} [Fintype ι]
    {W : ι → Type}
    [(i : ι) → AddCommGroup (W i)]
    [(i : ι) → Module ℂ (W i)]
    [(i : ι) → FiniteDimensional ℂ (W i)]
    (tau : Representation ℂ G U)
    (rho : Representation ℂ G V)
    (sigma : (i : ι) → Representation ℂ G (W i))
    (hchar : tau.character =
      ∑ i : ι, (sigma i).character) :
    Module.finrank ℂ (tau.IntertwiningMap rho) =
      ∑ i : ι,
        Module.finrank ℂ ((sigma i).IntertwiningMap rho) := by
  classical
  letI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have htau :=
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      tau rho
  have hsigma (i : ι) :=
    Representation.card_inv_mul_sum_char_mul_char_eq_finrank
      (sigma i) rho
  have hcast :
      (Module.finrank ℂ (tau.IntertwiningMap rho) : ℂ) =
        ∑ i : ι,
          (Module.finrank ℂ
            ((sigma i).IntertwiningMap rho) : ℂ) := by
    calc
      (Module.finrank ℂ (tau.IntertwiningMap rho) : ℂ) =
          (Nat.card G : ℂ)⁻¹ *
            ∑ g : G,
              rho.character g * tau.character g⁻¹ :=
        htau.symm
      _ = (Nat.card G : ℂ)⁻¹ *
            ∑ g : G,
              rho.character g *
                ∑ i : ι, (sigma i).character g⁻¹ := by
        rw [hchar]
        simp only [Finset.sum_apply]
      _ = ∑ g : G, ∑ i : ι,
            (Nat.card G : ℂ)⁻¹ *
              (rho.character g *
                (sigma i).character g⁻¹) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _hg
        rw [Finset.mul_sum]
        rw [Finset.mul_sum]
      _ = ∑ i : ι, ∑ g : G,
            (Nat.card G : ℂ)⁻¹ *
              (rho.character g *
                (sigma i).character g⁻¹) :=
        Finset.sum_comm
      _ = ∑ i : ι,
            ((Nat.card G : ℂ)⁻¹ *
              ∑ g : G,
                rho.character g *
                  (sigma i).character g⁻¹) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [Finset.mul_sum]
      _ = ∑ i : ι,
            (Module.finrank ℂ
              ((sigma i).IntertwiningMap rho) : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hsigma i]
  exact_mod_cast hcast

end CharacterSumMultiplicity

section OrbitProjectionFormula

variable {G X V : Type} [Group G] [Fintype G]
variable [MulAction G X] [Fintype X]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

noncomputable local instance :
    Fintype (MulAction.orbitRel.Quotient G X) :=
  Fintype.ofFinite _

/-- Tensoring by the permutation representation of a finite `G`-set has
multiplicity equal to the sum of restriction endomorphism dimensions over
its orbits. -/
theorem permutation_projection_multiplicity
    (rho : Representation ℂ G V) :
    Module.finrank ℂ
        ((rho.tprod
          (Representation.ofMulAction ℂ G X)).IntertwiningMap rho) =
      ∑ ω : MulAction.orbitRel.Quotient G X,
        Module.finrank ℂ
          (Representation.IntertwiningMap
            (rho.comp
              (MulAction.stabilizer G ω.out).subtype :
                Representation ℂ
                  (MulAction.stabilizer G ω.out) V)
            (rho.comp
              (MulAction.stabilizer G ω.out).subtype :
                Representation ℂ
                  (MulAction.stabilizer G ω.out) V)) := by
  classical
  let tau :=
    rho.tprod (Representation.ofMulAction ℂ G X)
  let sigma :
      (ω : MulAction.orbitRel.Quotient G X) →
        Representation ℂ G
          (V ⊗[ℂ]
            (RightCoset
              (MulAction.stabilizer G ω.out) →₀ ℂ)) :=
    fun ω =>
      rho.tprod
        (cosetRepresentation ℂ
          (MulAction.stabilizer G ω.out))
  have hchar :
      tau.character =
        ∑ ω : MulAction.orbitRel.Quotient G X,
          (sigma ω).character := by
    funext g
    simp only [Finset.sum_apply]
    calc
      tau.character g =
          rho.character g *
            (Nat.card
              (Function.fixedPoints
                (g • · : X → X)) : ℂ) := by
        rw [congrFun
          (Representation.char_tensor rho
            (Representation.ofMulAction ℂ G X)) g]
        simp only [Pi.mul_apply]
        rw [character_ofMulAction_eq_fixedPoints_ncard]
        rw [← Nat.card_coe_set_eq]
      _ = rho.character g *
            (∑ ω : MulAction.orbitRel.Quotient G X,
              cosetMark
                (MulAction.stabilizer G ω.out) g : ℕ) := by
        rw [fixedPointCard_eq_sum_orbit_cosetMark]
      _ = ∑ ω : MulAction.orbitRel.Quotient G X,
            rho.character g *
              (cosetMark
                (MulAction.stabilizer G ω.out) g : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
      _ = ∑ ω : MulAction.orbitRel.Quotient G X,
            (sigma ω).character g := by
        apply Finset.sum_congr rfl
        intro ω _hω
        exact
          (tprod_cosetRepresentation_character
            rho (MulAction.stabilizer G ω.out) g).symm
  rw [finrank_intertwiningMap_eq_sum_of_source_characters
    tau rho sigma hchar]
  apply Finset.sum_congr rfl
  intro ω _hω
  let H := MulAction.stabilizer G ω.out
  calc
    Module.finrank ℂ ((sigma ω).IntertwiningMap rho) =
        Module.finrank ℂ
          ((Representation.ind H.subtype
            (rho.comp H.subtype)).IntertwiningMap rho) :=
      (intertwiningMapSourceEquiv rho
        (tensorCosetEquivIndRestriction rho H)).finrank_eq
    _ = Module.finrank ℂ
          (Representation.IntertwiningMap
            (rho.comp H.subtype : Representation ℂ H V)
            (rho.comp H.subtype : Representation ℂ H V)) :=
      finrank_ind_intertwining_eq_finrank_res
        H.subtype (rho.comp H.subtype) rho

/-- If all point stabilizers have hereditary cyclic-normal steps, the
permutation-tensor multiplicity has a `p²` factor under the global Brauer
divisibility hypothesis. -/
theorem prime_sq_dvd_permutation_projection_multiplicity
    {p : ℕ}
    (rho : Representation ℂ G V)
    (hglobal : ∀ a : BrauerAtom G,
      p ∣ brauerMultiplicity rho a)
    (hstabilizer : ∀ x : X,
      HasHereditaryCyclicNormalQuotientSteps
        (MulAction.stabilizer G x)) :
    p ^ 2 ∣
      Module.finrank ℂ
        ((rho.tprod
          (Representation.ofMulAction ℂ G X)).IntertwiningMap rho) := by
  classical
  rw [permutation_projection_multiplicity rho]
  apply Finset.dvd_sum
  intro ω _hω
  letI : Fintype (MulAction.stabilizer G ω.out) :=
    Fintype.ofFinite _
  exact
    prime_sq_dvd_restriction_end
      rho hglobal
        (MulAction.stabilizer G ω.out).subtype
        (MulAction.stabilizer G ω.out).subtype_injective
        (hstabilizer ω.out)

end OrbitProjectionFormula
-/

end

end Submission.Helpers
