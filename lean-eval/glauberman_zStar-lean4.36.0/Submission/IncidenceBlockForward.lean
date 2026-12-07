import Submission.OrdinaryBlockCompositionSupport

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

private theorem ordinaryIrrep_rep_nontrivial'
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) : Nontrivial χ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ χ.rep) :=
    IrrepIndex.rep_isIrreducible χ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton χ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ χ.rep))
  apply le_antisymm bot_le
  intro v _
  change v = 0
  exact Subsingleton.elim _ _

private theorem ordinaryWittIndex_nonempty
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Nonempty (OrdinaryWittIndex χ) := by
  letI : Nontrivial χ.rep := ordinaryIrrep_rep_nontrivial' χ
  by_contra hempty
  letI : IsEmpty (OrdinaryWittIndex χ) := not_nonempty_iff.mp hempty
  have hsubPi : Subsingleton (OrdinaryWittIndex χ → ℂ) := inferInstance
  have hsubRep : Subsingleton χ.rep := by
    constructor
    intro x y
    apply (ordinaryComplexBasis χ).equivFun.injective
    exact hsubPi.elim _ _
  exact not_subsingleton_iff_nontrivial.mpr inferInstance hsubRep

noncomputable instance ordinaryDescendedSpace_nontrivial
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Nontrivial (OrdinaryDescendedSpace χ) :=
  Pi.nontrivial_at (ordinaryWittIndex_nonempty χ).some

theorem ordinaryStableLattice_carrier_nontrivial
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Nontrivial (ordinaryStableLattice χ).carrier := by
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton (ordinaryStableLattice χ).carrier := hsub
  have hcarrier : (ordinaryStableLattice χ).carrier = ⊥ := by
    ext x
    constructor
    · intro hx
      change x = 0
      exact congrArg Subtype.val
        (Subsingleton.elim
          (⟨x, hx⟩ : (ordinaryStableLattice χ).carrier) 0)
    · intro hx
      rw [Submodule.mem_bot] at hx
      subst x
      exact Submodule.zero_mem _
  have hspan := (ordinaryStableLattice χ).span_eq_top
  rw [hcarrier] at hspan
  simp at hspan

theorem primitiveCentralWittIdempotent_eq_of_actions_one
    {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V]
    [Module R V] [Nontrivial V]
    (action : MonoidAlgebra BrauerWittRing G → Module.End R V)
    (action_zero : action 0 = 0)
    (action_mul : ∀ x y, action (x * y) = action x * action y)
    {e f : MonoidAlgebra BrauerWittRing G}
    (he : IsPrimitiveCentralWittIdempotent e)
    (hf : IsPrimitiveCentralWittIdempotent f)
    (heaction : action e = 1) (hfaction : action f = 1) :
    e = f := by
  let ef := e * f
  have hefIdem : IsIdempotentElem ef := by
    change (e * f) * (e * f) = e * f
    calc
      (e * f) * (e * f) = e * (f * e) * f := by group
      _ = e * (e * f) * f := by rw [hf.2.1 e]
      _ = (e * e) * (f * f) := by group
      _ = e * f := by rw [he.1.eq, hf.1.eq]
  have hefCentral : ∀ z, ef * z = z * ef := by
    intro z
    dsimp only [ef]
    rw [mul_assoc, hf.2.1 z, ← mul_assoc, he.2.1 z, mul_assoc]
  have hefAction : action ef = 1 := by
    dsimp only [ef]
    rw [action_mul, heaction, hfaction, one_mul]
  have hefNe : ef ≠ 0 := by
    intro hefZero
    have hzero : action ef = 0 := by rw [hefZero, action_zero]
    exact zero_ne_one (hzero.symm.trans hefAction)
  have hefLeE : ef * e = ef := by
    dsimp only [ef]
    calc
      (e * f) * e = e * (f * e) := by rw [mul_assoc]
      _ = e * (e * f) := by rw [hf.2.1 e]
      _ = (e * e) * f := by rw [mul_assoc]
      _ = e * f := by rw [he.1.eq]
  have hefLeF : ef * f = ef := by
    dsimp only [ef]
    rw [mul_assoc, hf.1.eq]
  rcases he.2.2.2 ef hefIdem hefCentral hefLeE with hefZero | hefEqE
  · exact (hefNe hefZero).elim
  rcases hf.2.2.2 ef hefIdem hefCentral hefLeF with hefZero | hefEqF
  · exact (hefNe hefZero).elim
  exact hefEqE.symm.trans hefEqF

theorem brauerIrrepBlockIdempotent_eq_of_decompositionNumbers_ne_zero
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ ψ : BrauerIrrep G)
    (hφ : decompositionNumberAtOne χ φ ≠ 0)
    (hψ : decompositionNumberAtOne χ ψ ≠ 0) :
    brauerIrrepBlockIdempotent φ = brauerIrrepBlockIdempotent ψ := by
  letI : Nontrivial (ordinaryStableLattice χ).carrier :=
    ordinaryStableLattice_carrier_nontrivial χ
  let action : MonoidAlgebra BrauerWittRing G →
      Module.End (OrdinaryCoefficientRing χ)
        (ordinaryStableLattice χ).carrier := fun e ↦
    stableLatticeGroupAlgebraAction
      (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
      (MonoidAlgebra.mapRingHom G
        (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ)) e)
  have action_zero : action 0 = 0 := by
    simp [action]
  have action_mul : ∀ x y, action (x * y) = action x * action y := by
    intro x y
    simp [action]
  have hφaction : action (brauerIrrepWittBlockIdempotent φ) = 1 := by
    change stableLatticeGroupAlgebraAction
      (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
      (ordinaryCoefficientRingWittBlockIdempotent χ φ) = 1
    exact
      ordinaryStableLattice_wittBlockIdempotent_action_eq_one_of_decompositionNumber_ne_zero
        χ φ hφ
  have hψaction : action (brauerIrrepWittBlockIdempotent ψ) = 1 := by
    change stableLatticeGroupAlgebraAction
      (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
      (ordinaryCoefficientRingWittBlockIdempotent χ ψ) = 1
    exact
      ordinaryStableLattice_wittBlockIdempotent_action_eq_one_of_decompositionNumber_ne_zero
        χ ψ hψ
  have hwitt : brauerIrrepWittBlockIdempotent φ =
      brauerIrrepWittBlockIdempotent ψ :=
    primitiveCentralWittIdempotent_eq_of_actions_one
      (R := OrdinaryCoefficientRing χ) (G := G)
      (V := (ordinaryStableLattice χ).carrier)
      (action := action) (action_zero := action_zero)
      (action_mul := action_mul)
      (e := brauerIrrepWittBlockIdempotent φ)
      (f := brauerIrrepWittBlockIdempotent ψ)
      (brauerIrrepWittBlockIdempotent_primitive φ)
      (brauerIrrepWittBlockIdempotent_primitive ψ)
      hφaction hψaction
  have hreduced := congrArg (brauerWittGroupAlgebraReduction G) hwitt
  rw [brauerIrrepWittBlockIdempotent_reduction,
    brauerIrrepWittBlockIdempotent_reduction] at hreduced
  exact hreduced

end

end Submission
