import Mathlib
import Submission.BrauerDecomposition
import Submission.TwoModularSystem

namespace Submission

noncomputable def modularGroupAlgebraAction
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    MonoidAlgebra BrauerField G →ₐ[BrauerField]
      Module.End BrauerField φ.rep :=
  Representation.asAlgebraHom (FDRep.ρ φ.rep)

def IsPrimitiveCentralIdempotent
    {G : Type*} [Group G]
    (e : MonoidAlgebra BrauerField G) : Prop :=
  IsIdempotentElem e ∧
    (∀ z, e * z = z * e) ∧
    e ≠ 0 ∧
    ∀ f, IsIdempotentElem f → (∀ z, f * z = z * f) →
      f * e = f → f = 0 ∨ f = e

@[simp]
private theorem modularGroupAlgebraAction_single
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G)
    (g : G) (r : BrauerField) :
    modularGroupAlgebraAction φ (MonoidAlgebra.single g r) =
      r • FDRep.ρ φ.rep g := by
  exact Representation.asAlgebraHom_single (FDRep.ρ φ.rep) g r

private theorem modularGroupAlgebraAction_eq_smul_one_of_central
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G)
    (e : MonoidAlgebra BrauerField G)
    (he : ∀ z, e * z = z * e) :
    ∃ a : BrauerField, modularGroupAlgebraAction φ e = a • 1 := by
  let ρ := FDRep.ρ φ.rep
  letI : Representation.IsIrreducible ρ :=
    IrrepIndex.rep_isIrreducible φ
  have heCenter : e ∈ Submonoid.center (MonoidAlgebra BrauerField G) := by
    rw [Submonoid.mem_center_iff]
    exact fun z ↦ (he z).symm
  let f := Representation.IntertwiningMap.centralAlgebraMul ρ heCenter
  obtain ⟨a, ha⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective f
  refine ⟨a, ?_⟩
  have hlinear :
      ((algebraMap BrauerField (Representation.IntertwiningMap ρ ρ) a :
        Representation.IntertwiningMap ρ ρ) :
          Module.End BrauerField φ.rep) =
        (f : Module.End BrauerField φ.rep) := by
    simpa using congrArg
      (fun h : Representation.IntertwiningMap ρ ρ =>
        (h : Module.End BrauerField φ.rep)) ha
  calc
    modularGroupAlgebraAction φ e =
        (f : Module.End BrauerField φ.rep) := rfl
    _ = ((algebraMap BrauerField
        (Representation.IntertwiningMap ρ ρ) a :
          Representation.IntertwiningMap ρ ρ) :
            Module.End BrauerField φ.rep) := hlinear.symm
    _ = a • (1 : Module.End BrauerField φ.rep) := by
      ext v
      simp [Representation.IntertwiningMap.algebraMap_apply,
        LinearMap.smul_apply]

private theorem modularGroupAlgebraAction_eq_zero_or_one
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G)
    (e : MonoidAlgebra BrauerField G)
    (heidem : IsIdempotentElem e)
    (hecentral : ∀ z, e * z = z * e) :
    modularGroupAlgebraAction φ e = 0 ∨
      modularGroupAlgebraAction φ e = 1 := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  letI : Nontrivial φ.rep := by
    apply not_subsingleton_iff_nontrivial.mp
    intro hsub
    letI : Subsingleton φ.rep := hsub
    apply bot_ne_top (α := Subrepresentation (FDRep.ρ φ.rep))
    apply le_antisymm bot_le
    intro v _
    change v = 0
    exact Subsingleton.elim _ _
  obtain ⟨a, ha⟩ :=
    modularGroupAlgebraAction_eq_smul_one_of_central φ e hecentral
  have haction :
      modularGroupAlgebraAction φ e * modularGroupAlgebraAction φ e =
        modularGroupAlgebraAction φ e := by
    rw [← map_mul, heidem.eq]
  have hscalar : a * a = a := by
    apply (smul_left_injective BrauerField
      (M := Module.End BrauerField φ.rep) one_ne_zero)
    simpa [mul_smul, ha] using haction
  have hfactor : a * (a - 1) = 0 := by
    rw [mul_sub, mul_one, hscalar, sub_self]
  rcases mul_eq_zero.mp hfactor with ha0 | ha1
  · left
    simpa [ha0] using ha
  · right
    have haOne : a = 1 := sub_eq_zero.mp ha1
    simpa [haOne] using ha

private noncomputable def modularRightIdeal
    {G : Type*} [Group G]
    (e : MonoidAlgebra BrauerField G) :
    Submodule BrauerField (MonoidAlgebra BrauerField G) :=
  LinearMap.range (LinearMap.mulRight BrauerField e)

private theorem modularRightIdeal_lt_of_subidempotent
    {G : Type*} [Group G]
    {e f : MonoidAlgebra BrauerField G}
    (hf : IsIdempotentElem f)
    (hfe : f * e = f) (hef : e * f = f) (hne : f ≠ e) :
    modularRightIdeal f < modularRightIdeal e := by
  have hle : modularRightIdeal f ≤ modularRightIdeal e := by
    rintro y ⟨x, rfl⟩
    refine ⟨x * f, ?_⟩
    change (x * f) * e = x * f
    rw [mul_assoc, hfe]
  apply lt_of_le_of_ne hle
  intro heq
  apply hne
  have he_mem : e ∈ modularRightIdeal e := by
    refine ⟨1, ?_⟩
    simp
  have he_mem_f : e ∈ modularRightIdeal f := heq.symm ▸ he_mem
  obtain ⟨x, hx⟩ := he_mem_f
  change x * f = e at hx
  calc
    f = e * f := hef.symm
    _ = (x * f) * f := by rw [hx]
    _ = x * (f * f) := by rw [mul_assoc]
    _ = x * f := by rw [hf.eq]
    _ = e := hx

private theorem brauerIrrep_rep_nontrivial
    {G : Type*} [Group G] (φ : BrauerIrrep G) : Nontrivial φ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton φ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ φ.rep))
  apply le_antisymm bot_le
  intro v _
  change v = 0
  exact Subsingleton.elim _ _

private def CentralIdempotentActsOne
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G)
    (e : MonoidAlgebra BrauerField G) : Prop :=
  IsIdempotentElem e ∧
    (∀ z, e * z = z * e) ∧
    modularGroupAlgebraAction φ e = 1

theorem exists_primitiveCentralIdempotent_acting_one
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    ∃ e : MonoidAlgebra BrauerField G,
      IsPrimitiveCentralIdempotent e ∧
        modularGroupAlgebraAction φ e = 1 := by
  classical
  letI : Nontrivial φ.rep := brauerIrrep_rep_nontrivial φ
  let rankRightIdeal (e : MonoidAlgebra BrauerField G) : ℕ :=
    Module.finrank BrauerField (modularRightIdeal e)
  have hexists : ∃ n : ℕ, ∃ e : MonoidAlgebra BrauerField G,
      CentralIdempotentActsOne φ e ∧ rankRightIdeal e = n := by
    refine ⟨rankRightIdeal 1, 1, ?_, rfl⟩
    refine ⟨IsIdempotentElem.one, fun z ↦ by simp, ?_⟩
    exact map_one (modularGroupAlgebraAction φ)
  obtain ⟨e, he, herank⟩ := Nat.find_spec hexists
  rcases he with ⟨heidem, hecentral, heaction⟩
  have hminimal {f : MonoidAlgebra BrauerField G}
      (hf : CentralIdempotentActsOne φ f) :
      rankRightIdeal e ≤ rankRightIdeal f := by
    calc
      rankRightIdeal e = Nat.find hexists := herank
      _ ≤ rankRightIdeal f :=
        Nat.find_min' hexists ⟨f, hf, rfl⟩
  have hene : e ≠ 0 := by
    intro hezero
    have hzero : modularGroupAlgebraAction φ e = 0 := by
      rw [hezero, map_zero]
    exact zero_ne_one (hzero.symm.trans heaction)
  refine ⟨e, ⟨heidem, hecentral, hene, ?_⟩, heaction⟩
  intro f hfidem hfcentral hfe
  have hef : e * f = f := by
    rw [hecentral f, hfe]
  by_cases hfzero : f = 0
  · exact Or.inl hfzero
  by_cases hfeq : f = e
  · exact Or.inr hfeq
  rcases modularGroupAlgebraAction_eq_zero_or_one φ f hfidem hfcentral with
    hfaction | hfaction
  · let d := e - f
    have hdidem : IsIdempotentElem d := by
      change (e - f) * (e - f) = e - f
      noncomm_ring [heidem.eq, hfidem.eq, hfe, hef]
    have hdcentral : ∀ z, d * z = z * d := by
      intro z
      dsimp only [d]
      rw [sub_mul, mul_sub, hecentral z, hfcentral z]
    have hdaction : modularGroupAlgebraAction φ d = 1 := by
      dsimp only [d]
      rw [map_sub, heaction, hfaction, sub_zero]
    have hde : d * e = d := by
      dsimp only [d]
      rw [sub_mul, heidem.eq, hfe]
    have hed : e * d = d := by
      rw [hecentral d, hde]
    have hdne : d ≠ e := by
      intro hdeq
      exact hfzero (sub_eq_self.mp hdeq)
    have hlt := modularRightIdeal_lt_of_subidempotent
      hdidem hde hed hdne
    have hfinranklt : rankRightIdeal d < rankRightIdeal e :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hmin := hminimal ⟨hdidem, hdcentral, hdaction⟩
    omega
  · have hlt := modularRightIdeal_lt_of_subidempotent
      hfidem hfe hef hfeq
    have hfinranklt : rankRightIdeal f < rankRightIdeal e :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hmin := hminimal ⟨hfidem, hfcentral, hfaction⟩
    omega

private theorem ordinaryIrrep_rep_nontrivial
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

private theorem exists_nonzero_decompositionNumberAtOne
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    ∃ φ : BrauerIrrep G, decompositionNumberAtOne χ φ ≠ 0 := by
  classical
  letI : Nontrivial χ.rep := ordinaryIrrep_rep_nontrivial χ
  by_contra hnone
  push Not at hnone
  have hzero : ordinaryTwoRegularClassFunction χ = 0 := by
    apply (brauerCharacterBasis G).repr.injective
    ext φ
    simpa [decompositionNumberAtOne] using hnone φ
  have hone := congrArg
    (fun f : BrauerClassFunctions G =>
      f.1 (⟨1, isTwoRegular_one⟩ : TwoRegularElements G)) hzero
  have hdegree : χ.character 1 ≠ 0 := by
    rw [OrdinaryIrrep.character, FDRep.char_one]
    exact_mod_cast (ne_of_gt (Module.finrank_pos :
      0 < Module.finrank ℂ χ.rep))
  exact hdegree (by simpa [ordinaryTwoRegularClassFunction] using hone)

theorem exists_brauerIrrep_mem_block
    {G : Type*} [Group G] [Finite G] (B : BrauerBlock G) :
    ∃ φ : BrauerIrrep G,
      Quotient.mk' (Sum.inr φ : BlockVertex G) = B := by
  classical
  induction B using Quotient.inductionOn with
  | _ vertex =>
      rcases vertex with χ | φ
      · obtain ⟨ψ, hψ⟩ := exists_nonzero_decompositionNumberAtOne χ
        refine ⟨ψ, ?_⟩
        exact (Quotient.sound
          (Relation.EqvGen.rel _ _ (show BlockAdjacent
            (Sum.inl χ) (Sum.inr ψ) from hψ))).symm
      · exact ⟨φ, rfl⟩

theorem primitiveCentralIdempotent_eq_of_actions_one
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G)
    {e f : MonoidAlgebra BrauerField G}
    (he : IsPrimitiveCentralIdempotent e)
    (hf : IsPrimitiveCentralIdempotent f)
    (heaction : modularGroupAlgebraAction φ e = 1)
    (hfaction : modularGroupAlgebraAction φ f = 1) : e = f := by
  letI : Nontrivial φ.rep := brauerIrrep_rep_nontrivial φ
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
  have hefAction : modularGroupAlgebraAction φ ef = 1 := by
    dsimp only [ef]
    rw [map_mul, heaction, hfaction, one_mul]
  have hefNe : ef ≠ 0 := by
    intro hefZero
    have hzero : modularGroupAlgebraAction φ ef = 0 := by
      rw [hefZero, map_zero]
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

noncomputable def brauerIrrepBlockIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    MonoidAlgebra BrauerField G :=
  Classical.choose (exists_primitiveCentralIdempotent_acting_one φ)

theorem brauerIrrepBlockIdempotent_primitive
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    IsPrimitiveCentralIdempotent (brauerIrrepBlockIdempotent φ) :=
  (Classical.choose_spec
    (exists_primitiveCentralIdempotent_acting_one φ)).1

theorem brauerIrrepBlockIdempotent_action
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    modularGroupAlgebraAction φ (brauerIrrepBlockIdempotent φ) = 1 :=
  (Classical.choose_spec
    (exists_primitiveCentralIdempotent_acting_one φ)).2

theorem brauerIrrepBlockIdempotent_eq_iff_action
    {G : Type*} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    brauerIrrepBlockIdempotent φ = brauerIrrepBlockIdempotent ψ ↔
      modularGroupAlgebraAction ψ (brauerIrrepBlockIdempotent φ) = 1 := by
  constructor
  · intro h
    rw [h]
    exact brauerIrrepBlockIdempotent_action ψ
  · intro haction
    exact primitiveCentralIdempotent_eq_of_actions_one ψ
      (brauerIrrepBlockIdempotent_primitive φ)
      (brauerIrrepBlockIdempotent_primitive ψ)
      haction (brauerIrrepBlockIdempotent_action ψ)

def RepresentsBlock
    {G : Type*} [Group G] [Finite G]
    (e : MonoidAlgebra BrauerField G) (B : BrauerBlock G) : Prop :=
  ∀ φ : BrauerIrrep G,
    Quotient.mk' (Sum.inr φ : BlockVertex G) = B ↔
      modularGroupAlgebraAction φ e = 1

end Submission
