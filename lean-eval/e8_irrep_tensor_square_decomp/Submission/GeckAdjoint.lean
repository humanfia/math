import Submission.E8Complex
import Submission.RootPairingEquiv
import Submission.SerreHom
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis

namespace Submission.GeckAdjoint

open RootPairing RootPairing.GeckConstruction
open Submission.E8Complex
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

abbrev GeckLie := lieAlgebra simpleBase

def hLie (i : Fin 8) : GeckLie :=
  ⟨h (simpleEquiv i), h_mem_lieAlgebra (simpleEquiv i)⟩

def eLie (i : Fin 8) : GeckLie :=
  ⟨e (simpleEquiv i), e_mem_lieAlgebra (simpleEquiv i)⟩

def fLie (i : Fin 8) : GeckLie :=
  ⟨f (simpleEquiv i), f_mem_lieAlgebra (simpleEquiv i)⟩

noncomputable def certificate : SerreHom.Certificate GeckLie :=
  SerreHom.Certificate.ofChevalleyRelations hLie eLie fLie
    (fun i j => Subtype.ext (lie_h_h (simpleEquiv i) (simpleEquiv j)))
    (fun i => Subtype.ext (lie_e_f_same (simpleEquiv i)))
    (fun i j hij => Subtype.ext (lie_e_f_ne (simpleEquiv.injective.ne hij)))
    (fun i j => by
      apply Subtype.ext
      simpa [hLie, eLie, simpleBase_cartan i j] using lie_h_e (simpleEquiv j) (simpleEquiv i))
    (fun i j => by
      apply Subtype.ext
      simpa [hLie, fLie, simpleBase_cartan i j] using lie_h_f (simpleEquiv j) (simpleEquiv i))
    (fun i j => by
      apply Subtype.ext
      change (lieAlgebra simpleBase).incl
        ((LieAlgebra.ad ℂ GeckLie (eLie i) ^ (-CartanMatrix.E₈ i j).toNat)
          ⁅eLie i, eLie j⁆) = 0
      rw [SerreAction.Certificate.map_ad_pow]
      change (LieAlgebra.ad ℂ
        (Matrix (simpleBase.support ⊕ E8RootSystem.Index)
          (simpleBase.support ⊕ E8RootSystem.Index) ℂ) (e (simpleEquiv i)) ^
          (-CartanMatrix.E₈ i j).toNat) ⁅e (simpleEquiv i), e (simpleEquiv j)⁆ = 0
      rw [← simpleBase_cartan i j]
      exact Submission.GeckE8.serreEMatrix (simpleEquiv i) (simpleEquiv j))
    (fun i j => by
      apply Subtype.ext
      change (lieAlgebra simpleBase).incl
        ((LieAlgebra.ad ℂ GeckLie (fLie i) ^ (-CartanMatrix.E₈ i j).toNat)
          ⁅fLie i, fLie j⁆) = 0
      rw [SerreAction.Certificate.map_ad_pow]
      change (LieAlgebra.ad ℂ
        (Matrix (simpleBase.support ⊕ E8RootSystem.Index)
          (simpleBase.support ⊕ E8RootSystem.Index) ℂ) (f (simpleEquiv i)) ^
          (-CartanMatrix.E₈ i j).toNat) ⁅f (simpleEquiv i), f (simpleEquiv j)⁆ = 0
      rw [← simpleBase_cartan i j]
      exact Submission.GeckE8.serreFMatrix (simpleEquiv i) (simpleEquiv j))

@[simp]
theorem toLieHom_e (i : Fin 8) :
    certificate.toLieHom
      (LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ (.E i))) = eLie i := by
  simp [certificate, eLie, SerreHom.Certificate.ofChevalleyRelations,
    SerreHom.Certificate.ofRelationFamilies]

@[simp]
theorem toLieHom_f (i : Fin 8) :
    certificate.toLieHom
      (LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ (.F i))) = fLie i := by
  simp [certificate, fLie, SerreHom.Certificate.ofChevalleyRelations,
    SerreHom.Certificate.ofRelationFamilies]

theorem toLieHom_surjective : Function.Surjective certificate.toLieHom := by
  rw [← LieHom.range_eq_top]
  apply top_unique
  rw [← (RootPairing.GeckConstruction.basis simpleBase).span_ef]
  rw [LieSubalgebra.lieSpan_le]
  rintro x (hx | hx)
  · obtain ⟨i, rfl⟩ := hx
    refine ⟨LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ (.E (simpleEquiv.symm i))), ?_⟩
    simpa [eLie, RootPairing.GeckConstruction.basis] using
      toLieHom_e (simpleEquiv.symm i)
  · obtain ⟨i, rfl⟩ := hx
    refine ⟨LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ (.F (simpleEquiv.symm i))), ?_⟩
    simpa [fLie, RootPairing.GeckConstruction.basis] using
      toLieHom_f (simpleEquiv.symm i)

@[implicit_reducible]
noncomputable def lieRingModule : LieRingModule (LieAlgebra.e₈ ℂ) GeckLie :=
  LieRingModule.compLieHom (L₁ := LieAlgebra.e₈ ℂ) (L₂ := GeckLie)
    GeckLie certificate.toLieHom

theorem lieModule :
    @LieModule ℂ (LieAlgebra.e₈ ℂ) GeckLie _ _ _ _ _ lieRingModule :=
  LieModule.compLieHom (L₁ := LieAlgebra.e₈ ℂ) (L₂ := GeckLie)
    GeckLie certificate.toLieHom

theorem geckLie_isSimple : LieAlgebra.IsSimple ℂ GeckLie := by
  apply (LieAlgebra.IsKilling.isSimple_iff_isIrreducible
    (H := cartanSubalgebra' simpleBase)).mp
  exact RootPairingEquiv.isIrreducible
    (RootPairing.GeckConstruction.equivRootSystem simpleBase)

local notation "H" => cartanSubalgebra' simpleBase

theorem finrank_eq_sum_rootSpace :
    Module.finrank ℂ GeckLie =
      ∑ χ : LieModule.Weight ℂ H GeckLie, Module.finrank ℂ (LieAlgebra.rootSpace H χ) := by
  classical
  let A : LieModule.Weight ℂ H GeckLie → Submodule ℂ GeckLie :=
    fun χ => LieAlgebra.rootSpace H χ
  have hds : DirectSum.IsInternal A :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.mpr <|
        LieModule.iSupIndep_genWeightSpace' ℂ H GeckLie)
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr <|
        LieModule.iSup_genWeightSpace_eq_top' ℂ H GeckLie)
  letI : Fintype (LieModule.Weight ℂ H GeckLie) := Fintype.ofFinite _
  let bχ := fun χ => Module.Free.chooseBasis ℂ (A χ)
  letI (χ : LieModule.Weight ℂ H GeckLie) :
      Fintype (Module.Free.ChooseBasisIndex ℂ (A χ)) := Fintype.ofFinite _
  let b := hds.collectedBasis bχ
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro χ _
  exact (Module.finrank_eq_card_basis (bχ χ)).symm

theorem cartan_finrank : Module.finrank ℂ H = 8 := by
  let b := RootPairing.GeckConstruction.basis simpleBase
  change Module.finrank ℂ b.cartan = 8
  let e : b.cartan ≃ₗ[ℂ] (b.cartan : Submodule ℂ GeckLie) :=
    { toFun := fun x => ⟨x, x.property⟩
      invFun := fun x => ⟨x, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq]
  rw [show (b.cartan : Submodule ℂ GeckLie) =
      Submodule.span ℂ (Set.range b.h) by simp]
  rw [finrank_span_eq_card b.linInd]
  rw [← Fintype.card_congr simpleEquiv]
  simp

set_option maxHeartbeats 0 in
theorem geckLie_finrank : Module.finrank ℂ GeckLie = 248 := by
  classical
  let eH : H ≃ₗ[ℂ] (cartanSubalgebra' simpleBase).toLieSubmodule :=
    { toFun := fun x => ⟨x, x.property⟩
      invFun := fun x => ⟨x, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcartanLie : Module.finrank ℂ (cartanSubalgebra' simpleBase).toLieSubmodule = 8 := by
    rw [← eH.finrank_eq]
    exact cartan_finrank
  letI : Nontrivial (cartanSubalgebra' simpleBase).toLieSubmodule :=
    Module.nontrivial_of_finrank_pos (by rw [hcartanLie]; norm_num)
  letI : Nontrivial (LieAlgebra.rootSpace H (0 : H → ℂ)) := by
    rw [LieAlgebra.rootSpace_zero_eq ℂ GeckLie H]
    infer_instance
  rw [finrank_eq_sum_rootSpace]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0]
  have hzero : Module.finrank ℂ
      (LieAlgebra.rootSpace H (0 : LieModule.Weight ℂ H GeckLie)) = 8 := by
    calc
      Module.finrank ℂ (LieAlgebra.rootSpace H (0 : LieModule.Weight ℂ H GeckLie)) =
          Module.finrank ℂ (cartanSubalgebra' simpleBase).toLieSubmodule := by
        change Module.finrank ℂ (LieAlgebra.rootSpace H (0 : H → ℂ)) = _
        rw [LieAlgebra.rootSpace_zero_eq ℂ GeckLie H]
      _ = 8 := hcartanLie
  rw [hzero]
  have hone (χ : { χ : LieModule.Weight ℂ H GeckLie // χ ≠ 0 }) :
      Module.finrank ℂ (LieAlgebra.rootSpace H χ.1) = 1 := by
    apply LieAlgebra.IsKilling.finrank_rootSpace_eq_one
    simpa [LieModule.Weight.isNonZero_iff_ne_zero] using χ.property
  simp_rw [hone]
  let nonzeroWeightEquivRoot :
      { χ : LieModule.Weight ℂ H GeckLie // χ ≠ 0 } ≃
        (cartanSubalgebra' simpleBase).root :=
    { toFun := fun χ =>
        ⟨χ, by simpa [LieModule.Weight.isNonZero_iff_ne_zero] using χ.property⟩
      invFun := fun χ =>
        ⟨χ, by
          have hχ := χ.property
          have hχ' : (χ.1 : LieModule.Weight ℂ H GeckLie).IsNonZero := by
            simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ,
              true_and] using hχ
          exact LieModule.Weight.isNonZero_iff_ne_zero.mp hχ'⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : Fintype.card { χ : LieModule.Weight ℂ H GeckLie // χ ≠ 0 } = 240 := by
    calc
      Fintype.card { χ : LieModule.Weight ℂ H GeckLie // χ ≠ 0 } =
          Fintype.card (cartanSubalgebra' simpleBase).root :=
        Fintype.card_congr nonzeroWeightEquivRoot
      _ = Fintype.card E8RootSystem.Index :=
        (Fintype.card_congr
          (RootPairing.GeckConstruction.equivRootSystem simpleBase).indexEquiv).symm
      _ = 240 := E8RootSystem.index_card
  simp [hcard]

theorem isIrreducible :
    @LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) GeckLie _ _ _ _ lieRingModule := by
  letI := lieRingModule
  letI := lieModule
  letI : LieAlgebra.IsSimple ℂ GeckLie := geckLie_isSimple
  haveI : Nontrivial GeckLie := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    letI := h
    exact LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := GeckLie) inferInstance
  apply LieModule.IsIrreducible.mk
  intro U hU
  let I : LieIdeal ℂ GeckLie :=
    { __ := (U : Submodule ℂ GeckLie)
      lie_mem := by
        intro x y hy
        obtain ⟨z, rfl⟩ := toLieHom_surjective x
        exact U.lie_mem hy }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with hbot | htop
  · exfalso
    apply hU
    apply LieSubmodule.toSubmodule_injective
    simpa [I] using congrArg LieSubmodule.toSubmodule hbot
  · apply LieSubmodule.toSubmodule_injective
    simpa [I] using congrArg LieSubmodule.toSubmodule htop

noncomputable def bracketLinear : (GeckLie ⊗[ℂ] GeckLie) →ₗ[ℂ] GeckLie :=
  TensorProduct.lift (LieAlgebra.ad ℂ GeckLie).toLinearMap

@[simp]
theorem bracketLinear_tmul (x y : GeckLie) : bracketLinear (x ⊗ₜ[ℂ] y) = ⁅x, y⁆ := by
  simp [bracketLinear, LieAlgebra.ad_apply]

noncomputable def bracketLieModuleHom :
    letI := lieRingModule
    letI := lieModule
    (GeckLie ⊗[ℂ] GeckLie) →ₗ⁅ℂ,LieAlgebra.e₈ ℂ⁆ GeckLie := by
  letI := lieRingModule
  letI := lieModule
  exact
    { toLinearMap := bracketLinear
      map_lie' := by
        intro z t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          rw [TensorProduct.LieModule.lie_tmul_right]
          change ⁅⁅certificate.toLieHom z, x⁆, y⁆ +
            ⁅x, ⁅certificate.toLieHom z, y⁆⁆ =
              ⁅certificate.toLieHom z, ⁅x, y⁆⁆
          exact (leibniz_lie _ _ _).symm
        | add x y hx hy =>
          have hx' : bracketLinear ⁅z, x⁆ = ⁅z, bracketLinear x⁆ := hx
          have hy' : bracketLinear ⁅z, y⁆ = ⁅z, bracketLinear y⁆ := hy
          change bracketLinear ⁅z, x + y⁆ = ⁅z, bracketLinear (x + y)⁆
          rw [lie_add, map_add, hx', hy', map_add, lie_add] }

noncomputable def bracketRange : LieSubalgebra ℂ GeckLie where
  __ := LinearMap.range bracketLinear
  lie_mem' {x y} _ hy := by
    letI := lieRingModule
    letI := lieModule
    obtain ⟨z, rfl⟩ := toLieHom_surjective x
    obtain ⟨t, rfl⟩ := hy
    refine ⟨⁅z, t⁆, ?_⟩
    exact bracketLieModuleHom.map_lie z t

theorem bracketRange_eq_top : bracketRange = ⊤ := by
  apply top_unique
  rw [← (RootPairing.GeckConstruction.basis simpleBase).span_ef]
  rw [LieSubalgebra.lieSpan_le]
  rintro x (hx | hx)
  · obtain ⟨i, rfl⟩ := hx
    let b := RootPairing.GeckConstruction.basis simpleBase
    refine ⟨(2 : ℂ)⁻¹ • (b.h i ⊗ₜ[ℂ] b.e i), ?_⟩
    rw [map_smul, bracketLinear_tmul]
    change (2 : ℂ)⁻¹ • ⁅b.h i, b.e i⁆ = b.e i
    rw [(b.sl2 i).lie_h_e_nsmul]
    module
  · obtain ⟨i, rfl⟩ := hx
    let b := RootPairing.GeckConstruction.basis simpleBase
    refine ⟨(-2 : ℂ)⁻¹ • (b.h i ⊗ₜ[ℂ] b.f i), ?_⟩
    rw [map_smul, bracketLinear_tmul]
    change (-2 : ℂ)⁻¹ • ⁅b.h i, b.f i⁆ = b.f i
    rw [(b.sl2 i).lie_h_f_nsmul]
    module

theorem bracketLinear_surjective : Function.Surjective bracketLinear := by
  rw [← LinearMap.range_eq_top]
  have h := congrArg LieSubalgebra.toSubmodule bracketRange_eq_top
  simpa [bracketRange] using h

end

end Submission.GeckAdjoint
