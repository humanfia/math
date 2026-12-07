import Submission.SerreAction
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Semisimple

namespace Submission.GeckE8

open RootPairing
open RootPairing.GeckConstruction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible] {b : P.Base}

abbrev MatrixSpace (b : P.Base) := b.support ⊕ ι → ℂ

theorem negSwapSl2 {L : Type*} [LieRing L] {h e f : L}
    (t : IsSl2Triple h e f) : IsSl2Triple (-h) f e where
  h_ne_zero := neg_ne_zero.mpr t.h_ne_zero
  lie_e_f := calc
    ⁅f, e⁆ = -⁅e, f⁆ := (lie_skew f e).symm
    _ = -h := congrArg Neg.neg t.lie_e_f
  lie_h_e_nsmul := calc
    ⁅-h, f⁆ = -⁅h, f⁆ := neg_lie h f
    _ = -(-(2 • f)) := congrArg Neg.neg t.lie_h_f_nsmul
    _ = 2 • f := neg_neg _
  lie_h_f_nsmul := calc
    ⁅-h, e⁆ = -⁅h, e⁆ := neg_lie h e
    _ = -(2 • e) := congrArg Neg.neg t.lie_h_e_nsmul

omit [Nonempty ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
theorem matrixToEnd_eq_ad (x : Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℂ) :
    LieModule.toEnd ℂ (Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℂ)
      (Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℂ) x =
      LieAlgebra.ad ℂ (Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℂ) x := by
  ext y u v
  rfl

omit [P.IsRootSystem] in
lemma serreFMatrix (i j : b.support) :
    (LieAlgebra.ad ℂ (Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℂ) (f i) ^
      (-b.cartanMatrix j i).toNat) ⁅f i, f j⁆ = 0 := by
  by_cases hij : i = j
  · subst j
    simp
  · have hnonneg : 0 ≤ -b.cartanMatrix j i :=
      neg_nonneg.mpr (b.cartanMatrix_le_zero_of_ne j i (Ne.symm hij))
    let t : IsSl2Triple (h i) (e i) (f i) := isSl2Triple i
    have primitive : t.HasPrimitiveVectorWith (f j) ((-b.cartanMatrix j i : ℤ) : ℂ) :=
      { ne_zero := (isSl2Triple j).f_ne_zero
        lie_h := by
          rw [lie_h_f j i]
          rw [← Int.cast_smul_eq_zsmul ℂ]
        lie_e := lie_e_f_ne hij }
    have hcast : ((-b.cartanMatrix j i : ℤ) : ℂ) =
        ((-b.cartanMatrix j i).toNat : ℂ) := by
      exact_mod_cast (Int.natCast_toNat_eq_self.mpr hnonneg).symm
    have hz := primitive.pow_toEnd_f_eq_zero_of_eq_nat hcast
    rw [← matrixToEnd_eq_ad] at *
    simpa [pow_succ, LieAlgebra.ad_apply] using hz

omit [P.IsRootSystem] in
lemma serreEMatrix (i j : b.support) :
    (LieAlgebra.ad ℂ (Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℂ) (e i) ^
      (-b.cartanMatrix j i).toNat) ⁅e i, e j⁆ = 0 := by
  by_cases hij : i = j
  · subst j
    simp
  · have hnonneg : 0 ≤ -b.cartanMatrix j i :=
      neg_nonneg.mpr (b.cartanMatrix_le_zero_of_ne j i (Ne.symm hij))
    let t : IsSl2Triple (h i) (e i) (f i) := isSl2Triple i
    let t' : IsSl2Triple (-h i) (f i) (e i) := negSwapSl2 t
    have primitive : t'.HasPrimitiveVectorWith (e j) ((-b.cartanMatrix j i : ℤ) : ℂ) :=
      { ne_zero := (isSl2Triple j).e_ne_zero
        lie_h := by
          rw [neg_lie, lie_h_e j i]
          rw [← Int.cast_smul_eq_zsmul ℂ]
          simp
        lie_e := calc
          ⁅f i, e j⁆ = -⁅e j, f i⁆ := (lie_skew (f i) (e j)).symm
          _ = 0 := by rw [lie_e_f_ne (Ne.symm hij)]; simp }
    have hcast : ((-b.cartanMatrix j i : ℤ) : ℂ) =
        ((-b.cartanMatrix j i).toNat : ℂ) := by
      exact_mod_cast (Int.natCast_toNat_eq_self.mpr hnonneg).symm
    have hz := primitive.pow_toEnd_f_eq_zero_of_eq_nat hcast
    rw [← matrixToEnd_eq_ad] at *
    simpa [pow_succ, LieAlgebra.ad_apply] using hz

abbrev EndSpace (b : P.Base) := Module.End ℂ (MatrixSpace b)

noncomputable def matrixLieEquiv (b : P.Base) :
    Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℂ ≃ₗ⁅ℂ⁆ EndSpace b :=
  Matrix.toLinAlgEquiv'.toLieEquiv

noncomputable def hEnd (b : P.Base) (s : Fin 8 ≃ b.support) (i : Fin 8) : EndSpace b :=
  matrixLieEquiv b (h (s i))

noncomputable def eEnd (b : P.Base) (s : Fin 8 ≃ b.support) (i : Fin 8) : EndSpace b :=
  matrixLieEquiv b (e (s i))

noncomputable def fEnd (b : P.Base) (s : Fin 8 ≃ b.support) (i : Fin 8) : EndSpace b :=
  matrixLieEquiv b (f (s i))

noncomputable def certificate (b : P.Base) (s : Fin 8 ≃ b.support)
    (cartan : ∀ i j, b.cartanMatrix (s j) (s i) = CartanMatrix.E₈ i j) :
    SerreAction.Certificate (MatrixSpace b) :=
  SerreAction.Certificate.ofChevalleyRelations (hEnd b s) (eEnd b s) (fEnd b s)
    (fun i j => by
      have hm := congrArg (matrixLieEquiv b) (lie_h_h (s i) (s j))
      rw [(matrixLieEquiv b).map_lie] at hm
      simpa only [hEnd, map_zero] using hm)
    (fun i => by
      have hm := congrArg (matrixLieEquiv b) (lie_e_f_same (s i))
      rw [(matrixLieEquiv b).map_lie] at hm
      simpa only [hEnd, eEnd, fEnd] using hm)
    (fun i j hij => by
      have hm := congrArg (matrixLieEquiv b) (lie_e_f_ne (s.injective.ne hij))
      rw [(matrixLieEquiv b).map_lie] at hm
      simpa only [eEnd, fEnd, map_zero] using hm)
    (fun i j => by
      have hm := congrArg (matrixLieEquiv b) (lie_h_e (s j) (s i))
      rw [(matrixLieEquiv b).map_lie] at hm
      simpa only [hEnd, eEnd, map_zsmul, cartan i j] using hm)
    (fun i j => by
      have hm := congrArg (matrixLieEquiv b) (lie_h_f (s j) (s i))
      rw [(matrixLieEquiv b).map_lie] at hm
      simpa only [hEnd, fEnd, map_neg, map_zsmul, cartan i j] using hm)
    (fun i j => by
      let g := (matrixLieEquiv b).toLieHom
      have hm := congrArg g (serreEMatrix (s i) (s j))
      rw [SerreAction.Certificate.map_ad_pow g] at hm
      rw [g.map_lie] at hm
      rw [cartan i j] at hm
      change (LieAlgebra.ad ℂ (EndSpace b) (g (e (s i))) ^
        (-CartanMatrix.E₈ i j).toNat) ⁅g (e (s i)), g (e (s j))⁆ = 0
      simpa only [map_zero] using hm)
    (fun i j => by
      let g := (matrixLieEquiv b).toLieHom
      have hm := congrArg g (serreFMatrix (s i) (s j))
      rw [SerreAction.Certificate.map_ad_pow g] at hm
      rw [g.map_lie] at hm
      rw [cartan i j] at hm
      change (LieAlgebra.ad ℂ (EndSpace b) (g (f (s i))) ^
        (-CartanMatrix.E₈ i j).toNat) ⁅g (f (s i)), g (f (s j))⁆ = 0
      simpa only [map_zero] using hm)

@[simp]
theorem toLieHom_generator {V : Type} [AddCommGroup V] [Module ℂ V]
    (c : SerreAction.Certificate V) (x : CartanMatrix.Generators (Fin 8)) :
    c.toLieHom (LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ x)) = c.generator x := by
  change c.quotientLinearMap (LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ x)) = _
  rw [SerreAction.Certificate.quotientLinearMap_mk]
  exact FreeLieAlgebra.lift_of_apply c.generator x

omit [P.IsRootSystem] in
theorem hEnd_mem_range (b : P.Base) (s : Fin 8 ≃ b.support)
    (cartan : ∀ i j, b.cartanMatrix (s j) (s i) = CartanMatrix.E₈ i j) (i : Fin 8) :
    hEnd b s i ∈ (certificate b s cartan).toLieHom.range := by
  refine ⟨LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ (.H i)), ?_⟩
  simp [certificate, hEnd, SerreAction.Certificate.ofChevalleyRelations,
    SerreAction.Certificate.ofRelationFamilies]

omit [P.IsRootSystem] in
theorem eEnd_mem_range (b : P.Base) (s : Fin 8 ≃ b.support)
    (cartan : ∀ i j, b.cartanMatrix (s j) (s i) = CartanMatrix.E₈ i j) (i : Fin 8) :
    eEnd b s i ∈ (certificate b s cartan).toLieHom.range := by
  refine ⟨LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ (.E i)), ?_⟩
  simp [certificate, eEnd, SerreAction.Certificate.ofChevalleyRelations,
    SerreAction.Certificate.ofRelationFamilies]

omit [P.IsRootSystem] in
theorem fEnd_mem_range (b : P.Base) (s : Fin 8 ≃ b.support)
    (cartan : ∀ i j, b.cartanMatrix (s j) (s i) = CartanMatrix.E₈ i j) (i : Fin 8) :
    fEnd b s i ∈ (certificate b s cartan).toLieHom.range := by
  refine ⟨LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℂ (.F i)), ?_⟩
  simp [certificate, fEnd, SerreAction.Certificate.ofChevalleyRelations,
    SerreAction.Certificate.ofRelationFamilies]

noncomputable def geckEndLieHom (b : P.Base) :
    Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℂ →ₗ⁅ℂ⁆ EndSpace b :=
  (matrixLieEquiv b).toLieHom

omit [P.IsRootSystem] in
theorem geckLieAlgebra_le_comap_range (b : P.Base) (s : Fin 8 ≃ b.support)
    (cartan : ∀ i j, b.cartanMatrix (s j) (s i) = CartanMatrix.E₈ i j) :
    lieAlgebra b ≤ (certificate b s cartan).toLieHom.range.comap (geckEndLieHom b) := by
  rw [lieAlgebra, LieSubalgebra.lieSpan_le]
  rintro x ((hx | hx) | hx)
  · obtain ⟨i, rfl⟩ := hx
    change geckEndLieHom b (h i) ∈ (certificate b s cartan).toLieHom.range
    simpa [geckEndLieHom, hEnd] using hEnd_mem_range b s cartan (s.symm i)
  · obtain ⟨i, rfl⟩ := hx
    change geckEndLieHom b (e i) ∈ (certificate b s cartan).toLieHom.range
    simpa [geckEndLieHom, eEnd] using eEnd_mem_range b s cartan (s.symm i)
  · obtain ⟨i, rfl⟩ := hx
    change geckEndLieHom b (f i) ∈ (certificate b s cartan).toLieHom.range
    simpa [geckEndLieHom, fEnd] using fEnd_mem_range b s cartan (s.symm i)

noncomputable def asGeckLieSubmodule (b : P.Base) (s : Fin 8 ≃ b.support)
    (cartan : ∀ i j, b.cartanMatrix (s j) (s i) = CartanMatrix.E₈ i j)
    (U : @LieSubmodule ℂ (LieAlgebra.e₈ ℂ) (MatrixSpace b) _ _ _ _
      (certificate b s cartan).lieRingModule) :
    LieSubmodule ℂ (lieAlgebra b) (MatrixSpace b) where
  __ := (U : Submodule ℂ (MatrixSpace b))
  lie_mem := by
    letI := (certificate b s cartan).lieRingModule
    intro x v hv
    have hx := geckLieAlgebra_le_comap_range b s cartan x.property
    obtain ⟨y, hy⟩ := hx
    have huv := U.lie_mem (x := y) hv
    change (certificate b s cartan).toLieHom y v ∈ U at huv
    have hyv := congrArg (fun F : EndSpace b => F v) hy
    have huv' : geckEndLieHom b x.1 v ∈ U := by
      exact hyv ▸ huv
    simpa [geckEndLieHom, matrixLieEquiv, Matrix.toLinAlgEquiv'_apply] using huv'

theorem isIrreducible (b : P.Base) (s : Fin 8 ≃ b.support)
    (cartan : ∀ i j, b.cartanMatrix (s j) (s i) = CartanMatrix.E₈ i j) :
    @LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) (MatrixSpace b) _ _ _ _
      (certificate b s cartan).lieRingModule := by
  let c := certificate b s cartan
  letI := c.lieRingModule
  letI : Nonempty (b.support ⊕ ι) := ⟨Sum.inl (s 0)⟩
  refine LieModule.IsIrreducible.mk fun U hU => ?_
  let U' := asGeckLieSubmodule b s cartan U
  have hU' : (U' : Submodule ℂ (MatrixSpace b)) ≠ ⊥ := by
    intro hbot
    apply hU
    apply LieSubmodule.toSubmodule_injective
    simpa [U', asGeckLieSubmodule] using hbot
  letI : Nontrivial U' := Submodule.nontrivial_iff_ne_bot.mpr hU'
  have htop := LieSubmodule.eq_top_of_isIrreducible ℂ (lieAlgebra b) (MatrixSpace b) U'
  apply LieSubmodule.toSubmodule_injective
  have htop' := congrArg LieSubmodule.toSubmodule htop
  simpa [U', asGeckLieSubmodule] using htop'

end Submission.GeckE8
