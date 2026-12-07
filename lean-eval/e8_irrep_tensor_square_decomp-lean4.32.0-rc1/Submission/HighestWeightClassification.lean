import Submission.HighestWeightCyclic
import Submission.EnvelopingModule

namespace Submission.HighestWeightClassification

open LieModule

noncomputable section

variable {L M N I : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
  [AddCommGroup N] [Module ℂ N] [LieRingModule L N] [LieModule ℂ L N]
  [Fintype I]

variable (b : LieAlgebra.Basis I ℂ L)

local instance prodBracket : Bracket L (M × N) where
  bracket x p := (⁅x, p.1⁆, ⁅x, p.2⁆)

local instance prodLieRingModule : LieRingModule L (M × N) where
  add_lie := by
    intro x y p
    exact Prod.ext (add_lie x y p.1) (add_lie x y p.2)
  lie_add := by
    intro x p q
    exact Prod.ext (lie_add x p.1 q.1) (lie_add x p.2 q.2)
  leibniz_lie := by
    intro x y p
    exact Prod.ext (leibniz_lie x y p.1) (leibniz_lie x y p.2)

local instance prodLieModule : LieModule ℂ L (M × N) where
  smul_lie := by
    intro c x p
    exact Prod.ext (smul_lie c x p.1) (smul_lie c x p.2)
  lie_smul := by
    intro c x p
    exact Prod.ext (lie_smul c x p.1) (lie_smul c x p.2)

def fstHom : M × N →ₗ⁅ℂ,L⁆ M where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by
    intro x p
    rfl

def sndHom : M × N →ₗ⁅ℂ,L⁆ N where
  toFun x := x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by
    intro x p
    rfl

/-- Two finite-dimensional irreducible modules with the same concrete
highest weight are equivalent. -/
theorem nonempty_equiv_of_highest
    (hM : LieModule.IsIrreducible ℂ L M)
    (hN : LieModule.IsIrreducible ℂ L N)
    (χ : Module.Dual ℂ b.cartan)
    (v : M) (w : N) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvWeight : ∀ x : b.cartan, ⁅(x : L), v⁆ = χ x • v)
    (hwWeight : ∀ x : b.cartan, ⁅(x : L), w⁆ = χ x • w)
    (hvRaise : ∀ i, ⁅b.e i, v⁆ = 0)
    (hwRaise : ∀ i, ⁅b.e i, w⁆ = 0) :
    Nonempty (M ≃ₗ⁅ℂ,L⁆ N) := by
  let d : M × N := (v, w)
  let D : LieSubmodule ℂ L (M × N) := LieSubmodule.lieSpan ℂ L {d}
  let pM : D →ₗ⁅ℂ,L⁆ M := (fstHom (L := L) (M := M) (N := N)).comp D.incl
  let pN : D →ₗ⁅ℂ,L⁆ N := (sndHom (L := L) (M := M) (N := N)).comp D.incl
  have hdD : d ∈ D := LieSubmodule.subset_lieSpan (Set.mem_singleton d)
  let dD : D := ⟨d, hdD⟩
  have hpMv : pM dD = v := by
    change d.1 = v
    rfl
  have hpNw : pN dD = w := by
    change d.2 = w
    rfl
  have hpM_surj : Function.Surjective pM := by
    rw [← LieModuleHom.range_eq_top]
    have hne : pM.range ≠ ⊥ := by
      intro hbot
      apply hv
      have : v ∈ pM.range := ⟨dD, hpMv⟩
      rw [hbot] at this
      simpa using this
    letI : LieModule.IsIrreducible ℂ L M := hM
    letI : Nontrivial pM.range :=
      (LieSubmodule.nontrivial_iff_ne_bot ℂ L M).mpr hne
    exact LieSubmodule.eq_top_of_isIrreducible ℂ L M pM.range
  have hpN_surj : Function.Surjective pN := by
    rw [← LieModuleHom.range_eq_top]
    have hne : pN.range ≠ ⊥ := by
      intro hbot
      apply hw
      have : w ∈ pN.range := ⟨dD, hpNw⟩
      rw [hbot] at this
      simpa using this
    letI : LieModule.IsIrreducible ℂ L N := hN
    letI : Nontrivial pN.range :=
      (LieSubmodule.nontrivial_iff_ne_bot ℂ L N).mpr hne
    exact LieSubmodule.eq_top_of_isIrreducible ℂ L N pN.range
  have hdWeight : ∀ x : b.cartan, ⁅(x : L), dD⁆ = χ x • dD := by
    intro x
    apply Subtype.ext
    exact Prod.ext (hvWeight x) (hwWeight x)
  have hdRaise : ∀ i, ⁅b.e i, dD⁆ = 0 := by
    intro i
    apply Subtype.ext
    exact Prod.ext (hvRaise i) (hwRaise i)
  have hdCyclic : LieSubmodule.lieSpan ℂ L {dD} = ⊤ := by
    apply LieSubmodule.map_injective_of_injective
      (f := D.incl) (fun _ _ h => Subtype.ext h)
    rw [LieSubmodule.map_incl_top]
    apply le_antisymm
    · rintro _ ⟨x, _, rfl⟩
      exact x.property
    · change LieSubmodule.lieSpan ℂ L {d} ≤
        (LieSubmodule.lieSpan ℂ L {dD}).map D.incl
      rw [LieSubmodule.lieSpan_le]
      rintro _ rfl
      exact LieSubmodule.mem_map_of_mem
        (LieSubmodule.subset_lieSpan (Set.mem_singleton dD))
  have hdLower :
      (HighestWeightCyclic.loweringCyclic b dD : Submodule ℂ D) = ⊤ :=
    HighestWeightCyclic.loweringCyclic_eq_top_of_cyclic
      b dD χ hdWeight hdRaise hdCyclic
  have hspan :
      (genWeightSpace D χ : Submodule ℂ D) = ℂ ∙ dD :=
    HighestWeightCyclic.genWeightSpace_eq_span_of_loweringCyclic_eq_top
      b dD χ hdWeight hdLower
  have hpM_inj : Function.Injective pM := by
    intro x₁ x₂ hx₁₂
    apply sub_eq_zero.mp
    by_contra hdiff
    have hmem : x₁ - x₂ ∈ pM.ker := by
      change pM (x₁ - x₂) = 0
      rw [map_sub, hx₁₂, sub_self]
    have hker : pM.ker ≠ ⊥ := by
      intro hbot
      have : x₁ - x₂ ∈ (⊥ : LieSubmodule ℂ L D) := hbot ▸ hmem
      exact hdiff (by simpa using this)
    letI : Nontrivial pM.ker :=
      (LieSubmodule.nontrivial_iff_ne_bot ℂ L D).mpr hker
    let x : pM.ker := ⟨x₁ - x₂, hmem⟩
    have hx : x ≠ 0 := by
      intro hx0
      apply hdiff
      exact congrArg Subtype.val hx0
    let qN : pM.ker →ₗ⁅ℂ,L⁆ N := pN.comp pM.ker.incl
    have hqN_inj : Function.Injective qN := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · have hx0 := x.property
        have hy0 := y.property
        change ((x : D) : M × N).1 = 0 at hx0
        change ((y : D) : M × N).1 = 0 at hy0
        rw [hx0, hy0]
      · exact hxy
    have hqN_range_ne : qN.range ≠ ⊥ := by
      intro hbot
      have hqx : qN x ∈ qN.range := ⟨x, rfl⟩
      rw [hbot] at hqx
      have : qN x = 0 := by simpa using hqx
      exact hx (hqN_inj (this.trans (map_zero qN).symm))
    have hqN_surj : Function.Surjective qN := by
      rw [← LieModuleHom.range_eq_top]
      letI : LieModule.IsIrreducible ℂ L N := hN
      letI : Nontrivial qN.range :=
        (LieSubmodule.nontrivial_iff_ne_bot ℂ L N).mpr hqN_range_ne
      exact LieSubmodule.eq_top_of_isIrreducible ℂ L N qN.range
    obtain ⟨y, hy⟩ := hqN_surj w
    let yD : D := pM.ker.incl y
    have hyFirst : (yD : M × N).1 = 0 := by
      exact y.property
    have hySecond : (yD : M × N).2 = w := by
      exact hy
    have hyWeight : yD ∈ genWeightSpace D χ := by
      apply HighestWeightCyclic.mem_genWeightSpace_of_weight
      intro x
      apply Subtype.ext
      apply Prod.ext
      · change ⁅(x : L), (yD : M × N).1⁆ =
          χ x • (yD : M × N).1
        rw [hyFirst]
        simp
      · change ⁅(x : L), (yD : M × N).2⁆ =
          χ x • (yD : M × N).2
        rw [hySecond]
        exact hwWeight x
    have hySpan : yD ∈ ℂ ∙ dD := by
      rw [← hspan]
      exact hyWeight
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hySpan
    have hfirst : (0 : M) = a • v := by
      calc
        0 = (yD : M × N).1 := hyFirst.symm
        _ = ((a • dD : D) : M × N).1 :=
          congrArg (fun z : D => (z : M × N).1) ha.symm
        _ = a • v := rfl
    have ha0 : a = 0 := by
      rcases smul_eq_zero.mp hfirst.symm with ha0 | hv0
      · exact ha0
      · exact (hv hv0).elim
    apply hw
    calc
      w = (yD : M × N).2 := hySecond.symm
      _ = ((a • dD : D) : M × N).2 :=
        congrArg (fun z : D => (z : M × N).2) ha.symm
      _ = a • w := rfl
      _ = 0 := by simp [ha0]
  have hpN_inj : Function.Injective pN := by
    intro x₁ x₂ hx₁₂
    apply sub_eq_zero.mp
    by_contra hdiff
    have hmem : x₁ - x₂ ∈ pN.ker := by
      change pN (x₁ - x₂) = 0
      rw [map_sub, hx₁₂, sub_self]
    have hker : pN.ker ≠ ⊥ := by
      intro hbot
      have : x₁ - x₂ ∈ (⊥ : LieSubmodule ℂ L D) := hbot ▸ hmem
      exact hdiff (by simpa using this)
    letI : Nontrivial pN.ker :=
      (LieSubmodule.nontrivial_iff_ne_bot ℂ L D).mpr hker
    let x : pN.ker := ⟨x₁ - x₂, hmem⟩
    have hx : x ≠ 0 := by
      intro hx0
      apply hdiff
      exact congrArg Subtype.val hx0
    let qM : pN.ker →ₗ⁅ℂ,L⁆ M := pM.comp pN.ker.incl
    have hqM_inj : Function.Injective qM := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact hxy
      · have hx0 := x.property
        have hy0 := y.property
        change ((x : D) : M × N).2 = 0 at hx0
        change ((y : D) : M × N).2 = 0 at hy0
        rw [hx0, hy0]
    have hqM_range_ne : qM.range ≠ ⊥ := by
      intro hbot
      have hqx : qM x ∈ qM.range := ⟨x, rfl⟩
      rw [hbot] at hqx
      have : qM x = 0 := by simpa using hqx
      exact hx (hqM_inj (this.trans (map_zero qM).symm))
    have hqM_surj : Function.Surjective qM := by
      rw [← LieModuleHom.range_eq_top]
      letI : LieModule.IsIrreducible ℂ L M := hM
      letI : Nontrivial qM.range :=
        (LieSubmodule.nontrivial_iff_ne_bot ℂ L M).mpr hqM_range_ne
      exact LieSubmodule.eq_top_of_isIrreducible ℂ L M qM.range
    obtain ⟨y, hy⟩ := hqM_surj v
    let yD : D := pN.ker.incl y
    have hyFirst : (yD : M × N).1 = v := by exact hy
    have hySecond : (yD : M × N).2 = 0 := by exact y.property
    have hyWeight : yD ∈ genWeightSpace D χ := by
      apply HighestWeightCyclic.mem_genWeightSpace_of_weight
      intro x
      apply Subtype.ext
      apply Prod.ext
      · change ⁅(x : L), (yD : M × N).1⁆ =
          χ x • (yD : M × N).1
        rw [hyFirst]
        exact hvWeight x
      · change ⁅(x : L), (yD : M × N).2⁆ =
          χ x • (yD : M × N).2
        rw [hySecond]
        simp
    have hySpan : yD ∈ ℂ ∙ dD := by
      rw [← hspan]
      exact hyWeight
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hySpan
    have hsecond : (0 : N) = a • w := by
      calc
        0 = (yD : M × N).2 := hySecond.symm
        _ = ((a • dD : D) : M × N).2 :=
          congrArg (fun z : D => (z : M × N).2) ha.symm
        _ = a • w := rfl
    have ha0 : a = 0 := by
      rcases smul_eq_zero.mp hsecond.symm with ha0 | hw0
      · exact ha0
      · exact (hw hw0).elim
    apply hv
    calc
      v = (yD : M × N).1 := hyFirst.symm
      _ = ((a • dD : D) : M × N).1 :=
        congrArg (fun z : D => (z : M × N).1) ha.symm
      _ = a • v := rfl
      _ = 0 := by simp [ha0]
  let eMlin : D ≃ₗ[ℂ] M :=
    LinearEquiv.ofBijective pM.toLinearMap ⟨hpM_inj, hpM_surj⟩
  let eNlin : D ≃ₗ[ℂ] N :=
    LinearEquiv.ofBijective pN.toLinearMap ⟨hpN_inj, hpN_surj⟩
  let eM : D ≃ₗ⁅ℂ,L⁆ M :=
    { eMlin with
      map_lie' := by
        intro x m
        exact pM.map_lie x m }
  let eN : D ≃ₗ⁅ℂ,L⁆ N :=
    { eNlin with
      map_lie' := by
        intro x m
        exact pN.map_lie x m }
  exact ⟨eM.symm.trans eN⟩

end

end Submission.HighestWeightClassification
