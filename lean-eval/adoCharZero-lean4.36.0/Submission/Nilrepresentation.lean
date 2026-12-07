import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.SemiDirect
import Submission.Helpers
import Submission.UniversalEnvelopingPBW

noncomputable section

namespace Submission.Nilrepresentation

universe u

variable {K L W : Type u} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup W] [Module K W]

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev U (K L : Type u) [Field K] [LieRing L] [LieAlgebra K L] :=
  UniversalEnvelopingAlgebra K L

/-- A representation is nilpotent when each representing endomorphism is nilpotent. -/
def IsNilrepresentation (ρ : L →ₗ⁅K⁆ Module.End K W) : Prop :=
  ∀ x, IsNilpotent (ρ x)

/-- The algebra action on the enveloping algebra induced by a representation. -/
noncomputable def envelopingAction (ρ : L →ₗ⁅K⁆ Module.End K W) :
    U K L →ₐ[K] Module.End K W :=
  UniversalEnvelopingAlgebra.lift K ρ

/-- A nilrepresentation on a finite-dimensional space defines a nilpotent Lie module. -/
theorem lieModule_isNilpotent (ρ : L →ₗ⁅K⁆ Module.End K W)
    [FiniteDimensional K W] (hρ : IsNilrepresentation ρ) :
    letI : LieRingModule L W := LieRingModule.compLieHom W ρ
    letI : LieModule K L W := LieModule.compLieHom W ρ
    LieModule.IsNilpotent L W := by
  letI : LieRingModule L W := LieRingModule.compLieHom W ρ
  letI : LieModule K L W := LieModule.compLieHom W ρ
  apply (LieModule.isNilpotent_iff_forall' (R := K) (L := L) (M := W)).2
  have htoEnd : LieModule.toEnd K L W = ρ := by
    ext x w
    rfl
  rw [htoEnd]
  exact hρ

/-- A PBW word acts into the corresponding term of the module lower central series. -/
theorem envelopingAction_pbwMonomial_mem_lowerCentralSeries {ι : Type*}
    (ρ : L →ₗ⁅K⁆ Module.End K W) (b : Module.Basis ι K L)
    (word : List ι) (w : W) :
    letI : LieRingModule L W := LieRingModule.compLieHom W ρ
    letI : LieModule K L W := LieModule.compLieHom W ρ
    envelopingAction ρ (UniversalEnvelopingPBW.pbwMonomial b word) w ∈
      LieModule.lowerCentralSeries K L W word.length := by
  letI : LieRingModule L W := LieRingModule.compLieHom W ρ
  letI : LieModule K L W := LieModule.compLieHom W ρ
  induction word with
  | nil => simp [UniversalEnvelopingPBW.pbwMonomial]
  | cons i word ih =>
      simp only [UniversalEnvelopingPBW.pbwMonomial, List.map_cons, List.prod_cons,
        map_mul, Module.End.mul_apply, envelopingAction,
        UniversalEnvelopingAlgebra.lift_ι_apply, List.length_cons]
      change ⁅b i, envelopingAction ρ
        ((word.map fun j => UniversalEnvelopingAlgebra.ι K (b j)).prod) w⁆ ∈
          LieModule.lowerCentralSeries K L W (word.length + 1)
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ih

private theorem wordWeight_one_eq_length {ι : Type*} (word : List ι) :
    UniversalEnvelopingPBW.wordWeight (fun _ : ι => 1) word = word.length := by
  simp [UniversalEnvelopingPBW.wordWeight]

/-- A cofinite left ideal stable under enveloping derivations and killed by a representation. -/
structure StableCofiniteTail (ρ : L →ₗ⁅K⁆ Module.End K W) where
  ideal : Submodule K (U K L)
  basisIndex : Type
  basisIndexFintype : Fintype basisIndex
  basis : Module.Basis basisIndex K L
  wordBound : ℕ
  ideal_eq_wordTail : ideal =
    UniversalEnvelopingPBW.weightedWordTail basis (fun _ ↦ 1) wordBound
  isLeftIdeal : AssociativeDerivation.IsLeftIdeal ideal
  isRightIdeal : AssociativeDerivation.IsRightIdeal ideal
  stable : ∀ D : LieDerivation K L L, AssociativeDerivation.Stable ideal
    (UniversalEnvelopingPBW.envelopingAssociativeDerivationLieHom D)
  quotientFiniteDimensional : FiniteDimensional K (U K L ⧸ ideal)
  le_actionKernel : ideal ≤ LinearMap.ker (envelopingAction ρ).toLinearMap
  iota_pow_mem : ∀ x : L, ∃ power : ℕ, (UniversalEnvelopingAlgebra.ι K x) ^ power ∈ ideal

/-- Every finite-dimensional nilrepresentation has a uniform stable cofinite tail. -/
theorem exists_stableCofiniteTail (ρ : L →ₗ⁅K⁆ Module.End K W)
    [FiniteDimensional K L] [FiniteDimensional K W]
    (hρ : IsNilrepresentation ρ) :
    Nonempty (StableCofiniteTail ρ) := by
  let b := Module.finBasis K L
  letI : LieRingModule L W := LieRingModule.compLieHom W ρ
  letI : LieModule K L W := LieModule.compLieHom W ρ
  letI : LieModule.IsNilpotent L W := lieModule_isNilpotent ρ hρ
  obtain ⟨bound, hbound⟩ := LieModule.IsNilpotent.nilpotent K L W
  let J := UniversalEnvelopingPBW.weightedWordTail b (fun _ => 1) bound
  refine ⟨{
    ideal := J
    basisIndex := Fin (Module.finrank K L)
    basisIndexFintype := inferInstance
    basis := b
    wordBound := bound
    ideal_eq_wordTail := rfl
    isLeftIdeal := ?_
    isRightIdeal := ?_
    stable := ?_
    quotientFiniteDimensional := ?_
    le_actionKernel := ?_
    iota_pow_mem := ?_ }⟩
  · intro a c hc
    exact UniversalEnvelopingPBW.weightedWordTail_mul_left b (fun _ => 1) bound a c hc
  · intro a ha c
    exact UniversalEnvelopingPBW.weightedWordTail_mul_right b (fun _ => 1) bound a c ha
  · intro D a ha
    exact UniversalEnvelopingPBW.envelopingDerivation_weightedWordTail_mem
      b (fun _ => 1) D (by simp [UniversalEnvelopingPBW.DerivationWeightCompatible])
      bound ha
  · exact UniversalEnvelopingPBW.weightedWordTail_quotient_finiteDimensional
      b (fun _ => 1) (by simp) bound
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨word, hword⟩, rfl⟩
    change envelopingAction ρ (UniversalEnvelopingPBW.pbwMonomial b word) = 0
    apply LinearMap.ext
    intro w
    rw [LinearMap.zero_apply]
    have hmem := envelopingAction_pbwMonomial_mem_lowerCentralSeries ρ b word w
    have hle : bound ≤ word.length := by
      simpa [wordWeight_one_eq_length] using Nat.le_of_lt hword
    have hzero := LieModule.antitone_lowerCentralSeries K L W hle hmem
    rw [hbound] at hzero
    exact hzero
  · intro x
    exact ⟨bound + 1, UniversalEnvelopingPBW.iota_pow_mem_weightedWordTail b bound x⟩

namespace StableCofiniteTail

variable {ρ : L →ₗ⁅K⁆ Module.End K W} (data : StableCofiniteTail ρ)

/-- The left regular action on the stable cofinite quotient. -/
def quotientLeftAction : U K L →ₐ[K] Module.End K (U K L ⧸ data.ideal) :=
  AssociativeDerivation.quotientLeftAction data.ideal data.isLeftIdeal

/-- The original Lie algebra acts by left multiplication on the stable cofinite quotient. -/
def leftRepresentation : L →ₗ⁅K⁆ Module.End K (U K L ⧸ data.ideal) :=
  (quotientLeftAction data : U K L →ₗ⁅K⁆ Module.End K (U K L ⧸ data.ideal)).comp
    (UniversalEnvelopingAlgebra.ι K)

@[simp]
theorem leftRepresentation_apply_mk (x : L) (a : U K L) :
    leftRepresentation data x (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι K x * a) :=
  rfl

@[simp]
theorem leftRepresentation_pow_apply_mk (x : L) (power : ℕ) (a : U K L) :
    ((leftRepresentation data x) ^ power) (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ((UniversalEnvelopingAlgebra.ι K x) ^ power * a) := by
  induction power generalizing a with
  | zero => simp
  | succ power ih =>
      rw [pow_succ, Module.End.mul_apply, leftRepresentation_apply_mk, ih, pow_succ, mul_assoc]

/-- The restriction of a stable cofinite quotient action is again a nilrepresentation. -/
theorem leftRepresentation_isNilrepresentation :
    IsNilrepresentation (leftRepresentation data) := by
  intro x
  obtain ⟨power, hpower⟩ := data.iota_pow_mem x
  refine ⟨power, ?_⟩
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
      rw [leftRepresentation_pow_apply_mk, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero data.ideal).2 (data.isRightIdeal hpower a)

/-- Restricting the quotient action back to `L` can only shrink the original kernel. -/
theorem leftRepresentation_kernel_le :
    LinearMap.ker (leftRepresentation data).toLinearMap ≤ LinearMap.ker ρ.toLinearMap := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hq : Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι K x) =
      (0 : U K L ⧸ data.ideal) := by
    simpa using congrArg (fun f : Module.End K (U K L ⧸ data.ideal) =>
      f (Submodule.Quotient.mk (1 : U K L))) hx
  have hmem : UniversalEnvelopingAlgebra.ι K x ∈ data.ideal := by
    exact (Submodule.Quotient.mk_eq_zero data.ideal).mp hq
  have hkernel := data.le_actionKernel hmem
  change envelopingAction ρ (UniversalEnvelopingAlgebra.ι K x) = 0 at hkernel
  simpa [envelopingAction] using hkernel

/-- Stable enveloping derivations act on the cofinite quotient. -/
def derivationRepresentation :
    LieDerivation K L L →ₗ⁅K⁆ Module.End K (U K L ⧸ data.ideal) :=
  UniversalEnvelopingPBW.descendedEnvelopingDerivationLieHom data.ideal data.stable

@[simp]
theorem derivationRepresentation_apply_mk (D : LieDerivation K L L) (a : U K L) :
    derivationRepresentation data D (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (UniversalEnvelopingPBW.envelopingDerivation D a) :=
  rfl

/-- Descended derivations have the expected mixed commutator with left multiplication. -/
theorem derivation_commutator_leftRepresentation (D : LieDerivation K L L) (x : L) :
    ⁅derivationRepresentation data D, leftRepresentation data x⁆ =
      leftRepresentation data (D x) := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
      change derivationRepresentation data D
          (leftRepresentation data x (Submodule.Quotient.mk a)) -
        leftRepresentation data x
          (derivationRepresentation data D (Submodule.Quotient.mk a)) =
        leftRepresentation data (D x) (Submodule.Quotient.mk a)
      rw [leftRepresentation_apply_mk, derivationRepresentation_apply_mk,
        derivationRepresentation_apply_mk, leftRepresentation_apply_mk,
        leftRepresentation_apply_mk]
      rw [UniversalEnvelopingPBW.envelopingDerivation_mul,
        UniversalEnvelopingPBW.envelopingDerivation_ι]
      simp

section SemiDirect

variable {H : Type u} [LieRing H] [LieAlgebra K H]

/-- Left multiplication and descended derivations form the split-extension representation. -/
def semiDirectRepresentation (ψ : H →ₗ⁅K⁆ LieDerivation K L L) :
    (L ⋊⁅ψ⁆ H) →ₗ⁅K⁆ Module.End K (U K L ⧸ data.ideal) where
  toLinearMap :=
    { toFun := fun z => leftRepresentation data z.left + derivationRepresentation data (ψ z.right)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro q
        simp
        abel
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro q
        simp }
  map_lie' := by
    intro x y
    change
      leftRepresentation data
          (⁅x.left, y.left⁆ + ψ x.right y.left - ψ y.right x.left) +
        derivationRepresentation data (ψ ⁅x.right, y.right⁆) =
      ⁅leftRepresentation data x.left + derivationRepresentation data (ψ x.right),
        leftRepresentation data y.left + derivationRepresentation data (ψ y.right)⁆
    simp only [map_add, map_sub, LieHom.map_lie, lie_add, add_lie]
    rw [derivation_commutator_leftRepresentation]
    rw [show ⁅leftRepresentation data x.left, derivationRepresentation data (ψ y.right)⁆ =
        -leftRepresentation data (ψ y.right x.left) by
      calc
        ⁅leftRepresentation data x.left, derivationRepresentation data (ψ y.right)⁆ =
            -⁅derivationRepresentation data (ψ y.right), leftRepresentation data x.left⁆ :=
          (lie_skew _ _).symm
        _ = -leftRepresentation data (ψ y.right x.left) := by
          rw [derivation_commutator_leftRepresentation]]
    abel

@[simp]
theorem semiDirectRepresentation_apply_mk (ψ : H →ₗ⁅K⁆ LieDerivation K L L)
    (z : L ⋊⁅ψ⁆ H) (a : U K L) :
    semiDirectRepresentation data ψ z (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι K z.left * a +
        UniversalEnvelopingPBW.envelopingDerivation (ψ z.right) a) := by
  change leftRepresentation data z.left (Submodule.Quotient.mk a) +
      derivationRepresentation data (ψ z.right) (Submodule.Quotient.mk a) = _
  rw [leftRepresentation_apply_mk, derivationRepresentation_apply_mk]
  exact (data.ideal.mkQ.map_add _ _).symm

@[simp]
theorem semiDirectRepresentation_inl (ψ : H →ₗ⁅K⁆ LieDerivation K L L) (x : L) :
    semiDirectRepresentation data ψ (LieAlgebra.SemiDirectSum.inl ψ x) =
      leftRepresentation data x := by
  simp [semiDirectRepresentation]

/-- The split-extension representation remains nilpotent on the predecessor. -/
theorem semiDirectRepresentation_inl_isNilrepresentation
    (ψ : H →ₗ⁅K⁆ LieDerivation K L L) :
    IsNilrepresentation ((semiDirectRepresentation data ψ).comp
      (LieAlgebra.SemiDirectSum.inl ψ)) := by
  intro x
  simpa only [LieHom.coe_comp, Function.comp_apply, semiDirectRepresentation_inl] using
    leftRepresentation_isNilrepresentation data x

/-- The split-extension representation retains the predecessor kernel control. -/
theorem semiDirectRepresentation_inl_kernel_le
    (ψ : H →ₗ⁅K⁆ LieDerivation K L L) :
    LinearMap.ker ((semiDirectRepresentation data ψ).comp
      (LieAlgebra.SemiDirectSum.inl ψ)).toLinearMap ≤ LinearMap.ker ρ.toLinearMap := by
  intro x hx
  apply leftRepresentation_kernel_le data
  rw [LinearMap.mem_ker] at hx ⊢
  change semiDirectRepresentation data ψ (LieAlgebra.SemiDirectSum.inl ψ x) = 0 at hx
  rw [semiDirectRepresentation_inl] at hx
  exact hx

end SemiDirect

end StableCofiniteTail

/-- Common quotient data shared by full nilrepresentation tails and general nilradical
refinements. -/
structure StableQuotient (ρ : L →ₗ⁅K⁆ Module.End K W) where
  ideal : Submodule K (U K L)
  isLeftIdeal : AssociativeDerivation.IsLeftIdeal ideal
  isRightIdeal : AssociativeDerivation.IsRightIdeal ideal
  stable : ∀ D : LieDerivation K L L, AssociativeDerivation.Stable ideal
    (UniversalEnvelopingPBW.envelopingAssociativeDerivationLieHom D)
  quotientFiniteDimensional : FiniteDimensional K (U K L ⧸ ideal)
  le_actionKernel : ideal ≤ LinearMap.ker (envelopingAction ρ).toLinearMap

namespace StableQuotient

variable {ρ : L →ₗ⁅K⁆ Module.End K W} (data : StableQuotient ρ)

/-- The left regular action attached to common stable quotient data. -/
def quotientLeftAction : U K L →ₐ[K] Module.End K (U K L ⧸ data.ideal) :=
  AssociativeDerivation.quotientLeftAction data.ideal data.isLeftIdeal

/-- The predecessor acts on a common stable quotient by left multiplication. -/
def leftRepresentation : L →ₗ⁅K⁆ Module.End K (U K L ⧸ data.ideal) :=
  (quotientLeftAction data : U K L →ₗ⁅K⁆ Module.End K (U K L ⧸ data.ideal)).comp
    (UniversalEnvelopingAlgebra.ι K)

@[simp]
theorem leftRepresentation_apply_mk (x : L) (a : U K L) :
    leftRepresentation data x (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι K x * a) :=
  rfl

@[simp]
theorem leftRepresentation_pow_apply_mk (x : L) (power : ℕ) (a : U K L) :
    ((leftRepresentation data x) ^ power) (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ((UniversalEnvelopingAlgebra.ι K x) ^ power * a) := by
  induction power generalizing a with
  | zero => simp
  | succ power ih =>
      rw [pow_succ, Module.End.mul_apply, leftRepresentation_apply_mk, ih, pow_succ, mul_assoc]

/-- Kernel control for the predecessor action only uses common stable quotient data. -/
theorem leftRepresentation_kernel_le :
    LinearMap.ker (leftRepresentation data).toLinearMap ≤ LinearMap.ker ρ.toLinearMap := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hq : Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι K x) =
      (0 : U K L ⧸ data.ideal) := by
    simpa using congrArg (fun f : Module.End K (U K L ⧸ data.ideal) =>
      f (Submodule.Quotient.mk (1 : U K L))) hx
  have hmem : UniversalEnvelopingAlgebra.ι K x ∈ data.ideal :=
    (Submodule.Quotient.mk_eq_zero data.ideal).mp hq
  have hkernel := data.le_actionKernel hmem
  change envelopingAction ρ (UniversalEnvelopingAlgebra.ι K x) = 0 at hkernel
  simpa [envelopingAction] using hkernel

/-- Stable enveloping derivations act on a common stable quotient. -/
def derivationRepresentation :
    LieDerivation K L L →ₗ⁅K⁆ Module.End K (U K L ⧸ data.ideal) :=
  UniversalEnvelopingPBW.descendedEnvelopingDerivationLieHom data.ideal data.stable

@[simp]
theorem derivationRepresentation_apply_mk (D : LieDerivation K L L) (a : U K L) :
    derivationRepresentation data D (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (UniversalEnvelopingPBW.envelopingDerivation D a) :=
  rfl

/-- Descended derivations satisfy the mixed commutator identity on a common quotient. -/
theorem derivation_commutator_leftRepresentation (D : LieDerivation K L L) (x : L) :
    ⁅derivationRepresentation data D, leftRepresentation data x⁆ =
      leftRepresentation data (D x) := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
      change derivationRepresentation data D
          (leftRepresentation data x (Submodule.Quotient.mk a)) -
        leftRepresentation data x
          (derivationRepresentation data D (Submodule.Quotient.mk a)) =
        leftRepresentation data (D x) (Submodule.Quotient.mk a)
      rw [leftRepresentation_apply_mk, derivationRepresentation_apply_mk,
        derivationRepresentation_apply_mk, leftRepresentation_apply_mk,
        leftRepresentation_apply_mk]
      rw [UniversalEnvelopingPBW.envelopingDerivation_mul,
        UniversalEnvelopingPBW.envelopingDerivation_ι]
      simp

section SemiDirect

variable {H : Type u} [LieRing H] [LieAlgebra K H]

/-- Left multiplication and descended derivations form the common split-extension action. -/
def semiDirectRepresentation (ψ : H →ₗ⁅K⁆ LieDerivation K L L) :
    (L ⋊⁅ψ⁆ H) →ₗ⁅K⁆ Module.End K (U K L ⧸ data.ideal) where
  toLinearMap :=
    { toFun := fun z => leftRepresentation data z.left + derivationRepresentation data (ψ z.right)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro q
        simp
        abel
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro q
        simp }
  map_lie' := by
    intro x y
    change
      leftRepresentation data
          (⁅x.left, y.left⁆ + ψ x.right y.left - ψ y.right x.left) +
        derivationRepresentation data (ψ ⁅x.right, y.right⁆) =
      ⁅leftRepresentation data x.left + derivationRepresentation data (ψ x.right),
        leftRepresentation data y.left + derivationRepresentation data (ψ y.right)⁆
    simp only [map_add, map_sub, LieHom.map_lie, lie_add, add_lie]
    rw [derivation_commutator_leftRepresentation]
    rw [show ⁅leftRepresentation data x.left, derivationRepresentation data (ψ y.right)⁆ =
        -leftRepresentation data (ψ y.right x.left) by
      calc
        ⁅leftRepresentation data x.left, derivationRepresentation data (ψ y.right)⁆ =
            -⁅derivationRepresentation data (ψ y.right), leftRepresentation data x.left⁆ :=
          (lie_skew _ _).symm
        _ = -leftRepresentation data (ψ y.right x.left) := by
          rw [derivation_commutator_leftRepresentation]]
    abel

@[simp]
theorem semiDirectRepresentation_apply_mk (ψ : H →ₗ⁅K⁆ LieDerivation K L L)
    (z : L ⋊⁅ψ⁆ H) (a : U K L) :
    semiDirectRepresentation data ψ z (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι K z.left * a +
        UniversalEnvelopingPBW.envelopingDerivation (ψ z.right) a) := by
  change leftRepresentation data z.left (Submodule.Quotient.mk a) +
      derivationRepresentation data (ψ z.right) (Submodule.Quotient.mk a) = _
  rw [leftRepresentation_apply_mk, derivationRepresentation_apply_mk]
  exact (data.ideal.mkQ.map_add _ _).symm

@[simp]
theorem semiDirectRepresentation_inl (ψ : H →ₗ⁅K⁆ LieDerivation K L L) (x : L) :
    semiDirectRepresentation data ψ (LieAlgebra.SemiDirectSum.inl ψ x) =
      leftRepresentation data x := by
  simp [semiDirectRepresentation]

/-- The common split-extension action retains predecessor kernel control. -/
theorem semiDirectRepresentation_inl_kernel_le
    (ψ : H →ₗ⁅K⁆ LieDerivation K L L) :
    LinearMap.ker ((semiDirectRepresentation data ψ).comp
      (LieAlgebra.SemiDirectSum.inl ψ)).toLinearMap ≤ LinearMap.ker ρ.toLinearMap := by
  intro x hx
  apply leftRepresentation_kernel_le data
  rw [LinearMap.mem_ker] at hx ⊢
  change semiDirectRepresentation data ψ (LieAlgebra.SemiDirectSum.inl ψ x) = 0 at hx
  rw [semiDirectRepresentation_inl] at hx
  exact hx

end SemiDirect

end StableQuotient

/-- In a finite-dimensional nilpotent semidirect product, every derivation supplied by the
complement action is nilpotent on the normal factor. -/
theorem semiDirectRightDerivation_isNilpotent {H : Type u} [LieRing H] [LieAlgebra K H]
    [FiniteDimensional K L] [FiniteDimensional K H]
    (ψ : H →ₗ⁅K⁆ LieDerivation K L L) [LieRing.IsNilpotent (L ⋊⁅ψ⁆ H)] (h : H) :
    IsNilpotent (ψ h).toLinearMap := by
  letI : FiniteDimensional K (L ⋊⁅ψ⁆ H) :=
    (LieAlgebra.SemiDirectSum.toProdl ψ).symm.finiteDimensional
  have hAd : IsNilpotent ((LieAlgebra.ad K (L ⋊⁅ψ⁆ H))
      (LieAlgebra.SemiDirectSum.inr ψ h)) :=
    (LieAlgebra.isNilpotent_iff_forall (R := K) (L := L ⋊⁅ψ⁆ H)).mp
      (by infer_instance) _
  obtain ⟨power, hpower⟩ := hAd
  refine ⟨power, ?_⟩
  apply LinearMap.ext
  intro x
  apply LieAlgebra.SemiDirectSum.inl_injective ψ
  have hintertwine (y : L) :
      LieAlgebra.SemiDirectSum.inl ψ ((ψ h) y) =
        (LieAlgebra.ad K (L ⋊⁅ψ⁆ H) (LieAlgebra.SemiDirectSum.inr ψ h))
          (LieAlgebra.SemiDirectSum.inl ψ y) := by
    ext <;> simp [LieAlgebra.ad_apply]
  have hiterate (n : ℕ) (y : L) :
      LieAlgebra.SemiDirectSum.inl ψ (((ψ h).toLinearMap ^ n) y) =
        ((LieAlgebra.ad K (L ⋊⁅ψ⁆ H) (LieAlgebra.SemiDirectSum.inr ψ h)) ^ n)
          (LieAlgebra.SemiDirectSum.inl ψ y) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change LieAlgebra.SemiDirectSum.inl ψ
            ((ψ h) (((ψ h).toLinearMap ^ n) y)) = _
        rw [hintertwine, ih]
  rw [hiterate power x]
  change (((LieAlgebra.ad K (L ⋊⁅ψ⁆ H)) (LieAlgebra.SemiDirectSum.inr ψ h)) ^ power)
      (LieAlgebra.SemiDirectSum.inl ψ x) = _
  rw [hpower]
  rfl

namespace StableCofiniteTail

variable {ρ : L →ₗ⁅K⁆ Module.End K W} (data : StableCofiniteTail ρ)

/-- Forget the concrete uniform-tail witness and retain common stable quotient data. -/
def toStableQuotient : StableQuotient ρ where
  ideal := data.ideal
  isLeftIdeal := data.isLeftIdeal
  isRightIdeal := data.isRightIdeal
  stable := data.stable
  quotientFiniteDimensional := data.quotientFiniteDimensional
  le_actionKernel := data.le_actionKernel

/-- The common quotient action attached to a concrete uniform tail is a nilrepresentation. -/
theorem toStableQuotient_leftRepresentation_isNilrepresentation :
    IsNilrepresentation data.toStableQuotient.leftRepresentation :=
  data.leftRepresentation_isNilrepresentation

section SemiDirectNilpotence

variable {H : Type u} [LieRing H] [LieAlgebra K H]

private theorem semiDirectRepresentation_pow_apply_mk_mem
    (ψ : H →ₗ⁅K⁆ LieDerivation K L L) (z : L ⋊⁅ψ⁆ H)
    {exponent : ℕ} (hpositive : 0 < exponent)
    (hpower : (ψ z.right).toLinearMap ^ exponent = 0)
    (power minimum : ℕ) (a : U K L)
    (ha : a ∈ UniversalEnvelopingPBW.iteratedDerivationWordGE data.basis
      (ψ z.right) exponent minimum) :
    ∃ c : U K L,
      c ∈ UniversalEnvelopingPBW.iteratedDerivationWordGE data.basis
          (ψ z.right) exponent (minimum + power) ∧
        ((data.toStableQuotient.semiDirectRepresentation ψ z) ^ power)
            (Submodule.Quotient.mk a) = Submodule.Quotient.mk c := by
  letI := data.basisIndexFintype
  induction power with
  | zero =>
      exact ⟨a, by simpa, by simp⟩
  | succ power ih =>
      obtain ⟨c, hc, heq⟩ := ih
      let c' := UniversalEnvelopingAlgebra.ι K z.left * c +
        UniversalEnvelopingPBW.envelopingDerivation (ψ z.right) c
      refine ⟨c', ?_, ?_⟩
      · simpa [c', Nat.add_assoc] using
          UniversalEnvelopingPBW.affineEnvelopingOperator_mem_succ data.basis
            (ψ z.right) hpositive hpower z.left hc
      · rw [pow_succ', Module.End.mul_apply, heq,
          StableQuotient.semiDirectRepresentation_apply_mk]

/-- On the concrete uniform-tail quotient, nilpotence of the complement derivation makes the
corresponding split-extension operator nilpotent. -/
theorem semiDirectRepresentation_isNilpotent_of_right
    (ψ : H →ₗ⁅K⁆ LieDerivation K L L) (z : L ⋊⁅ψ⁆ H)
    (hD : IsNilpotent (ψ z.right).toLinearMap) :
    IsNilpotent (data.toStableQuotient.semiDirectRepresentation ψ z) := by
  obtain ⟨power, hpower⟩ := hD
  let exponent := power + 1
  have hpositive : 0 < exponent := by simp [exponent]
  have hpower' : (ψ z.right).toLinearMap ^ exponent = 0 := by
    rw [show exponent = power + 1 by rfl, pow_succ, hpower, zero_mul]
  let total := exponent * data.wordBound + 1
  refine ⟨total, ?_⟩
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
      letI := data.basisIndexFintype
      have ha : a ∈ UniversalEnvelopingPBW.iteratedDerivationWordGE data.basis
          (ψ z.right) exponent 0 := by
        rw [UniversalEnvelopingPBW.iteratedDerivationWordGE_zero_eq_top
          data.basis (ψ z.right) hpositive]
        trivial
      obtain ⟨c, hc, heq⟩ := data.semiDirectRepresentation_pow_apply_mk_mem
        ψ z hpositive hpower' total 0 a ha
      rw [heq, LinearMap.zero_apply]
      apply (Submodule.Quotient.mk_eq_zero data.ideal).2
      rw [data.ideal_eq_wordTail]
      exact UniversalEnvelopingPBW.iteratedDerivationWordGE_le_weightedWordTail
        data.basis (ψ z.right) exponent data.wordBound (by simpa [total] using hc)

/-- A nilpotent split extension acts as a nilrepresentation on the concrete uniform-tail
quotient. -/
theorem semiDirectRepresentation_isNilrepresentation_of_nilpotent
    [FiniteDimensional K L] [FiniteDimensional K H]
    (ψ : H →ₗ⁅K⁆ LieDerivation K L L) [LieRing.IsNilpotent (L ⋊⁅ψ⁆ H)] :
    IsNilrepresentation (data.toStableQuotient.semiDirectRepresentation ψ) := by
  intro z
  exact data.semiDirectRepresentation_isNilpotent_of_right ψ z
    (semiDirectRightDerivation_isNilpotent ψ z.right)

end SemiDirectNilpotence

end StableCofiniteTail

/-- The square-zero center representation is a nilrepresentation. -/
theorem centerNilrep_isNilrepresentation {A : Type u} [LieRing A] [LieAlgebra K A] :
    IsNilrepresentation (Submission.Helpers.centerNilrep (K := K) (L := A)) := by
  intro x
  refine ⟨2, ?_⟩
  rw [pow_two, Submission.Helpers.centerNilrep_mul]

/-- The center nilrepresentation initializes the stable cofinite-tail construction. -/
theorem center_exists_stableCofiniteTail {A : Type u} [LieRing A] [LieAlgebra K A]
    [FiniteDimensional K A] :
    Nonempty (StableCofiniteTail (Submission.Helpers.centerNilrep (K := K) (L := A))) := by
  exact exists_stableCofiniteTail (Submission.Helpers.centerNilrep (K := K) (L := A))
    centerNilrep_isNilrepresentation

end Submission.Nilrepresentation
