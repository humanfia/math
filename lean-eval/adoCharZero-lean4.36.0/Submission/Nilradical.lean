import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.SemiDirect

noncomputable section

namespace Submission.Nilradical

universe u

open LieAlgebra LieModule
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L M : Type u} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

section BaseChange

variable {E : Type u} [Field E] [Algebra K E]

/-- Scalar extension maps the tensor product of an ideal onto the corresponding base-changed
ideal. -/
noncomputable def baseChangeIdealMap (A : LieIdeal K L) :
    E ⊗[K] A →ₗ⁅E⁆ A.baseChange E where
  __ := A.toSubmodule.toBaseChange E
  map_lie' := by
    intro x y
    apply Subtype.ext
    let g : E ⊗[K] A →ₗ⁅K⁆ E ⊗[K] L :=
      LieAlgebra.ExtendScalars.map (AlgHom.id K E) A.incl
    change g ⁅x, y⁆ = ⁅g x, g y⁆
    exact g.map_lie x y

theorem baseChangeIdealMap_surjective (A : LieIdeal K L) :
    Function.Surjective (baseChangeIdealMap (E := E) A) :=
  A.toSubmodule.toBaseChange_surjective E

theorem baseChangeIdealMap_injective [Module.Flat K E] (A : LieIdeal K L) :
    Function.Injective (baseChangeIdealMap (E := E) A) :=
  A.toSubmodule.toBaseChange_injective E

theorem baseChangeIdeal_isSolvable (A : LieIdeal K L) [LieAlgebra.IsSolvable A] :
    LieAlgebra.IsSolvable (A.baseChange E) := by
  exact (baseChangeIdealMap_surjective (E := E) A).lieAlgebra_isSolvable

theorem baseChangeIdeal_isNilpotent (A : LieIdeal K L) [LieRing.IsNilpotent A] :
    LieRing.IsNilpotent (A.baseChange E) := by
  exact (baseChangeIdealMap_surjective (E := E) A).lieAlgebra_isNilpotent

theorem baseChange_sup (I J : LieIdeal K L) :
    (I ⊔ J : LieIdeal K L).baseChange E = I.baseChange E ⊔ J.baseChange E := by
  rw [← LieSubmodule.toSubmodule_inj]
  apply le_antisymm
  · rw [LieSubmodule.coe_baseChange, Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro - ⟨x, hx, rfl⟩
    obtain ⟨i, hi, j, hj, hij⟩ := LieSubmodule.mem_sup I J x |>.mp hx
    change 1 ⊗ₜ[K] x ∈ _
    rw [← hij, TensorProduct.tmul_add]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left <| LieSubmodule.tmul_mem_baseChange_of_mem 1 hi)
      (Submodule.mem_sup_right <| LieSubmodule.tmul_mem_baseChange_of_mem 1 hj)
  · apply sup_le
    · exact Submodule.baseChange_mono E le_sup_left
    · exact Submodule.baseChange_mono E le_sup_right

end BaseChange

/-- Over an algebraically closed field, the commutator of an ambient Lie algebra with a solvable
ideal acts nilpotently in every finite-dimensional representation. -/
private theorem commutator_isNilpotent_of_isSolvable_of_isAlgClosed
    [CharZero K] [IsAlgClosed K] [Module.Finite K M]
    (A : LieIdeal K L) [LieAlgebra.IsSolvable A] :
    LieModule.IsNilpotent (⁅(⊤ : LieIdeal K L), A⁆ : LieIdeal K L) M := by
  induction hdim : Module.finrank K M using Nat.strong_induction_on generalizing M with
  | ind n ih =>
      let B : LieIdeal K L := ⁅(⊤ : LieIdeal K L), A⁆
      obtain hM | hM := subsingleton_or_nontrivial M
      · letI : Subsingleton M := hM
        exact LieModule.trivialIsNilpotent B M
      letI : Nontrivial M := hM
      obtain ⟨χ, hχ⟩ :=
        LieModule.exists_nontrivial_weightSpace_of_isSolvable (k := K) (L := A) (V := M)
      let W : LieSubmodule K L M := LieModule.weightSpaceOfIsLieTower K M χ
      let WB : LieSubmodule K B M :=
        { toSubmodule := W
          lie_mem := fun {x m} hm => W.lie_mem hm }
      letI : Nontrivial W := hχ
      have hW_pos : 0 < Module.finrank K WB := by
        change 0 < Module.finrank K W
        exact Module.finrank_pos
      have hWB_triv : WB ≤ LieModule.maxTrivSubmodule K B M := by
        intro w hw
        rw [LieModule.mem_maxTrivSubmodule]
        rintro ⟨x, hx⟩
        change ⁅x, w⁆ = 0
        have hx' : x ∈ LieSubmodule.toSubmodule
            (⁅(⊤ : LieIdeal K L), A⁆ : LieIdeal K L) := hx
        rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
        refine Submodule.span_induction (p := fun x _ => ⁅x, w⁆ = 0) ?_ ?_ ?_ ?_ hx'
        · rintro - ⟨z, -, a, ha, rfl⟩
          have hwA (a' : A) : ⁅(a' : L), w⁆ = χ a' • w := by
            have hw' : ∀ a : L, ∀ ha : a ∈ A, ⁅a, w⁆ = χ ⟨a, ha⟩ • w := by
              simpa [WB, W, LieModule.weightSpaceOfIsLieTower,
                LieModule.mem_weightSpace] using hw
            exact hw' a' a'.property
          have hzw : ⁅z, w⁆ ∈ W := W.lie_mem hw
          have hzwA : ⁅a, ⁅z, w⁆⁆ = χ ⟨a, ha⟩ • ⁅z, w⁆ := by
            have hzw' : ∀ a : L, ∀ ha : a ∈ A,
                ⁅a, ⁅z, w⁆⁆ = χ ⟨a, ha⟩ • ⁅z, w⁆ := by
              simpa [W, LieModule.weightSpaceOfIsLieTower,
                LieModule.mem_weightSpace] using hzw
            exact hzw' a ha
          calc
            ⁅⁅z, a⁆, w⁆ = ⁅z, ⁅a, w⁆⁆ - ⁅a, ⁅z, w⁆⁆ := by
              rw [eq_sub_iff_add_eq]
              exact (leibniz_lie z a w).symm
            _ = ⁅z, χ ⟨a, ha⟩ • w⁆ - χ ⟨a, ha⟩ • ⁅z, w⁆ := by
              rw [hwA ⟨a, ha⟩, hzwA]
            _ = 0 := by simp
        · simp
        · intro x y _ _ hx hy
          simp [hx, hy]
        · intro c x _ hx
          simp [hx]
      have hquot : LieModule.IsNilpotent B (M ⧸ WB) := by
        apply ih (Module.finrank K (M ⧸ WB))
        · show Module.finrank K (M ⧸ WB.toSubmodule) < n
          rw [WB.toSubmodule.finrank_quotient, ← hdim]
          exact Nat.sub_lt Module.finrank_pos hW_pos
        · rfl
      exact LieModule.nilpotentOfNilpotentQuotient K B M hWB_triv hquot

/-- The commutator with the solvable radical acts nilpotently in every finite-dimensional
representation over a characteristic-zero field. -/
theorem commutator_radical_isNilpotent [CharZero K] [Module.Finite K L]
    [Module.Finite K M] :
    LieModule.IsNilpotent
      (⁅(⊤ : LieIdeal K L), LieAlgebra.radical K L⁆ : LieIdeal K L) M := by
  let E := AlgebraicClosure K
  letI : Field E := show Field (AlgebraicClosure K) from AlgebraicClosure.instField K
  letI : Algebra K E :=
    show Algebra K (AlgebraicClosure K) from AlgebraicClosure.instAlgebra K
  let A : LieIdeal K L := LieAlgebra.radical K L
  let B : LieIdeal K L := ⁅(⊤ : LieIdeal K L), A⁆
  let AE : LieIdeal E (E ⊗[K] L) := A.baseChange E
  let BE : LieIdeal E (E ⊗[K] L) := B.baseChange E
  letI : LieAlgebra.IsSolvable AE := baseChangeIdeal_isSolvable (E := E) A
  have hBE : BE = ⁅(⊤ : LieIdeal E (E ⊗[K] L)), AE⁆ := by
    dsimp [BE, B, AE]
    rw [LieSubmodule.lie_baseChange, LieSubmodule.baseChange_top]
  letI : LieModule.IsNilpotent BE (E ⊗[K] M) := by
    rw [hBE]
    exact commutator_isNilpotent_of_isSolvable_of_isAlgClosed AE
  let f : E ⊗[K] B →ₗ⁅E⁆ BE := baseChangeIdealMap (E := E) B
  let g : E ⊗[K] M →ₗ[E] E ⊗[K] M := LinearMap.id
  let inclusion : E ⊗[K] B →ₗ[E] E ⊗[K] L :=
    LinearMap.baseChange E B.incl.toLinearMap
  let lhs : E ⊗[K] B →ₗ[E] Module.End E (E ⊗[K] M) :=
    (LieModule.toEnd E (E ⊗[K] L) (E ⊗[K] M)).toLinearMap.comp inclusion
  let rhs : E ⊗[K] B →ₗ[E] Module.End E (E ⊗[K] M) :=
    (LieModule.toEnd E (E ⊗[K] B) (E ⊗[K] M)).toLinearMap
  have hmaps : lhs = rhs := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp [lhs, rhs]
    | tmul a x =>
        apply LinearMap.ext
        intro m
        induction m using TensorProduct.induction_on with
        | zero => simp
        | tmul b m => rfl
        | add m n hm hn => simp [hm, hn]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hfg (x : E ⊗[K] B) (m : E ⊗[K] M) : ⁅f x, g m⁆ = g ⁅x, m⁆ := by
    change ⁅(f x : E ⊗[K] L), m⁆ = ⁅x, m⁆
    change lhs x m = rhs x m
    rw [hmaps]
  letI : LieModule.IsNilpotent (E ⊗[K] B) (E ⊗[K] M) :=
    Function.injective_id.lieModuleIsNilpotent hfg
  obtain ⟨bound, hbound⟩ := LieModule.IsNilpotent.nilpotent E (E ⊗[K] B) (E ⊗[K] M)
  rw [LieModule.isNilpotent_iff K]
  refine ⟨bound, ?_⟩
  change LieModule.lowerCentralSeries K B M bound = ⊥
  rw [eq_bot_iff]
  intro m hm
  have hmE : 1 ⊗ₜ[K] m ∈
      (LieModule.lowerCentralSeries K B M bound).baseChange E :=
    LieSubmodule.tmul_mem_baseChange_of_mem 1 hm
  rw [← LieSubmodule.lowerCentralSeries_tensor_eq_baseChange K E B M, hbound] at hmE
  rw [LieSubmodule.mem_bot] at hmE ⊢
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff K M m).mp hmE

private theorem isNilpotent_toEnd_quotient (N : LieSubmodule K L M) (x : L)
    (hx : IsNilpotent (LieModule.toEnd K L M x)) :
    IsNilpotent (LieModule.toEnd K L (M ⧸ N) x) := by
  obtain ⟨power, hpower⟩ := hx
  refine ⟨power, ?_⟩
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ m =>
      have hiterate (n : ℕ) :
          (LieModule.toEnd K L (M ⧸ N) x ^ n) (LieSubmodule.Quotient.mk m) =
            LieSubmodule.Quotient.mk ((LieModule.toEnd K L M x ^ n) m) := by
        induction n with
        | zero => simp
        | succ n ih =>
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
            rfl
      rw [hiterate, hpower]
      simp

private theorem isNilpotent_ad_of_mem_nilpotentIdeal (I : LieIdeal K L)
    [LieRing.IsNilpotent I] {x : L} (hx : x ∈ I) :
    IsNilpotent (LieAlgebra.ad K L x) := by
  obtain ⟨bound, hbound⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra K I
  let xI : I := ⟨x, hx⟩
  refine ⟨bound + 1, ?_⟩
  apply LinearMap.ext
  intro y
  let first : I := ⟨⁅x, y⁆, lie_mem_left K L I x y hx⟩
  have hiterate (n : ℕ) (z : I) :
      (LieAlgebra.ad K L x ^ n) (z : L) =
        ((LieAlgebra.ad K I xI ^ n) z : I) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        rfl
  rw [pow_succ, Module.End.mul_apply]
  change (LieAlgebra.ad K L x ^ bound) (first : L) = 0
  rw [hiterate, hbound xI]
  rfl

/-- If two subspaces spanning a solvable Lie algebra act pointwise nilpotently, then the whole
algebra acts nilpotently. -/
private theorem isNilpotent_of_isSolvable_of_sup_eq_top [CharZero K] [IsAlgClosed K]
    [Module.Finite K M] [LieAlgebra.IsSolvable L]
    (I J : Submodule K L) (hsup : I ⊔ J = ⊤)
    (hI : ∀ x : L, x ∈ I → IsNilpotent (LieModule.toEnd K L M x))
    (hJ : ∀ x : L, x ∈ J → IsNilpotent (LieModule.toEnd K L M x)) :
    LieModule.IsNilpotent L M := by
  induction hdim : Module.finrank K M using Nat.strong_induction_on generalizing M with
  | ind n ih =>
      obtain hM | hM := subsingleton_or_nontrivial M
      · letI : Subsingleton M := hM
        exact LieModule.trivialIsNilpotent L M
      letI : Nontrivial M := hM
      obtain ⟨χ, hχ⟩ :=
        LieModule.exists_nontrivial_weightSpace_of_isSolvable K L M
      let W : LieSubmodule K L M := LieModule.weightSpace M χ
      letI : Nontrivial W := hχ
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      have hw_ne : (w : M) ≠ 0 := by simpa using hw
      have hw_weight (x : L) : ⁅x, (w : M)⁆ = χ x • (w : M) := by
        exact (LieModule.mem_weightSpace (M := M) χ (w : M)).mp w.property x
      have weight_eq_zero_of_mem (P : Submodule K L)
          (hP : ∀ x : L, x ∈ P → IsNilpotent (LieModule.toEnd K L M x))
          {x : L} (hxP : x ∈ P) : χ x = 0 := by
        obtain ⟨power, hpower⟩ := hP x hxP
        have hiterate (r : ℕ) :
            (LieModule.toEnd K L M x ^ r) (w : M) = (χ x) ^ r • (w : M) := by
          induction r with
          | zero => simp
          | succ r ih =>
              rw [pow_succ', Module.End.mul_apply, ih, map_smul,
                LieModule.toEnd_apply_apply, hw_weight, smul_smul, pow_succ']
              rw [mul_comm]
        have hzero : (χ x) ^ power • (w : M) = 0 := by
          rw [← hiterate, hpower]
          simp
        exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hzero).resolve_right hw_ne)
      have hχ_zero : χ = 0 := by
        apply LinearMap.ext
        intro x
        have hx : x ∈ I ⊔ J := by rw [hsup]; trivial
        obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hx
        simp [weight_eq_zero_of_mem I hI hi, weight_eq_zero_of_mem J hJ hj]
      have hW_triv : W ≤ LieModule.maxTrivSubmodule K L M := by
        intro m hm
        rw [LieModule.mem_maxTrivSubmodule]
        intro x
        have hm' := (LieModule.mem_weightSpace χ m).mp hm x
        simpa [hχ_zero] using hm'
      have hquot : LieModule.IsNilpotent L (M ⧸ W) := by
        apply ih (Module.finrank K (M ⧸ W))
        · show Module.finrank K (M ⧸ W.toSubmodule) < n
          rw [W.toSubmodule.finrank_quotient, ← hdim]
          exact Nat.sub_lt Module.finrank_pos Module.finrank_pos
        · intro x hx
          exact isNilpotent_toEnd_quotient W x (hI x hx)
        · intro x hx
          exact isNilpotent_toEnd_quotient W x (hJ x hx)
        · rfl
      exact LieModule.nilpotentOfNilpotentQuotient K L M hW_triv hquot

private theorem isNilpotent_sup_of_isAlgClosed [CharZero K] [IsAlgClosed K]
    [Module.Finite K L] (I J : LieIdeal K L)
    [LieRing.IsNilpotent I] [LieRing.IsNilpotent J] :
    LieRing.IsNilpotent (I ⊔ J : LieIdeal K L) := by
  let S : LieIdeal K L := I ⊔ J
  let IS : Submodule K S := I.toSubmodule.comap S.incl.toLinearMap
  let JS : Submodule K S := J.toSubmodule.comap S.incl.toLinearMap
  letI : LieAlgebra.IsSolvable S := by
    change LieAlgebra.IsSolvable (I ⊔ J : LieIdeal K L)
    rw [← LieSubmodule.add_eq_sup]
    exact LieAlgebra.isSolvableAdd K L
  have hsup : IS ⊔ JS = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : L) ∈ I ⊔ J := x.property
    obtain ⟨i, hi, j, hj, hij⟩ := LieSubmodule.mem_sup I J (x : L) |>.mp hx
    apply Submodule.mem_sup.mpr
    refine ⟨⟨i, (le_sup_left : I ≤ I ⊔ J) hi⟩, hi,
      ⟨j, (le_sup_right : J ≤ I ⊔ J) hj⟩, hj, ?_⟩
    apply Subtype.ext
    exact hij
  apply isNilpotent_of_isSolvable_of_sup_eq_top IS JS hsup
  · intro x hx
    apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (S : LieSubalgebra K L)
    exact isNilpotent_ad_of_mem_nilpotentIdeal I hx
  · intro x hx
    apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (S : LieSubalgebra K L)
    exact isNilpotent_ad_of_mem_nilpotentIdeal J hx

/-- The supremum of two internally nilpotent ideals is internally nilpotent in finite dimension and
characteristic zero. -/
theorem isNilpotent_sup [CharZero K] [Module.Finite K L]
    (I J : LieIdeal K L) [LieRing.IsNilpotent I] [LieRing.IsNilpotent J] :
    LieRing.IsNilpotent (I ⊔ J : LieIdeal K L) := by
  let E := AlgebraicClosure K
  letI : Field E := show Field (AlgebraicClosure K) from AlgebraicClosure.instField K
  letI : Algebra K E :=
    show Algebra K (AlgebraicClosure K) from AlgebraicClosure.instAlgebra K
  let IE : LieIdeal E (E ⊗[K] L) := I.baseChange E
  let JE : LieIdeal E (E ⊗[K] L) := J.baseChange E
  let S : LieIdeal K L := I ⊔ J
  let SE : LieIdeal E (E ⊗[K] L) := S.baseChange E
  letI : LieRing.IsNilpotent IE := baseChangeIdeal_isNilpotent (E := E) I
  letI : LieRing.IsNilpotent JE := baseChangeIdeal_isNilpotent (E := E) J
  letI : LieRing.IsNilpotent SE := by
    rw [show SE = IE ⊔ JE by exact baseChange_sup (E := E) I J]
    exact isNilpotent_sup_of_isAlgClosed IE JE
  let f : E ⊗[K] S →ₗ⁅E⁆ SE := baseChangeIdealMap (E := E) S
  letI : LieRing.IsNilpotent (E ⊗[K] S) :=
    (baseChangeIdealMap_injective (E := E) S).lieAlgebra_isNilpotent
  obtain ⟨bound, hbound⟩ := LieModule.IsNilpotent.nilpotent E (E ⊗[K] S) (E ⊗[K] S)
  change LieModule.IsNilpotent S S
  rw [LieModule.isNilpotent_iff K]
  refine ⟨bound, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  have hxE : 1 ⊗ₜ[K] x ∈
      (LieModule.lowerCentralSeries K S S bound).baseChange E :=
    LieSubmodule.tmul_mem_baseChange_of_mem 1 hx
  rw [← LieSubmodule.lowerCentralSeries_tensor_eq_baseChange K E S S, hbound] at hxE
  rw [LieSubmodule.mem_bot] at hxE ⊢
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff K S x).mp hxE

/-- The nilradical is the supremum of all internally nilpotent Lie ideals. -/
def nilradical (K L : Type u) [Field K] [LieRing L] [LieAlgebra K L] : LieIdeal K L :=
  sSup {I : LieIdeal K L | LieRing.IsNilpotent I}

instance nilradicalIsNilpotent [CharZero K] [Module.Finite K L] :
    LieRing.IsNilpotent (nilradical K L) := by
  have hwf := LieSubmodule.wellFoundedGT_of_noetherian K L L
  rw [← isSupClosedCompact_iff_wellFoundedGT] at hwf
  refine hwf {I : LieIdeal K L | LieRing.IsNilpotent I} ⟨⊥, ?_⟩
    (fun I hI J hJ => ?_)
  · exact LieModule.trivialIsNilpotent (⊥ : LieIdeal K L) (⊥ : LieIdeal K L)
  · rw [Set.mem_setOf_eq] at hI hJ ⊢
    letI : LieRing.IsNilpotent I := hI
    letI : LieRing.IsNilpotent J := hJ
    exact isNilpotent_sup I J

/-- Every internally nilpotent ideal lies in the nilradical. -/
theorem le_nilradical (I : LieIdeal K L) (hI : LieRing.IsNilpotent I) :
    I ≤ nilradical K L :=
  le_sSup hI

theorem isNilpotent_iff_le_nilradical [CharZero K] [Module.Finite K L]
    (I : LieIdeal K L) :
    LieRing.IsNilpotent I ↔ I ≤ nilradical K L :=
  ⟨le_nilradical I, fun h => by
    exact (LieIdeal.inclusion_injective h).lieAlgebra_isNilpotent⟩

theorem nilradical_le_radical [CharZero K] [Module.Finite K L] :
    nilradical K L ≤ LieAlgebra.radical K L := by
  rw [← LieIdeal.solvable_iff_le_radical]
  exact LieAlgebra.isSolvable_of_isNilpotent (nilradical K L)

private theorem internal_isNilpotent_of_module (I : LieIdeal K L)
    (hI : LieModule.IsNilpotent I L) : LieRing.IsNilpotent I := by
  letI : LieModule.IsNilpotent I L := hI
  let f : I →ₗ⁅K⁆ I := LieHom.id
  let g : I →ₗ[K] L := I.incl.toLinearMap
  exact I.incl_injective.lieModuleIsNilpotent (f := f) (g := g) (fun _ _ => rfl)

/-- The commutator of the ambient algebra with its radical lies in the nilradical. -/
theorem commutator_radical_le_nilradical [CharZero K] [Module.Finite K L] :
    (⁅(⊤ : LieIdeal K L), LieAlgebra.radical K L⁆ : LieIdeal K L) ≤ nilradical K L := by
  let B : LieIdeal K L := ⁅(⊤ : LieIdeal K L), LieAlgebra.radical K L⁆
  apply le_nilradical B
  exact internal_isNilpotent_of_module B commutator_radical_isNilpotent

private theorem isNilpotent_ad_mul_of_mem_ideal (I : LieIdeal K L)
    (hI : LieModule.IsNilpotent I L) {x y : L} (hx : x ∈ I) :
    IsNilpotent (LieAlgebra.ad K L x * LieAlgebra.ad K L y) := by
  letI : LieModule.IsNilpotent I L := hI
  obtain ⟨bound, hbound⟩ := LieModule.IsNilpotent.nilpotent K I L
  let T : Module.End K L := LieAlgebra.ad K L x * LieAlgebra.ad K L y
  have hmem (n : ℕ) (z : L) : (T ^ n) z ∈ I.lcs L n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        rw [LieIdeal.lcs_succ]
        exact LieSubmodule.lie_mem_lie hx ((I.lcs L n).lie_mem ih)
  have hlcs : I.lcs L bound = ⊥ := by
    rw [← LieSubmodule.toSubmodule_inj, LieIdeal.coe_lcs_eq, hbound]
    rfl
  refine ⟨bound, ?_⟩
  apply LinearMap.ext
  intro z
  have hz := hmem bound z
  rw [hlcs, LieSubmodule.mem_bot] at hz
  exact hz

/-- In finite-dimensional characteristic zero, the radical is the Killing orthogonal of the
derived ideal. -/
theorem radical_eq_derived_killingCompl [CharZero K] [Module.Finite K L] :
    LieAlgebra.radical K L =
      LieIdeal.killingCompl K L (LieAlgebra.derivedSeries K L 1) := by
  let R : LieIdeal K L := LieAlgebra.radical K L
  let D : LieIdeal K L := LieAlgebra.derivedSeries K L 1
  let B : LieIdeal K L := ⁅(⊤ : LieIdeal K L), R⁆
  have hB : LieModule.IsNilpotent B L := commutator_radical_isNilpotent
  apply le_antisymm
  · intro x hx
    rw [LieIdeal.mem_killingCompl]
    intro y hy
    change y ∈ D at hy
    have hy' : y ∈ ((LieAlgebra.derivedSeries K L 1 : LieIdeal K L) :
        LieSubalgebra K L).toSubmodule := hy
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hy'
    refine Submodule.span_induction (p := fun y _ => killingForm K L y x = 0)
      ?_ ?_ ?_ ?_ hy'
    · rintro - ⟨a, b, rfl⟩
      rw [LieModule.traceForm_apply_lie_apply]
      have hbx : ⁅b, x⁆ ∈ B := by
        apply LieSubmodule.lie_mem_lie
        · exact LieSubmodule.mem_top b
        · exact hx
      have hnil := isNilpotent_ad_mul_of_mem_ideal B hB hbx (y := a)
      rw [LieModule.traceForm_apply_apply, ← Module.End.mul_eq_comp,
        LinearMap.trace_mul_comm]
      exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
    · simp
    · intro y z _ _ hy hz
      simp [hy, hz]
    · intro c y _ hy
      simp [hy]
  · rw [← LieIdeal.solvable_iff_le_radical]
    apply LieIdeal.isSolvable_of_killingForm_apply_lie_eq_zero
    intro x hx y hy
    have hyD : y ∈ D := by
      have hle : (⁅LieIdeal.killingCompl K L D, LieIdeal.killingCompl K L D⁆ :
          LieIdeal K L) ≤ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ :=
        LieSubmodule.mono_lie le_top le_top
      have := hle hy
      simpa [D, LieAlgebra.derivedSeriesOfIdeal_succ] using this
    rw [LieModule.traceForm_comm]
    exact (LieIdeal.mem_killingCompl K L D).mp hx y hyD

private theorem killingForm_derivation (D : LieDerivation K L L) (x y : L) :
    killingForm K L (D x) y = -killingForm K L x (D y) := by
  let d : Module.End K L := D.toLinearMap
  have had (z : L) : LieModule.toEnd K L L (D z) = ⁅d, LieModule.toEnd K L L z⁆ := by
    ext w
    change ⁅D z, w⁆ = D ⁅z, w⁆ - ⁅z, D w⁆
    rw [D.apply_lie_eq_add]
    abel
  rw [LieModule.traceForm_apply_apply, LieModule.traceForm_apply_apply, had x, had y]
  change LinearMap.trace K L (⁅d, LieAlgebra.ad K L x⁆ * LieAlgebra.ad K L y) =
    -LinearMap.trace K L (LieAlgebra.ad K L x * ⁅d, LieAlgebra.ad K L y⁆)
  calc
    LinearMap.trace K L (⁅d, LieAlgebra.ad K L x⁆ * LieAlgebra.ad K L y) =
        -LinearMap.trace K L (⁅LieAlgebra.ad K L x, d⁆ * LieAlgebra.ad K L y) := by
          simp only [Ring.lie_def, sub_mul, map_sub]
          abel
    _ = -LinearMap.trace K L (LieAlgebra.ad K L x * ⁅d, LieAlgebra.ad K L y⁆) := by
      rw [LinearMap.trace_lie_mul_eq]

private theorem derivation_mem_derived (D : LieDerivation K L L) {x : L}
    (hx : x ∈ LieAlgebra.derivedSeries K L 1) :
    D x ∈ LieAlgebra.derivedSeries K L 1 := by
  have hx' : x ∈ ((LieAlgebra.derivedSeries K L 1 : LieIdeal K L) :
      LieSubalgebra K L).toSubmodule := hx
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hx'
  have hDx : D x ∈ Submodule.span K {⁅a, b⁆ | (a : L) (b : L)} := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
    · rintro - ⟨a, b, rfl⟩
      rw [D.apply_lie_eq_add]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨a, D b, rfl⟩)
        (Submodule.subset_span ⟨D a, b, rfl⟩)
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  change D x ∈ ((LieAlgebra.derivedSeries K L 1 : LieIdeal K L) :
    LieSubalgebra K L).toSubmodule
  rw [LieAlgebra.coe_derivedSeries_one_eq]
  exact hDx

/-- Every derivation preserves the solvable radical. -/
theorem derivation_radical_le [CharZero K] [Module.Finite K L]
    (D : LieDerivation K L L) :
    ∀ x ∈ LieAlgebra.radical K L, D x ∈ LieAlgebra.radical K L := by
  rw [radical_eq_derived_killingCompl]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx ⊢
  intro y hy
  have hDy := derivation_mem_derived D hy
  have h := killingForm_derivation D y x
  rw [hx (D y) hDy] at h
  simpa [LieModule.traceForm_comm] using h.symm

private def scalarDerivationLieHom (D : LieDerivation K L L) :
    K →ₗ⁅K⁆ LieDerivation K L L where
  toFun a := a • D
  map_add' a b := by rw [add_smul]
  map_smul' a b := by simp [smul_smul]
  map_lie' := by simp [Ring.lie_def, mul_comm]

private def semidirectRadical [CharZero K] [Module.Finite K L]
    (D : LieDerivation K L L) :
    LieIdeal K (L ⋊⁅scalarDerivationLieHom D⁆ K) where
  toSubmodule :=
    { carrier := {z | z.right = 0 ∧ z.left ∈ LieAlgebra.radical K L}
      zero_mem' := by simp
      add_mem' := by
        rintro x y ⟨hx0, hxR⟩ ⟨hy0, hyR⟩
        exact ⟨by simp [hx0, hy0], Submodule.add_mem _ hxR hyR⟩
      smul_mem' := by
        rintro a x ⟨hx0, hxR⟩
        exact ⟨by simp [hx0], Submodule.smul_mem _ a hxR⟩ }
  lie_mem := by
    rintro z x ⟨hx0, hxR⟩
    constructor
    · simp [LieAlgebra.SemiDirectSum.lie_eq_mk, hx0]
    · have hlie : ⁅z.left, x.left⁆ ∈ LieAlgebra.radical K L :=
        (LieAlgebra.radical K L).lie_mem hxR
      have hD : D x.left ∈ LieAlgebra.radical K L :=
        derivation_radical_le D x.left hxR
      have hscaled : z.right • D x.left ∈ LieAlgebra.radical K L :=
        (LieAlgebra.radical K L).toSubmodule.smul_mem z.right hD
      have hsum : ⁅z.left, x.left⁆ + z.right • D x.left ∈
          LieAlgebra.radical K L :=
        (LieAlgebra.radical K L).toSubmodule.add_mem hlie hscaled
      rw [LieAlgebra.SemiDirectSum.lie_eq_mk]
      simpa [scalarDerivationLieHom, hx0] using hsum

private theorem semidirectRadical_isSolvable [CharZero K] [Module.Finite K L]
    (D : LieDerivation K L L) :
    LieAlgebra.IsSolvable (semidirectRadical D) := by
  let R := semidirectRadical D
  let f : R →ₗ⁅K⁆ LieAlgebra.radical K L :=
    { toFun := fun x => ⟨x.1.left, x.2.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      map_lie' := by
        intro x y
        have hx := x.property
        have hy := y.property
        change x.1.right = 0 ∧ x.1.left ∈ LieAlgebra.radical K L at hx
        change y.1.right = 0 ∧ y.1.left ∈ LieAlgebra.radical K L at hy
        apply Subtype.ext
        change (⁅x.1, y.1⁆ : L ⋊⁅scalarDerivationLieHom D⁆ K).left = ⁅x.1.left, y.1.left⁆
        rw [LieAlgebra.SemiDirectSum.lie_eq_mk]
        simp [hx.1, hy.1] }
  have hf : Function.Injective f := by
    intro x y hxy
    have hx := x.property
    have hy := y.property
    change x.1.right = 0 ∧ x.1.left ∈ LieAlgebra.radical K L at hx
    change y.1.right = 0 ∧ y.1.left ∈ LieAlgebra.radical K L at hy
    apply Subtype.ext
    apply LieAlgebra.SemiDirectSum.ext
    · exact congr_arg Subtype.val hxy
    · exact hx.1.trans hy.1.symm
  exact hf.lieAlgebra_isSolvable

/-- Every derivation maps the solvable radical into the nilradical. -/
theorem derivation_radical_le_nilradical [CharZero K] [Module.Finite K L]
    (D : LieDerivation K L L) :
    ∀ x ∈ LieAlgebra.radical K L, D x ∈ nilradical K L := by
  let ψ := scalarDerivationLieHom D
  letI : Module.Finite K (L ⋊⁅ψ⁆ K) :=
    (Module.Finite.equiv_iff (LieAlgebra.SemiDirectSum.toProdl ψ)).mpr inferInstance
  have hRle : semidirectRadical D ≤ LieAlgebra.radical K (L ⋊⁅ψ⁆ K) := by
    rw [← LieIdeal.solvable_iff_le_radical]
    exact semidirectRadical_isSolvable D
  intro x hxR
  have hxS : LieAlgebra.SemiDirectSum.inl ψ x ∈ semidirectRadical D :=
    ⟨rfl, hxR⟩
  have hxRE : LieAlgebra.SemiDirectSum.inl ψ x ∈
      LieAlgebra.radical K (L ⋊⁅ψ⁆ K) := hRle hxS
  have hcomm : ⁅LieAlgebra.SemiDirectSum.inr ψ (1 : K),
        LieAlgebra.SemiDirectSum.inl ψ x⁆ ∈
      (⁅(⊤ : LieIdeal K (L ⋊⁅ψ⁆ K)), LieAlgebra.radical K (L ⋊⁅ψ⁆ K)⁆ :
        LieIdeal K (L ⋊⁅ψ⁆ K)) :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hxRE
  have hnil : ⁅LieAlgebra.SemiDirectSum.inr ψ (1 : K),
        LieAlgebra.SemiDirectSum.inl ψ x⁆ ∈ nilradical K (L ⋊⁅ψ⁆ K) :=
    commutator_radical_le_nilradical hcomm
  have hDxE : LieAlgebra.SemiDirectSum.inl ψ (D x) ∈
      nilradical K (L ⋊⁅ψ⁆ K) := by
    rw [LieAlgebra.SemiDirectSum.lie_eq_mk] at hnil
    simp only [LieAlgebra.SemiDirectSum.inr_eq_mk,
      LieAlgebra.SemiDirectSum.inl_eq_mk] at hnil
    rw [LieAlgebra.SemiDirectSum.inl_eq_mk]
    simpa [ψ, scalarDerivationLieHom] using hnil
  let P : LieIdeal K L := LieIdeal.comap (LieAlgebra.SemiDirectSum.inl ψ)
    (nilradical K (L ⋊⁅ψ⁆ K))
  let f : P →ₗ⁅K⁆ nilradical K (L ⋊⁅ψ⁆ K) :=
    { toFun := fun y => ⟨LieAlgebra.SemiDirectSum.inl ψ y.1, y.2⟩
      map_add' := by intros; apply Subtype.ext; simp
      map_smul' := by intros; apply Subtype.ext; simp
      map_lie' := by
        intro y z
        apply Subtype.ext
        exact (LieAlgebra.SemiDirectSum.inl ψ).map_lie y.1 z.1 }
  have hf : Function.Injective f := by
    intro y z hyz
    apply Subtype.ext
    exact LieAlgebra.SemiDirectSum.inl_injective
      (ψ := ψ) (congr_arg Subtype.val hyz)
  have hP : LieRing.IsNilpotent P := hf.lieAlgebra_isNilpotent
  apply le_nilradical P hP
  exact hDxE

/-- Every derivation preserves the nilradical. -/
theorem derivation_nilradical_le [CharZero K] [Module.Finite K L]
    (D : LieDerivation K L L) :
    ∀ x ∈ nilradical K L, D x ∈ nilradical K L := by
  intro x hx
  exact derivation_radical_le_nilradical D x (nilradical_le_radical hx)

/-- Every derivation of a solvable finite-dimensional Lie algebra takes values in its
nilradical. -/
theorem derivation_mem_nilradical_of_isSolvable [CharZero K] [Module.Finite K L]
    [LieAlgebra.IsSolvable L] (D : LieDerivation K L L) (x : L) :
    D x ∈ nilradical K L := by
  apply derivation_radical_le_nilradical D
  rw [LieAlgebra.radical_eq_top_of_isSolvable]
  trivial

end Submission.Nilradical
