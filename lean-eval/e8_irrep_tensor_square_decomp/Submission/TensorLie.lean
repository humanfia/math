import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Trace

namespace Submission.TensorLie

open scoped TensorProduct

variable {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- Swapping tensor factors is an equivalence of diagonal Lie modules. -/
noncomputable def comm : M ⊗[R] N ≃ₗ⁅R,L⁆ N ⊗[R] M where
  __ := TensorProduct.comm R M N
  map_lie' := by
    intro x t
    change TensorProduct.comm R M N ⁅x, t⁆ = ⁅x, TensorProduct.comm R M N t⁆
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add]
      simp only [TensorProduct.comm_tmul, TensorProduct.LieModule.lie_tmul_right]
      abel
    | add a b ha hb =>
      simpa only [map_add, lie_add] using congrArg₂ (· + ·) ha hb

@[simp]
theorem comm_tmul (m : M) (n : N) : comm (L := L) (m ⊗ₜ[R] n) = n ⊗ₜ[R] m :=
  rfl

@[simp]
theorem comm_comm (t : M ⊗[R] M) : comm (L := L) (comm (L := L) t) = t := by
  exact TensorProduct.comm_comm R M M t

theorem trace_comm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Free K V] [Module.Finite K V] :
    LinearMap.trace K (V ⊗[K] V) (TensorProduct.comm K V V).toLinearMap =
      Module.finrank K V := by
  let b := Module.Free.chooseBasis K V
  rw [LinearMap.trace_eq_matrix_trace K (b.tensorProduct b)]
  rw [TensorProduct.toMatrix_comm]
  rw [Module.finrank_eq_card_basis b]
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp [Matrix.submatrix, Matrix.one_apply, Prod.ext_iff, eq_comm]

variable (R L M)

/-- The symmetric tensors, as a Lie submodule. -/
noncomputable def symmetricSubmodule : LieSubmodule R L (M ⊗[R] M) :=
  ((comm (R := R) (L := L) (M := M) (N := M)).toLieModuleHom - LieModuleHom.id).ker

/-- The alternating tensors, as a Lie submodule. -/
noncomputable def alternatingSubmodule : LieSubmodule R L (M ⊗[R] M) :=
  ((comm (R := R) (L := L) (M := M) (N := M)).toLieModuleHom + LieModuleHom.id).ker

variable {R L M}

theorem mem_symmetricSubmodule_iff (t : M ⊗[R] M) :
    t ∈ symmetricSubmodule R L M ↔ comm (L := L) t = t := by
  simp [symmetricSubmodule, sub_eq_zero]

theorem mem_alternatingSubmodule_iff (t : M ⊗[R] M) :
    t ∈ alternatingSubmodule R L M ↔ comm (L := L) t = -t := by
  simp [alternatingSubmodule, eq_neg_iff_add_eq_zero]

theorem isCompl_symmetric_alternating_complex {L M : Type*}
    [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M]
    [LieRingModule L M] [LieModule ℂ L M] :
    IsCompl (symmetricSubmodule ℂ L M) (alternatingSubmodule ℂ L M) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · apply le_antisymm
    · intro t ht
      have hs : comm (L := L) t = t := mem_symmetricSubmodule_iff t |>.mp ht.1
      have ha : comm (L := L) t = -t := mem_alternatingSubmodule_iff t |>.mp ht.2
      have htneg : t = -t := hs.symm.trans ha
      have htwo : (2 : ℂ) • t = 0 := by
        rw [two_smul ℂ]
        nth_rw 2 [htneg]
        exact add_neg_cancel t
      have ht0 : t = 0 := (smul_eq_zero.mp htwo).resolve_left (by norm_num)
      simp [ht0]
    · exact bot_le
  · apply top_unique
    intro t _
    let s := (2 : ℂ)⁻¹ • (t + comm (L := L) t)
    let a := (2 : ℂ)⁻¹ • (t - comm (L := L) t)
    have hs : s ∈ symmetricSubmodule ℂ L M := by
      rw [mem_symmetricSubmodule_iff]
      simp only [s, map_smul, map_add, comm_comm]
      module
    have ha : a ∈ alternatingSubmodule ℂ L M := by
      rw [mem_alternatingSubmodule_iff]
      simp only [a, map_smul, map_sub, comm_comm]
      module
    rw [LieSubmodule.mem_sup]
    refine ⟨s, hs, a, ha, ?_⟩
    dsimp [s, a]
    module

theorem trace_comm_eq_finrank_sub {L M : Type*}
    [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M]
    [LieRingModule L M] [LieModule ℂ L M] [Module.Free ℂ M] [Module.Finite ℂ M] :
    LinearMap.trace ℂ (M ⊗[ℂ] M)
        (comm (R := ℂ) (L := L) (M := M) (N := M)).toLinearMap =
      (Module.finrank ℂ (symmetricSubmodule ℂ L M) : ℂ) -
        Module.finrank ℂ (alternatingSubmodule ℂ L M) := by
  let p := symmetricSubmodule ℂ L M
  let q := alternatingSubmodule ℂ L M
  let φ : Module.End ℂ (M ⊗[ℂ] M) :=
    (comm (R := ℂ) (L := L) (M := M) (N := M)).toLinearMap
  have hp : ∀ x ∈ p, φ x ∈ p := by
    intro x hx
    rw [mem_symmetricSubmodule_iff] at hx ⊢
    change comm (L := L) (comm (L := L) x) = comm (L := L) x
    rw [comm_comm]
    exact hx.symm
  have hq : ∀ x ∈ q, φ x ∈ q := by
    intro x hx
    rw [mem_alternatingSubmodule_iff] at hx ⊢
    change comm (L := L) (comm (L := L) x) = -comm (L := L) x
    rw [comm_comm]
    have hneg := congrArg Neg.neg hx
    simpa only [neg_neg] using hneg.symm
  let F := φ.restrict hp
  let G := φ.restrict hq
  let ψ := F.prodMap G
  have hpq : IsCompl p q := isCompl_symmetric_alternating_complex
  have hpq' : IsCompl (p : Submodule ℂ (M ⊗[ℂ] M))
      (q : Submodule ℂ (M ⊗[ℂ] M)) :=
    LieSubmodule.isCompl_toSubmodule.mpr hpq
  let e := Submodule.prodEquivOfIsCompl (p : Submodule ℂ (M ⊗[ℂ] M))
    (q : Submodule ℂ (M ⊗[ℂ] M)) hpq'
  have hψ : ψ = e.symm.conj φ := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply e.injective
    change e (F x, G y) = e (e.symm (φ (e (x, y))))
    rw [e.apply_symm_apply]
    change φ (x : M ⊗[ℂ] M) + φ (y : M ⊗[ℂ] M) =
      φ ((x : M ⊗[ℂ] M) + (y : M ⊗[ℂ] M))
    exact (map_add φ _ _).symm
  have hF : F = LinearMap.id := by
    ext x
    change comm (L := L) (x : M ⊗[ℂ] M) = (x : M ⊗[ℂ] M)
    have hx := x.property
    change (x : M ⊗[ℂ] M) ∈ symmetricSubmodule ℂ L M at hx
    exact (mem_symmetricSubmodule_iff (R := ℂ) (L := L) (M := M)
      (x : M ⊗[ℂ] M)).mp hx
  have hG : G = -LinearMap.id := by
    ext x
    change comm (L := L) (x : M ⊗[ℂ] M) = -(x : M ⊗[ℂ] M)
    have hx := x.property
    change (x : M ⊗[ℂ] M) ∈ alternatingSubmodule ℂ L M at hx
    exact (mem_alternatingSubmodule_iff (R := ℂ) (L := L) (M := M)
      (x : M ⊗[ℂ] M)).mp hx
  rw [← LinearMap.trace_conj' φ e.symm, ← hψ, LinearMap.trace_prodMap', hF, hG,
    LinearMap.trace_id]
  change (Module.finrank ℂ p : ℂ) +
      (LinearMap.trace ℂ q) (- (LinearMap.id : Module.End ℂ q)) = _
  rw [map_neg, LinearMap.trace_id]
  dsimp only [p, q]
  ring

end Submission.TensorLie
