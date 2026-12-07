import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Submission.CasimirSpectral

namespace Submission.TensorCasimir

open scoped TensorProduct
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [Module.Free K L] [Module.Finite K L]

/-- The invariant tensor associated to a nondegenerate bilinear form. -/
noncomputable def element (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) :
    L ⊗[K] L :=
  let b := Module.Free.chooseBasis K L
  ∑ i, b i ⊗ₜ[K] B.dualBasis hB b i

theorem element_lie (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L) (x : L) :
    ⁅x, element B hB⁆ = 0 := by
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  change ⁅x, ∑ i, b i ⊗ₜ[K] d i⁆ = 0
  apply (b.tensorProduct d).ext_elem
  intro p
  rcases p with ⟨j, k⟩
  simp only [lie_sum, TensorProduct.LieModule.lie_tmul_right, map_sum]
  simp only [map_add, map_zero, Finsupp.zero_apply]
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.add_apply, Basis.tensorProduct_repr_tmul_apply,
    Basis.repr_self_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single j]
  · rw [show b.repr ⁅x, b k⁆ j = B ⁅x, b k⁆ (d j) by
        have hd : B.dualBasis hB d = b := B.dualBasis_dualBasis hB hBsymm b
        rw [congrArg (fun q => q.repr) hd.symm]
        exact B.dualBasis_repr_apply hB d ⁅x, b k⁆ j,
      show d.repr ⁅x, d j⁆ k = B ⁅x, d j⁆ (b k) by
        exact B.dualBasis_repr_apply hB b ⁅x, d j⁆ k,
      hBinv]
    rw [hBsymm.eq]
    simp
  · intro i _ hik
    simp [hik]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

theorem element_lie_sum (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L) (x : L) :
    let b := Module.Free.chooseBasis K L
    let d := B.dualBasis hB b
    ∑ i, (⁅x, b i⁆ ⊗ₜ[K] d i + b i ⊗ₜ[K] ⁅x, d i⁆) = 0 := by
  simpa only [element, lie_sum, TensorProduct.LieModule.lie_tmul_right] using
    element_lie B hB hBsymm hBinv x

theorem element_comm (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) :
    TensorProduct.comm K L L (element B hB) = element B hB := by
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  change TensorProduct.comm K L L (∑ i, b i ⊗ₜ[K] d i) = ∑ i, b i ⊗ₜ[K] d i
  rw [map_sum]
  simp only [TensorProduct.comm_tmul]
  apply (b.tensorProduct b).ext_elem
  rintro ⟨j, k⟩
  simp only [map_sum]
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  simp only [Basis.tensorProduct_repr_tmul_apply, Basis.repr_self_apply, ite_smul,
    one_smul, zero_smul]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single j]
  · have hd : B.dualBasis hB d = b := B.dualBasis_dualBasis hB hBsymm b
    rw [show b.repr (d k) j = B (d k) (d j) by
          rw [congrArg (fun q => q.repr) hd.symm]
          exact B.dualBasis_repr_apply hB d (d k) j,
      show b.repr (d j) k = B (d j) (d k) by
          rw [congrArg (fun q => q.repr) hd.symm]
          exact B.dualBasis_repr_apply hB d (d j) k]
    simpa using hBsymm.eq (d k) (d j)
  · intro i _ hik
    simp [hik]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

theorem contraction_element (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) :
    TensorProduct.lift B (element B hB) = Module.finrank K L := by
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  change TensorProduct.lift B (∑ i, b i ⊗ₜ[K] d i) = Module.finrank K L
  simp only [map_sum, TensorProduct.lift.tmul]
  have hd (i) : B (b i) (d i) = 1 := by
    simpa [d] using B.apply_dualBasis_right hB hBsymm b i i
  simp_rw [hd]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Module.finrank_eq_card_basis b]

variable [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]

def actionAt (m : M) : L →ₗ[K] M where
  toFun x := ⁅x, m⁆
  map_add' x y := add_lie x y m
  map_smul' r x := smul_lie r x m

omit [Module.Free K L] [Module.Finite K L] in
@[simp]
theorem actionAt_apply (m : M) (x : L) :
    actionAt (K := K) (L := L) m x = ⁅x, m⁆ := rfl

def doubleActionAt (m : M) : L →ₗ[K] L →ₗ[K] M where
  toFun x :=
    { toFun := fun y => ⁅x, ⁅y, m⁆⁆
      map_add' := fun y z => by simp only [add_lie, lie_add]
      map_smul' := fun r y => by simp only [smul_lie, lie_smul, RingHom.id_apply] }
  map_add' x y := by
    ext z
    change ⁅x + y, ⁅z, m⁆⁆ = ⁅x, ⁅z, m⁆⁆ + ⁅y, ⁅z, m⁆⁆
    exact add_lie x y _
  map_smul' r x := by
    ext y
    change ⁅r • x, ⁅y, m⁆⁆ = r • ⁅x, ⁅y, m⁆⁆
    exact smul_lie r x _

omit [Module.Free K L] [Module.Finite K L] in
@[simp]
theorem doubleActionAt_apply (m : M) (x y : L) :
    doubleActionAt (K := K) (L := L) m x y = ⁅x, ⁅y, m⁆⁆ := rfl

theorem mapped_element_double_lie (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L)
    (x : L) (m : M) :
    let b := Module.Free.chooseBasis K L
    let d := B.dualBasis hB b
    ∑ i, (⁅⁅x, b i⁆, ⁅d i, m⁆⁆ + ⁅b i, ⁅⁅x, d i⁆, m⁆⁆) = 0 := by
  let f := TensorProduct.lift (doubleActionAt (K := K) (L := L) m)
  have h := congrArg f (element_lie_sum B hB hBsymm hBinv x)
  dsimp only [f] at h
  simpa only [map_sum, map_add, TensorProduct.lift.tmul, map_zero,
    doubleActionAt_apply] using h

/-- The Casimir endomorphism associated to a nondegenerate invariant form. -/
noncomputable def casimir (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) :
    Module.End K M :=
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  ∑ i, (LieModule.toEnd K L M (b i)).comp (LieModule.toEnd K L M (d i))

@[simp]
theorem casimir_apply (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (m : M) :
    casimir (M := M) B hB m =
      let b := Module.Free.chooseBasis K L
      let d := B.dualBasis hB b
      ∑ i, ⁅b i, ⁅d i, m⁆⁆ := by
  simp [casimir]

theorem casimir_lie (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L) (x : L) (m : M) :
    casimir (M := M) B hB ⁅x, m⁆ = ⁅x, casimir (M := M) B hB m⁆ := by
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  have hzero := mapped_element_double_lie (M := M) B hB hBsymm hBinv x m
  simp only [casimir_apply, lie_sum]
  change (∑ i, ⁅b i, ⁅d i, ⁅x, m⁆⁆⁆) = ∑ i, ⁅x, ⁅b i, ⁅d i, m⁆⁆⁆
  have hinner (i) : ⁅x, ⁅d i, m⁆⁆ = ⁅⁅x, d i⁆, m⁆ + ⁅d i, ⁅x, m⁆⁆ := by
    rw [leibniz_lie]
  have houter (i) : ⁅x, ⁅b i, ⁅d i, m⁆⁆⁆ =
      ⁅⁅x, b i⁆, ⁅d i, m⁆⁆ + ⁅b i, ⁅⁅x, d i⁆, m⁆⁆ +
        ⁅b i, ⁅d i, ⁅x, m⁆⁆⁆ := by
    rw [leibniz_lie, hinner]
    rw [lie_add]
    abel
  simp_rw [houter, Finset.sum_add_distrib]
  have hzero' : (∑ i, ⁅⁅x, b i⁆, ⁅d i, m⁆⁆) +
      ∑ i, ⁅b i, ⁅⁅x, d i⁆, m⁆⁆ = 0 := by
    simpa only [b, d, Finset.sum_add_distrib] using hzero
  rw [hzero', zero_add]

/-- The Casimir endomorphism, packaged as a Lie-module endomorphism. -/
noncomputable def casimirHom (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L) : M →ₗ⁅K,L⁆ M where
  toLinearMap := casimir B hB
  map_lie' := by
    intro x m
    exact casimir_lie B hB hBsymm hBinv x m

theorem casimir_eq_smul_id [Module.Finite K M] [IsAlgClosed K] [Nontrivial M]
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L)
    (irreducible : LieModule.IsIrreducible K L M) :
    ∃ a : K, casimir (M := M) B hB = a • LinearMap.id := by
  simpa [casimirHom] using
    Submission.CasimirSpectral.lieModuleHom_eq_smul_id
      (casimirHom (M := M) B hB hBsymm hBinv) irreducible

theorem casimir_eq_smul_id_of_apply [Module.Finite K M] [IsAlgClosed K] [Nontrivial M]
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L)
    (irreducible : LieModule.IsIrreducible K L M)
    {a : K} {m : M} (hm : m ≠ 0) (hcas : casimir (M := M) B hB m = a • m) :
    casimir (M := M) B hB = a • LinearMap.id := by
  simpa [casimirHom] using
    Submission.CasimirSpectral.lieModuleHom_eq_smul_id_of_apply
      (casimirHom (M := M) B hB hBsymm hBinv) irreducible hm hcas

theorem map_casimir (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (f : M →ₗ⁅K,L⁆ N) (m : M) :
    f (casimir (M := M) B hB m) = casimir (M := N) B hB (f m) := by
  simp only [casimir_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [f.map_lie, f.map_lie]

theorem sum_dual_apply_eq_trace (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (T : Module.End K L) :
    let b := Module.Free.chooseBasis K L
    let d := B.dualBasis hB b
    ∑ i, B (b i) (T (d i)) = LinearMap.trace K L T := by
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  rw [LinearMap.trace_eq_matrix_trace K d, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  change B (b i) (T (d i)) = (LinearMap.toMatrix d d T) i i
  rw [LinearMap.toMatrix_apply]
  change B (b i) (T (d i)) = d.repr (T (d i)) i
  rw [show d.repr (T (d i)) i = B (T (d i)) (b i) by
    exact B.dualBasis_repr_apply hB b (T (d i)) i]
  exact hBsymm.eq _ _

/-- With respect to the Killing form, the Casimir acts as the identity on the
adjoint representation. -/
theorem killing_casimir_adjoint [LieAlgebra.IsKilling K L] :
    casimir (M := L) (killingForm K L)
      (LieAlgebra.IsKilling.killingForm_nondegenerate K L) = LinearMap.id := by
  let B := killingForm K L
  let hB := LieAlgebra.IsKilling.killingForm_nondegenerate K L
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply hB.1
  intro y
  rw [map_sub]
  change B (casimir (M := L) B hB x) y - B x y = 0
  rw [sub_eq_zero]
  simp only [casimir_apply, map_sum]
  let ev : (L →ₗ[K] K) →ₗ[K] K := {
    toFun f := f y
    map_add' f g := rfl
    map_smul' r f := rfl }
  change ev (∑ i, B ⁅b i, ⁅d i, x⁆⁆) = B x y
  rw [map_sum]
  change (∑ i, B ⁅b i, ⁅d i, x⁆⁆ y) = B x y
  have hinv (a c e : L) : B ⁅a, c⁆ e = B a ⁅c, e⁆ :=
    LieModule.traceForm_apply_lie_apply K L L a c e
  simp_rw [hinv]
  let T : Module.End K L := (LieAlgebra.ad K L y).comp (LieAlgebra.ad K L x)
  have hT (z : L) : T z = ⁅⁅z, x⁆, y⁆ := by
    change ⁅y, ⁅x, z⁆⁆ = ⁅⁅z, x⁆, y⁆
    calc
      ⁅y, ⁅x, z⁆⁆ = -⁅⁅x, z⁆, y⁆ := (lie_skew y ⁅x, z⁆).symm
      _ = ⁅-⁅x, z⁆, y⁆ := (neg_lie ⁅x, z⁆ y).symm
      _ = ⁅⁅z, x⁆, y⁆ := congrArg (fun w => ⁅w, y⁆) (lie_skew z x)
  simp_rw [← hT]
  have hBsymm : B.IsSymm := by
    constructor
    intro u v
    exact LieModule.traceForm_comm K L L u v
  rw [sum_dual_apply_eq_trace B hB hBsymm T]
  change B y x = B x y
  exact LieModule.traceForm_comm K L L y x

noncomputable def tensorBracket : L ⊗[K] L →ₗ[K] L :=
  TensorProduct.lift (LieAlgebra.ad K L).toLinearMap

omit [Module.Free K L] [Module.Finite K L] in
@[simp]
theorem tensorBracket_tmul (x y : L) :
    tensorBracket (K := K) (L := L) (x ⊗ₜ[K] y) = ⁅x, y⁆ := by
  simp [tensorBracket, LieAlgebra.ad_apply]

noncomputable def coBracket (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) :
    L →ₗ[K] L ⊗[K] L :=
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  ∑ i, (TensorProduct.mk K L L (b i)).comp (LieAlgebra.ad K L (d i))

@[simp]
theorem coBracket_apply (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (x : L) :
    coBracket B hB x =
      let b := Module.Free.chooseBasis K L
      let d := B.dualBasis hB b
      ∑ i, b i ⊗ₜ[K] ⁅d i, x⁆ := by
  simp [coBracket, LieAlgebra.ad_apply]

theorem tensorBracket_coBracket (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) (x : L) :
    tensorBracket (coBracket B hB x) = casimir (M := L) B hB x := by
  simp only [coBracket_apply, map_sum, tensorBracket_tmul, casimir_apply]

theorem mapped_element_right_lie (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L)
    (x y : L) :
    let b := Module.Free.chooseBasis K L
    let d := B.dualBasis hB b
    ∑ i, (⁅x, b i⁆ ⊗ₜ[K] ⁅d i, y⁆ + b i ⊗ₜ[K] ⁅⁅x, d i⁆, y⁆) = 0 := by
  let f := TensorProduct.map (LinearMap.id : L →ₗ[K] L)
    (actionAt (K := K) (L := L) y)
  have h := congrArg f (element_lie_sum B hB hBsymm hBinv x)
  dsimp only [f] at h
  simpa only [map_sum, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
    actionAt_apply, map_zero] using h

theorem mapped_element_left_comm (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (x : L) :
    let b := Module.Free.chooseBasis K L
    let d := B.dualBasis hB b
    (∑ i, ⁅x, b i⁆ ⊗ₜ[K] d i) = ∑ i, ⁅x, d i⁆ ⊗ₜ[K] b i := by
  let f := TensorProduct.map (LieAlgebra.ad K L x) (LinearMap.id : L →ₗ[K] L)
  have h := congrArg f (element_comm B hB hBsymm)
  dsimp only [f] at h
  simpa only [element, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
    LieAlgebra.ad_apply, TensorProduct.comm_tmul] using h.symm

theorem coBracket_comm (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L) (x : L) :
    TensorProduct.comm K L L (coBracket B hB x) = -coBracket B hB x := by
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  have hleft := mapped_element_left_comm B hB hBsymm x
  have hinv := element_lie_sum B hB hBsymm hBinv x
  have hzero : (∑ i, ⁅x, d i⁆ ⊗ₜ[K] b i) +
      ∑ i, b i ⊗ₜ[K] ⁅x, d i⁆ = 0 := by
    have hinv' : (∑ i, ⁅x, b i⁆ ⊗ₜ[K] d i) +
        ∑ i, b i ⊗ₜ[K] ⁅x, d i⁆ = 0 := by
      simpa only [b, d, Finset.sum_add_distrib] using hinv
    rw [hleft] at hinv'
    exact hinv'
  simp only [coBracket_apply, map_sum, TensorProduct.comm_tmul]
  have hskew (z : L) : ⁅z, x⁆ = -⁅x, z⁆ := (lie_skew z x).symm
  simp_rw [hskew, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
    Finset.sum_neg_distrib]
  let A := ∑ i, ⁅x, d i⁆ ⊗ₜ[K] b i
  let C := ∑ i, b i ⊗ₜ[K] ⁅x, d i⁆
  change -A = - -C
  have hAC : A + C = 0 := by simpa only [A, C] using hzero
  calc
    -A = C := neg_eq_of_add_eq_zero_right hAC
    _ = - -C := (neg_neg C).symm

theorem coBracket_lie (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L) (x y : L) :
    coBracket B hB ⁅x, y⁆ = ⁅x, coBracket B hB y⁆ := by
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  have hzero := mapped_element_right_lie B hB hBsymm hBinv x y
  simp only [coBracket_apply, lie_sum, TensorProduct.LieModule.lie_tmul_right]
  change (∑ i, b i ⊗ₜ[K] ⁅d i, ⁅x, y⁆⁆) =
    ∑ i, (⁅x, b i⁆ ⊗ₜ[K] ⁅d i, y⁆ + b i ⊗ₜ[K] ⁅x, ⁅d i, y⁆⁆)
  have hinner (i) : ⁅x, ⁅d i, y⁆⁆ = ⁅⁅x, d i⁆, y⁆ + ⁅d i, ⁅x, y⁆⁆ := by
    rw [leibniz_lie]
  simp_rw [hinner, TensorProduct.tmul_add, Finset.sum_add_distrib]
  have hzero' : (∑ i, ⁅x, b i⁆ ⊗ₜ[K] ⁅d i, y⁆) +
      ∑ i, b i ⊗ₜ[K] ⁅⁅x, d i⁆, y⁆ = 0 := by
    simpa only [b, d, Finset.sum_add_distrib] using hzero
  calc
    (∑ i, b i ⊗ₜ[K] ⁅d i, ⁅x, y⁆⁆) =
        0 + ∑ i, b i ⊗ₜ[K] ⁅d i, ⁅x, y⁆⁆ := by rw [zero_add]
    _ = ((∑ i, ⁅x, b i⁆ ⊗ₜ[K] ⁅d i, y⁆) +
          ∑ i, b i ⊗ₜ[K] ⁅⁅x, d i⁆, y⁆) +
        ∑ i, b i ⊗ₜ[K] ⁅d i, ⁅x, y⁆⁆ := by rw [hzero']
    _ = (∑ i, ⁅x, b i⁆ ⊗ₜ[K] ⁅d i, y⁆) +
        ((∑ i, b i ⊗ₜ[K] ⁅⁅x, d i⁆, y⁆) +
          ∑ i, b i ⊗ₜ[K] ⁅d i, ⁅x, y⁆⁆) := by abel

noncomputable def coBracketHom (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L) : L →ₗ⁅K,L⁆ L ⊗[K] L where
  toLinearMap := coBracket B hB
  map_lie' := by
    intro x y
    exact coBracket_lie B hB hBsymm hBinv x y

/-- The interaction term in the tensor-product Casimir operator. -/
noncomputable def interaction (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) :
    M ⊗[K] N →ₗ[K] M ⊗[K] N :=
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  ∑ i, TensorProduct.map (LieModule.toEnd K L M (b i))
    (LieModule.toEnd K L N (d i))

@[simp]
theorem interaction_tmul (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (m : M) (n : N) :
    interaction B hB (m ⊗ₜ[K] n) =
      let b := Module.Free.chooseBasis K L
      let d := B.dualBasis hB b
      ∑ i, ⁅b i, m⁆ ⊗ₜ[K] ⁅d i, n⁆ := by
  simp [interaction]

theorem mapped_element_lie (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L) (x : L) (m : M) (n : N) :
    let b := Module.Free.chooseBasis K L
    let d := B.dualBasis hB b
    ∑ i, (⁅⁅x, b i⁆, m⁆ ⊗ₜ[K] ⁅d i, n⁆ +
      ⁅b i, m⁆ ⊗ₜ[K] ⁅⁅x, d i⁆, n⁆) = 0 := by
  let f := TensorProduct.map (actionAt (K := K) (L := L) m)
    (actionAt (K := K) (L := L) n)
  have h := congrArg f (element_lie_sum B hB hBsymm hBinv x)
  dsimp only [f] at h
  simpa only [map_sum, map_add, TensorProduct.map_tmul, map_zero, actionAt_apply] using h

theorem mapped_element_comm (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (m : M) (n : N) :
    let b := Module.Free.chooseBasis K L
    let d := B.dualBasis hB b
    (∑ i, ⁅b i, m⁆ ⊗ₜ[K] ⁅d i, n⁆) =
      ∑ i, ⁅d i, m⁆ ⊗ₜ[K] ⁅b i, n⁆ := by
  let f := TensorProduct.map (actionAt (K := K) (L := L) m)
    (actionAt (K := K) (L := L) n)
  have h := congrArg f (element_comm B hB hBsymm)
  dsimp only [f] at h
  simpa only [element, map_sum, TensorProduct.map_tmul, map_zero, actionAt_apply,
    TensorProduct.comm_tmul] using h.symm

theorem interaction_lie (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L) (x : L) (t : M ⊗[K] N) :
    interaction B hB ⁅x, t⁆ = ⁅x, interaction B hB t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    let b := Module.Free.chooseBasis K L
    let d := B.dualBasis hB b
    have hzero := mapped_element_lie B hB hBsymm hBinv x m n
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, interaction_tmul, lie_sum]
    change (∑ i, ⁅b i, ⁅x, m⁆⁆ ⊗ₜ[K] ⁅d i, n⁆) +
        (∑ i, ⁅b i, m⁆ ⊗ₜ[K] ⁅d i, ⁅x, n⁆⁆) =
      ∑ i, (⁅x, ⁅b i, m⁆⁆ ⊗ₜ[K] ⁅d i, n⁆ +
        ⁅b i, m⁆ ⊗ₜ[K] ⁅x, ⁅d i, n⁆⁆)
    have hbm (i) : ⁅b i, ⁅x, m⁆⁆ = ⁅x, ⁅b i, m⁆⁆ - ⁅⁅x, b i⁆, m⁆ := by
      rw [leibniz_lie, (lie_skew (b i) x).symm, neg_lie]
      abel
    have hdn (i) : ⁅d i, ⁅x, n⁆⁆ = ⁅x, ⁅d i, n⁆⁆ - ⁅⁅x, d i⁆, n⁆ := by
      rw [leibniz_lie, (lie_skew (d i) x).symm, neg_lie]
      abel
    simp_rw [hbm, hdn, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
      Finset.sum_sub_distrib]
    have hzero' : (∑ i, ⁅⁅x, b i⁆, m⁆ ⊗ₜ[K] ⁅d i, n⁆) +
        ∑ i, ⁅b i, m⁆ ⊗ₜ[K] ⁅⁅x, d i⁆, n⁆ = 0 := by
      simpa only [b, d, Finset.sum_add_distrib] using hzero
    rw [Finset.sum_add_distrib]
    let A := ∑ i, ⁅x, ⁅b i, m⁆⁆ ⊗ₜ[K] ⁅d i, n⁆
    let C := ∑ i, ⁅⁅x, b i⁆, m⁆ ⊗ₜ[K] ⁅d i, n⁆
    let D := ∑ i, ⁅b i, m⁆ ⊗ₜ[K] ⁅x, ⁅d i, n⁆⁆
    let E := ∑ i, ⁅b i, m⁆ ⊗ₜ[K] ⁅⁅x, d i⁆, n⁆
    change A - C + (D - E) = A + D
    have hCE : C + E = 0 := by
      simpa only [C, E] using hzero'
    have hneg : -C + -E = 0 := by
      calc
        -C + -E = -(C + E) := by abel
        _ = 0 := by rw [hCE, neg_zero]
    calc
      A - C + (D - E) = (A + D) + (-C + -E) := by abel
      _ = A + D := by rw [hneg, add_zero]
  | add a b ha hb =>
    simpa only [lie_add, map_add] using congrArg₂ (· + ·) ha hb

theorem interaction_comm (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (t : M ⊗[K] M) :
    interaction B hB (TensorProduct.comm K M M t) =
      TensorProduct.comm K M M (interaction B hB t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    have h := mapped_element_comm (M := M) (N := M) B hB hBsymm n m
    simpa only [TensorProduct.comm_tmul, interaction_tmul, map_sum] using h
  | add a b ha hb =>
    simpa only [map_add] using congrArg₂ (· + ·) ha hb

theorem trace_interaction_eq_zero
    [Module.Free K M] [Module.Finite K M]
    [Module.Free K N] [Module.Finite K N]
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hM : ∀ x : L, LinearMap.trace K M (LieModule.toEnd K L M x) = 0) :
    LinearMap.trace K (M ⊗[K] N) (interaction B hB) = 0 := by
  simp [interaction, LinearMap.trace_tensorProduct', hM]

theorem coBracket_second_eq_interaction_swap
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L) (x y : L) :
    let b := Module.Free.chooseBasis K L
    let d := B.dualBasis hB b
    (∑ i, b i ⊗ₜ[K] ⁅x, ⁅d i, y⁆⁆) =
      ∑ i, ⁅b i, y⁆ ⊗ₜ[K] ⁅d i, x⁆ := by
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  let f := TensorProduct.map (LinearMap.id : L →ₗ[K] L) (LieAlgebra.ad K L x)
  have hmap := congrArg f (coBracket_comm B hB hBsymm hBinv y)
  dsimp only [f] at hmap
  simp only [coBracket_apply, map_sum, TensorProduct.comm_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply, LieAlgebra.ad_apply, map_neg] at hmap
  change (∑ i, ⁅d i, y⁆ ⊗ₜ[K] ⁅x, b i⁆) =
    -(∑ i, b i ⊗ₜ[K] ⁅x, ⁅d i, y⁆⁆) at hmap
  have hxb (i) : ⁅x, b i⁆ = -⁅b i, x⁆ := (lie_skew x (b i)).symm
  simp_rw [hxb, TensorProduct.tmul_neg, Finset.sum_neg_distrib] at hmap
  have hmap' :
      -(∑ i, ⁅d i, y⁆ ⊗ₜ[K] ⁅b i, x⁆) =
        -(∑ i, b i ⊗ₜ[K] ⁅x, ⁅d i, y⁆⁆) := by
    simpa only [b, d] using hmap
  have heq :
      (∑ i, ⁅d i, y⁆ ⊗ₜ[K] ⁅b i, x⁆) =
        ∑ i, b i ⊗ₜ[K] ⁅x, ⁅d i, y⁆⁆ := neg_inj.mp hmap'
  have hswap := mapped_element_comm (M := L) (N := L) B hB hBsymm y x
  calc
    (∑ i, b i ⊗ₜ[K] ⁅x, ⁅d i, y⁆⁆) =
        ∑ i, ⁅d i, y⁆ ⊗ₜ[K] ⁅b i, x⁆ := heq.symm
    _ = ∑ i, ⁅b i, y⁆ ⊗ₜ[K] ⁅d i, x⁆ := by
      simpa only [b, d] using hswap.symm

/-- On the adjoint tensor square, the skew part of the Casimir interaction is
the Killing-dual cobracket after the tensor bracket. -/
theorem coBracket_tensorBracket
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L)
    (t : L ⊗[K] L) :
    coBracket B hB (tensorBracket t) =
      interaction (M := L) (N := L) B hB (TensorProduct.comm K L L t) -
        interaction (M := L) (N := L) B hB t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [tensorBracket_tmul, coBracket_lie B hB hBsymm hBinv x y]
    simp only [coBracket_apply, lie_sum, TensorProduct.LieModule.lie_tmul_right,
      TensorProduct.comm_tmul, interaction_tmul, Finset.sum_add_distrib]
    rw [coBracket_second_eq_interaction_swap B hB hBsymm hBinv x y]
    have hskew (z : L) : ⁅x, z⁆ = -⁅z, x⁆ := (lie_skew x z).symm
    simp_rw [hskew, TensorProduct.neg_tmul, Finset.sum_neg_distrib]
    abel
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel

theorem casimir_tensor_tmul (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (m : M) (n : N) :
    casimir (M := M ⊗[K] N) B hB (m ⊗ₜ[K] n) =
      casimir (M := M) B hB m ⊗ₜ[K] n +
        m ⊗ₜ[K] casimir (M := N) B hB n +
        (2 : K) • interaction (M := M) (N := N) B hB (m ⊗ₜ[K] n) := by
  let b := Module.Free.chooseBasis K L
  let d := B.dualBasis hB b
  simp only [casimir_apply, TensorProduct.LieModule.lie_tmul_right, lie_add,
    interaction_tmul]
  simp_rw [Finset.sum_add_distrib]
  have hcross := mapped_element_comm (M := M) (N := N) B hB hBsymm m n
  change
    ((∑ i, ⁅b i, ⁅d i, m⁆⁆ ⊗ₜ[K] n) +
        (∑ i, ⁅d i, m⁆ ⊗ₜ[K] ⁅b i, n⁆)) +
      ((∑ i, ⁅b i, m⁆ ⊗ₜ[K] ⁅d i, n⁆) +
        ∑ i, m ⊗ₜ[K] ⁅b i, ⁅d i, n⁆⁆) =
      (∑ i, ⁅b i, ⁅d i, m⁆⁆) ⊗ₜ[K] n +
        m ⊗ₜ[K] (∑ i, ⁅b i, ⁅d i, n⁆⁆) +
        (2 : K) • ∑ i, ⁅b i, m⁆ ⊗ₜ[K] ⁅d i, n⁆
  simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  have hcross' : (∑ i, ⁅d i, m⁆ ⊗ₜ[K] ⁅b i, n⁆) =
      ∑ i, ⁅b i, m⁆ ⊗ₜ[K] ⁅d i, n⁆ := by
    simpa only [b, d] using hcross.symm
  rw [hcross']
  module

theorem killing_casimir_tensor_adjoint [LieAlgebra.IsKilling K L]
    (t : L ⊗[K] L) :
    casimir (M := L ⊗[K] L) (killingForm K L)
        (LieAlgebra.IsKilling.killingForm_nondegenerate K L) t =
      (2 : K) • t + (2 : K) • interaction (M := L) (N := L)
        (killingForm K L) (LieAlgebra.IsKilling.killingForm_nondegenerate K L) t := by
  let hB := LieAlgebra.IsKilling.killingForm_nondegenerate K L
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have hsymm : (killingForm K L).IsSymm := by
      constructor
      intro u v
      exact LieModule.traceForm_comm K L L u v
    rw [casimir_tensor_tmul (killingForm K L) hB hsymm x y]
    rw [LinearMap.congr_fun killing_casimir_adjoint x,
      LinearMap.congr_fun killing_casimir_adjoint y]
    simp only [LinearMap.id_apply]
    module
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add]
    module

/-- The interaction Casimir is an endomorphism of diagonal Lie modules. -/
noncomputable def interactionHom (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L) :
    (M ⊗[K] N) →ₗ⁅K,L⁆ M ⊗[K] N where
  toLinearMap := interaction B hB
  map_lie' := by
    intro x t
    exact interaction_lie (M := M) (N := N) B hB hBsymm hBinv x t

end Submission.TensorCasimir
