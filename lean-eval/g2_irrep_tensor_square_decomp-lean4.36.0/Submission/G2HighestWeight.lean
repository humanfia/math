import Submission.CompleteReducibility
import Submission.G2NormalForm
import Submission.G2Representation
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
The explicit 64-dimensional highest-weight module of weight `(1, 1)`.  The construction uses the
fourteen-word normal form for an arbitrary pinned `G₂` and the kernel-checked sparse matrices in
`Submission.G2Representation`.
-/

namespace Submission.G2HighestWeight

open Function LieModule Module Set Submodule

noncomputable section


variable {G : Type*} [LieRing G] [LieAlgebra ℂ G] [Module.Finite ℂ G]

local instance : LieRing (Module.End ℂ G2Representation.RepSpace) :=
  LieRing.ofAssociativeRing

local instance : LieAlgebra ℂ (Module.End ℂ G2Representation.RepSpace) :=
  LieAlgebra.ofAssociativeAlgebra

/-- The linear map sending the fourteen root words to their certified operators. -/
noncomputable def representationLinearMap (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) : G →ₗ[ℂ] Module.End ℂ G2Representation.RepSpace :=
  (G2NormalForm.rootBasis p hgenerate hdim).constr ℂ G2Representation.rootOp

@[simp] theorem representationLinearMap_root (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) (j : Fin 14) :
    representationLinearMap p hgenerate hdim (G2NormalForm.roots p j) = G2Representation.rootOp j := by
  rw [← G2NormalForm.rootBasis_apply p hgenerate hdim j]
  exact Basis.constr_basis (G2NormalForm.rootBasis p hgenerate hdim) ℂ G2Representation.rootOp j

theorem representationLinearMap_sparseCombination (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) (column : SparseColumn 14) :
    representationLinearMap p hgenerate hdim (G2NormalForm.sparseCombination p column) =
      G2Representation.rootCombination column := by
  induction column with
  | nil => simp [G2NormalForm.sparseCombination, G2Representation.rootCombination]
  | cons entry column ih =>
      simp [G2NormalForm.sparseCombination, G2Representation.rootCombination, ih]

private theorem representationLinearMap_e (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) (i : Fin 2) :
    representationLinearMap p hgenerate hdim (p.e i) = G2Representation.rootOp ⟨i + 2, by omega⟩ := by
  fin_cases i
  · change representationLinearMap p hgenerate hdim (G2NormalForm.roots p 2) = G2Representation.rootOp 2
    exact representationLinearMap_root p hgenerate hdim 2
  · change representationLinearMap p hgenerate hdim (G2NormalForm.roots p 3) = G2Representation.rootOp 3
    exact representationLinearMap_root p hgenerate hdim 3

private theorem representationLinearMap_f (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) (i : Fin 2) :
    representationLinearMap p hgenerate hdim (p.f i) = G2Representation.rootOp ⟨i + 8, by omega⟩ := by
  fin_cases i
  · change representationLinearMap p hgenerate hdim (G2NormalForm.roots p 8) = G2Representation.rootOp 8
    exact representationLinearMap_root p hgenerate hdim 8
  · change representationLinearMap p hgenerate hdim (G2NormalForm.roots p 9) = G2Representation.rootOp 9
    exact representationLinearMap_root p hgenerate hdim 9

private theorem representationLinearMap_h (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) (i : Fin 2) :
    representationLinearMap p hgenerate hdim (p.h i) = G2Representation.rootOp ⟨i, by omega⟩ := by
  fin_cases i
  · change representationLinearMap p hgenerate hdim (G2NormalForm.roots p 0) =
      G2Representation.rootOp 0
    exact representationLinearMap_root p hgenerate hdim 0
  · change representationLinearMap p hgenerate hdim (G2NormalForm.roots p 1) =
      G2Representation.rootOp 1
    exact representationLinearMap_root p hgenerate hdim 1

private theorem representationLinearMap_lie_e (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) (i : Fin 2) (y : G) :
    representationLinearMap p hgenerate hdim ⁅p.e i, y⁆ =
      ⁅representationLinearMap p hgenerate hdim (p.e i),
        representationLinearMap p hgenerate hdim y⁆ := by
  let b := G2NormalForm.rootBasis p hgenerate hdim
  let left : G →ₗ[ℂ] Module.End ℂ G2Representation.RepSpace :=
    (representationLinearMap p hgenerate hdim).comp (LieAlgebra.ad ℂ G (p.e i))
  let right : G →ₗ[ℂ] Module.End ℂ G2Representation.RepSpace :=
    (LieAlgebra.ad ℂ (Module.End ℂ G2Representation.RepSpace)
      (representationLinearMap p hgenerate hdim (p.e i))).comp
        (representationLinearMap p hgenerate hdim)
  have hmaps : left = right := by
    apply b.ext
    intro j
    simp only [left, right, b, LinearMap.comp_apply, LieAlgebra.ad_apply,
      G2NormalForm.rootBasis_apply]
    rw [G2NormalForm.lie_e_roots, representationLinearMap_sparseCombination,
      representationLinearMap_e, representationLinearMap_root, G2Representation.rootOp_lie_e]
  simpa only [left, right, LinearMap.comp_apply, LieAlgebra.ad_apply] using
    LinearMap.congr_fun hmaps y

private theorem representationLinearMap_lie_f (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) (i : Fin 2) (y : G) :
    representationLinearMap p hgenerate hdim ⁅p.f i, y⁆ =
      ⁅representationLinearMap p hgenerate hdim (p.f i),
        representationLinearMap p hgenerate hdim y⁆ := by
  let b := G2NormalForm.rootBasis p hgenerate hdim
  let left : G →ₗ[ℂ] Module.End ℂ G2Representation.RepSpace :=
    (representationLinearMap p hgenerate hdim).comp (LieAlgebra.ad ℂ G (p.f i))
  let right : G →ₗ[ℂ] Module.End ℂ G2Representation.RepSpace :=
    (LieAlgebra.ad ℂ (Module.End ℂ G2Representation.RepSpace)
      (representationLinearMap p hgenerate hdim (p.f i))).comp
        (representationLinearMap p hgenerate hdim)
  have hmaps : left = right := by
    apply b.ext
    intro j
    simp only [left, right, b, LinearMap.comp_apply, LieAlgebra.ad_apply,
      G2NormalForm.rootBasis_apply]
    rw [G2NormalForm.lie_f_roots, representationLinearMap_sparseCombination,
      representationLinearMap_f, representationLinearMap_root, G2Representation.rootOp_lie_f]
  simpa only [left, right, LinearMap.comp_apply, LieAlgebra.ad_apply] using
    LinearMap.congr_fun hmaps y

/-- Elements on which the proposed linear representation already preserves all brackets. -/
private def representationStabilizer (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) : LieSubalgebra ℂ G where
  carrier := {x | ∀ y, representationLinearMap p hgenerate hdim ⁅x, y⁆ =
    ⁅representationLinearMap p hgenerate hdim x,
      representationLinearMap p hgenerate hdim y⁆}
  zero_mem' := by intro y; simp
  add_mem' hx hy := by
    intro z
    rw [add_lie, map_add, map_add, add_lie, hx, hy]
  smul_mem' a x hx := by
    intro z
    rw [smul_lie, map_smul, map_smul, smul_lie, hx]
  lie_mem' hx hy := by
    intro z
    rw [lie_lie, map_sub, hx, hy, hy, hx, hx, lie_lie]

theorem representationLinearMap_map_lie (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) (x y : G) :
    representationLinearMap p hgenerate hdim ⁅x, y⁆ =
      ⁅representationLinearMap p hgenerate hdim x,
        representationLinearMap p hgenerate hdim y⁆ := by
  have hle : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) ≤
      representationStabilizer p hgenerate hdim := by
    rw [LieSubalgebra.lieSpan_le]
    rintro z (hz | hz)
    · obtain ⟨i, rfl⟩ := hz
      exact representationLinearMap_lie_e p hgenerate hdim i
    · obtain ⟨i, rfl⟩ := hz
      exact representationLinearMap_lie_f p hgenerate hdim i
  apply hle
  rw [hgenerate]
  exact LieSubalgebra.mem_top x

/-- The certified representation of the arbitrary pinned algebra. -/
noncomputable def representation (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) : G →ₗ⁅ℂ⁆ Module.End ℂ G2Representation.RepSpace where
  __ := representationLinearMap p hgenerate hdim
  map_lie' {x y} := representationLinearMap_map_lie p hgenerate hdim x y

/-- The Lie-ring action obtained by pulling the usual endomorphism action back along
`representation`. -/
@[instance_reducible]
noncomputable def representationLieRingModule (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) : LieRingModule G G2Representation.RepSpace :=
  LieRingModule.compLieHom G2Representation.RepSpace (representation p hgenerate hdim)

/-- Compatibility of the pulled-back action with complex scalar multiplication. -/
theorem representationLieModule (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) :
    @LieModule ℂ G G2Representation.RepSpace _ _ _ _ _
      (representationLieRingModule p hgenerate hdim) :=
  LieModule.compLieHom G2Representation.RepSpace (representation p hgenerate hdim)

theorem lie_f_basisVector (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) (n : Fin 63) :
    letI := representationLieRingModule p hgenerate hdim
    ⁅p.f (G2HighestWeight.loweringIndex n),
      G2Representation.basisVector (G2HighestWeight.loweringParent n)⁆ =
        G2Representation.basisVector (G2Representation.loweringChild n) := by
  change representationLinearMap p hgenerate hdim
      (p.f (G2HighestWeight.loweringIndex n))
        (G2Representation.basisVector (G2HighestWeight.loweringParent n)) = _
  rw [representationLinearMap_f]
  exact G2Representation.rootOp_lowering n

theorem lie_e_eq (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) :
    letI := representationLieRingModule p hgenerate hdim
    ∀ (i : Fin 2) (v : G2Representation.RepSpace),
      ⁅p.e i, v⁆ = G2Representation.rootOp ⟨i + 2, by omega⟩ v := by
  let _ : LieRingModule G G2Representation.RepSpace :=
    representationLieRingModule p hgenerate hdim
  intro i v
  change representationLinearMap p hgenerate hdim (p.e i) v = _
  rw [representationLinearMap_e]

/-- The action of a pinned Cartan generator in the certified representation. -/
theorem lie_h_eq (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) :
    letI := representationLieRingModule p hgenerate hdim
    ∀ (i : Fin 2) (v : G2Representation.RepSpace),
      ⁅p.h i, v⁆ = G2Representation.rootOp ⟨i, by omega⟩ v := by
  let _ : LieRingModule G G2Representation.RepSpace :=
    representationLieRingModule p hgenerate hdim
  intro i v
  change representationLinearMap p hgenerate hdim (p.h i) v = _
  rw [representationLinearMap_h]

theorem lie_h_basisVector_zero (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) :
    letI := representationLieRingModule p hgenerate hdim
    ∀ i : Fin 2, ⁅p.h i, G2Representation.basisVector 0⁆ =
      G2Representation.basisVector 0 := by
  let _ : LieRingModule G G2Representation.RepSpace :=
    representationLieRingModule p hgenerate hdim
  intro i
  change representationLinearMap p hgenerate hdim (p.h i)
      (G2Representation.basisVector 0) = _
  rw [representationLinearMap_h]
  exact G2Representation.rootOp_h_highest i

theorem highest_eq_smul_basisVector_zero (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) :
    letI := representationLieRingModule p hgenerate hdim
    ∀ (v : G2Representation.RepSpace), (∀ i : Fin 2, ⁅p.e i, v⁆ = 0) →
      v = v 0 • G2Representation.basisVector 0 := by
  let _ : LieRingModule G G2Representation.RepSpace :=
    representationLieRingModule p hgenerate hdim
  intro v hv
  apply G2Representation.eq_smul_basisVector_zero_of_raising_eq_zero
  · have h := hv 0
    rw [lie_e_eq p hgenerate hdim] at h
    change G2Representation.rootOp 2 v = 0 at h
    exact h
  · have h := hv 1
    rw [lie_e_eq p hgenerate hdim] at h
    change G2Representation.rootOp 3 v = 0 at h
    exact h

theorem basisVector_zero_ne_zero : G2Representation.basisVector 0 ≠ 0 := by
  intro hzero
  have := congrArg (fun v : G2Representation.RepSpace ↦ v 0) hzero
  simp [G2Representation.basisVector] at this

private theorem basisVector_mem_of_zero_mem (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) :
    letI := representationLieRingModule p hgenerate hdim
    ∀ (N : LieSubmodule ℂ G G2Representation.RepSpace),
      G2Representation.basisVector 0 ∈ N → ∀ k : Fin 64,
        G2Representation.basisVector k ∈ N := by
  let _ : LieRingModule G G2Representation.RepSpace :=
    representationLieRingModule p hgenerate hdim
  intro N hzero k
  have hall : ∀ n : ℕ, ∀ hn : n < 64,
      G2Representation.basisVector ⟨n, hn⟩ ∈ N := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hn
        by_cases hnzero : n = 0
        · subst n
          simpa using hzero
        · let m : Fin 63 := ⟨n - 1, by omega⟩
          have hparent : G2Representation.basisVector
              (G2HighestWeight.loweringParent m) ∈ N :=
            ih (G2HighestWeight.loweringParent m).val
              (calc
                (G2HighestWeight.loweringParent m).val <
                    (G2Representation.loweringChild m).val :=
                  G2Representation.loweringParent_lt m
                _ = n := by simp [G2Representation.loweringChild, m]; omega)
              (G2HighestWeight.loweringParent m).isLt
          have hacted := N.lie_mem
            (x := p.f (G2HighestWeight.loweringIndex m)) hparent
          rw [lie_f_basisVector p hgenerate hdim m] at hacted
          have hchild : G2Representation.loweringChild m = ⟨n, hn⟩ := by
            apply Fin.ext
            simp [G2Representation.loweringChild, m]
            omega
          simpa [hchild] using hacted
  exact hall k.val k.isLt

theorem eq_top_of_basisVector_zero_mem (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) :
    letI := representationLieRingModule p hgenerate hdim
    ∀ (N : LieSubmodule ℂ G G2Representation.RepSpace),
      G2Representation.basisVector 0 ∈ N → N = ⊤ := by
  let _ : LieRingModule G G2Representation.RepSpace :=
    representationLieRingModule p hgenerate hdim
  intro N hzero
  apply top_unique
  have hall : ∀ v : G2Representation.RepSpace, v ∈ N := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => exact N.zero_mem
    | add left right hleft hright => exact N.add_mem hleft hright
    | single k z =>
        have hmem := N.smul_mem z
          (basisVector_mem_of_zero_mem p hgenerate hdim N hzero k)
        simpa [G2Representation.basisVector, Finsupp.smul_single] using hmem
  intro v _
  exact hall v

theorem cyclic (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) :
    letI := representationLieRingModule p hgenerate hdim
    LieSubmodule.lieSpan ℂ G
      ({G2Representation.basisVector 0} : Set G2Representation.RepSpace) = ⊤ := by
  let _ : LieRingModule G G2Representation.RepSpace :=
    representationLieRingModule p hgenerate hdim
  apply eq_top_of_basisVector_zero_mem p hgenerate hdim
  exact LieSubmodule.subset_lieSpan (by simp)

/-- The explicit highest-weight module is irreducible.  Complete reducibility splits any proposed
submodule; the component of the cyclic highest vector in that submodule is again highest, and the
certified common-kernel computation forces it onto the original highest-weight line. -/
theorem irreducible (p : G2NormalForm.Pinning G)
    (hgenerate : LieSubalgebra.lieSpan ℂ G (Set.range p.e ∪ Set.range p.f) = ⊤)
    (hdim : Module.finrank ℂ G = 14) (hsimple : LieAlgebra.IsSimple ℂ G) :
    letI := representationLieRingModule p hgenerate hdim
    letI := representationLieModule p hgenerate hdim
    LieModule.IsIrreducible ℂ G G2Representation.RepSpace := by
  let _ : LieRingModule G G2Representation.RepSpace :=
    representationLieRingModule p hgenerate hdim
  let _ : LieModule ℂ G G2Representation.RepSpace :=
    representationLieModule p hgenerate hdim
  let _ : LieAlgebra.IsSimple ℂ G := hsimple
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  obtain ⟨N', hcompl⟩ :=
    CompleteReducibility.exists_isCompl_of_simple (G := G) N
  have hcomplSub : IsCompl (N : Submodule ℂ G2Representation.RepSpace)
      (N' : Submodule ℂ G2Representation.RepSpace) :=
    LieSubmodule.isCompl_toSubmodule.mpr hcompl
  obtain ⟨n, n', hsum, _⟩ :=
    Submodule.existsUnique_add_of_isCompl hcomplSub
      (G2Representation.basisVector 0)
  have hezero (i : Fin 2) :
      ⁅p.e i, G2Representation.basisVector 0⁆ = 0 := by
    rw [lie_e_eq p hgenerate hdim]
    exact G2Representation.rootOp_e_highest i
  have hhighestN (i : Fin 2) : ⁅p.e i, (n : G2Representation.RepSpace)⁆ = 0 := by
    have hsumzero :
        ⁅p.e i, (n : G2Representation.RepSpace)⁆ +
            ⁅p.e i, (n' : G2Representation.RepSpace)⁆ = 0 := by
      rw [← lie_add, hsum, hezero]
    have hleftN : ⁅p.e i, (n : G2Representation.RepSpace)⁆ ∈ N :=
      N.lie_mem n.property
    have hrightN' : ⁅p.e i, (n' : G2Representation.RepSpace)⁆ ∈ N' :=
      N'.lie_mem n'.property
    have hleftN' : ⁅p.e i, (n : G2Representation.RepSpace)⁆ ∈ N' := by
      rw [eq_neg_of_add_eq_zero_left hsumzero]
      exact N'.neg_mem hrightN'
    have hbotmem := hcompl.disjoint.le_bot ⟨hleftN, hleftN'⟩
    simpa using hbotmem
  have hnform := highest_eq_smul_basisVector_zero p hgenerate hdim
    (n : G2Representation.RepSpace) hhighestN
  by_cases hnzero : (n : G2Representation.RepSpace) = 0
  · have hn'eq : (n' : G2Representation.RepSpace) =
        G2Representation.basisVector 0 := by
      simpa [hnzero] using hsum
    have hvN' : G2Representation.basisVector 0 ∈ N' := by
      rw [← hn'eq]
      exact n'.property
    have hN'top := eq_top_of_basisVector_zero_mem p hgenerate hdim N' hvN'
    have hcomplTop : IsCompl N ⊤ := by simpa [hN'top] using hcompl
    exact (hN (eq_bot_of_isCompl_top hcomplTop)).elim
  · have hcoefficient : ((n : G2Representation.RepSpace) 0) ≠ 0 := by
      intro hzero
      apply hnzero
      rw [hnform, hzero, zero_smul]
    have hvN := N.smul_mem ((n : G2Representation.RepSpace) 0)⁻¹ n.property
    have hrecover : ((n : G2Representation.RepSpace) 0)⁻¹ •
        (n : G2Representation.RepSpace) = G2Representation.basisVector 0 := by
      rw [hnform]
      simp [G2Representation.basisVector, hcoefficient]
    rw [hrecover] at hvN
    exact eq_top_of_basisVector_zero_mem p hgenerate hdim N hvN

end

end Submission.G2HighestWeight
