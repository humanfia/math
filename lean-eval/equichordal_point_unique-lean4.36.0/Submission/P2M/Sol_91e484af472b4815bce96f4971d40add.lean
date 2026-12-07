import Submission.P2M.Context_3878a822bf354a3aa2979068baa2b5be
import Submission.Definitions.Def_Topology_JordanBrouwer_SpernerGrid
                                                         

namespace Topology.JordanBrouwer

namespace GridVertex

end GridVertex

namespace KuhnSimplex

end KuhnSimplex

namespace CubeLabel

end CubeLabel

namespace SpernerParity

open Matrix

private theorem sum_basisMatrix_column {d N : ℕ} (label : GridVertex d N → CubeLabel d)
    (s : KuhnSimplex d N) (k : Fin (d + 1)) :
    ∑ r, basisMatrix label s r k = 1 := by
  simp [basisMatrix]

private theorem det_augmentedMatrixAt_eq_det_basisMatrix {d N : ℕ}
    (label : GridVertex d N → CubeLabel d) (s : KuhnSimplex d N)
    (pivot : Fin (d + 1)) :
    (augmentedMatrixAt label s pivot).det = (basisMatrix label s).det := by
  have hrow : (fun _ : Fin (d + 1) => (1 : ZMod 2)) =
      ∑ r, (1 : ZMod 2) • basisMatrix label s r := by
    funext k
    simp only [one_smul]
    exact (sum_basisMatrix_column label s k).symm.trans
      (Finset.sum_apply k Finset.univ
        (fun r : Fin (d + 1) => fun j : Fin (d + 1) => basisMatrix label s r j)).symm
  rw [augmentedMatrixAt, hrow, Matrix.det_updateRow_sum]
  simp

private theorem det_augmentedMatrix_eq_det_basisMatrix {d N : ℕ}
    (label : GridVertex d N → CubeLabel d) (s : KuhnSimplex d N) :
    (augmentedMatrix label s).det = (basisMatrix label s).det := by
  exact det_augmentedMatrixAt_eq_det_basisMatrix label s (Fin.last d)

private theorem det_basisMatrix {d N : ℕ} (label : GridVertex d N → CubeLabel d)
    (s : KuhnSimplex d N) :
    (basisMatrix label s).det =
      if Function.Surjective (fun k : Fin (d + 1) => labelIndex (label (s.vertex k)))
      then 1 else 0 := by
  classical
  let g : Fin (d + 1) → Fin (d + 1) :=
    fun k => labelIndex (label (s.vertex k))
  by_cases hg : Function.Surjective g
  · rw [if_pos hg]
    have hi : Function.Injective g := (Finite.injective_iff_surjective).2 hg
    let e : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective g ⟨hi, hg⟩
    have hmatrix : basisMatrix label s = Equiv.Perm.permMatrix (ZMod 2) e.symm := by
      ext r k
      simp only [basisMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
      change (if g k = r then (1 : ZMod 2) else 0) =
        (if e.symm r = k then 1 else 0)
      have hcond : g k = r ↔ e.symm r = k := by
        change e k = r ↔ e.symm r = k
        rw [e.apply_eq_iff_eq_symm_apply, eq_comm]
      simp only [hcond]
    rw [hmatrix, Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hsign | hsign
    · simp [hsign]
    · simp [hsign]
  · rw [if_neg hg]
    have hni : ¬Function.Injective g := by
      intro hi
      exact hg ((Finite.injective_iff_surjective).1 hi)
    obtain ⟨k, l, hkl, hne⟩ := Function.not_injective_iff.mp hni
    apply Matrix.det_zero_of_column_eq hne
    intro r
    simp [basisMatrix, g, hkl]

private theorem surjective_labelIndex_iff {d N : ℕ} (label : GridVertex d N → CubeLabel d)
    (s : KuhnSimplex d N) :
    Function.Surjective (fun k : Fin (d + 1) => labelIndex (label (s.vertex k))) ↔
      FullyLabeled label s := by
  constructor
  · intro h l
    obtain ⟨k, hk⟩ := h (labelIndex l)
    exact ⟨k, labelIndex.injective hk⟩
  · intro h r
    obtain ⟨k, hk⟩ := h (labelIndex.symm r)
    exact ⟨k, by simpa using congrArg labelIndex hk⟩

end SpernerParity

end Topology.JordanBrouwer

open Topology.JordanBrouwer Topology.JordanBrouwer.SpernerParity

theorem _root_.P2M_Sol_91e484af472b4815bce96f4971d40add.solution {d N : ℕ} (label : GridVertex d N → CubeLabel d)
    (s : KuhnSimplex d N) :
    (augmentedMatrix label s).det = if FullyLabeled label s then 1 else 0 := by
  classical
  rw [det_augmentedMatrix_eq_det_basisMatrix, det_basisMatrix]
  simp only [surjective_labelIndex_iff]

