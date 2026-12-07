import Submission.P2M.Context_961e54cccfae495cae22fda250c02c28
import Submission.Definitions.Def_Topology_JordanBrouwer_SpernerIncidence
                                                              

namespace Topology.JordanBrouwer

namespace GridVertex

@[ext]
private theorem ext {d N : ℕ} {v w : GridVertex d N}
    (h : ∀ i, v.coord i = w.coord i) : v = w := by
  cases v
  cases w
  simp only at h
  simp [funext h]

end GridVertex

namespace KuhnSimplex

@[simp]
private theorem vertex_coord {d N : ℕ} (s : KuhnSimplex d N) (k : Fin (d + 1)) (i : Fin d) :
    (s.vertex k).coord i =
      if (s.perm.symm i).val < k.val then
        ⟨(s.base i).val + 1, by omega⟩
      else
        ⟨(s.base i).val, by omega⟩ := by
  simp [vertex]

end KuhnSimplex

namespace CubeLabel

end CubeLabel

namespace SpernerParity

open Matrix

private theorem facetWeightAt_congr {d N : ℕ} (label : GridVertex d N → CubeLabel d)
    {s t : KuhnSimplex d N} {pivot k l : Fin (d + 1)}
    (h : ∀ j : Fin d, s.vertex (k.succAbove j) = t.vertex (l.succAbove j)) :
    facetWeightAt label s pivot k = facetWeightAt label t pivot l := by
  apply congrArg Matrix.det
  ext r j
  simp [augmentedMatrixAt, basisMatrix, h j]

end SpernerParity

end Topology.JordanBrouwer
namespace Topology.JordanBrouwer

namespace SpernerParity

private theorem kuhnSimplex_ext {d N : ℕ} {s t : KuhnSimplex d N}
    (hbase : s.base = t.base) (hperm : s.perm = t.perm) : s = t := by
  cases s
  cases t
  cases hbase
  cases hperm
  rfl

private theorem forwardNeighbor_facet {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (h : (s.base (s.perm 0)).val + 1 < N) (j : Fin (n + 1)) :
    s.vertex ((0 : Fin (n + 2)).succAbove j) =
      (forwardNeighbor s h).vertex ((Fin.last (n + 1)).succAbove j) := by
  ext i
  simp only [KuhnSimplex.vertex_coord]
  by_cases hp : s.perm.symm i = 0
  · have hi : i = s.perm 0 := by
      calc
        i = s.perm (s.perm.symm i) := (s.perm.apply_symm_apply i).symm
        _ = s.perm 0 := congrArg s.perm hp
    subst i
    simp [forwardNeighbor]
    simp [show ¬n < j.val by omega]
  · have hi : i ≠ s.perm 0 := by
      intro hi
      apply hp
      simp [hi]
    simp only [forwardNeighbor, Equiv.symm_trans_apply, Function.update_of_ne hi,
      finRotate_symm_apply, Fin.val_sub_one_of_ne_zero hp, Fin.succAbove_zero,
      Fin.val_succ, Fin.succAbove_last, Fin.val_castSucc]
    have hpval : 0 < (s.perm.symm i).val := Fin.pos_iff_ne_zero.2 hp
    have hcond : (s.perm.symm i).val < j.val + 1 ↔
        (s.perm.symm i).val - 1 < j.val := by omega
    simp only [hcond]

private theorem backwardNeighbor_facet {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (h : 0 < (s.base (s.perm (Fin.last n))).val) (j : Fin (n + 1)) :
    s.vertex ((Fin.last (n + 1)).succAbove j) =
      (backwardNeighbor s h).vertex ((0 : Fin (n + 2)).succAbove j) := by
  ext i
  simp only [KuhnSimplex.vertex_coord]
  by_cases hp : s.perm.symm i = Fin.last n
  · have hi : i = s.perm (Fin.last n) := by
      calc
        i = s.perm (s.perm.symm i) := (s.perm.apply_symm_apply i).symm
        _ = s.perm (Fin.last n) := congrArg s.perm hp
    subst i
    simp [backwardNeighbor]
    simp only [if_neg (show ¬n < j.val by omega)]
    change (s.base (s.perm (Fin.last n))).val =
      (s.base (s.perm (Fin.last n))).val - 1 + 1
    omega
  · have hi : i ≠ s.perm (Fin.last n) := by
      intro hi
      apply hp
      simp [hi]
    have hplast : s.perm.symm i < Fin.last n := Fin.lt_last_iff_ne_last.2 hp
    simp only [backwardNeighbor, Equiv.symm_trans_apply, Equiv.symm_symm_apply,
      Function.update_of_ne hi, finRotate_apply, Fin.val_add_one_of_lt hplast,
      Fin.succAbove_last, Fin.val_castSucc, Fin.succAbove_zero, Fin.val_succ]
    split <;> split <;> omega

private theorem middleNeighbor_facet {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (k : Fin (n + 2)) (hk0 : 0 < k.val) (hktop : k.val < n + 1)
    (j : Fin (n + 1)) :
    s.vertex (k.succAbove j) = (middleNeighbor s k hk0 hktop).vertex (k.succAbove j) := by
  ext i
  simp only [KuhnSimplex.vertex_coord]
  let a : Fin (n + 1) := ⟨k.val - 1, by omega⟩
  let b : Fin (n + 1) := ⟨k.val, hktop⟩
  have hab : a ≠ b := by
    intro hab
    have := congrArg Fin.val hab
    simp [a, b] at this
    omega
  have hface : k.succAbove j ≠ k := Fin.succAbove_ne _ _
  by_cases ha : s.perm.symm i = a
  · simp [middleNeighbor, a, ha]
    split <;> split <;> omega
  · by_cases hb : s.perm.symm i = b
    · simp [middleNeighbor, b, hb]
      split <;> split <;> omega
    · simp [middleNeighbor, a, b, ha, hb, Equiv.swap_apply_def]

private theorem forwardNeighbor_canBackward {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (h : (s.base (s.perm 0)).val + 1 < N) :
    0 < ((forwardNeighbor s h).base
      ((forwardNeighbor s h).perm (Fin.last n))).val := by
  simp [forwardNeighbor]

private theorem backwardNeighbor_canForward {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (h : 0 < (s.base (s.perm (Fin.last n))).val) :
    ((backwardNeighbor s h).base ((backwardNeighbor s h).perm 0)).val + 1 < N := by
  have hrotate : (finRotate (n + 1)).symm 0 = Fin.last n := by
    apply (finRotate (n + 1)).injective
    simp
  simp [backwardNeighbor, hrotate]
  omega

private theorem backward_forwardNeighbor {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (h : (s.base (s.perm 0)).val + 1 < N) :
    backwardNeighbor (forwardNeighbor s h) (forwardNeighbor_canBackward s h) = s := by
  apply kuhnSimplex_ext
  · funext i
    by_cases hi : i = s.perm 0
    · subst i
      apply Fin.ext
      simp [backwardNeighbor, forwardNeighbor]
    · simp [backwardNeighbor, forwardNeighbor]
  · ext i
    simp [backwardNeighbor, forwardNeighbor]

private theorem forward_backwardNeighbor {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (h : 0 < (s.base (s.perm (Fin.last n))).val) :
    forwardNeighbor (backwardNeighbor s h) (backwardNeighbor_canForward s h) = s := by
  have hrotate : (finRotate (n + 1)).symm 0 = Fin.last n := by
    apply (finRotate (n + 1)).injective
    simp
  apply kuhnSimplex_ext
  · funext i
    by_cases hi : i = s.perm (Fin.last n)
    · subst i
      apply Fin.ext
      simp [backwardNeighbor, forwardNeighbor, hrotate]
      omega
    · simp [backwardNeighbor, forwardNeighbor, hrotate]
      rw [Function.update_of_ne hi]
  · ext i
    simp [backwardNeighbor, forwardNeighbor, hrotate]

private theorem middleNeighbor_involution {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (k : Fin (n + 2)) (hk0 : 0 < k.val) (hktop : k.val < n + 1) :
    middleNeighbor (middleNeighbor s k hk0 hktop) k hk0 hktop = s := by
  apply kuhnSimplex_ext
  · rfl
  · ext i
    simp [middleNeighbor]

private theorem middleNeighbor_ne {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (k : Fin (n + 2)) (hk0 : 0 < k.val) (hktop : k.val < n + 1) :
    middleNeighbor s k hk0 hktop ≠ s := by
  let a : Fin (n + 1) := ⟨k.val - 1, by omega⟩
  let b : Fin (n + 1) := ⟨k.val, hktop⟩
  have hab : a ≠ b := by
    intro hab
    have := congrArg Fin.val hab
    simp [a, b] at this
    omega
  intro hs
  have hp := congrArg (fun t : KuhnSimplex (n + 1) N => t.perm a) hs
  simp [middleNeighbor, a] at hp
  exact hab (Fin.ext hp.symm)

private theorem incidencePartner_involution {n N : ℕ} (a : FacetIncidence n N) :
    incidencePartner (incidencePartner a) = a := by
  rcases a with ⟨s, k⟩
  by_cases hzero : k = 0
  · subst k
    by_cases hforward : (s.base (s.perm 0)).val + 1 < N
    · simp [incidencePartner, hforward, forwardNeighbor_canBackward,
        backward_forwardNeighbor]
    · simp [incidencePartner, hforward]
  · by_cases hlast : k = Fin.last (n + 1)
    · subst k
      by_cases hbackward : 0 < (s.base (s.perm (Fin.last n))).val
      · simp [incidencePartner, hbackward, backwardNeighbor_canForward,
          forward_backwardNeighbor]
      · simp [incidencePartner, hbackward]
    · simp [incidencePartner, hzero, hlast]
      exact middleNeighbor_involution s k (Fin.pos_iff_ne_zero.2 hzero)
        (Fin.lt_last_iff_ne_last.2 hlast)

private theorem incidencePartner_weight {n N : ℕ} (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (pivot : Fin (n + 2)) (a : FacetIncidence n N) :
    facetWeightAt label (incidencePartner a).simplex pivot (incidencePartner a).face =
      facetWeightAt label a.simplex pivot a.face := by
  rcases a with ⟨s, k⟩
  by_cases hzero : k = 0
  · subst k
    by_cases hforward : (s.base (s.perm 0)).val + 1 < N
    · simp only [incidencePartner, hforward]
      exact (facetWeightAt_congr label (forwardNeighbor_facet s hforward)).symm
    · simp [incidencePartner, hforward]
  · by_cases hlast : k = Fin.last (n + 1)
    · subst k
      by_cases hbackward : 0 < (s.base (s.perm (Fin.last n))).val
      · have hlast0 : (Fin.last (n + 1) : Fin (n + 2)) ≠ 0 :=
          Fin.ne_of_gt (Fin.last_pos)
        simp only [incidencePartner, hbackward, hlast0]
        exact (facetWeightAt_congr label (backwardNeighbor_facet s hbackward)).symm
      · simp [incidencePartner, hbackward]
    · simp only [incidencePartner, hzero, hlast]
      exact (facetWeightAt_congr label
        (middleNeighbor_facet s k (Fin.pos_iff_ne_zero.2 hzero)
          (Fin.lt_last_iff_ne_last.2 hlast))).symm

private theorem sum_internalIncidences {n N : ℕ}
    (label : GridVertex (n + 1) N → CubeLabel (n + 1)) (pivot : Fin (n + 2)) :
    ∑ a ∈ internalIncidences n N, incidenceWeight label pivot a = 0 := by
  classical
  apply Finset.sum_involution (fun a _ => incidencePartner a)
  · intro a _
    rw [incidenceWeight, incidenceWeight, incidencePartner_weight]
    exact CharTwo.add_self_eq_zero _
  · intro a ha _
    exact (Finset.mem_filter.1 ha).2
  · intro a ha
    simp only [internalIncidences, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne := (Finset.mem_filter.1 ha).2
    simpa [incidencePartner_involution] using hne.symm
  · intro a _
    exact incidencePartner_involution a

end SpernerParity

end Topology.JordanBrouwer

open Topology.JordanBrouwer Topology.JordanBrouwer.SpernerParity

theorem _root_.P2M_Sol_110d4acc19c045d1b1754c23ce0debc3.solution {n N : ℕ}
    (label : GridVertex (n + 1) N → CubeLabel (n + 1)) (pivot : Fin (n + 2)) :
    ∑ a, incidenceWeight label pivot a =
      ∑ a ∈ Finset.univ.filter (fun a : FacetIncidence n N => incidencePartner a = a),
        incidenceWeight label pivot a := by
  classical
  calc
    ∑ a, incidenceWeight label pivot a =
        (∑ a ∈ internalIncidences n N, incidenceWeight label pivot a) +
          ∑ a ∈ Finset.univ.filter
            (fun a : FacetIncidence n N => ¬incidencePartner a ≠ a),
            incidenceWeight label pivot a := by
      symm
      exact Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun a : FacetIncidence n N => incidencePartner a ≠ a)
        (incidenceWeight label pivot)
    _ = ∑ a ∈ Finset.univ.filter
          (fun a : FacetIncidence n N => incidencePartner a = a),
          incidenceWeight label pivot a := by
      rw [sum_internalIncidences, zero_add]
      congr 2
      ext a
      simp

