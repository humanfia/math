import Submission.P2M.Context_4dadcd3661f642ab8af6f3092773a3b3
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

@[simp]
private theorem labelIndex_none {d : ℕ} : labelIndex (d := d) none = Fin.last d :=
  finSuccEquivLast_symm_none

@[simp]
private theorem labelIndex_some {d : ℕ} (i : Fin d) :
    labelIndex (some i) = i.castSucc :=
  finSuccEquivLast_symm_some i

private theorem facetWeightAt_eq_zero_of_missing {d N : ℕ}
    (label : GridVertex d N → CubeLabel d) (s : KuhnSimplex d N)
    {pivot k r : Fin (d + 1)} (hr : r ≠ pivot)
    (hmissing : ∀ j : Fin d, labelIndex (label (s.vertex (k.succAbove j))) ≠ r) :
    facetWeightAt label s pivot k = 0 := by
  obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hr
  apply Matrix.det_eq_zero_of_row_eq_zero r'
  intro j
  simp only [Matrix.submatrix_apply, augmentedMatrixAt]
  rw [Matrix.updateRow_ne]
  · simp [basisMatrix, hr', hmissing j]
  · exact Fin.succAbove_ne _ _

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

private theorem incidencePartner_eq_iff_boundary {n N : ℕ} (a : FacetIncidence n N) :
    incidencePartner a = a ↔
      (a.face = 0 ∧ ¬(a.simplex.base (a.simplex.perm 0)).val + 1 < N) ∨
      (a.face = Fin.last (n + 1) ∧
        ¬0 < (a.simplex.base (a.simplex.perm (Fin.last n))).val) := by
  rcases a with ⟨s, k⟩
  by_cases hzero : k = 0
  · subst k
    by_cases hforward : (s.base (s.perm 0)).val + 1 < N
    · simp [incidencePartner, hforward]
    · simp [incidencePartner, hforward]
  · by_cases hlast : k = Fin.last (n + 1)
    · subst k
      by_cases hbackward : 0 < (s.base (s.perm (Fin.last n))).val
      · simp [incidencePartner, hbackward]
      · simp [incidencePartner, hbackward]
    · constructor
      · intro h
        have hs := congrArg FacetIncidence.simplex h
        simp only [incidencePartner, hzero, hlast] at hs
        exact ((middleNeighbor_ne s k (Fin.pos_iff_ne_zero.2 hzero)
          (Fin.lt_last_iff_ne_last.2 hlast)) hs).elim
      · rintro (h | h)
        · exact (hzero h.1).elim
        · exact (hlast h.1).elim

private theorem distinguishedIncidence_partner_eq {n N : ℕ} {a : FacetIncidence n N}
    (ha : distinguishedIncidence a) : incidencePartner a = a := by
  rw [incidencePartner_eq_iff_boundary]
  exact Or.inr ⟨ha.1, by simp [ha.2.1, ha.2.2]⟩

private theorem upperFacet_coord {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (hupper : ¬(s.base (s.perm 0)).val + 1 < N) (j : Fin (n + 1)) :
    ((s.vertex ((0 : Fin (n + 2)).succAbove j)).coord (s.perm 0)).val = N := by
  simp [KuhnSimplex.vertex]
  omega

private theorem lowerFacet_coord {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (hlower : ¬0 < (s.base (s.perm (Fin.last n))).val) (j : Fin (n + 1)) :
    ((s.vertex ((Fin.last (n + 1)).succAbove j)).coord
      (s.perm (Fin.last n))).val = 0 := by
  have hj : ¬(Fin.last n).val < j.val := not_lt_of_ge (Fin.le_last j)
  simp only [KuhnSimplex.vertex_coord, Equiv.symm_apply_apply,
    Fin.succAbove_last, Fin.val_castSucc, if_neg hj]
  exact Nat.eq_zero_of_not_pos hlower

private theorem upperFacet_weight_eq_zero {n N : ℕ}
    (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (hadm : SpernerAdmissible label) (s : KuhnSimplex (n + 1) N)
    (hupper : ¬(s.base (s.perm 0)).val + 1 < N) :
    facetWeightAt label s (inductionPivot n) 0 = 0 := by
  apply facetWeightAt_eq_zero_of_missing label s (r := labelIndex none)
  · intro hpivot
    have := labelIndex.injective hpivot
    simp at this
  · intro j hlabel
    have hnone : label (s.vertex ((0 : Fin (n + 2)).succAbove j)) = none :=
      labelIndex.injective hlabel
    have hlt := hadm.1 _ hnone (s.perm 0)
    rw [upperFacet_coord s hupper j] at hlt
    omega

private theorem lowerFacet_weight_eq_zero {n N : ℕ}
    (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (hadm : SpernerAdmissible label) (s : KuhnSimplex (n + 1) N)
    (hlower : ¬0 < (s.base (s.perm (Fin.last n))).val)
    (hq : s.perm (Fin.last n) ≠ Fin.last n) :
    facetWeightAt label s (inductionPivot n) (Fin.last (n + 1)) = 0 := by
  let q := s.perm (Fin.last n)
  apply facetWeightAt_eq_zero_of_missing label s (r := labelIndex (some q))
  · simp [inductionPivot, q, hq]
  · intro j hlabel
    have hsome : label (s.vertex ((Fin.last (n + 1)).succAbove j)) = some q :=
      labelIndex.injective hlabel
    have hpos := hadm.2 _ q hsome
    rw [lowerFacet_coord s hlower j] at hpos
    omega

private theorem fixed_incidenceWeight_eq_zero_of_not_distinguished {n N : ℕ}
    (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (hadm : SpernerAdmissible label) (a : FacetIncidence n N)
    (hfixed : incidencePartner a = a) (hnot : ¬distinguishedIncidence a) :
    incidenceWeight label (inductionPivot n) a = 0 := by
  rcases a with ⟨s, k⟩
  rw [incidencePartner_eq_iff_boundary] at hfixed
  rcases hfixed with hupper | hlower
  · have hk : k = 0 := by simpa using hupper.1
    subst k
    exact upperFacet_weight_eq_zero label hadm s hupper.2
  · have hk : k = Fin.last (n + 1) := by simpa using hlower.1
    subst k
    have hq : s.perm (Fin.last n) ≠ Fin.last n := by
      intro hq
      apply hnot
      refine ⟨rfl, hq, ?_⟩
      apply Nat.eq_zero_of_not_pos
      simpa [hq] using hlower.2
    exact lowerFacet_weight_eq_zero label hadm s hlower.2 hq

end SpernerParity

end Topology.JordanBrouwer

open Topology.JordanBrouwer Topology.JordanBrouwer.SpernerParity

theorem _root_.P2M_Sol_2ac97f68fba74f41a70166b19cf19166.solution {n N : ℕ}
    (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (hadm : SpernerAdmissible label) :
    ∑ a ∈ Finset.univ.filter (fun a : FacetIncidence n N => incidencePartner a = a),
        incidenceWeight label (inductionPivot n) a =
      ∑ a ∈ Finset.univ.filter (fun a : FacetIncidence n N => distinguishedIncidence a),
        incidenceWeight label (inductionPivot n) a := by
  classical
  symm
  apply Finset.sum_subset
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact distinguishedIncidence_partner_eq ha
  · intro a hafixed hadist
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hafixed hadist
    exact fixed_incidenceWeight_eq_zero_of_not_distinguished label hadm a hafixed hadist

