import Submission.Definitions.Def_Topology_JordanBrouwer_SpernerGrid

namespace Topology.JordanBrouwer

namespace SpernerParity

def forwardNeighbor {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (h : (s.base (s.perm 0)).val + 1 < N) : KuhnSimplex (n + 1) N where
  base := Function.update s.base (s.perm 0) ⟨(s.base (s.perm 0)).val + 1, h⟩
  perm := (finRotate (n + 1)).trans s.perm

def backwardNeighbor {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (h : 0 < (s.base (s.perm (Fin.last n))).val) : KuhnSimplex (n + 1) N where
  base := Function.update s.base (s.perm (Fin.last n))
    ⟨(s.base (s.perm (Fin.last n))).val - 1, by omega⟩
  perm := (finRotate (n + 1)).symm.trans s.perm

def middleNeighbor {n N : ℕ} (s : KuhnSimplex (n + 1) N)
    (k : Fin (n + 2)) (hk0 : 0 < k.val) (hktop : k.val < n + 1) :
    KuhnSimplex (n + 1) N where
  base := s.base
  perm := (Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, hktop⟩).trans s.perm

structure FacetIncidence (n N : ℕ) where
  simplex : KuhnSimplex (n + 1) N
  face : Fin (n + 2)
deriving DecidableEq, Fintype

def incidencePartner {n N : ℕ} (a : FacetIncidence n N) : FacetIncidence n N :=
  if hzero : a.face = 0 then
    if hforward : (a.simplex.base (a.simplex.perm 0)).val + 1 < N then
      ⟨forwardNeighbor a.simplex hforward, Fin.last (n + 1)⟩
    else
      a
  else if hlast : a.face = Fin.last (n + 1) then
    if hbackward : 0 < (a.simplex.base (a.simplex.perm (Fin.last n))).val then
      ⟨backwardNeighbor a.simplex hbackward, 0⟩
    else
      a
  else
    ⟨middleNeighbor a.simplex a.face (Fin.pos_iff_ne_zero.2 hzero)
      (Fin.lt_last_iff_ne_last.2 hlast), a.face⟩

def incidenceWeight {n N : ℕ} (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (pivot : Fin (n + 2)) (a : FacetIncidence n N) : ZMod 2 :=
  facetWeightAt label a.simplex pivot a.face

def internalIncidences (n N : ℕ) : Finset (FacetIncidence n N) :=
  Finset.univ.filter fun a => incidencePartner a ≠ a

def distinguishedIncidence {n N : ℕ} (a : FacetIncidence n N) : Prop :=
  a.face = Fin.last (n + 1) ∧
    a.simplex.perm (Fin.last n) = Fin.last n ∧
      (a.simplex.base (Fin.last n)).val = 0

instance {n N : ℕ} (a : FacetIncidence n N) : Decidable (distinguishedIncidence a) :=
  by
    unfold distinguishedIncidence
    infer_instance

def inductionPivot (n : ℕ) : Fin (n + 2) :=
  labelIndex (some (Fin.last n))

end SpernerParity

end Topology.JordanBrouwer
