import Mathlib

namespace Topology.JordanBrouwer

structure GridVertex (d N : ℕ) where
  coord : Fin d → Fin (N + 1)
deriving DecidableEq, Fintype

namespace GridVertex

noncomputable def point {d N : ℕ} (_hN : 0 < N) (v : GridVertex d N) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (v.coord i : ℝ) / N

end GridVertex

structure KuhnSimplex (d N : ℕ) where
  base : Fin d → Fin N
  perm : Equiv.Perm (Fin d)
deriving DecidableEq, Fintype

namespace KuhnSimplex

def vertex {d N : ℕ} (s : KuhnSimplex d N) (k : Fin (d + 1)) : GridVertex d N where
  coord i := by
    by_cases h : (s.perm.symm i).val < k.val
    · exact ⟨(s.base i).val + 1, by omega⟩
    · exact ⟨(s.base i).val, by omega⟩

end KuhnSimplex

abbrev CubeLabel (d : ℕ) := Option (Fin d)

namespace CubeLabel

def castSucc {d : ℕ} : CubeLabel d → CubeLabel (d + 1) :=
  Option.map Fin.castSucc

end CubeLabel

def SpernerAdmissible {d N : ℕ} (label : GridVertex d N → CubeLabel d) : Prop :=
  (∀ v, label v = none → ∀ i, (v.coord i).val < N) ∧
    ∀ v i, label v = some i → 0 < (v.coord i).val

def FullyLabeled {d N : ℕ} (label : GridVertex d N → CubeLabel d)
    (s : KuhnSimplex d N) : Prop :=
  Function.Surjective fun k : Fin (d + 1) => label (s.vertex k)

instance {d N : ℕ} (label : GridVertex d N → CubeLabel d) (s : KuhnSimplex d N) :
    Decidable (FullyLabeled label s) := by
  unfold FullyLabeled
  infer_instance

namespace SpernerParity

open Matrix

def labelIndex {d : ℕ} : CubeLabel d ≃ Fin (d + 1) :=
  finSuccEquivLast.symm

def basisMatrix {d N : ℕ} (label : GridVertex d N → CubeLabel d)
    (s : KuhnSimplex d N) : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2) :=
  fun r k => if labelIndex (label (s.vertex k)) = r then 1 else 0

def augmentedMatrixAt {d N : ℕ} (label : GridVertex d N → CubeLabel d)
    (s : KuhnSimplex d N) (pivot : Fin (d + 1)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2) :=
  (basisMatrix label s).updateRow pivot (fun _ => 1)

def augmentedMatrix {d N : ℕ} (label : GridVertex d N → CubeLabel d)
    (s : KuhnSimplex d N) : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod 2) :=
  augmentedMatrixAt label s (Fin.last d)

def facetWeightAt {d N : ℕ} (label : GridVertex d N → CubeLabel d)
    (s : KuhnSimplex d N) (pivot k : Fin (d + 1)) : ZMod 2 :=
  ((augmentedMatrixAt label s pivot).submatrix pivot.succAbove k.succAbove).det

end SpernerParity

end Topology.JordanBrouwer
