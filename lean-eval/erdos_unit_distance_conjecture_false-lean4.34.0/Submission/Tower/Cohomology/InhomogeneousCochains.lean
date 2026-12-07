/-
Adapted from `logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/Cohomology/InhomogContsCochains.lean`.

This is a concrete continuous inhomogeneous-cochain model.  It is independent
of the continuous-cohomology functor refactor between Mathlib 4.29 and 4.33
and will be connected explicitly to the pinned homogeneous model.
-/

import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Algebra.Ring.Basic

set_option linter.unusedSectionVars false

namespace Submission.Tower.InhomogeneousCochains

open scoped BigOperators
open ContinuousMap

variable (p : ℕ) [Fact p.Prime]
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def Cochain (n : ℕ) : Type := C(Fin n → G, ZMod p)

namespace Cochain

instance (n : ℕ) : AddCommGroup (Cochain p G n) :=
  inferInstanceAs (AddCommGroup C(Fin n → G, ZMod p))
instance (n : ℕ) : Module (ZMod p) (Cochain p G n) :=
  inferInstanceAs (Module (ZMod p) C(Fin n → G, ZMod p))
instance (n : ℕ) : FunLike (Cochain p G n) (Fin n → G) (ZMod p) :=
  inferInstanceAs (FunLike C(Fin n → G, ZMod p) (Fin n → G) (ZMod p))

omit [Fact p.Prime] [Group G] [IsTopologicalGroup G] in
@[ext]
theorem ext {n : ℕ} {f g : Cochain p G n} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

end Cochain

namespace dAux

variable {p G}

def toFun (n : ℕ) (f : Cochain p G n) : (Fin (n + 1) → G) → ZMod p :=
  fun g =>
    f (fun i => g i.succ) +
      (Finset.univ : Finset (Fin (n + 1))).sum
        (fun j =>
          (-1 : ZMod p) ^ ((j : ℕ) + 1) •
            f (Fin.contractNth j (· * ·) g))

theorem continuous_contractNth (n : ℕ) (j : Fin (n + 1)) :
    Continuous (fun g : Fin (n + 1) → G =>
      Fin.contractNth j (· * ·) g) := by
  classical
  refine continuous_pi ?_
  intro k
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · have hk : (fun g : Fin (n + 1) → G =>
        Fin.contractNth j (· * ·) g k) =
        fun g => g (Fin.castSucc k) := by
      funext g
      exact Fin.contractNth_apply_of_lt j (· * ·) g k h
    rw [hk]
    exact continuous_apply (i := Fin.castSucc k)
  · have hk : (fun g : Fin (n + 1) → G =>
        Fin.contractNth j (· * ·) g k) =
        fun g => g (Fin.castSucc k) * g k.succ := by
      funext g
      exact Fin.contractNth_apply_of_eq j (· * ·) g k h
    rw [hk]
    exact (continuous_apply (i := Fin.castSucc k)).mul
      (continuous_apply (i := k.succ))
  · have hk : (fun g : Fin (n + 1) → G =>
        Fin.contractNth j (· * ·) g k) = fun g => g k.succ := by
      funext g
      exact Fin.contractNth_apply_of_gt j (· * ·) g k h
    rw [hk]
    exact continuous_apply (i := k.succ)

omit [Fact p.Prime] in
theorem continuous_toFun (n : ℕ) (f : Cochain p G n) :
    Continuous (toFun n f) := by
  have hzero : Continuous fun g : Fin (n + 1) → G =>
      f (fun i => g i.succ) :=
    f.continuous.comp (Pi.continuous_precomp fun i : Fin n => i.succ)
  have hterm : ∀ j : Fin (n + 1),
      Continuous fun g : Fin (n + 1) → G =>
        (-1 : ZMod p) ^ ((j : ℕ) + 1) •
          f (Fin.contractNth j (· * ·) g) := by
    intro j
    change Continuous
      ((fun _ : Fin (n + 1) → G =>
          ((-1 : ZMod p) ^ ((j : ℕ) + 1))) *
        fun g => f (Fin.contractNth j (· * ·) g))
    exact continuous_const.mul
      (f.continuous.comp (continuous_contractNth n j))
  have hsum : Continuous fun g : Fin (n + 1) → G =>
      (Finset.univ : Finset (Fin (n + 1))).sum
        (fun j =>
          (-1 : ZMod p) ^ ((j : ℕ) + 1) •
            f (Fin.contractNth j (· * ·) g)) := by
    simpa [Finset.sum_apply] using
      (continuous_finsetSum (Finset.univ : Finset (Fin (n + 1)))
        fun j _ => hterm j)
  change Continuous
    ((fun g : Fin (n + 1) → G => f (fun i => g i.succ)) +
      fun g =>
        (Finset.univ : Finset (Fin (n + 1))).sum
          (fun j =>
            (-1 : ZMod p) ^ ((j : ℕ) + 1) •
              f (Fin.contractNth j (· * ·) g)))
  exact hzero.add hsum

end dAux

def d (n : ℕ) : Cochain p G n →ₗ[ZMod p] Cochain p G (n + 1) where
  toFun f :=
    { toFun := dAux.toFun n f
      continuous_toFun := dAux.continuous_toFun n f }
  map_add' f g := by
    ext x
    change
      (f + g) (fun i => x i.succ) +
        (Finset.univ : Finset (Fin (n + 1))).sum
          (fun j : Fin (n + 1) =>
            (-1 : ZMod p) ^ ((j : ℕ) + 1) •
              (f + g) (Fin.contractNth j (· * ·) x)) =
        (f (fun i => x i.succ) +
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                (-1 : ZMod p) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) x))) +
          (g (fun i => x i.succ) +
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                (-1 : ZMod p) ^ ((j : ℕ) + 1) •
                  g (Fin.contractNth j (· * ·) x)))
    have hsum :
        (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              (-1 : ZMod p) ^ ((j : ℕ) + 1) •
                (f + g) (Fin.contractNth j (· * ·) x)) =
          (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              ((-1 : ZMod p) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) x) +
                (-1 : ZMod p) ^ ((j : ℕ) + 1) •
                  g (Fin.contractNth j (· * ·) x))) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [show (f + g) (Fin.contractNth j (· * ·) x) =
          f (Fin.contractNth j (· * ·) x) +
            g (Fin.contractNth j (· * ·) x) from rfl, smul_add]
    have hshift : (f + g) (fun i => x i.succ) =
        f (fun i => x i.succ) + g (fun i => x i.succ) := rfl
    rw [hshift, hsum, Finset.sum_add_distrib]
    abel
  map_smul' r f := by
    ext x
    change
      (r • f) (fun i => x i.succ) +
        (Finset.univ : Finset (Fin (n + 1))).sum
          (fun j : Fin (n + 1) =>
            (-1 : ZMod p) ^ ((j : ℕ) + 1) •
              (r • f) (Fin.contractNth j (· * ·) x)) =
        r •
          (f (fun i => x i.succ) +
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                (-1 : ZMod p) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) x)))
    have hsum :
        (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              (-1 : ZMod p) ^ ((j : ℕ) + 1) •
                (r • f (Fin.contractNth j (· * ·) x))) =
          r •
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                (-1 : ZMod p) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) x)) := by
      calc
        _ = (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                r • (((-1 : ZMod p) ^ ((j : ℕ) + 1)) •
                  f (Fin.contractNth j (· * ·) x))) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [smul_smul, smul_smul, mul_comm]
        _ = r •
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                (-1 : ZMod p) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) x)) := by
            rw [Finset.smul_sum]
    have hshift : (r • f) (fun i => x i.succ) =
        r • f (fun i => x i.succ) := rfl
    rw [hshift]
    calc
      r • f (fun i => x i.succ) +
          (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              (-1 : ZMod p) ^ ((j : ℕ) + 1) •
                (r • f) (Fin.contractNth j (· * ·) x)) =
        r • f (fun i => x i.succ) +
          (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              (-1 : ZMod p) ^ ((j : ℕ) + 1) •
                (r • f (Fin.contractNth j (· * ·) x))) := by
          congr 1
      _ = r • f (fun i => x i.succ) +
          r • (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              (-1 : ZMod p) ^ ((j : ℕ) + 1) •
                f (Fin.contractNth j (· * ·) x)) := by rw [hsum]
      _ = r •
          (f (fun i => x i.succ) +
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                (-1 : ZMod p) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) x))) := by rw [← smul_add]

@[simp]
theorem d_apply (n : ℕ) (f : Cochain p G n) (g : Fin (n + 1) → G) :
    d p G n f g = dAux.toFun n f g := rfl

theorem d_apply_eq_inhomogeneousCochains_d
    (n : ℕ) (f : Cochain p G n) (g : Fin (n + 1) → G) :
    d p G n f g =
      (_root_.inhomogeneousCochains.d
        (_root_.Rep.trivial (ZMod p) G (ZMod p)) n f) g := rfl

theorem d_comp_d (n : ℕ) : (d p G (n + 1)).comp (d p G n) = 0 := by
  classical
  let A := _root_.Rep.trivial (ZMod p) G (ZMod p)
  refine LinearMap.ext fun f => ?_
  refine Cochain.ext _ _ fun g => ?_
  change d p G (n + 1) (d p G n f) g = 0
  rw [d_apply_eq_inhomogeneousCochains_d p G (n + 1) (d p G n f) g]
  have hf : d p G n f = _root_.inhomogeneousCochains.d A n f := by
    funext x
    exact d_apply_eq_inhomogeneousCochains_d p G n f x
  rw [hf]
  have hcochain := congrArg (fun φ => φ.hom f)
    (groupCohomology.inhomogeneousCochains.d_comp_d (A := A) (n := n))
  have hcochain' :
      (_root_.inhomogeneousCochains.d A (n + 1)).hom
          ((_root_.inhomogeneousCochains.d A n).hom f) =
        (0 : (Fin (n + 2) → G) → ZMod p) := by
    simpa [ModuleCat.hom_comp] using hcochain
  have heval := congrArg (fun c => c g) hcochain'
  simpa only [A, ContinuousMap.coe_zero, Pi.zero_apply,
    ZeroMemClass.coe_zero] using heval

noncomputable def complex : CochainComplex (ModuleCat (ZMod p)) ℕ :=
  CochainComplex.of
    (fun n => ModuleCat.of (ZMod p) (Cochain p G n))
    (fun n => ModuleCat.ofHom (d p G n))
    (fun n => by
      apply ModuleCat.hom_ext
      change (d p G (n + 1)).comp (d p G n) = 0
      exact d_comp_d p G n)

@[simp]
theorem complex_X (n : ℕ) :
    (complex p G).X n = ModuleCat.of (ZMod p) (Cochain p G n) := rfl

end Submission.Tower.InhomogeneousCochains
