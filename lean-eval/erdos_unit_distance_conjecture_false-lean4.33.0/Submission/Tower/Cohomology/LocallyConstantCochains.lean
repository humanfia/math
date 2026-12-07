import Submission.Tower.Cohomology.InhomogeneousCochains
import Mathlib.Topology.ContinuousMap.LocallyConstant

/-!
# Inhomogeneous cochains with a discrete coefficient module

For an arbitrary additive coefficient group, continuous cochains with the
discrete coefficient topology are represented intrinsically as locally
constant functions.  This avoids changing the ambient topology on `ℚ` when
forming the coefficient sequence `0 -> ℤ -> ℚ -> ℚ/ℤ -> 0`.
-/

set_option linter.unusedSectionVars false

namespace Submission.Tower.LocallyConstantCochains

open CategoryTheory
open scoped BigOperators

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Type) [AddCommGroup A]

/-- Locally constant inhomogeneous `n`-cochains. -/
abbrev Cochain (n : ℕ) : Type := LocallyConstant (Fin n → G) A

namespace Cochain

instance (n : ℕ) : AddCommGroup (Cochain G A n) := inferInstance

instance (n : ℕ) : Module ℤ (Cochain G A n) := inferInstance

instance (n : ℕ) : FunLike (Cochain G A n) (Fin n → G) A := inferInstance

@[ext]
theorem ext {n : ℕ} {f g : Cochain G A n} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

end Cochain

namespace dAux

variable {G A}

def toFun (n : ℕ) (f : Cochain G A n) : (Fin (n + 1) → G) → A :=
  fun g =>
    f (fun i => g i.succ) +
      (Finset.univ : Finset (Fin (n + 1))).sum
        (fun j =>
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            f (Fin.contractNth j (· * ·) g))

theorem locallyConstant_toFun (n : ℕ) (f : Cochain G A n) :
    IsLocallyConstant (toFun n f) := by
  classical
  have hzero : IsLocallyConstant fun g : Fin (n + 1) → G =>
      f (fun i => g i.succ) :=
    f.isLocallyConstant.comp_continuous
      (Pi.continuous_precomp fun i : Fin n => i.succ)
  have hterm : ∀ j : Fin (n + 1),
      IsLocallyConstant fun g : Fin (n + 1) → G =>
        (-1 : ℤ) ^ ((j : ℕ) + 1) •
          f (Fin.contractNth j (· * ·) g) := by
    intro j
    exact
      (f.isLocallyConstant.comp_continuous
        (InhomogeneousCochains.dAux.continuous_contractNth n j)).comp
          (fun a => (-1 : ℤ) ^ ((j : ℕ) + 1) • a)
  have hsum_aux : ∀ s : Finset (Fin (n + 1)),
      IsLocallyConstant fun g : Fin (n + 1) → G =>
        s.sum fun j =>
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            f (Fin.contractNth j (· * ·) g) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have heq :
            (fun g : Fin (n + 1) → G =>
              (∅ : Finset (Fin (n + 1))).sum fun j =>
                (-1 : ℤ) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) g)) =
              Function.const (Fin (n + 1) → G) (0 : A) := by
          funext g
          simp
        rw [heq]
        exact IsLocallyConstant.const 0
    | @insert j s hj ih =>
        have heq :
            (fun g : Fin (n + 1) → G =>
              (insert j s).sum fun i =>
                (-1 : ℤ) ^ ((i : ℕ) + 1) •
                  f (Fin.contractNth i (· * ·) g)) =
              (fun g =>
                (-1 : ℤ) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) g)) +
                (fun g =>
                  s.sum fun i =>
                    (-1 : ℤ) ^ ((i : ℕ) + 1) •
                      f (Fin.contractNth i (· * ·) g)) := by
          funext g
          simp [Finset.sum_insert, hj]
        rw [heq]
        exact (hterm j).add ih
  exact hzero.add (hsum_aux Finset.univ)

end dAux

/-- The inhomogeneous differential on locally constant cochains for the
trivial action. -/
def d (n : ℕ) : Cochain G A n →ₗ[ℤ] Cochain G A (n + 1) where
  toFun f :=
    { toFun := dAux.toFun n f
      isLocallyConstant := dAux.locallyConstant_toFun n f }
  map_add' f g := by
    ext x
    change
      (f + g) (fun i => x i.succ) +
          (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              (-1 : ℤ) ^ ((j : ℕ) + 1) •
                (f + g) (Fin.contractNth j (· * ·) x)) =
        (f (fun i => x i.succ) +
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                (-1 : ℤ) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) x))) +
          (g (fun i => x i.succ) +
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                (-1 : ℤ) ^ ((j : ℕ) + 1) •
                  g (Fin.contractNth j (· * ·) x)))
    have hsum :
        (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              (-1 : ℤ) ^ ((j : ℕ) + 1) •
                (f + g) (Fin.contractNth j (· * ·) x)) =
          (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              ((-1 : ℤ) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) x) +
                (-1 : ℤ) ^ ((j : ℕ) + 1) •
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
              (-1 : ℤ) ^ ((j : ℕ) + 1) •
                (r • f) (Fin.contractNth j (· * ·) x)) =
        r •
          (f (fun i => x i.succ) +
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                (-1 : ℤ) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) x)))
    have hsum :
        (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              (-1 : ℤ) ^ ((j : ℕ) + 1) •
                (r • f (Fin.contractNth j (· * ·) x))) =
          r •
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                (-1 : ℤ) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) x)) := by
      calc
        _ = (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                r • (((-1 : ℤ) ^ ((j : ℕ) + 1)) •
                  f (Fin.contractNth j (· * ·) x))) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [smul_smul, smul_smul, mul_comm]
        _ = r •
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                (-1 : ℤ) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) x)) := by
            rw [Finset.smul_sum]
    have hshift : (r • f) (fun i => x i.succ) =
        r • f (fun i => x i.succ) := rfl
    rw [hshift]
    calc
      r • f (fun i => x i.succ) +
          (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              (-1 : ℤ) ^ ((j : ℕ) + 1) •
                (r • f) (Fin.contractNth j (· * ·) x)) =
        r • f (fun i => x i.succ) +
          (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              (-1 : ℤ) ^ ((j : ℕ) + 1) •
                (r • f (Fin.contractNth j (· * ·) x))) := by
          congr 1
      _ = r • f (fun i => x i.succ) +
          r • (Finset.univ : Finset (Fin (n + 1))).sum
            (fun j : Fin (n + 1) =>
              (-1 : ℤ) ^ ((j : ℕ) + 1) •
                f (Fin.contractNth j (· * ·) x)) := by rw [hsum]
      _ = r •
          (f (fun i => x i.succ) +
            (Finset.univ : Finset (Fin (n + 1))).sum
              (fun j : Fin (n + 1) =>
                (-1 : ℤ) ^ ((j : ℕ) + 1) •
                  f (Fin.contractNth j (· * ·) x))) := by rw [smul_add]

@[simp]
theorem d_apply (n : ℕ) (f : Cochain G A n) (g : Fin (n + 1) → G) :
    d G A n f g = dAux.toFun n f g := rfl

theorem d_one_apply (f : Cochain G A 1) (g h : G) :
    d G A 1 f ![g, h] = f ![h] - f ![g * h] + f ![g] := by
  have hshift : (fun i => ![g, h] i.succ) = ![h] := by
    funext i
    fin_cases i
    rfl
  have hzero : Fin.contractNth 0 (· * ·) ![g, h] = ![g * h] := by
    funext i
    fin_cases i
    rw [Fin.contractNth_apply_of_eq _ _ _ _ (by decide)]
    rfl
  have hone : Fin.contractNth 1 (· * ·) ![g, h] = ![g] := by
    funext i
    fin_cases i
    rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)]
    rfl
  rw [d_apply, dAux.toFun, Fin.sum_univ_two, hshift, hzero, hone]
  simp [sub_eq_add_neg, add_assoc]

theorem d_two_apply (f : Cochain G A 2) (g h k : G) :
    d G A 2 f ![g, h, k] =
      f ![h, k] - f ![g * h, k] + f ![g, h * k] - f ![g, h] := by
  have hshift : (fun i => ![g, h, k] i.succ) = ![h, k] := by
    funext i
    fin_cases i <;> rfl
  have hzero : Fin.contractNth 0 (· * ·) ![g, h, k] = ![g * h, k] := by
    funext i
    fin_cases i
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by decide)]
      rfl
  have hone : Fin.contractNth 1 (· * ·) ![g, h, k] = ![g, h * k] := by
    funext i
    fin_cases i
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by decide)]
      rfl
  have htwo : Fin.contractNth 2 (· * ·) ![g, h, k] = ![g, h] := by
    funext i
    fin_cases i <;>
      rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)] <;> rfl
  rw [d_apply, dAux.toFun, Fin.sum_univ_three,
    hshift, hzero, hone, htwo]
  simp [sub_eq_add_neg, add_assoc]

theorem d_three_apply (f : Cochain G A 3) (g h k l : G) :
    d G A 3 f ![g, h, k, l] =
      f ![h, k, l] - f ![g * h, k, l] + f ![g, h * k, l] -
        f ![g, h, k * l] + f ![g, h, k] := by
  have hshift : (fun i => ![g, h, k, l] i.succ) = ![h, k, l] := by
    funext i
    fin_cases i <;> rfl
  have hzero :
      Fin.contractNth 0 (· * ·) ![g, h, k, l] = ![g * h, k, l] := by
    funext i
    fin_cases i
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by decide)]
      rfl
  have hone :
      Fin.contractNth 1 (· * ·) ![g, h, k, l] = ![g, h * k, l] := by
    funext i
    fin_cases i
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by decide)]
      rfl
  have htwo :
      Fin.contractNth 2 (· * ·) ![g, h, k, l] = ![g, h, k * l] := by
    funext i
    fin_cases i
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)]
      rfl
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by decide)]
      rfl
  have hthree :
      Fin.contractNth 3 (· * ·) ![g, h, k, l] = ![g, h, k] := by
    funext i
    fin_cases i <;>
      rw [Fin.contractNth_apply_of_lt _ _ _ _ (by decide)] <;> rfl
  rw [d_apply, dAux.toFun, Fin.sum_univ_four,
    hshift, hzero, hone, htwo, hthree]
  simp [sub_eq_add_neg, add_assoc]

theorem d_apply_eq_inhomogeneousCochains_d
    (n : ℕ) (f : Cochain G A n) (g : Fin (n + 1) → G) :
    d G A n f g =
      (_root_.inhomogeneousCochains.d
        (_root_.Rep.trivial ℤ G A) n f) g := rfl

theorem d_comp_d (n : ℕ) : (d G A (n + 1)).comp (d G A n) = 0 := by
  classical
  let R := _root_.Rep.trivial ℤ G A
  refine LinearMap.ext fun f => ?_
  refine Cochain.ext G A fun g => ?_
  change d G A (n + 1) (d G A n f) g = 0
  rw [d_apply_eq_inhomogeneousCochains_d G A (n + 1) (d G A n f) g]
  have hf : d G A n f = _root_.inhomogeneousCochains.d R n f := by
    funext x
    exact d_apply_eq_inhomogeneousCochains_d G A n f x
  rw [hf]
  have hcochain := congrArg (fun phi => phi.hom f)
    (groupCohomology.inhomogeneousCochains.d_comp_d (A := R) (n := n))
  have hcochain' :
      (_root_.inhomogeneousCochains.d R (n + 1)).hom
          ((_root_.inhomogeneousCochains.d R n).hom f) =
        (0 : (Fin (n + 2) → G) → A) := by
    simpa [ModuleCat.hom_comp] using hcochain
  have heval := congrArg (fun c => c g) hcochain'
  simpa only [R, Pi.zero_apply] using heval

/-- Postcomposition of locally constant cochains by an additive homomorphism. -/
def map {B : Type} [AddCommGroup B] (phi : A →+ B) (n : ℕ) :
    Cochain G A n →ₗ[ℤ] Cochain G B n where
  toFun f := LocallyConstant.map phi f
  map_add' f g := by
    apply Cochain.ext G B
    intro x
    exact phi.map_add (f x) (g x)
  map_smul' z f := by
    apply Cochain.ext G B
    intro x
    exact phi.map_zsmul z (f x)

@[simp]
theorem map_apply {B : Type} [AddCommGroup B] (phi : A →+ B)
    (n : ℕ) (f : Cochain G A n) (x : Fin n → G) :
    map G A phi n f x = phi (f x) := rfl

/-- The inhomogeneous differential is natural in the coefficient group. -/
theorem d_map {B : Type} [AddCommGroup B] (phi : A →+ B) (n : ℕ) :
    (d G B n).comp (map G A phi n) =
      (map G A phi (n + 1)).comp (d G A n) := by
  apply LinearMap.ext
  intro f
  apply Cochain.ext G B
  intro x
  simp only [LinearMap.comp_apply, d_apply, dAux.toFun, map_apply,
    map_add, map_sum, map_zsmul]

/-- The cochain complex of locally constant inhomogeneous cochains. -/
noncomputable def complex : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of
    (fun n => ModuleCat.of ℤ (Cochain G A n))
    (fun n => ModuleCat.ofHom (d G A n))
    (fun n => by
      apply ModuleCat.hom_ext
      exact d_comp_d G A n)

end Submission.Tower.LocallyConstantCochains
