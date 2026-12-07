import Submission.Tower.Cohomology.InhomogeneousCochains
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Instances.Int

/-!
The degreewise short exact sequence of continuous inhomogeneous cochains
induced by

`0 -> ℤ --(3 * ·)--> ℤ -> ZMod 3 -> 0`.

This is the coefficient-sequence input for the dimension-only form of the
Shafarevich--Wingberg relation estimate.  It is kept over `ModuleCat ℤ` so
that the integral and mod-three complexes belong to one abelian category.
-/

set_option linter.unusedSectionVars false

namespace Submission.Tower.IntegralCoefficientSequence

open CategoryTheory
open scoped BigOperators
open ContinuousMap

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Continuous integral inhomogeneous cochains. -/
abbrev IntegralCochain (n : ℕ) : Type := C(Fin n → G, ℤ)

namespace IntegralCochain

instance (n : ℕ) : AddCommGroup (IntegralCochain G n) :=
  inferInstanceAs (AddCommGroup C(Fin n → G, ℤ))

instance (n : ℕ) : Module ℤ (IntegralCochain G n) :=
  inferInstanceAs (Module ℤ C(Fin n → G, ℤ))

instance (n : ℕ) : FunLike (IntegralCochain G n) (Fin n → G) ℤ :=
  inferInstanceAs (FunLike C(Fin n → G, ℤ) (Fin n → G) ℤ)

@[ext]
theorem ext {n : ℕ} {f g : IntegralCochain G n}
    (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

end IntegralCochain

namespace integralDAux

variable {G}

def toFun (n : ℕ) (f : IntegralCochain G n) :
    (Fin (n + 1) → G) → ℤ :=
  fun g =>
    f (fun i => g i.succ) +
      (Finset.univ : Finset (Fin (n + 1))).sum
        (fun j =>
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            f (Fin.contractNth j (· * ·) g))

theorem continuous_contractNth (n : ℕ) (j : Fin (n + 1)) :
    Continuous (fun g : Fin (n + 1) → G =>
      Fin.contractNth j (· * ·) g) :=
  InhomogeneousCochains.dAux.continuous_contractNth n j

theorem continuous_toFun (n : ℕ) (f : IntegralCochain G n) :
    Continuous (toFun n f) := by
  have hzero : Continuous fun g : Fin (n + 1) → G =>
      f (fun i => g i.succ) :=
    f.continuous.comp (Pi.continuous_precomp fun i : Fin n => i.succ)
  have hterm : ∀ j : Fin (n + 1),
      Continuous fun g : Fin (n + 1) → G =>
        (-1 : ℤ) ^ ((j : ℕ) + 1) •
          f (Fin.contractNth j (· * ·) g) := by
    intro j
    change Continuous
      ((fun _ : Fin (n + 1) → G =>
          ((-1 : ℤ) ^ ((j : ℕ) + 1))) *
        fun g => f (Fin.contractNth j (· * ·) g))
    exact continuous_const.mul
      (f.continuous.comp (continuous_contractNth n j))
  have hsum : Continuous fun g : Fin (n + 1) → G =>
      (Finset.univ : Finset (Fin (n + 1))).sum
        (fun j =>
          (-1 : ℤ) ^ ((j : ℕ) + 1) •
            f (Fin.contractNth j (· * ·) g)) := by
    simpa [Finset.sum_apply] using
      (continuous_finsetSum (Finset.univ : Finset (Fin (n + 1)))
        fun j _ => hterm j)
  exact hzero.add hsum

end integralDAux

/-- The continuous inhomogeneous differential with integral coefficients. -/
def integralD (n : ℕ) :
    IntegralCochain G n →ₗ[ℤ] IntegralCochain G (n + 1) where
  toFun f :=
    { toFun := integralDAux.toFun n f
      continuous_toFun := integralDAux.continuous_toFun n f }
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
theorem integralD_apply (n : ℕ) (f : IntegralCochain G n)
    (g : Fin (n + 1) → G) :
    integralD G n f g = integralDAux.toFun n f g := rfl

theorem integralD_apply_eq_inhomogeneousCochains_d
    (n : ℕ) (f : IntegralCochain G n) (g : Fin (n + 1) → G) :
    integralD G n f g =
      (_root_.inhomogeneousCochains.d
        (_root_.Rep.trivial ℤ G ℤ) n f) g := rfl

theorem integralD_comp_integralD (n : ℕ) :
    (integralD G (n + 1)).comp (integralD G n) = 0 := by
  classical
  let A := _root_.Rep.trivial ℤ G ℤ
  refine LinearMap.ext fun f => ?_
  refine IntegralCochain.ext G fun g => ?_
  change integralD G (n + 1) (integralD G n f) g = 0
  rw [integralD_apply_eq_inhomogeneousCochains_d]
  have hf : integralD G n f =
      _root_.inhomogeneousCochains.d A n f := by
    funext x
    exact integralD_apply_eq_inhomogeneousCochains_d G n f x
  rw [hf]
  have hcochain := congrArg (fun φ => φ.hom f)
    (groupCohomology.inhomogeneousCochains.d_comp_d (A := A) (n := n))
  have hcochain' :
      (_root_.inhomogeneousCochains.d A (n + 1)).hom
          ((_root_.inhomogeneousCochains.d A n).hom f) =
        (0 : (Fin (n + 2) → G) → ℤ) := by
    simpa [ModuleCat.hom_comp] using hcochain
  have heval := congrArg (fun c => c g) hcochain'
  simpa only [A, Pi.zero_apply] using heval

/-- Integral continuous cochains as a complex of `ℤ`-modules. -/
noncomputable def integralComplex : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of
    (fun n => ModuleCat.of ℤ (IntegralCochain G n))
    (fun n => ModuleCat.ofHom (integralD G n))
    (fun n => by
      apply ModuleCat.hom_ext
      exact integralD_comp_integralD G n)

/-- The existing mod-three continuous cochains, with scalars restricted to
`ℤ`, as a complex in the same category as `integralComplex`. -/
noncomputable def modThreeComplex : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of
    (fun n => ModuleCat.of ℤ (InhomogeneousCochains.Cochain 3 G n))
    (fun n => ModuleCat.ofHom
      ((InhomogeneousCochains.d 3 G n).restrictScalars ℤ))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      have h := LinearMap.congr_fun
        (InhomogeneousCochains.d_comp_d 3 G n) f
      exact h)

/-- Pointwise multiplication by three on integral cochains. -/
def timesThree (n : ℕ) :
    IntegralCochain G n →ₗ[ℤ] IntegralCochain G n where
  toFun f := 3 • f
  map_add' f g := smul_add 3 f g
  map_smul' r f := by
    ext x
    change (3 : ℤ) * (r * f x) = r * (3 * f x)
    ring

/-- Pointwise reduction modulo three as an additive homomorphism.  Passing
through `toIntLinearMap` below avoids any choice between the two available
descriptions of the restricted `ℤ`-module structure on `ZMod 3`. -/
def reduceModThreeAddHom (n : ℕ) :
    IntegralCochain G n →+
      InhomogeneousCochains.Cochain 3 G n where
  toFun f :=
    { toFun := fun x => (f x : ZMod 3)
      continuous_toFun :=
        continuous_of_discreteTopology.comp f.continuous }
  map_zero' := by
    apply ContinuousMap.ext
    intro x
    exact Int.cast_zero
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    exact Int.cast_add (f x) (g x)

/-- Pointwise reduction modulo three. -/
def reduceModThree (n : ℕ) :
    IntegralCochain G n →ₗ[ℤ] InhomogeneousCochains.Cochain 3 G n :=
  (reduceModThreeAddHom G n).toIntLinearMap

@[simp]
theorem reduceModThree_apply (n : ℕ) (f : IntegralCochain G n)
    (x : Fin n → G) : reduceModThree G n f x = (f x : ZMod 3) := rfl

theorem timesThree_injective (n : ℕ) :
    Function.Injective (timesThree G n) := by
  intro f g h
  ext x
  have hx := DFunLike.congr_fun h x
  change (3 : ℤ) * f x = 3 * g x at hx
  omega

/-- The canonical integer representative is a continuous pointwise lift of a
mod-three continuous cochain. -/
def liftModThree {n : ℕ}
    (f : InhomogeneousCochains.Cochain 3 G n) : IntegralCochain G n where
  toFun x := (f x).val
  continuous_toFun := by
    exact (continuous_of_discreteTopology :
      Continuous (fun z : ZMod 3 => (z.val : ℤ))).comp f.continuous

theorem reduceModThree_liftModThree {n : ℕ}
    (f : InhomogeneousCochains.Cochain 3 G n) :
    reduceModThree G n (liftModThree G f) = f := by
  ext x
  exact ZMod.natCast_zmod_val (f x)

theorem reduceModThree_surjective (n : ℕ) :
    Function.Surjective (reduceModThree G n) := by
  intro f
  exact ⟨liftModThree G f, reduceModThree_liftModThree G f⟩

theorem reduceModThree_timesThree (n : ℕ) :
    (reduceModThree G n).comp (timesThree G n) = 0 := by
  apply LinearMap.ext
  intro f
  apply InhomogeneousCochains.Cochain.ext 3 G
  intro x
  rw [LinearMap.comp_apply, reduceModThree_apply]
  change ((3 * f x : ℤ) : ZMod 3) = 0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (3 * f x) 3).mpr
  exact ⟨f x, by ring⟩

/-- A continuous integral cochain all of whose values are divisible by three
can be divided by three continuously. -/
def divideByThree {n : ℕ} (f : IntegralCochain G n) :
    IntegralCochain G n where
  toFun x := f x / 3
  continuous_toFun := by
    exact (continuous_of_discreteTopology :
      Continuous (fun z : ℤ => z / 3)).comp f.continuous

theorem timesThree_divideByThree_of_reduce_eq_zero {n : ℕ}
    (f : IntegralCochain G n) (hf : reduceModThree G n f = 0) :
    timesThree G n (divideByThree G f) = f := by
  ext x
  have hx := DFunLike.congr_fun hf x
  rw [reduceModThree_apply] at hx
  change ((f x : ℤ) : ZMod 3) = 0 at hx
  have hdiv : (3 : ℤ) ∣ f x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (f x) 3).mp hx
  change (3 : ℤ) * (f x / 3) = f x
  rw [mul_comm]
  exact Int.ediv_mul_cancel hdiv

theorem timesThree_reduceModThree_exact (n : ℕ) :
    Function.Exact (timesThree G n) (reduceModThree G n) := by
  intro f
  constructor
  · intro hf
    exact ⟨divideByThree G f,
      timesThree_divideByThree_of_reduce_eq_zero G f hf⟩
  · rintro ⟨g, rfl⟩
    exact LinearMap.congr_fun (reduceModThree_timesThree G n) g

theorem integralD_timesThree (n : ℕ) :
    (integralD G n).comp (timesThree G n) =
      (timesThree G (n + 1)).comp (integralD G n) := by
  apply LinearMap.ext
  intro f
  change integralD G n (3 • f) = 3 • integralD G n f
  exact (integralD G n).map_smul (3 : ℤ) f

theorem integralD_reduceModThree (n : ℕ) :
    ((InhomogeneousCochains.d 3 G n).restrictScalars ℤ).comp
        (reduceModThree G n) =
      (reduceModThree G (n + 1)).comp (integralD G n) := by
  apply LinearMap.ext
  intro f
  apply InhomogeneousCochains.Cochain.ext 3 G
  intro x
  simp only [LinearMap.comp_apply]
  change
    (reduceModThree G n f) (fun i => x i.succ) +
        (Finset.univ : Finset (Fin (n + 1))).sum
          (fun j => (-1 : ZMod 3) ^ ((j : ℕ) + 1) •
            (reduceModThree G n f)
              (Fin.contractNth j (· * ·) x)) =
      (((f (fun i => x i.succ) +
        (Finset.univ : Finset (Fin (n + 1))).sum
          (fun j => (-1 : ℤ) ^ ((j : ℕ) + 1) •
            f (Fin.contractNth j (· * ·) x))) : ℤ) : ZMod 3)
  simp only [reduceModThree_apply]
  change
    (f (fun i => x i.succ) : ZMod 3) +
        (Finset.univ : Finset (Fin (n + 1))).sum
          (fun j => (-1 : ZMod 3) ^ ((j : ℕ) + 1) *
            (f (Fin.contractNth j (· * ·) x) : ZMod 3)) =
      (((f (fun i => x i.succ) +
        (Finset.univ : Finset (Fin (n + 1))).sum
          (fun j => (-1 : ℤ) ^ ((j : ℕ) + 1) *
            f (Fin.contractNth j (· * ·) x))) : ℤ) : ZMod 3)
  rw [Int.cast_add, Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul, Int.cast_pow]
  norm_num

/-- Multiplication by three as a morphism of integral cochain complexes. -/
noncomputable def timesThreeHom :
    integralComplex G ⟶ integralComplex G where
  f n := ModuleCat.ofHom (timesThree G n)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst j
    simp only [integralComplex, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom] using
      integralD_timesThree G i

/-- Reduction modulo three as a morphism of cochain complexes. -/
noncomputable def reduceModThreeHom :
    integralComplex G ⟶ modThreeComplex G where
  f n := ModuleCat.ofHom (reduceModThree G n)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst j
    simp only [integralComplex, modThreeComplex, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_ofHom] using
      integralD_reduceModThree G i

/-- The coefficient short complex of continuous cochain complexes. -/
noncomputable def coefficientShortComplex :
    ShortComplex (CochainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (timesThreeHom G) (reduceModThreeHom G) (by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    change (reduceModThree G n).comp (timesThree G n) = 0
    exact reduceModThree_timesThree G n)

/-- The coefficient sequence is short exact degree by degree, hence short
exact as a sequence of cochain complexes. -/
theorem coefficientShortComplex_shortExact :
    (coefficientShortComplex G).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  apply ModuleCat.shortComplex_shortExact
  · exact timesThree_reduceModThree_exact G n
  · exact timesThree_injective G n
  · exact reduceModThree_surjective G n

/-- Integral continuous cohomology in the explicit inhomogeneous model. -/
noncomputable abbrev IntegralCohomology (n : ℕ) : ModuleCat ℤ :=
  (integralComplex G).homology n

/-- Mod-three continuous cohomology in the same underlying `ℤ`-linear
category. -/
noncomputable abbrev ModThreeCohomology (n : ℕ) : ModuleCat ℤ :=
  (modThreeComplex G).homology n

/-- The Bockstein connecting morphism associated to
`0 -> ℤ -> ℤ -> ZMod 3 -> 0`. -/
noncomputable def bockstein (n : ℕ) :
    ModThreeCohomology G n ⟶ IntegralCohomology G (n + 1) :=
  (coefficientShortComplex_shortExact G).δ n (n + 1) (by rfl)

/-- The cochain endomorphism called `timesThreeHom` is literally the
threefold sum of the identity.  Recording this before passing to homology
prevents the coefficient long exact sequence from retaining an abstract,
unidentified endomorphism. -/
theorem timesThreeHom_eq_three_nsmul_id :
    timesThreeHom G = (3 : ℕ) • 𝟙 (integralComplex G) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change 3 • f = 3 • f
  rfl

/-- On integral cohomology, the map induced by pointwise multiplication by
three is multiplication by three. -/
theorem homologyMap_timesThree_eq_three_nsmul_id (n : ℕ) :
    HomologicalComplex.homologyMap (timesThreeHom G) n =
      (3 : ℕ) • 𝟙 (IntegralCohomology G n) := by
  rw [timesThreeHom_eq_three_nsmul_id]
  have hmap_nsmul : ∀ k : ℕ,
      HomologicalComplex.homologyMap
          (k • 𝟙 (integralComplex G)) n =
        k • HomologicalComplex.homologyMap
          (𝟙 (integralComplex G)) n := by
    intro k
    induction k with
    | zero =>
        rw [zero_nsmul, HomologicalComplex.homologyMap_zero,
          zero_nsmul]
    | succ k ih =>
        rw [succ_nsmul, HomologicalComplex.homologyMap_add, ih,
          succ_nsmul]
  rw [hmap_nsmul, HomologicalComplex.homologyMap_id]

/-- Exactness at the second integral term of the coefficient long exact
sequence, stated on underlying elements. -/
theorem exact_timesThree_reduce_on_cohomology (n : ℕ) :
    Function.Exact
      (HomologicalComplex.homologyMap (timesThreeHom G) n).hom
      (HomologicalComplex.homologyMap (reduceModThreeHom G) n).hom := by
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((coefficientShortComplex_shortExact G).homology_exact₂ n)

/-- Exactness at mod-three cohomology in the coefficient long exact
sequence. -/
theorem exact_reduce_bockstein_on_cohomology (n : ℕ) :
    Function.Exact
      (HomologicalComplex.homologyMap (reduceModThreeHom G) n).hom
      (bockstein G n).hom := by
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((coefficientShortComplex_shortExact G).homology_exact₃
      n (n + 1) (by rfl))

/-- Exactness at the next integral cohomology term in the coefficient long
exact sequence. -/
theorem exact_bockstein_timesThree_on_cohomology (n : ℕ) :
    Function.Exact
      (bockstein G n).hom
      (HomologicalComplex.homologyMap (timesThreeHom G) (n + 1)).hom := by
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((coefficientShortComplex_shortExact G).homology_exact₁
      n (n + 1) (by rfl))

/-- Exactness at integral cohomology, with the first map identified as actual
multiplication by three. -/
theorem exact_three_reduce_on_cohomology (n : ℕ) :
    Function.Exact
      (((3 : ℕ) • 𝟙 (IntegralCohomology G n)) :
        IntegralCohomology G n ⟶ IntegralCohomology G n).hom
      (HomologicalComplex.homologyMap (reduceModThreeHom G) n).hom := by
  rw [← homologyMap_timesThree_eq_three_nsmul_id G n]
  exact exact_timesThree_reduce_on_cohomology G n

/-- Exactness at the next integral cohomology term, with the outgoing map
identified as actual multiplication by three. -/
theorem exact_bockstein_three_on_cohomology (n : ℕ) :
    Function.Exact
      (bockstein G n).hom
      (((3 : ℕ) • 𝟙 (IntegralCohomology G (n + 1))) :
        IntegralCohomology G (n + 1) ⟶
          IntegralCohomology G (n + 1)).hom := by
  rw [← homologyMap_timesThree_eq_three_nsmul_id G (n + 1)]
  exact exact_bockstein_timesThree_on_cohomology G n

/-- An integral cohomology class reduces to zero modulo three exactly when
it is a threefold multiple.  This is the left-hand quotient term in the
usual low-degree Bockstein short exact sequence. -/
theorem reduceModThree_eq_zero_iff_three_multiple
    (n : ℕ) (x : IntegralCohomology G n) :
    (HomologicalComplex.homologyMap
        (reduceModThreeHom G) n).hom x = 0 ↔
      ∃ y : IntegralCohomology G n, 3 • y = x := by
  constructor
  · intro hx
    rcases (exact_three_reduce_on_cohomology G n x).mp hx with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change 3 • y = x at hy
    exact hy
  · rintro ⟨y, hy⟩
    apply (exact_three_reduce_on_cohomology G n x).mpr
    refine ⟨y, ?_⟩
    change 3 • y = x
    exact hy

/-- The Bockstein map surjects onto precisely the three-torsion in the next
integral cohomology group. -/
theorem exists_bockstein_eq_iff_three_smul_eq_zero
    (n : ℕ) (x : IntegralCohomology G (n + 1)) :
    (∃ y : ModThreeCohomology G n, (bockstein G n).hom y = x) ↔
      3 • x = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    have hx :=
      (exact_bockstein_three_on_cohomology G n x).mpr ⟨y, hy⟩
    change 3 • x = 0 at hx
    exact hx
  · intro hx
    apply (exact_bockstein_three_on_cohomology G n x).mp
    change 3 • x = 0
    exact hx

end Submission.Tower.IntegralCoefficientSequence
