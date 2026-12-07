/-
The algebraic section/defect calculations in this file are adapted from
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/Cohomology/FiveTerm_GroupCohomology.lean`.

Unlike that general algebraic five-term development, this file works directly
with the additive continuous inhomogeneous complex over `ZMod p` and only for
a finite Hausdorff quotient.  Finiteness makes the chosen quotient section
continuous and is exactly the case used by the Golod--Shafarevich
contradiction.
-/

import Submission.Tower.Cohomology.InhomogeneousHomogeneousIsoInternal
import Submission.Tower.Cohomology.NormalGeneratorBound
import Submission.Tower.NormalClosureQuotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false

namespace Submission.Tower
namespace FiniteQuotientFiveTerm

open InhomogeneousCochains InhomogeneousClassAPI

variable (p : ℕ) [Fact p.Prime]
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (N : Subgroup G) [N.Normal]

/-- The representative selected by Lean's quotient choice operation. -/
noncomputable def quotientSection : G ⧸ N → G :=
  Quotient.out

theorem quotientSection_spec (q : G ⧸ N) :
    (quotientSection G N q : G ⧸ N) = q := by
  exact QuotientGroup.out_eq' q

theorem continuous_quotientMk :
    Continuous (QuotientGroup.mk' N : G → G ⧸ N) := by
  exact QuotientGroup.continuous_mk

/-- The Schreier defect of the chosen quotient section. -/
noncomputable def quotientDefect (xy : (G ⧸ N) × (G ⧸ N)) : N :=
  ⟨quotientSection G N xy.1 * quotientSection G N xy.2 *
      (quotientSection G N (xy.1 * xy.2))⁻¹, by
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      quotientSection_spec]
    group⟩

theorem quotientDefect_spec (x y : G ⧸ N) :
    (quotientDefect G N (x, y) : G) =
      quotientSection G N x * quotientSection G N y *
        (quotientSection G N (x * y))⁻¹ :=
  rfl

/-- The `N`-part of an element relative to the chosen quotient section. -/
noncomputable def quotientRemainder (g : G) : N :=
  ⟨g * (quotientSection G N ((g : G ⧸ N)))⁻¹, by
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      quotientSection_spec]
    group⟩

theorem quotientRemainder_spec (g : G) :
    (quotientRemainder G N g : G) =
      g * (quotientSection G N ((g : G ⧸ N)))⁻¹ :=
  rfl

theorem quotientRemainder_mul (g h : G) :
    quotientRemainder G N (g * h) =
      quotientRemainder G N g *
        (MulAut.conjNormal (H := N)
          (quotientSection G N ((g : G ⧸ N)))
          (quotientRemainder G N h)) *
        quotientDefect G N ((g : G ⧸ N), (h : G ⧸ N)) := by
  apply Subtype.ext
  simp only [quotientRemainder_spec, quotientDefect_spec,
    MulAut.conjNormal_apply, Subgroup.coe_mul]
  simp only [QuotientGroup.mk_mul]
  group

theorem quotientDefect_identity (x y z : G ⧸ N) :
    quotientDefect G N (x, y) * quotientDefect G N (x * y, z) =
      MulAut.conjNormal (H := N) (quotientSection G N x)
          (quotientDefect G N (y, z)) *
        quotientDefect G N (x, y * z) := by
  apply Subtype.ext
  simp only [quotientDefect_spec, MulAut.conjNormal_apply,
    Subgroup.coe_mul]
  group

/-- The additive transgression factor.  The sign is chosen so that its
inflation is literally the coboundary of the remainder cochain. -/
noncomputable def transgressionFactor
    [T1Space (G ⧸ N)] [Finite (G ⧸ N)]
    (chi : NormalGeneratorBound.invariantContinuousHom p G N) :
    C((G ⧸ N) × (G ⧸ N), ZMod p) :=
  ⟨fun xy ↦ -(chi : N → ZMod p) (quotientDefect G N xy),
    continuous_of_discreteTopology⟩

@[simp]
theorem transgressionFactor_apply
    [T1Space (G ⧸ N)] [Finite (G ⧸ N)]
    (chi : NormalGeneratorBound.invariantContinuousHom p G N)
    (x y : G ⧸ N) :
    transgressionFactor p G N chi (x, y) =
      -(chi : N → ZMod p) (quotientDefect G N (x, y)) :=
  rfl

theorem transgressionFactor_isCocycle2
    [T1Space (G ⧸ N)] [Finite (G ⧸ N)]
    (chi : NormalGeneratorBound.invariantContinuousHom p G N) :
    IsCocycle2 p (G ⧸ N) (transgressionFactor p G N chi) := by
  rcases chi.property with ⟨hchi_mul, _, _, hchi_inv⟩
  intro x y z
  have hdef := congrArg (fun n : N ↦ (chi : N → ZMod p) n)
    (quotientDefect_identity G N x y z)
  simp only [hchi_mul] at hdef
  have hinv :
      (chi : N → ZMod p)
          (MulAut.conjNormal (H := N) (quotientSection G N x)
            (quotientDefect G N (y, z))) =
        (chi : N → ZMod p) (quotientDefect G N (y, z)) := by
    calc
      (chi : N → ZMod p)
          (MulAut.conjNormal (H := N) (quotientSection G N x)
            (quotientDefect G N (y, z))) =
          (chi : N → ZMod p)
            ⟨quotientSection G N x * (quotientDefect G N (y, z) : G) *
                (quotientSection G N x)⁻¹,
              ‹N.Normal›.conj_mem _ (quotientDefect G N (y, z)).2 _⟩ := by
        congr 1
      _ = (chi : N → ZMod p) (quotientDefect G N (y, z)) :=
        hchi_inv (quotientSection G N x) (quotientDefect G N (y, z))
  rw [hinv] at hdef
  simp only [transgressionFactor_apply]
  linear_combination hdef

/-- The Schreier factor, bundled as a two-cocycle. -/
noncomputable def transgressionCocycle
    [T1Space (G ⧸ N)] [Finite (G ⧸ N)] :
    NormalGeneratorBound.invariantContinuousHom p G N →ₗ[ZMod p]
      Cocycles p (G ⧸ N) 2 where
  toFun chi :=
    ofIsCocycle2 p (G ⧸ N) (transgressionFactor p G N chi)
      (transgressionFactor_isCocycle2 p G N chi)
  map_add' chi psi := by
    apply Subtype.ext
    apply Cochain.ext
    intro g
    change
      -(((chi + psi :
          NormalGeneratorBound.invariantContinuousHom p G N) : N → ZMod p)
          (quotientDefect G N (g 0, g 1))) =
        -(chi : N → ZMod p) (quotientDefect G N (g 0, g 1)) +
          -(psi : N → ZMod p) (quotientDefect G N (g 0, g 1))
    change
      -((chi : N → ZMod p) (quotientDefect G N (g 0, g 1)) +
          (psi : N → ZMod p) (quotientDefect G N (g 0, g 1))) = _
    abel
  map_smul' a chi := by
    apply Subtype.ext
    apply Cochain.ext
    intro g
    change
      -(((a • chi :
          NormalGeneratorBound.invariantContinuousHom p G N) : N → ZMod p)
          (quotientDefect G N (g 0, g 1))) =
        a • (-(chi : N → ZMod p) (quotientDefect G N (g 0, g 1)))
    change -(a * (chi : N → ZMod p) (quotientDefect G N (g 0, g 1))) =
      a * (-(chi : N → ZMod p) (quotientDefect G N (g 0, g 1)))
    ring

/-- Transgression into concrete continuous inhomogeneous `H²`. -/
noncomputable def transgression
    [T1Space (G ⧸ N)] [Finite (G ⧸ N)] :
    NormalGeneratorBound.invariantContinuousHom p G N →ₗ[ZMod p]
      Cohomology p (G ⧸ N) 2 :=
  (classMap p (G ⧸ N) 2).comp (transgressionCocycle p G N)

/-- Pullback of cocycles along a continuous homomorphism. -/
noncomputable def cocyclePullback
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) (n : ℕ) :
    Cocycles p H n →ₗ[ZMod p] Cocycles p G n where
  toFun c := ⟨
    InhomogeneousHomogeneousIsoInternal.inhomogCochainPullback
      p G H f hf n c.1,
    by
      rw [Cocycles, LinearMap.mem_ker]
      have hc : d p H n c.1 = 0 := by
        exact c.2
      have hcomm := LinearMap.congr_fun
        (InhomogeneousHomogeneousIsoInternal.inhomogCochainPullback_comm_d
          p G H f hf n) c.1
      simp only [LinearMap.comp_apply] at hcomm
      rw [hc] at hcomm
      simpa using hcomm⟩
  map_add' _ _ := by
    apply Subtype.ext
    rfl
  map_smul' _ _ := by
    apply Subtype.ext
    rfl

theorem cocyclePullback_preserves_degreeTwoBoundaries
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) :
    coboundariesInCocycles p H 2 ≤
      (coboundariesInCocycles p G 2).comap
        (cocyclePullback p G H f hf 2) := by
  intro c hc
  change (c.1 : Cochain p H 2) ∈ Coboundaries p H 2 at hc
  change
    (InhomogeneousHomogeneousIsoInternal.inhomogCochainPullback
      p G H f hf 2 c.1 : Cochain p G 2) ∈ Coboundaries p G 2
  change _ ∈ LinearMap.range (d p G 1)
  change (c.1 : Cochain p H 2) ∈ LinearMap.range (d p H 1) at hc
  rcases hc with ⟨b, hb⟩
  refine ⟨InhomogeneousHomogeneousIsoInternal.inhomogCochainPullback
    p G H f hf 1 b, ?_⟩
  have hcomm := LinearMap.congr_fun
    (InhomogeneousHomogeneousIsoInternal.inhomogCochainPullback_comm_d
      p G H f hf 1) b
  exact hcomm.trans (congrArg
    (InhomogeneousHomogeneousIsoInternal.inhomogCochainPullback
      p G H f hf 2) hb)

/-- Inflation on the concrete inhomogeneous cohomology quotient. -/
noncomputable def inflation
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) :
    Cohomology p H 2 →ₗ[ZMod p] Cohomology p G 2 :=
  (coboundariesInCocycles p H 2).mapQ
    (coboundariesInCocycles p G 2)
    (cocyclePullback p G H f hf 2)
    (cocyclePullback_preserves_degreeTwoBoundaries p G H f hf)

theorem inflation_classMap
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf : Continuous f) (c : Cocycles p H 2) :
    inflation p G H f hf (classMap p H 2 c) =
      classMap p G 2 (cocyclePullback p G H f hf 2 c) := by
  exact LinearMap.congr_fun
    (Submodule.mapQ_mkQ
      (p := coboundariesInCocycles p H 2)
      (q := coboundariesInCocycles p G 2)
      (f := cocyclePullback p G H f hf 2)
      (h := cocyclePullback_preserves_degreeTwoBoundaries p G H f hf)) c

/-- A pair written as the corresponding `Fin 2` tuple. -/
def pairTuple {X : Type} (xy : X × X) : Fin 2 → X :=
  Fin.cases xy.1 (fun _ ↦ xy.2)

@[simp] theorem pairTuple_zero {X : Type} (xy : X × X) :
    pairTuple xy 0 = xy.1 := rfl

@[simp] theorem pairTuple_one {X : Type} (xy : X × X) :
    pairTuple xy 1 = xy.2 := rfl

/-- View an arbitrary degree-two cochain as a map on pairs. -/
def cochainToProd
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (c : Cochain p H 2) : C(H × H, ZMod p) :=
  c.comp ⟨pairTuple, by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd⟩

@[simp]
theorem cochainToProd_apply
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (c : Cochain p H 2) (x y : H) :
    cochainToProd p H c (x, y) = c (pairTuple (x, y)) :=
  rfl

theorem ofProd_cochainToProd
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (c : Cochain p H 2) :
    ofProd p H (cochainToProd p H c) = c := by
  apply Cochain.ext
  intro g
  change c (pairTuple (g 0, g 1)) = c g
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A point written as the corresponding `Fin 1` tuple. -/
def singleTuple {X : Type} (x : X) : Fin 1 → X :=
  fun _ ↦ x

/-- View an arbitrary degree-one cochain as a map on the group. -/
def cochainToSingle
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (b : Cochain p H 1) : C(H, ZMod p) :=
  b.comp ⟨singleTuple, continuous_pi fun _ ↦ continuous_id⟩

@[simp]
theorem cochainToSingle_apply
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (b : Cochain p H 1) (x : H) :
    cochainToSingle p H b x = b (singleTuple x) :=
  rfl

theorem ofSingle_cochainToSingle
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (b : Cochain p H 1) :
    ofSingle p H (cochainToSingle p H b) = b := by
  apply Cochain.ext
  intro g
  change b (singleTuple (g 0)) = b g
  congr 1
  funext i
  fin_cases i
  rfl

/-- Three entries written as a `Fin 3` tuple. -/
def tripleTuple {X : Type} (x y z : X) : Fin 3 → X :=
  Fin.cases x (Fin.cases y (fun _ ↦ z))

@[simp] theorem tripleTuple_zero {X : Type} (x y z : X) :
    tripleTuple x y z 0 = x := rfl

@[simp] theorem tripleTuple_one {X : Type} (x y z : X) :
    tripleTuple x y z 1 = y := rfl

@[simp] theorem tripleTuple_two {X : Type} (x y z : X) :
    tripleTuple x y z 2 = z := rfl

theorem cochainToProd_isCocycle2
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (c : Cocycles p H 2) :
    IsCocycle2 p H (cochainToProd p H c.1) := by
  intro x y z
  have hc : d p H 2 c.1 = 0 := c.2
  have hprod : d p H 2 (ofProd p H (cochainToProd p H c.1)) = 0 := by
    rw [ofProd_cochainToProd]
    exact hc
  have heval := congrArg
    (fun q : Cochain p H 3 ↦ q (tripleTuple x y z)) hprod
  rw [d_two_ofProd_apply] at heval
  change
    cochainToProd p H c.1 (y, z) -
          cochainToProd p H c.1 (x * y, z) +
          cochainToProd p H c.1 (x, y * z) -
        cochainToProd p H c.1 (x, y) = 0 at heval
  exact heval

theorem IsCocycle2.left_unit_constant
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {a : C(H × H, ZMod p)} (ha : IsCocycle2 p H a) (q : H) :
    a (1, q) = a (1, 1) := by
  have h := ha 1 1 q
  simp only [one_mul] at h
  linear_combination h

theorem IsCocycle2.right_unit_constant
    (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {a : C(H × H, ZMod p)} (ha : IsCocycle2 p H a) (q : H) :
    a (q, 1) = a (1, 1) := by
  have h := ha q⁻¹ q 1
  simp only [mul_one, inv_mul_cancel] at h
  linear_combination h

/-- The one-sided degree-two exactness needed for the dimension estimate. -/
theorem ker_inflation_le_range_transgression
    [T1Space (G ⧸ N)] [Finite (G ⧸ N)] :
    LinearMap.ker
        (inflation p G (G ⧸ N) (QuotientGroup.mk' N)
          (continuous_quotientMk G N)) ≤
      LinearMap.range (transgression p G N) := by
  intro x hx
  have hxzero := (LinearMap.mem_ker.mp hx)
  obtain ⟨c, hc⟩ := Submodule.mkQ_surjective
    (coboundariesInCocycles p (G ⧸ N) 2) x
  change classMap p (G ⧸ N) 2 c = x at hc
  have hinfzero :
      inflation p G (G ⧸ N) (QuotientGroup.mk' N)
          (continuous_quotientMk G N)
          (classMap p (G ⧸ N) 2 c) = 0 := by
    rw [hc]
    exact hxzero
  rw [inflation_classMap] at hinfzero
  have hboundary :=
    (classMap_eq_zero_iff p G 2
      (cocyclePullback p G (G ⧸ N) (QuotientGroup.mk' N)
        (continuous_quotientMk G N) 2 c)).mp hinfzero
  change
    (InhomogeneousHomogeneousIsoInternal.inhomogCochainPullback
      p G (G ⧸ N) (QuotientGroup.mk' N)
        (continuous_quotientMk G N) 2 c.1 : Cochain p G 2) ∈
      LinearMap.range (d p G 1) at hboundary
  rcases hboundary with ⟨b, hb⟩
  let alpha : C((G ⧸ N) × (G ⧸ N), ZMod p) :=
    cochainToProd p (G ⧸ N) c.1
  have halpha : IsCocycle2 p (G ⧸ N) alpha :=
    cochainToProd_isCocycle2 p (G ⧸ N) c
  let bfun : C(G, ZMod p) := cochainToSingle p G b
  have hbcochain : ofSingle p G bfun = b :=
    ofSingle_cochainToSingle p G b
  have hb' :
      d p G 1 (ofSingle p G bfun) =
        InhomogeneousHomogeneousIsoInternal.inhomogCochainPullback
          p G (G ⧸ N) (QuotientGroup.mk' N)
            (continuous_quotientMk G N) 2 c.1 := by
    rw [hbcochain]
    exact hb
  have hinfl : ∀ g h : G,
      alpha ((g : G ⧸ N), (h : G ⧸ N)) =
        bfun h - bfun (g * h) + bfun g := by
    intro g h
    have heval := congrArg
      (fun q : Cochain p G 2 ↦ q (pairTuple (g, h))) hb'
    rw [d_one_ofSingle_apply] at heval
    simp only [pairTuple_zero, pairTuple_one] at heval
    have htuple :
        (fun i : Fin 2 ↦ ((pairTuple (g, h) i : G) : G ⧸ N)) =
          pairTuple ((g : G ⧸ N), (h : G ⧸ N)) := by
      funext i
      fin_cases i <;> rfl
    change
      bfun h - bfun (g * h) + bfun g =
        c.1 (fun i : Fin 2 ↦ ((pairTuple (g, h) i : G) : G ⧸ N)) at heval
    rw [htuple] at heval
    change
      bfun h - bfun (g * h) + bfun g =
        alpha ((g : G ⧸ N), (h : G ⧸ N)) at heval
    exact heval.symm
  have hb1 : alpha (1, 1) = bfun 1 := by
    simpa using hinfl 1 1
  let chiFun : N → ZMod p := fun n ↦ bfun (n : G) - bfun 1
  let chi : NormalGeneratorBound.invariantContinuousHom p G N :=
    ⟨chiFun, by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro n m
        have hnq : ((n : G) : G ⧸ N) = 1 :=
          (QuotientGroup.eq_one_iff (n : G)).mpr n.2
        have hmq : ((m : G) : G ⧸ N) = 1 :=
          (QuotientGroup.eq_one_iff (m : G)).mpr m.2
        have hnm := hinfl (n : G) (m : G)
        rw [hnq, hmq] at hnm
        dsimp only [chiFun]
        linear_combination hnm - hb1
      · dsimp only [chiFun]
        change bfun (1 : G) - bfun 1 = 0
        abel
      · exact
          (bfun.continuous.comp continuous_subtype_val).sub continuous_const
      · intro g n
        have hnq : ((n : G) : G ⧸ N) = 1 :=
          (QuotientGroup.eq_one_iff (n : G)).mpr n.2
        have hgn := hinfl g (n : G)
        rw [hnq,
          IsCocycle2.right_unit_constant p (G ⧸ N) halpha (g : G ⧸ N),
          hb1] at hgn
        have hmiddle :
            alpha ((g : G ⧸ N), ((g : G ⧸ N))⁻¹) =
              bfun g⁻¹ - bfun ((g * (n : G)) * g⁻¹) +
                bfun (g * (n : G)) := by
          simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
            hnq, mul_one] using hinfl (g * (n : G)) g⁻¹
        have hplain :
            alpha ((g : G ⧸ N), ((g : G ⧸ N))⁻¹) =
              bfun g⁻¹ - bfun 1 + bfun g := by
          simpa only [QuotientGroup.mk_inv, mul_inv_cancel] using hinfl g g⁻¹
        change
          bfun (g * (n : G) * g⁻¹) - bfun 1 =
            bfun (n : G) - bfun 1
        linear_combination hgn + hmiddle - hplain⟩
  let u : C(G ⧸ N, ZMod p) :=
    ⟨fun q ↦ bfun (quotientSection G N q),
      continuous_of_discreteTopology⟩
  have hb_leftN (n : N) (g : G) :
      bfun ((n : G) * g) = bfun (n : G) + bfun g - bfun 1 := by
    have hnq : ((n : G) : G ⧸ N) = 1 :=
      (QuotientGroup.eq_one_iff (n : G)).mpr n.2
    have h := hinfl (n : G) g
    rw [hnq,
      IsCocycle2.left_unit_constant p (G ⧸ N) halpha (g : G ⧸ N),
      hb1] at h
    linear_combination h
  have hformula : ∀ x y : G ⧸ N,
      alpha (x, y) - transgressionFactor p G N chi (x, y) =
        u y - u (x * y) + u x := by
    intro x y
    have hxy :
        alpha (x, y) =
          bfun (quotientSection G N y) -
            bfun (quotientSection G N x * quotientSection G N y) +
            bfun (quotientSection G N x) := by
      simpa only [quotientSection_spec] using
        hinfl (quotientSection G N x) (quotientSection G N y)
    have hdefmul :
        quotientSection G N x * quotientSection G N y =
          (quotientDefect G N (x, y) : G) *
            quotientSection G N (x * y) := by
      rw [quotientDefect_spec]
      group
    have hbdef :=
      hb_leftN (quotientDefect G N (x, y))
        (quotientSection G N (x * y))
    rw [← hdefmul] at hbdef
    change
      alpha (x, y) -
          (-(bfun (quotientDefect G N (x, y) : G) - bfun 1)) =
        bfun (quotientSection G N y) -
          bfun (quotientSection G N (x * y)) +
          bfun (quotientSection G N x)
    linear_combination hxy - hbdef
  let diffMap : C((G ⧸ N) × (G ⧸ N), ZMod p) :=
    alpha - transgressionFactor p G N chi
  have hdiffCoboundary : IsCoboundary2 p (G ⧸ N) diffMap := by
    refine ⟨u, ?_⟩
    intro q r
    exact hformula q r
  have hdiffMem :
      ofProd p (G ⧸ N) diffMap ∈ Coboundaries p (G ⧸ N) 2 :=
    ofProd_mem_coboundaries_of_isCoboundary2
      p (G ⧸ N) diffMap hdiffCoboundary
  let diffCycle : Cocycles p (G ⧸ N) 2 :=
    c - transgressionCocycle p G N chi
  have hdiffUnderlying :
      (diffCycle.1 : Cochain p (G ⧸ N) 2) =
        ofProd p (G ⧸ N) diffMap := by
    change
      c.1 - ofProd p (G ⧸ N) (transgressionFactor p G N chi) =
        ofProd p (G ⧸ N)
          (alpha - transgressionFactor p G N chi)
    rw [← ofProd_cochainToProd p (G ⧸ N) c.1]
    rfl
  have hdiffZero : classMap p (G ⧸ N) 2 diffCycle = 0 :=
    (classMap_eq_zero_iff p (G ⧸ N) 2 diffCycle).mpr
      (hdiffUnderlying.symm ▸ hdiffMem)
  have hclasses :
      classMap p (G ⧸ N) 2 c - transgression p G N chi = 0 := by
    exact hdiffZero
  have heq :
      classMap p (G ⧸ N) 2 c = transgression p G N chi :=
    sub_eq_zero.mp hclasses
  refine ⟨chi, ?_⟩
  rw [← hc]
  exact heq.symm

/-- The quotient-kernel form of one-sided exactness.  If a two-cocycle on a
surjective target becomes an explicit coboundary after pullback, then, after
identifying the target with the quotient by the kernel, its class is the
transgression of an invariant continuous character of that kernel. -/
theorem exists_transgression_preimage_of_surjective_coboundary
    (Q : Type) [Group Q]
    (q : G →* Q) (hq : Function.Surjective q)
    [T1Space (G ⧸ q.ker)] [Finite (G ⧸ q.ker)]
    (c : Q × Q → ZMod p)
    (hc : ∀ x y z : Q,
      c (y, z) - c (x * y, z) + c (x, y * z) - c (x, y) = 0)
    (b : C(G, ZMod p))
    (hb : ∀ g h : G,
      b h - b (g * h) + b g = c (q g, q h)) :
    let e := QuotientGroup.quotientKerEquivOfSurjective q hq
    let alpha : C((G ⧸ q.ker) × (G ⧸ q.ker), ZMod p) :=
      ⟨fun xy ↦ c (e xy.1, e xy.2), continuous_of_discreteTopology⟩
    ∃ chi : NormalGeneratorBound.invariantContinuousHom p G q.ker,
      classMap p (G ⧸ q.ker) 2
          (ofIsCocycle2 p (G ⧸ q.ker) alpha (by
            intro x y z
            simpa [alpha] using hc (e x) (e y) (e z))) =
        transgression p G q.ker chi := by
  let e := QuotientGroup.quotientKerEquivOfSurjective q hq
  let alpha : C((G ⧸ q.ker) × (G ⧸ q.ker), ZMod p) :=
    ⟨fun xy ↦ c (e xy.1, e xy.2), continuous_of_discreteTopology⟩
  have halpha : IsCocycle2 p (G ⧸ q.ker) alpha := by
    intro x y z
    simpa [alpha] using hc (e x) (e y) (e z)
  let cycle : Cocycles p (G ⧸ q.ker) 2 :=
    ofIsCocycle2 p (G ⧸ q.ker) alpha halpha
  let beta : C(G × G, ZMod p) :=
    alpha.comp
      ⟨fun gh ↦ ((gh.1 : G ⧸ q.ker), (gh.2 : G ⧸ q.ker)),
        (continuous_quotientMk G q.ker).comp continuous_fst |>.prodMk
          ((continuous_quotientMk G q.ker).comp continuous_snd)⟩
  have hbeta : IsCoboundary2 p G beta := by
    refine ⟨b, ?_⟩
    intro g h
    change c (q g, q h) = b h - b (g * h) + b g
    exact (hb g h).symm
  let x := classMap p (G ⧸ q.ker) 2 cycle
  have hx : x ∈ LinearMap.ker
      (inflation p G (G ⧸ q.ker) (QuotientGroup.mk' q.ker)
        (continuous_quotientMk G q.ker)) := by
    rw [LinearMap.mem_ker]
    dsimp only [x]
    rw [inflation_classMap]
    apply (classMap_eq_zero_iff p G 2 _).mpr
    have hmem := ofProd_mem_coboundaries_of_isCoboundary2 p G beta hbeta
    have heq :
        ((cocyclePullback p G (G ⧸ q.ker) (QuotientGroup.mk' q.ker)
          (continuous_quotientMk G q.ker) 2 cycle :
            Cocycles p G 2) : Cochain p G 2) = ofProd p G beta := by
      apply Cochain.ext
      intro gs
      rfl
    rw [heq]
    exact hmem
  obtain ⟨chi, hchi⟩ :=
    ker_inflation_le_range_transgression p G q.ker hx
  exact ⟨chi, hchi.symm⟩

/-- The concrete dimension consequence of one-sided exactness. -/
theorem cohomology_finite_and_finrank_le
    [T1Space (G ⧸ N)] [Finite (G ⧸ N)]
    [FiniteDimensional (ZMod p) (Cohomology p G 2)]
    [FiniteDimensional (ZMod p)
      (NormalGeneratorBound.invariantContinuousHom p G N)] :
    FiniteDimensional (ZMod p) (Cohomology p (G ⧸ N) 2) ∧
      Module.finrank (ZMod p) (Cohomology p (G ⧸ N) 2) ≤
        Module.finrank (ZMod p) (Cohomology p G 2) +
          Module.finrank (ZMod p)
            (NormalGeneratorBound.invariantContinuousHom p G N) := by
  let inf := inflation p G (G ⧸ N) (QuotientGroup.mk' N)
    (continuous_quotientMk G N)
  let trans := transgression p G N
  have hker : LinearMap.ker inf ≤ LinearMap.range trans :=
    ker_inflation_le_range_transgression p G N
  let inc : LinearMap.ker inf →ₗ[ZMod p] LinearMap.range trans :=
    Submodule.inclusion hker
  have hinc : Function.Injective inc := Submodule.inclusion_injective hker
  letI : FiniteDimensional (ZMod p) (LinearMap.ker inf) :=
    FiniteDimensional.of_injective inc hinc
  letI : FiniteDimensional (ZMod p) (LinearMap.range inf) :=
    FiniteDimensional.of_injective (LinearMap.range inf).subtype
      (Submodule.subtype_injective _)
  have hrankNat :
      Module.rank (ZMod p) (Cohomology p (G ⧸ N) 2) =
        (Module.finrank (ZMod p) (LinearMap.range inf) +
          Module.finrank (ZMod p) (LinearMap.ker inf) : ℕ) := by
    calc
      Module.rank (ZMod p) (Cohomology p (G ⧸ N) 2) =
          Module.rank (ZMod p) (LinearMap.range inf) +
            Module.rank (ZMod p) (LinearMap.ker inf) :=
        (LinearMap.rank_range_add_rank_ker inf).symm
      _ = (Module.finrank (ZMod p) (LinearMap.range inf) : Cardinal) +
            (Module.finrank (ZMod p) (LinearMap.ker inf) : Cardinal) := by
        rw [Module.finrank_eq_rank', Module.finrank_eq_rank']
      _ = (Module.finrank (ZMod p) (LinearMap.range inf) +
            Module.finrank (ZMod p) (LinearMap.ker inf) : ℕ) := by
        simp
  letI : FiniteDimensional (ZMod p) (Cohomology p (G ⧸ N) 2) :=
    FiniteDimensional.of_rank_eq_nat hrankNat
  constructor
  · infer_instance
  · have hnullity := LinearMap.finrank_range_add_finrank_ker inf
    have hrange :
        Module.finrank (ZMod p) (LinearMap.range inf) ≤
          Module.finrank (ZMod p) (Cohomology p G 2) :=
      (LinearMap.range inf).finrank_le
    have hkerRange :
        Module.finrank (ZMod p) (LinearMap.ker inf) ≤
          Module.finrank (ZMod p) (LinearMap.range trans) :=
      LinearMap.finrank_le_finrank_of_injective hinc
    have htrans :
        Module.finrank (ZMod p) (LinearMap.range trans) ≤
          Module.finrank (ZMod p)
            (NormalGeneratorBound.invariantContinuousHom p G N) :=
      LinearMap.finrank_range_le trans
    omega

/-- If the quotient is finite, killing a closed normal subgroup increases the
relation rank by at most the dimension of its invariant continuous `H¹`. -/
theorem relationRank_quotient_le_of_finite
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space (G ⧸ N)] [CompactSpace (G ⧸ N)]
    [TotallyDisconnectedSpace (G ⧸ N)] [Finite (G ⧸ N)]
    (hG2 : H2Finite p G)
    (hInv : NormalGeneratorBound.InvariantContinuousHomFinite p G N) :
    relationRank p (G ⧸ N) ≤
      relationRank p G +
        NormalGeneratorBound.invariantContinuousHomRank p G N := by
  letI : FiniteDimensional (ZMod p)
      (continuousCohomology 2 (trivialZModpRep p G)) := hG2
  let eG := InhomogeneousHomogeneousIsoInternal.cohomologyIso p G 2
  letI : FiniteDimensional (ZMod p) (Cohomology p G 2) :=
    FiniteDimensional.of_injective eG.toLinearMap eG.injective
  letI : FiniteDimensional (ZMod p)
      (NormalGeneratorBound.invariantContinuousHom p G N) := hInv
  have hconcrete := cohomology_finite_and_finrank_le p G N
  letI : FiniteDimensional (ZMod p) (Cohomology p (G ⧸ N) 2) :=
    hconcrete.1
  let eQ := InhomogeneousHomogeneousIsoInternal.cohomologyIso p (G ⧸ N) 2
  change
    Module.finrank (ZMod p)
        (continuousCohomology 2 (trivialZModpRep p (G ⧸ N))) ≤
      Module.finrank (ZMod p)
          (continuousCohomology 2 (trivialZModpRep p G)) +
        Module.finrank (ZMod p)
          (NormalGeneratorBound.invariantContinuousHom p G N)
  rw [← eQ.finrank_eq, ← eG.finrank_eq]
  exact hconcrete.2

/-- The finite-quotient five-term bound in the exact normal-generator form
used by the tower argument. -/
theorem relationRank_closedNormalClosure_quotient_le_of_finite
    [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG2 : H2Finite p G) {k : ℕ} (g : Fin k → G)
    [Finite (G ⧸ closedNormalClosureRange g)] :
    relationRank p (G ⧸ closedNormalClosureRange g) ≤
      relationRank p G + k := by
  let N : Subgroup G := closedNormalClosureRange g
  letI : N.Normal := by
    dsimp only [N]
    infer_instance
  letI : IsClosed (N : Set G) := by
    dsimp only [N]
    exact closedNormalClosureRange.isClosed g
  letI : T2Space (G ⧸ N) := inferInstance
  letI : TotallyDisconnectedSpace (G ⧸ N) :=
    QuotientGroup.totallyDisconnectedSpace N (by infer_instance)
  have hinv := NormalGeneratorBound.finite_and_rank_le_normal_generators
    p G g N (by rfl)
  have hrel := relationRank_quotient_le_of_finite p G N hG2 hinv.1
  change relationRank p (G ⧸ N) ≤ relationRank p G + k
  exact hrel.trans (Nat.add_le_add_left hinv.2 _)

end FiniteQuotientFiveTerm
end Submission.Tower
