import Submission.Tower.Cohomology.DegreeTwoFiniteQuotientRank
import Submission.Tower.Cohomology.FiniteQuotientFiveTerm

namespace Submission.Tower.ModThreeFiniteQuotientRank

open InhomogeneousCochains
open InhomogeneousClassAPI
open FiniteQuotientTorsionDescent

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Inflation from an open normal quotient into concrete continuous
inhomogeneous mod-three cohomology. -/
noncomputable def inflation (N : OpenNormalSubgroup G) :
    Cohomology 3 (G ⧸ (N : Subgroup G)) 2 →ₗ[ZMod 3]
    Cohomology 3 G 2 :=
  FiniteQuotientFiveTerm.inflation 3 G (G ⧸ (N : Subgroup G))
    (QuotientGroup.mk' (N : Subgroup G))
      (FiniteQuotientFiveTerm.continuous_quotientMk G (N : Subgroup G))

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Every finite family of continuous degree-two mod-three classes descends
simultaneously to one finite quotient. -/
theorem family_exists_common_finite_descent
    {I : Type} [Finite I]
    (x : I → Cohomology 3 G 2) :
    ∃ (N : OpenNormalSubgroup G)
      (y : I → Cohomology 3 (G ⧸ (N : Subgroup G)) 2),
      ∀ i, inflation G N (y i) = x i := by
  classical
  choose c hrep using fun i =>
    Submodule.mkQ_surjective
      (coboundariesInCocycles 3 G 2) (x i)
  let lc (i : I) :
      LocallyConstantClassAPI.Cocycles G (ZMod 3) 2 :=
    ⟨{
      toFun := c i
      isLocallyConstant :=
        (IsLocallyConstant.iff_continuous _).mpr (c i).1.continuous }, by
      apply LocallyConstantCochains.Cochain.ext
      intro q
      rw [show q = ![q 0, q 1, q 2] by
        ext j
        fin_cases j <;> rfl]
      rw [LocallyConstantCochains.d_two_apply]
      have hc := FiniteQuotientFiveTerm.cochainToProd_isCocycle2
        3 G (c i) (q 0) (q 1) (q 2)
      have hpair (g h : G) :
          FiniteQuotientFiveTerm.pairTuple (g, h) = ![g, h] := by
        funext j
        fin_cases j <;> rfl
      change
        (c i).1 ![q 1, q 2] - (c i).1 ![q 0 * q 1, q 2] +
            (c i).1 ![q 0, q 1 * q 2] - (c i).1 ![q 0, q 1] = 0
      simpa only [FiniteQuotientFiveTerm.cochainToProd_apply, hpair] using hc⟩
  let cp : LocallyConstantClassAPI.Cocycles G (I → ZMod 3) 2 :=
    DegreeTwoFiniteQuotientRank.cocyclePi G lc
  let bp : LocallyConstantCochains.Cochain G (I → ZMod 3) 1 := 0
  have hthree : 3 • (cp :
      LocallyConstantCochains.Cochain G (I → ZMod 3) 2) =
      LocallyConstantCochains.d G (I → ZMod 3) 1 bp := by
    apply LocallyConstantCochains.Cochain.ext
    intro q
    funext i
    simp only [bp, map_zero]
    exact ZModModule.char_nsmul_eq_zero 3 _
  obtain ⟨D⟩ := FiniteQuotientTorsionDescent.exists_descent
    G (I → ZMod 3) 3 cp cp.2 bp hthree
  let Q := G ⧸ (D.N : Subgroup G)
  letI : Finite Q := FiniteQuotientTorsionDescent.quotient_finite
    G (I → ZMod 3) D
  letI : IsClosed (D.N : Set G) := D.N.toOpenSubgroup.isClosed
  letI : T1Space Q := QuotientGroup.instT1Space
  letI : DiscreteTopology Q := Finite.instDiscreteTopology
  let alpha (i : I) : C(Q × Q, ZMod 3) :=
    ⟨fun qr => D.data.cocycle qr i, continuous_of_discreteTopology⟩
  have halpha (i : I) : IsCocycle2 3 Q (alpha i) := by
    intro g h k
    exact congrFun (D.data.cocycle_condition g h k) i
  let y (i : I) : Cohomology 3 Q 2 :=
    classMap 3 Q 2 (ofIsCocycle2 3 Q (alpha i) (halpha i))
  refine ⟨D.N, y, ?_⟩
  intro i
  rw [show inflation G D.N (y i) =
      classMap 3 G 2
        (FiniteQuotientFiveTerm.cocyclePullback 3 G Q
          (QuotientGroup.mk' (D.N : Subgroup G))
          (FiniteQuotientFiveTerm.continuous_quotientMk
            G (D.N : Subgroup G)) 2
          (ofIsCocycle2 3 Q (alpha i) (halpha i))) by
        exact FiniteQuotientFiveTerm.inflation_classMap
          3 G Q (QuotientGroup.mk' (D.N : Subgroup G))
            (FiniteQuotientFiveTerm.continuous_quotientMk
              G (D.N : Subgroup G))
              (ofIsCocycle2 3 Q (alpha i) (halpha i))]
  rw [← hrep i]
  apply congrArg (classMap 3 G 2)
  apply Subtype.ext
  apply Cochain.ext
  intro q
  rw [show q = ![q 0, q 1] by
    ext j
    fin_cases j <;> rfl]
  change D.data.cocycle
      ((QuotientGroup.mk (q 0) : Q), QuotientGroup.mk (q 1)) i =
    (c i).1 ![q 0, q 1]
  exact congrFun (D.pullback_cocycle (q 0) (q 1)) i

/-- A uniform bound on the ranks of finite-quotient inflation images in
concrete continuous mod-three cohomology. -/
def FiniteQuotientInflationRankBound (b : ℕ) : Prop :=
  ∀ N : OpenNormalSubgroup G,
    Module.rank (ZMod 3) (LinearMap.range (inflation G N)) ≤ b

/-- A uniform bound on all finite-quotient inflation images bounds the rank
of global continuous degree-two cohomology. -/
theorem global_rank_le (b : ℕ)
    (hstage : FiniteQuotientInflationRankBound G b) :
    Module.rank (ZMod 3) (Cohomology 3 G 2) ≤ b := by
  by_contra hle
  have hlt : (b : Cardinal) <
      Module.rank (ZMod 3) (Cohomology 3 G 2) :=
    lt_of_not_ge hle
  have hsuc : (b + 1 : ℕ) ≤
      Module.rank (ZMod 3) (Cohomology 3 G 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      Cardinal.natCast_add_one_le_iff.mpr hlt
  obtain ⟨x, hx⟩ := (natCast_le_rank_iff).mp hsuc
  obtain ⟨N, y, hyx⟩ := family_exists_common_finite_descent G x
  let f := inflation G N
  let z : Fin (b + 1) → LinearMap.range f := fun i =>
    ⟨f (y i), ⟨y i, rfl⟩⟩
  have hz : LinearIndependent (ZMod 3) z := by
    apply LinearIndependent.of_comp (LinearMap.range f).subtype
    have hcomp : (LinearMap.range f).subtype ∘ z = x := by
      funext i
      exact hyx i
    rw [hcomp]
    exact hx
  have hsucStage : (b + 1 : ℕ) ≤
      Module.rank (ZMod 3) (LinearMap.range f) :=
    (natCast_le_rank_iff).mpr ⟨z, hz⟩
  have himpossible : ((b + 1 : ℕ) : Cardinal) ≤ (b : Cardinal) :=
    hsucStage.trans (hstage N)
  have himpossible' : (b : Cardinal) + 1 ≤ (b : Cardinal) := by
    simpa only [Nat.cast_add, Nat.cast_one] using himpossible
  exact (lt_irrefl (b : Cardinal))
    (Cardinal.natCast_add_one_le_iff.mp himpossible')

/-- The same uniform finite-quotient bound makes global degree-two
cohomology finite-dimensional. -/
theorem global_finite (b : ℕ)
    (hstage : FiniteQuotientInflationRankBound G b) :
    FiniteDimensional (ZMod 3) (Cohomology 3 G 2) := by
  apply Module.rank_lt_aleph0_iff.mp
  exact (global_rank_le G b hstage).trans_lt Cardinal.natCast_lt_aleph0

/-- Finite-dimensional form of `global_rank_le`. -/
theorem global_finrank_le (b : ℕ)
    (hstage : FiniteQuotientInflationRankBound G b) :
    Module.finrank (ZMod 3) (Cohomology 3 G 2) ≤ b :=
  Module.finrank_le_of_rank_le (global_rank_le G b hstage)

end Submission.Tower.ModThreeFiniteQuotientRank
