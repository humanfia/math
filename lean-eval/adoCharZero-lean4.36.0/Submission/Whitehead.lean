import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

namespace Submission.Whitehead

universe u

open LieModule.Cohomology

variable {K S M : Type u} [Field K] [LieRing S] [LieAlgebra K S]
  [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A finite-dimensional semisimple Lie algebra is perfect. -/
theorem derivedSeries_one_eq_top [LieAlgebra.IsSemisimple K S] :
    LieAlgebra.derivedSeries K S 1 = ⊤ := by
  apply le_antisymm
  · exact le_top
  · rw [← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := S)]
    apply sSup_le
    intro I hI
    rw [Set.mem_setOf_eq] at hI
    rw [← lie_eq_self_of_isAtom_of_nonabelian I hI
      (LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI)]
    change ⁅I, I⁆ ≤ ⁅(⊤ : LieIdeal K S), ⊤⁆
    exact LieSubmodule.mono_lie (le_top : I ≤ (⊤ : LieIdeal K S)) le_top

/-- The degree-zero Chevalley--Eilenberg differential. -/
def d₀₁ : M →ₗ[K] LieModule.Cohomology.oneCochain K S M where
  toFun m :=
    { toFun := fun x ↦ ⁅x, m⁆
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  map_add' := by
    intro x y
    ext z
    simp
  map_smul' := by
    intro c x
    ext z
    simp

@[simp]
theorem d₀₁_apply (m : M) (x : S) : d₀₁ (K := K) (S := S) m x = ⁅x, m⁆ :=
  rfl

/-- Whitehead H¹ for a trivial coefficient module. -/
theorem whiteheadOne_of_trivial [LieAlgebra.IsSemisimple K S]
    [LieModule.IsTrivial S M]
    (f : LieModule.Cohomology.oneCochain K S M)
    (hf : LieModule.Cohomology.d₁₂ K S M f = 0) :
    ∃ m : M, f = d₀₁ m := by
  have hker : LieAlgebra.derivedSeries K S 1 ≤ LinearMap.ker f := by
    intro z hz
    change z ∈ ((LieAlgebra.derivedSeries K S 1 : LieIdeal K S) :
      LieSubalgebra K S).toSubmodule at hz
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hz
    refine Submodule.span_induction (p := fun z _ ↦ z ∈ LinearMap.ker f) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, y, rfl⟩
      change f ⁅x, y⁆ = 0
      have hxy := congrArg
        (fun c : LieModule.Cohomology.twoCochain K S M ↦ c x y) hf
      change LieModule.Cohomology.d₁₂ K S M f x y = 0 at hxy
      rw [LieModule.Cohomology.d₁₂_apply_apply_ofTrivial] at hxy
      simpa using hxy
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      exact Submodule.smul_mem _ c hx
  refine ⟨0, ?_⟩
  have hker' : (⊤ : Submodule K S) ≤ LinearMap.ker f := by
    rw [← show ((⊤ : LieIdeal K S) : LieSubalgebra K S).toSubmodule =
      (⊤ : Submodule K S) by rfl]
    rw [← derivedSeries_one_eq_top (K := K) (S := S)]
    exact hker
  have hfzero : f = 0 :=
    LinearMap.ker_eq_top.mp (eq_top_iff.mpr hker')
  rw [hfzero]
  ext x
  simp [d₀₁]

/-- A faithful nilrepresentation is an Engel witness for the Lie algebra itself. -/
theorem isNilpotent_of_faithful_nilrepresentation
    [FiniteDimensional K S] [FiniteDimensional K M]
    (hfaith : Function.Injective (LieModule.toEnd K S M))
    (hnil : LieModule.IsNilpotent S M) : LieRing.IsNilpotent S := by
  let A := (LieModule.toEnd K S M).range
  letI : LieModule.IsNilpotent A M := by
    change LieModule.IsNilpotent (LieModule.toEnd K S M).range M
    exact (LieModule.isNilpotent_range_toEnd_iff K S M).mpr hnil
  have hpointwise : ∀ a : A, IsNilpotent (a : Module.End K M) := by
    intro a
    have ha := (LieModule.isNilpotent_iff_forall' (R := K) (L := A) (M := M)).mp
      (by infer_instance) a
    change IsNilpotent ((LieModule.toEnd K A M) a)
    exact ha
  letI : LieRing.IsNilpotent A := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K) (L := A)]
    intro a
    exact LieAlgebra.isNilpotent_ad_of_isNilpotent (hpointwise a)
  have hrange : Function.Injective (LieModule.toEnd K S M).rangeRestrict := by
    intro x y hxy
    apply hfaith
    exact congrArg Subtype.val hxy
  exact hrange.lieAlgebra_isNilpotent

/-- The trace form of a faithful finite-dimensional representation of a semisimple Lie algebra is
nondegenerate. -/
theorem traceForm_nondegenerate_of_faithful
    [CharZero K] [FiniteDimensional K S] [FiniteDimensional K M]
    [LieAlgebra.HasTrivialRadical K S]
    (hfaith : Function.Injective (LieModule.toEnd K S M)) :
    (LieModule.traceForm K S M).Nondegenerate := by
  let B := LieModule.traceForm K S M
  let N : LieIdeal K S :=
    LieAlgebra.InvariantForm.orthogonal B
      (LieModule.traceForm_lieInvariant K S M) ⊤
  have htraceZero : LieModule.traceForm K N M = 0 := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change B (x : S) (y : S) = 0
    rw [LieModule.traceForm_comm K S M]
    exact (LieAlgebra.InvariantForm.mem_orthogonal B
      (LieModule.traceForm_lieInvariant K S M) ⊤ (x : S)).mp x.2 _
        (by simp)
  let D := LieAlgebra.derivedSeries K N 1
  letI : LieModule.IsNilpotent D M :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htraceZero
  have hfaithD : Function.Injective (LieModule.toEnd K D M) := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply hfaith
    exact hxy
  letI : LieRing.IsNilpotent D :=
    isNilpotent_of_faithful_nilrepresentation hfaithD (by infer_instance)
  have hNsolv : LieAlgebra.IsSolvable N := by
    letI : LieAlgebra.IsSolvable D := LieAlgebra.isSolvable_of_isNilpotent D
    obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable K D
    apply LieAlgebra.IsSolvable.mk (R := K) (L := N) (k := k + 1)
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
    change LieAlgebra.derivedSeriesOfIdeal K N (k + 1) ⊤ = ⊥
    rw [LieAlgebra.derivedSeriesOfIdeal_add]
    exact hk
  letI : LieAlgebra.IsSolvable N := hNsolv
  have hNbot : N = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable N
  refine (LieModule.traceForm_isSymm K S M).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  rw [LinearMap.separatingLeft_iff_ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro x hx
  have hxN : x ∈ N := by
    rw [LieAlgebra.InvariantForm.mem_orthogonal]
    intro y _
    rw [LieModule.traceForm_comm K S M]
    exact LinearMap.congr_fun hx y
  rw [hNbot] at hxN
  exact hxN

section TrivialCoefficients

variable {K S : Type*} [Field K] [CharZero K] [LieRing S] [LieAlgebra K S]
  [FiniteDimensional K S] [LieAlgebra.HasTrivialRadical K S]

local notation "T" => TrivialLieModule K S K

/-- A scalar-valued two-cocycle, curried as a map to the linear dual. -/
noncomputable def trivialTwoCocycleDual (c : twoCocycle K S T) :
    S →ₗ[K] Module.Dual K S :=
  { toFun := fun x ↦
      { toFun := fun y ↦ TrivialLieModule.equiv K S K ((c : twoCochain K S T) x y)
        map_add' := fun y z ↦ by simp
        map_smul' := fun r y ↦ by simp }
    map_add' := fun x y ↦ by ext z; simp
    map_smul' := fun r x ↦ by ext y; simp }

/-- The linear map represented by a scalar cocycle through the Killing form. -/
noncomputable def trivialTwoCocycleLinear (c : twoCocycle K S T) : S →ₗ[K] S :=
  ((killingForm K S).toDual
    (LieAlgebra.IsKilling.killingForm_nondegenerate K S)).symm.toLinearMap.comp
      (trivialTwoCocycleDual c)

@[simp]
theorem killingForm_trivialTwoCocycleLinear (c : twoCocycle K S T) (x y : S) :
    killingForm K S (trivialTwoCocycleLinear c x) y =
      TrivialLieModule.equiv K S K ((c : twoCochain K S T) x y) := by
  exact (killingForm K S).apply_toDual_symm_apply
    (hB := LieAlgebra.IsKilling.killingForm_nondegenerate K S) _ y

/-- A scalar-valued two-cocycle on a semisimple Lie algebra defines a derivation through the
Killing form. -/
noncomputable def derivationOfTrivialTwoCocycle (c : twoCocycle K S T) :
    LieDerivation K S S := by
  let B := killingForm K S
  have hB : B.Nondegenerate := LieAlgebra.IsKilling.killingForm_nondegenerate K S
  let D : S →ₗ[K] S := trivialTwoCocycleLinear c
  refine
    { toLinearMap := D
      leibniz' := ?_ }
  intro x y
  rw [← sub_eq_zero]
  apply hB.1
  intro z
  have hD (a b : S) : B (D a) b =
      TrivialLieModule.equiv K S K ((c : twoCochain K S T) a b) := by
    exact killingForm_trivialTwoCocycleLinear c a b
  have hc := (mem_twoCocycle_iff_of_trivial (a := (c : twoCochain K S T))).mp c.2
  simp only [map_sub, LinearMap.sub_apply, hD]
  rw [LieModule.traceForm_apply_lie_apply' K S S,
    LieModule.traceForm_apply_lie_apply' K S S, hD, hD]
  have hc' := congrArg (TrivialLieModule.equiv K S K) (hc x y z)
  simp only [map_add] at hc'
  linear_combination -hc'

@[simp]
theorem killingForm_derivationOfTrivialTwoCocycle (c : twoCocycle K S T) (x y : S) :
    killingForm K S (derivationOfTrivialTwoCocycle c x) y =
      TrivialLieModule.equiv K S K ((c : twoCochain K S T) x y) := by
  change killingForm K S (trivialTwoCocycleLinear c x) y = _
  exact killingForm_trivialTwoCocycleLinear c x y

/-- The second Whitehead lemma for one-dimensional trivial coefficients. -/
theorem whiteheadTwo_of_trivialScalar (c : twoCocycle K S T) :
    ∃ f : oneCochain K S T, d₁₂ K S T f = c := by
  obtain ⟨a, ha⟩ := LieDerivation.IsKilling.exists_eq_ad
    (derivationOfTrivialTwoCocycle c)
  let f : oneCochain K S T :=
    { toFun := fun x ↦ -(killingForm K S a x)
      map_add' := fun x y ↦ by simp only [map_add, neg_add_rev]; abel
      map_smul' := fun r x ↦ by
        change -(killingForm K S a (r • x)) = r * -(killingForm K S a x)
        rw [map_smul]
        exact (mul_neg _ _).symm }
  refine ⟨f, ?_⟩
  ext x y
  change d₁₂ K S T f x y = (c : twoCochain K S T) x y
  rw [d₁₂_apply_apply_ofTrivial]
  change -(-killingForm K S a ⁅x, y⁆) = (c : twoCochain K S T) x y
  rw [neg_neg]
  rw [← LieModule.traceForm_apply_lie_apply K S S]
  have hax : derivationOfTrivialTwoCocycle c x = ⁅a, x⁆ := by
    rw [← ha]
    calc
      ((LieDerivation.ad K S a) : S →ₗ[K] S) x = LieAlgebra.ad K S a x := by
        exact LinearMap.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply a) x
      _ = ⁅a, x⁆ := LieAlgebra.ad_apply K S a x
  rw [← hax]
  exact killingForm_derivationOfTrivialTwoCocycle c x y

end TrivialCoefficients

section TraceDualBasis

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A fixed finite basis used to write the trace-dual Casimir tensor. -/
noncomputable def traceBasis : Module.Basis (Fin (Module.finrank K V)) K V :=
  Module.finBasis K V

/-- The basis dual to `traceBasis` for a chosen nondegenerate trace form. -/
noncomputable def traceDualBasis (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) :
    Module.Basis (Fin (Module.finrank K V)) K V := B.dualBasis hB traceBasis

theorem sum_traceBasis_dual (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (hBsymm : B.IsSymm) (v : V) :
    ∑ i, B v (traceDualBasis B hB i) • traceBasis (K := K) (V := V) i = v := by
  let b := traceBasis (K := K) (V := V)
  let d := traceDualBasis B hB
  have hdb : B.dualBasis hB d = b := by
    exact B.dualBasis_dualBasis hB hBsymm b
  calc
    ∑ i, B v (d i) • b i = ∑ i, b.repr v i • b i := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      calc
        B v (d i) = (B.dualBasis hB d).repr v i :=
          (B.dualBasis_repr_apply hB d v i).symm
        _ = b.repr v i := by rw [hdb]
    _ = v := b.sum_repr v

theorem sum_traceDualBasis (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (v : V) :
    ∑ i, B v (traceBasis (K := K) (V := V) i) • traceDualBasis B hB i = v := by
  let b := traceBasis (K := K) (V := V)
  let d := traceDualBasis B hB
  calc
    ∑ i, B v (b i) • d i = ∑ i, d.repr v i • d i := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact (B.dualBasis_repr_apply hB b v i).symm
    _ = v := d.sum_repr v

end TraceDualBasis

section TraceDualTensor

variable {K S G N : Type*} [Field K] [LieRing S]
  [AddCommGroup G] [Module K G] [LieRingModule S G]
  [FiniteDimensional K G] [AddCommGroup N] [Module K N]

/-- The dual tensor of a nondegenerate invariant symmetric form is adjoint-invariant. -/
theorem sum_lie_traceBasis_dual_eq_zero
    (B : LinearMap.BilinForm K G) (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (hBinv : B.lieInvariant S) (F : G →ₗ[K] G →ₗ[K] N) (x : S) :
    ∑ i, (F ⁅x, traceBasis (K := K) (V := G) i⁆ (traceDualBasis B hB i) +
      F (traceBasis (K := K) (V := G) i) ⁅x, traceDualBasis B hB i⁆) = 0 := by
  let b := traceBasis (K := K) (V := G)
  let d := traceDualBasis B hB
  change ∑ i, (F ⁅x, b i⁆ (d i) + F (b i) ⁅x, d i⁆) = 0
  have hb (v : G) : ∑ j, B v (d j) • b j = v := sum_traceBasis_dual B hB hBsymm v
  have hd (v : G) : ∑ j, B v (b j) • d j = v := sum_traceDualBasis B hB v
  have hleft (i) : F ⁅x, b i⁆ (d i) = ∑ j, B ⁅x, b i⁆ (d j) • F (b j) (d i) := by
    nth_rw 1 [← hb ⁅x, b i⁆]
    simp
  have hright (i) : F (b i) ⁅x, d i⁆ = ∑ j, B ⁅x, d i⁆ (b j) • F (b i) (d j) := by
    nth_rw 1 [← hd ⁅x, d i⁆]
    simp
  have hcoeff (i j) : B ⁅x, d i⁆ (b j) = -B ⁅x, b j⁆ (d i) := by
    rw [hBinv]
    congr 1
    exact hBsymm.eq _ _
  rw [Finset.sum_add_distrib]
  simp_rw [hleft, hright, hcoeff]
  rw [Finset.sum_comm]
  simp only [neg_smul, Finset.sum_neg_distrib]
  abel

end TraceDualTensor

section Casimir

variable {K G M : Type*} [Field K] [LieRing G] [LieAlgebra K G]
  [AddCommGroup M] [Module K M] [LieRingModule G M] [LieModule K G M]
  [FiniteDimensional K G]

/-- The Casimir endomorphism associated to the trace form of a faithful representation. -/
noncomputable def casimir
    (hB : (LieModule.traceForm K G M).Nondegenerate) : Module.End K M :=
  ∑ i, (LieModule.toEnd K G M (traceBasis (K := K) (V := G) i)).comp
    (LieModule.toEnd K G M (traceDualBasis (LieModule.traceForm K G M) hB i))

@[simp]
theorem casimir_apply (hB : (LieModule.traceForm K G M).Nondegenerate) (m : M) :
    casimir hB m = ∑ i, ⁅traceBasis (K := K) (V := G) i,
      ⁅traceDualBasis (LieModule.traceForm K G M) hB i, m⁆⁆ := by
  rw [casimir]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  rfl

theorem trace_casimir (hB : (LieModule.traceForm K G M).Nondegenerate) :
    LinearMap.trace K M (casimir hB) = (Module.finrank K G : K) := by
  classical
  rw [casimir, map_sum]
  change ∑ i, LieModule.traceForm K G M (traceBasis (K := K) (V := G) i)
    (traceDualBasis (LieModule.traceForm K G M) hB i) = _
  simp_rw [traceDualBasis, LinearMap.BilinForm.apply_dualBasis_right hB
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K G M))]
  simp

end Casimir

section AmbientCasimir

variable {K S M : Type*} [Field K] [LieRing S] [LieAlgebra K S]
  [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
  [FiniteDimensional K S]

/-- The bilinear product of the two restricted action endomorphisms of an ideal. -/
def idealActionProduct (G : LieIdeal K S) : G →ₗ[K] G →ₗ[K] Module.End K M where
  toFun x :=
    { toFun := fun y ↦ (LieModule.toEnd K G M x).comp (LieModule.toEnd K G M y)
      map_add' := fun y z ↦ by ext m; simp
      map_smul' := fun r y ↦ by ext m; simp }
  map_add' := fun x y ↦ by ext z m; simp
  map_smul' := fun r x ↦ by ext y m; simp

/-- The Casimir operator of an ideal is equivariant for the ambient algebra whenever its trace
form is invariant under the ambient action. -/
noncomputable def casimirHomOfIdeal (G : LieIdeal K S)
    (hB : (LieModule.traceForm K G M).Nondegenerate)
    (hBinv : (LieModule.traceForm K G M).lieInvariant S) : M →ₗ⁅K,S⁆ M where
  toLinearMap := casimir hB
  map_lie' := by
    intro x m
    let B := LieModule.traceForm K G M
    let b := traceBasis (K := K) (V := G)
    let d := traceDualBasis B hB
    have hsum := sum_lie_traceBasis_dual_eq_zero (S := S) (G := G)
      (N := Module.End K M) B hB
      (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K G M))
      hBinv (idealActionProduct (K := K) (S := S) (M := M) G) x
    change ∑ i,
      ((LieModule.toEnd K G M ⁅x, b i⁆).comp (LieModule.toEnd K G M (d i)) +
        (LieModule.toEnd K G M (b i)).comp (LieModule.toEnd K G M ⁅x, d i⁆)) = 0 at hsum
    have hsumM := congrArg (fun f : Module.End K M ↦ f m) hsum
    change casimir hB ⁅x, m⁆ = ⁅x, casimir hB m⁆
    rw [casimir_apply, casimir_apply]
    change (∑ i, ⁅(b i : S), ⁅(d i : S), ⁅x, m⁆⁆⁆) =
      ⁅x, ∑ i, ⁅(b i : S), ⁅(d i : S), m⁆⁆⁆
    rw [lie_sum]
    have hterm (i) :
        ⁅x, ⁅(b i : S), ⁅(d i : S), m⁆⁆⁆ =
          ⁅⁅x, (b i : S)⁆, ⁅(d i : S), m⁆⁆ +
            ⁅(b i : S), ⁅⁅x, (d i : S)⁆, m⁆⁆ +
              ⁅(b i : S), ⁅(d i : S), ⁅x, m⁆⁆⁆ := by
      calc
        ⁅x, ⁅(b i : S), ⁅(d i : S), m⁆⁆⁆ =
            ⁅⁅x, (b i : S)⁆, ⁅(d i : S), m⁆⁆ +
              ⁅(b i : S), ⁅x, ⁅(d i : S), m⁆⁆⁆ := leibniz_lie x (b i : S) _
        _ = _ := by
          rw [leibniz_lie x (d i : S) m, lie_add]
          abel
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LieModule.toEnd_apply_apply, LinearMap.zero_apply] at hsumM
    rw [Finset.sum_add_distrib] at hsumM
    have hsumM' :
        (∑ i, ⁅⁅x, (b i : S)⁆, ⁅(d i : S), m⁆⁆) +
            (∑ i, ⁅(b i : S), ⁅⁅x, (d i : S)⁆, m⁆⁆) = 0 := by
      simpa only [LieSubmodule.coe_bracket, LieIdeal.coe_bracket_of_module] using hsumM
    rw [hsumM', zero_add]

end AmbientCasimir

section ActionKernelComplement

variable {K S M : Type u} [Field K] [CharZero K] [LieRing S] [LieAlgebra K S]
  [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
  [FiniteDimensional K S] [LieAlgebra.HasTrivialRadical K S]

/-- The Killing-orthogonal ideal complementary to the kernel of a representation. -/
noncomputable def actionKernelComplement : LieIdeal K S :=
  (LieModule.ker K S M).killingCompl K S

theorem actionKernel_isCompl :
    IsCompl (LieModule.ker K S M) (actionKernelComplement (K := K) (S := S) (M := M)) :=
  LieIdeal.isCompl_killingCompl (LieModule.ker K S M)

theorem actionKernelComplement_toEnd_injective :
    Function.Injective
      (LieModule.toEnd K (actionKernelComplement (K := K) (S := S) (M := M)) M) := by
  let I := LieModule.ker K S M
  let G := actionKernelComplement (K := K) (S := S) (M := M)
  intro x y hxy
  apply Subtype.ext
  rw [← sub_eq_zero]
  have hI : (x : S) - (y : S) ∈ I := by
    rw [LieModule.mem_ker]
    intro m
    have hm := LinearMap.congr_fun hxy m
    change ⁅(x : S), m⁆ = ⁅(y : S), m⁆ at hm
    rw [sub_lie, hm, sub_self]
  have hG : (x : S) - (y : S) ∈ G := sub_mem x.2 y.2
  have hbot : (x : S) - (y : S) ∈ (⊥ : LieIdeal K S) := by
    rw [← (actionKernel_isCompl (K := K) (S := S) (M := M)).inf_eq_bot]
    exact ⟨hI, hG⟩
  simpa using hbot

theorem killingForm_actionKernelComplement_nondegenerate :
    (killingForm K (actionKernelComplement (K := K) (S := S) (M := M))).Nondegenerate := by
  let I := LieModule.ker K S M
  let G := actionKernelComplement (K := K) (S := S) (M := M)
  let B := killingForm K G
  have hKS : (killingForm K S).Nondegenerate :=
    LieAlgebra.IsKilling.killingForm_nondegenerate K S
  refine (LieModule.traceForm_isSymm K G G).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  rw [LinearMap.separatingLeft_iff_ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro x hx
  have hxG (y : G) : killingForm K S (x : S) (y : S) = 0 := by
    have hxy := LinearMap.congr_fun hx y
    change killingForm K G x y = 0 at hxy
    rw [LieIdeal.killingForm_eq] at hxy
    exact hxy
  have hxS : (x : S) = 0 := by
    apply hKS.1
    intro z
    have hz : z ∈ I.toSubmodule ⊔ G.toSubmodule := by
      have hcompl : IsCompl I.toSubmodule G.toSubmodule := by
        change IsCompl I.toSubmodule ((killingForm K S).orthogonal I.toSubmodule)
        rw [LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
          (LieModule.traceForm_isSymm K S S).isRefl]
        rw [Submodule.disjoint_def]
        intro z hzI hzG
        have hzbot : z ∈ (⊥ : LieIdeal K S) := by
          rw [← (actionKernel_isCompl (K := K) (S := S) (M := M)).inf_eq_bot]
          exact ⟨hzI, hzG⟩
        simpa using hzbot
      rw [hcompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨i, hi, g, hg, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    have hxi : killingForm K S (x : S) i = 0 := by
      rw [LieModule.traceForm_comm K S S]
      exact (LieIdeal.mem_killingCompl K S I).mp x.2 i hi
    rw [hxi, zero_add]
    exact hxG ⟨g, hg⟩
  exact Subtype.ext hxS

theorem actionKernelComplement_isKilling :
    LieAlgebra.IsKilling K (actionKernelComplement (K := K) (S := S) (M := M)) := by
  let G := actionKernelComplement (K := K) (S := S) (M := M)
  have hG : (killingForm K G).Nondegenerate :=
    killingForm_actionKernelComplement_nondegenerate (K := K) (S := S) (M := M)
  constructor
  ext x
  constructor
  · intro hx
    have hx' : ∀ y : G, killingForm K G y x = 0 := fun y ↦
      (LieIdeal.mem_killingCompl K G (⊤ : LieIdeal K G)).mp hx y (by simp)
    have hxzero : x = 0 := by
      apply hG.1
      intro y
      rw [LieModule.traceForm_comm K G G]
      exact hx' y
    simp [hxzero]
  · intro hx
    have hxzero : x = 0 := by simpa using hx
    rw [LieIdeal.mem_killingCompl]
    intro y _
    simp [hxzero]

theorem traceForm_actionKernelComplement_nondegenerate [FiniteDimensional K M] :
    (LieModule.traceForm K
      (actionKernelComplement (K := K) (S := S) (M := M)) M).Nondegenerate := by
  let G := actionKernelComplement (K := K) (S := S) (M := M)
  letI : LieAlgebra.IsKilling K G :=
    actionKernelComplement_isKilling (K := K) (S := S) (M := M)
  exact traceForm_nondegenerate_of_faithful (K := K) (S := G) (M := M)
    (actionKernelComplement_toEnd_injective (K := K) (S := S) (M := M))

omit [CharZero K] [FiniteDimensional K S] [LieAlgebra.HasTrivialRadical K S] in
theorem traceForm_actionKernelComplement_lieInvariant :
    (LieModule.traceForm K
      (actionKernelComplement (K := K) (S := S) (M := M)) M).lieInvariant S := by
  let G := actionKernelComplement (K := K) (S := S) (M := M)
  intro x y z
  change LieModule.traceForm K S M ⁅x, (y : S)⁆ (z : S) =
    -LieModule.traceForm K S M (y : S) ⁅x, (z : S)⁆
  exact LieModule.traceForm_lieInvariant K S M x y z

theorem actionKernelComplement_nontrivial
    (hnottrivial : ¬LieModule.IsTrivial S M) :
    Nontrivial (actionKernelComplement (K := K) (S := S) (M := M)) := by
  let I := LieModule.ker K S M
  let G := actionKernelComplement (K := K) (S := S) (M := M)
  rw [← not_subsingleton_iff_nontrivial]
  intro hG
  have hGbot : G = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have hxzero : (⟨x, hx⟩ : G) = 0 := Subsingleton.elim _ _
    simpa using congrArg Subtype.val hxzero
  have hItop : I = ⊤ := by
    calc
      I = I ⊔ G := by rw [hGbot, sup_bot_eq]
      _ = ⊤ := (actionKernel_isCompl (K := K) (S := S) (M := M)).sup_eq_top
  apply hnottrivial
  refine ⟨?_⟩
  intro x m
  have hx : x ∈ LieModule.ker K S M := by
    change x ∈ I
    rw [hItop]
    exact LieSubmodule.mem_top x
  exact (LieModule.mem_ker K S M x).mp hx m

theorem actionKernelComplement_casimir_injective [FiniteDimensional K M]
    [LieModule.IsIrreducible K S M]
    (hnottrivial : ¬LieModule.IsTrivial S M) :
    Function.Injective
      (casimirHomOfIdeal
        (actionKernelComplement (K := K) (S := S) (M := M))
        (traceForm_actionKernelComplement_nondegenerate (K := K) (S := S) (M := M))
        (traceForm_actionKernelComplement_lieInvariant (K := K) (S := S) (M := M))) := by
  let G := actionKernelComplement (K := K) (S := S) (M := M)
  let hB : (LieModule.traceForm K G M).Nondegenerate :=
    traceForm_actionKernelComplement_nondegenerate (K := K) (S := S) (M := M)
  let C : M →ₗ⁅K,S⁆ M := casimirHomOfIdeal G hB
    (traceForm_actionKernelComplement_lieInvariant (K := K) (S := S) (M := M))
  letI : Nontrivial G :=
    actionKernelComplement_nontrivial (K := K) (S := S) (M := M) hnottrivial
  have hcast : (Module.finrank K G : K) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Module.finrank_pos (R := K) (M := G)))
  have hCne : (C : M →ₗ[K] M) ≠ 0 := by
    intro hC
    have htrace := trace_casimir hB
    change LinearMap.trace K M (C : M →ₗ[K] M) = (Module.finrank K G : K) at htrace
    rw [hC, map_zero] at htrace
    exact hcast htrace.symm
  have hkerne : C.ker ≠ ⊤ := by
    intro hker
    apply hCne
    ext m
    apply LieModuleHom.mem_ker.mp
    rw [hker]
    exact LieSubmodule.mem_top m
  have hker : C.ker = ⊥ :=
    (IsSimpleOrder.eq_bot_or_eq_top C.ker).resolve_right hkerne
  exact (LieModuleHom.ker_eq_bot C).mp hker

end ActionKernelComplement

section CasimirHomotopy

variable {K S M : Type u} [Field K] [LieRing S] [LieAlgebra K S]
  [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
  [FiniteDimensional K S]

/-- The bilinear term obtained by acting with one ideal element on a cocycle value. -/
def cocycleActionProduct (G : LieIdeal K S) (c : twoCocycle K S M) (y : S) :
    G →ₗ[K] G →ₗ[K] M where
  toFun g :=
    { toFun := fun h ↦ ⁅(g : S), (c : twoCochain K S M) (h : S) y⁆
      map_add' := fun h₁ h₂ ↦ by simp
      map_smul' := fun r h ↦ by simp }
  map_add' := fun g₁ g₂ ↦ by ext h; simp
  map_smul' := fun r g ↦ by ext h; simp

/-- The degree-one Casimir homotopy applied to a two-cocycle. -/
noncomputable def casimirOneCochain (G : LieIdeal K S)
    (hB : (LieModule.traceForm K G M).Nondegenerate) (c : twoCocycle K S M) :
    oneCochain K S M where
  toFun x := ∑ i, ⁅(traceBasis (K := K) (V := G) i : S),
    (c : twoCochain K S M)
      (traceDualBasis (LieModule.traceForm K G M) hB i : S) x⁆
  map_add' := fun x y ↦ by
    simp only [map_add, lie_add]
    rw [Finset.sum_add_distrib]
  map_smul' := fun r x ↦ by
    simp only [map_smul, lie_smul]
    rw [Finset.smul_sum]
    simp only [RingHom.id_apply]

omit [FiniteDimensional K S] in
theorem twoCocycle_rearrange (c : twoCocycle K S M) (x y d : S) :
    ⁅x, (c : twoCochain K S M) d y⁆ - ⁅y, (c : twoCochain K S M) d x⁆ -
        (c : twoCochain K S M) d ⁅x, y⁆ =
      ⁅d, (c : twoCochain K S M) x y⁆ +
        (c : twoCochain K S M) ⁅x, d⁆ y -
          (c : twoCochain K S M) x ⁅d, y⁆ := by
  have hc := (mem_twoCocycle_iff (a := (c : twoCochain K S M))).mp c.2
  have hc' := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hc x) d) y
  simp only [d₂₃_apply, LinearMap.zero_apply] at hc'
  rw [← twoCochain_skew (c : twoCochain K S M) d x,
    ← twoCochain_skew (c : twoCochain K S M) d ⁅x, y⁆] at hc'
  simp only [lie_neg] at hc'
  have hskew := twoCochain_skew (c : twoCochain K S M) ⁅d, y⁆ x
  simp only [sub_eq_add_neg] at hc'
  rw [hskew] at hc'
  rw [← sub_eq_zero]
  abel_nf at hc' ⊢
  exact hc'

theorem d_casimirOneCochain_apply (G : LieIdeal K S)
    (hB : (LieModule.traceForm K G M).Nondegenerate)
    (hBinv : (LieModule.traceForm K G M).lieInvariant S)
    (c : twoCocycle K S M) (x y : S) :
    d₁₂ K S M (casimirOneCochain G hB c) x y =
      casimir hB ((c : twoCochain K S M) x y) := by
  let B := LieModule.traceForm K G M
  let b := traceBasis (K := K) (V := G)
  let d := traceDualBasis B hB
  have hsumX := sum_lie_traceBasis_dual_eq_zero (S := S) (G := G) (N := M)
    B hB (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K G M))
    hBinv (cocycleActionProduct G c y) x
  have hsumY := sum_lie_traceBasis_dual_eq_zero (S := S) (G := G) (N := M)
    B hB (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K G M))
    hBinv (cocycleActionProduct G c x) y
  change ∑ i,
      (⁅((⁅x, b i⁆ : G) : S), (c : twoCochain K S M) (d i : S) y⁆ +
        ⁅(b i : S), (c : twoCochain K S M) (((⁅x, d i⁆ : G) : S)) y⁆) = 0 at hsumX
  change ∑ i,
      (⁅((⁅y, b i⁆ : G) : S), (c : twoCochain K S M) (d i : S) x⁆ +
        ⁅(b i : S), (c : twoCochain K S M) (((⁅y, d i⁆ : G) : S)) x⁆) = 0 at hsumY
  rw [d₁₂_apply_apply]
  simp only [casimirOneCochain, casimir_apply]
  change
    ⁅x, ∑ i, ⁅(b i : S), (c : twoCochain K S M) (d i : S) y⁆⁆ -
        ⁅y, ∑ i, ⁅(b i : S), (c : twoCochain K S M) (d i : S) x⁆⁆ -
          (∑ i, ⁅(b i : S), (c : twoCochain K S M) (d i : S) ⁅x, y⁆⁆) =
      ∑ i, ⁅(b i : S), ⁅(d i : S), (c : twoCochain K S M) x y⁆⁆
  rw [lie_sum, lie_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hterm (i) :
      ⁅x, ⁅(b i : S), (c : twoCochain K S M) (d i : S) y⁆⁆ -
          ⁅y, ⁅(b i : S), (c : twoCochain K S M) (d i : S) x⁆⁆ -
            ⁅(b i : S), (c : twoCochain K S M) (d i : S) ⁅x, y⁆⁆ =
        ⁅(b i : S), ⁅(d i : S), (c : twoCochain K S M) x y⁆⁆ +
          (⁅((⁅x, b i⁆ : G) : S), (c : twoCochain K S M) (d i : S) y⁆ +
            ⁅(b i : S), (c : twoCochain K S M) (((⁅x, d i⁆ : G) : S)) y⁆) -
          (⁅((⁅y, b i⁆ : G) : S), (c : twoCochain K S M) (d i : S) x⁆ +
            ⁅(b i : S), (c : twoCochain K S M) (((⁅y, d i⁆ : G) : S)) x⁆) := by
    have hc := twoCocycle_rearrange c x y (d i : S)
    have hcross : (c : twoCochain K S M) x ⁅(d i : S), y⁆ =
        (c : twoCochain K S M) ⁅y, (d i : S)⁆ x := by
      calc
        (c : twoCochain K S M) x ⁅(d i : S), y⁆ =
            -(c : twoCochain K S M) ⁅(d i : S), y⁆ x :=
          neg_eq_iff_eq_neg.mp
            (twoCochain_skew (c : twoCochain K S M) x ⁅(d i : S), y⁆)
        _ = (c : twoCochain K S M) ⁅y, (d i : S)⁆ x := by
          have hl : ⁅y, (d i : S)⁆ = -⁅(d i : S), y⁆ :=
            (lie_skew y (d i : S)).symm
          rw [hl, map_neg]
          exact (LinearMap.neg_apply _ _).symm
    rw [leibniz_lie x (b i : S), leibniz_lie y (b i : S)]
    have hbc := congrArg (fun m : M ↦ ⁅(b i : S), m⁆) hc
    simp only [lie_sub, lie_add] at hbc
    rw [hcross] at hbc
    simp only [LieSubmodule.coe_bracket]
    have hbc' := congrArg (fun z : M ↦ z +
      (⁅⁅x, (b i : S)⁆, (c : twoCochain K S M) (d i : S) y⁆ -
        ⁅⁅y, (b i : S)⁆, (c : twoCochain K S M) (d i : S) x⁆)) hbc
    abel_nf at hbc' ⊢
    exact hbc'
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsumX, hsumY, add_zero, sub_zero]

theorem whiteheadTwo_of_nontrivial_irreducible
    [CharZero K] [FiniteDimensional K M] [LieAlgebra.HasTrivialRadical K S]
    [LieModule.IsIrreducible K S M]
    (hnottrivial : ¬LieModule.IsTrivial S M) (c : twoCocycle K S M) :
    ∃ f : oneCochain K S M, d₁₂ K S M f = c := by
  let G := actionKernelComplement (K := K) (S := S) (M := M)
  let hB : (LieModule.traceForm K G M).Nondegenerate :=
    traceForm_actionKernelComplement_nondegenerate (K := K) (S := S) (M := M)
  let hBinv : (LieModule.traceForm K G M).lieInvariant S :=
    traceForm_actionKernelComplement_lieInvariant (K := K) (S := S) (M := M)
  let C : M →ₗ⁅K,S⁆ M := casimirHomOfIdeal G hB hBinv
  have hCinj : Function.Injective C :=
    actionKernelComplement_casimir_injective (K := K) (S := S) (M := M) hnottrivial
  have hCsurj : Function.Surjective C :=
    LinearMap.injective_iff_surjective.mp hCinj
  let eLin : M ≃ₗ[K] M := LinearEquiv.ofBijective (C : M →ₗ[K] M) ⟨hCinj, hCsurj⟩
  let e : M ≃ₗ⁅K,S⁆ M :=
    { C with
      invFun := eLin.symm
      left_inv := eLin.left_inv
      right_inv := eLin.right_inv }
  let h := casimirOneCochain G hB c
  let f : oneCochain K S M := (e.symm : M →ₗ[K] M).comp h
  refine ⟨f, ?_⟩
  ext x y
  change d₁₂ K S M f x y = (c : twoCochain K S M) x y
  rw [d₁₂_apply_apply]
  change ⁅x, e.symm (h y)⁆ - ⁅y, e.symm (h x)⁆ - e.symm (h ⁅x, y⁆) =
    (c : twoCochain K S M) x y
  have hmap (z : S) (m : M) : ⁅z, e.symm m⁆ = e.symm ⁅z, m⁆ :=
    (LieModuleHom.map_lie e.symm.toLieModuleHom z m).symm
  rw [hmap x (h y), hmap y (h x), ← map_sub, ← map_sub]
  change e.symm (d₁₂ K S M h x y) = (c : twoCochain K S M) x y
  rw [d_casimirOneCochain_apply G hB hBinv c x y]
  change e.symm (e ((c : twoCochain K S M) x y)) = _
  rw [e.symm_apply_apply]

theorem whiteheadTwo_of_trivial_irreducible
    [CharZero K] [FiniteDimensional K M] [LieAlgebra.HasTrivialRadical K S]
    [LieModule.IsIrreducible K S M] [LieModule.IsTrivial S M]
    (c : twoCocycle K S M) :
    ∃ f : oneCochain K S M, d₁₂ K S M f = c := by
  classical
  letI : Nontrivial M := LieModule.nontrivial_of_isIrreducible K S M
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : M, m₀ ≠ 0 := exists_ne 0
  let N : LieSubmodule K S M :=
    { __ := Submodule.span K {m₀}
      lie_mem := by
        intro x m _
        rw [trivial_lie_zero]
        exact Submodule.zero_mem _ }
  have hNne : N ≠ ⊥ := by
    intro hN
    have hm : m₀ ∈ (⊥ : LieSubmodule K S M) := by
      rw [← hN]
      exact Submodule.subset_span (Set.mem_singleton m₀)
    exact hm₀ (by simpa using hm)
  have hNtop : N = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left hNne
  let φ := LinearMap.toSpanSingleton K M m₀
  have hφsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton]
    change N.toSubmodule = ⊤
    rw [hNtop]
    rfl
  let e : K ≃ₗ[K] M := LinearEquiv.ofBijective φ
    ⟨(by
      intro r s hrs
      exact smul_left_injective K hm₀ hrs), hφsurj⟩
  let b : S →ₗ[K] S →ₗ[K] TrivialLieModule K S K :=
    { toFun := fun x ↦
        ((TrivialLieModule.equiv K S K).symm :
            K →ₗ[K] TrivialLieModule K S K).comp
          ((e.symm : M →ₗ[K] K).comp ((c : twoCochain K S M).val x))
      map_add' := fun x y ↦ by
        ext z
        apply (TrivialLieModule.equiv K S K).injective
        simp
      map_smul' := fun r x ↦ by
        ext y
        apply (TrivialLieModule.equiv K S K).injective
        simp }
  have hb_apply (x y : S) :
      TrivialLieModule.equiv K S K (b x y) =
        e.symm ((c : twoCochain K S M) x y) := by
    rfl
  let cT : twoCocycle K S (TrivialLieModule K S K) :=
    { val :=
        { val := b
          property := fun x ↦ by
            apply (TrivialLieModule.equiv K S K).injective
            rw [hb_apply]
            simp only [twoCochain_alt, map_zero] }
      property := by
        rw [mem_twoCocycle_iff_of_trivial]
        have hc := (mem_twoCocycle_iff_of_trivial (a := (c : twoCochain K S M))).mp c.2
        intro x y z
        change b x ⁅y, z⁆ = b ⁅x, y⁆ z + b y ⁅x, z⁆
        apply (TrivialLieModule.equiv K S K).injective
        rw [map_add, hb_apply, hb_apply, hb_apply]
        apply e.injective
        simpa only [map_add, e.apply_symm_apply] using hc x y z }
  obtain ⟨fT, hfT⟩ := whiteheadTwo_of_trivialScalar cT
  let f : oneCochain K S M := (e : K →ₗ[K] M).comp
    ((TrivialLieModule.equiv K S K).comp fT)
  refine ⟨f, ?_⟩
  ext x y
  change d₁₂ K S M f x y = (c : twoCochain K S M) x y
  rw [d₁₂_apply_apply_ofTrivial]
  change -e (TrivialLieModule.equiv K S K (fT ⁅x, y⁆)) =
    (c : twoCochain K S M) x y
  rw [← map_neg]
  have hfTxy : d₁₂ K S (TrivialLieModule K S K) fT x y =
      (cT : twoCochain K S (TrivialLieModule K S K)) x y := by
    rw [hfT]
  rw [d₁₂_apply_apply_ofTrivial] at hfTxy
  have hfTxyK := congrArg (TrivialLieModule.equiv K S K) hfTxy
  rw [map_neg] at hfTxyK
  rw [hfTxyK]
  exact e.apply_symm_apply ((c : twoCochain K S M) x y)

theorem whiteheadTwo_irreducible
    [CharZero K] [FiniteDimensional K M] [LieAlgebra.HasTrivialRadical K S]
    [LieModule.IsIrreducible K S M]
    (c : twoCocycle K S M) :
    ∃ f : oneCochain K S M, d₁₂ K S M f = c := by
  by_cases htrivial : LieModule.IsTrivial S M
  · letI : LieModule.IsTrivial S M := htrivial
    exact whiteheadTwo_of_trivial_irreducible c
  · exact whiteheadTwo_of_nontrivial_irreducible htrivial c

end CasimirHomotopy

section ExtensionSplitting

variable {K S A : Type u} [Field K] [LieRing S] [LieAlgebra K S]
  [LieRing A] [LieAlgebra K A]

/-- An abelian extension with atomic kernel induces an irreducible module on its kernel. -/
theorem LieAlgebra.Extension.ringModuleOf_isIrreducible [IsLieAbelian A]
    (E : LieAlgebra.Extension K A S) (hker : IsAtom E.proj.ker) :
    letI := E.ringModuleOf
    letI := E.lieModuleOf
    LieModule.IsIrreducible K S A := by
  letI := E.ringModuleOf
  letI := E.lieModuleOf
  letI : Nontrivial E.proj.ker :=
    (LieSubmodule.nontrivial_iff_ne_bot K E.L E.L).mpr hker.ne_bot
  letI : Nontrivial A := E.toKer.toLinearEquiv.toEquiv.nontrivial
  apply LieModule.IsIrreducible.mk
  intro N hN
  let I : LieIdeal K E.L :=
    { __ := N.toSubmodule.map E.incl.toLinearMap
      lie_mem := by
        intro x y hy
        rcases hy with ⟨m, hm, rfl⟩
        refine ⟨⁅E.proj x, m⁆, N.lie_mem hm, ?_⟩
        have h := E.ringModuleOf_bracket_proj m x
        have h' := congrArg E.toKer h
        rw [E.toKer.apply_symm_apply] at h'
        have hv := congrArg Subtype.val h'
        change E.incl ⁅E.proj x, m⁆ = ⁅x, E.incl m⁆ at hv
        exact hv }
  have hIle : I ≤ E.proj.ker := by
    intro x hx
    rcases hx with ⟨m, _, rfl⟩
    exact E.incl_apply_mem_ker m
  have hIne : I ≠ ⊥ := by
    intro hI
    apply hN
    apply le_antisymm
    · intro m hm
      have him : E.incl m ∈ I := ⟨m, hm, rfl⟩
      rw [hI] at him
      have heim : E.incl m = 0 := by simpa using him
      have hmzero : m = 0 := E.incl_injective (by simpa using heim)
      exact (LieSubmodule.mem_bot _).mpr hmzero
    · exact bot_le
  have hIker : I = E.proj.ker :=
    (hker.le_iff.mp hIle).resolve_left hIne
  apply top_unique
  intro m _
  have him : E.incl m ∈ I := by
    rw [hIker]
    exact E.incl_apply_mem_ker m
  rcases him with ⟨n, hn, hnm⟩
  have : n = m := E.incl_injective hnm
  exact this ▸ hn

/-- Vanishing of degree-two cocycles corrects a linear section into a Lie section. -/
theorem LieAlgebra.Extension.exists_lieSection_of_whiteheadTwo [IsLieAbelian A]
    (E : LieAlgebra.Extension K A S)
    (hH₂ :
      letI := E.ringModuleOf
      letI := E.lieModuleOf
      ∀ c : twoCocycle K S A, ∃ f : oneCochain K S A, d₁₂ K S A f = c) :
    ∃ s : S →ₗ⁅K⁆ E.L, Function.LeftInverse E.proj s := by
  letI := E.ringModuleOf
  letI := E.lieModuleOf
  obtain ⟨s₀, hs₀comp⟩ := E.proj.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr E.proj_surjective)
  have hs₀ : Function.LeftInverse E.proj s₀ := by
    intro x
    have hx := LinearMap.congr_fun hs₀comp x
    exact hx
  let c₀ := E.twoCocycleOf hs₀
  obtain ⟨f, hf⟩ := hH₂ c₀
  let sLin : S →ₗ[K] E.L := s₀ - E.incl.toLinearMap.comp f
  have hs : Function.LeftInverse E.proj sLin := by
    intro x
    simp [sLin, hs₀ x]
  have hcochain : E.oneCochainOfTwoSplitting hs₀ hs = f := by
    ext x
    apply E.toKer.injective
    apply Subtype.ext
    simp [sLin]
    change E.incl (f x) = E.incl (f x)
    rfl
  have hd := E.d₁₂_oneCochainOfTwoSplitting hs₀ hs
  rw [hcochain, hf] at hd
  change (c₀ : twoCochain K S A) = (c₀ : twoCochain K S A) -
    (E.twoCocycleOf hs : twoCochain K S A) at hd
  have hcs : E.twoCocycleOf hs = 0 := by
    apply Subtype.ext
    ext x y
    have hdxy := congrArg (fun a : twoCochain K S A ↦ a x y) hd
    change (c₀ : twoCochain K S A) x y =
      (c₀ : twoCochain K S A) x y -
        (E.twoCocycleOf hs : twoCochain K S A) x y at hdxy
    exact sub_eq_self.mp hdxy.symm
  let s : S →ₗ⁅K⁆ E.L :=
    { sLin with
      map_lie' := by
        intro x y
        have hcxy : (E.twoCocycleOf hs : twoCochain K S A) x y = 0 := by
          rw [hcs]
          rfl
        change E.toKer.symm
          ⟨⁅sLin x, sLin y⁆ - sLin ⁅x, y⁆, by simp [hs.eq]⟩ = 0 at hcxy
        have hkerxy := congrArg E.toKer hcxy
        rw [E.toKer.apply_symm_apply, map_zero] at hkerxy
        have hval := congrArg Subtype.val hkerxy
        change ⁅sLin x, sLin y⁆ - sLin ⁅x, y⁆ = 0 at hval
        exact (sub_eq_zero.mp hval).symm }
  exact ⟨s, hs⟩

/-- An abelian extension with atomic kernel and semisimple quotient splits. -/
theorem LieAlgebra.Extension.exists_lieSection_of_isAtom [IsLieAbelian A]
    [CharZero K] [FiniteDimensional K S] [FiniteDimensional K A]
    [LieAlgebra.HasTrivialRadical K S]
    (E : LieAlgebra.Extension K A S) (hker : IsAtom E.proj.ker) :
    ∃ s : S →ₗ⁅K⁆ E.L, Function.LeftInverse E.proj s := by
  letI := E.ringModuleOf
  letI := E.lieModuleOf
  letI : LieModule.IsIrreducible K S A := ringModuleOf_isIrreducible E hker
  exact exists_lieSection_of_whiteheadTwo E fun c ↦ whiteheadTwo_irreducible c

end ExtensionSplitting

end Submission.Whitehead
