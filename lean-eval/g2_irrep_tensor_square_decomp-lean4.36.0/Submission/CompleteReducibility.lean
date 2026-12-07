/-
Provenance notice

The following declarations and proof regions are adapted from TauCeti at commit
`6efdf55ff8a3cf3a99c5726c7fae5144180b1986`:

* `finrank_toSubmodule`, from `TauCeti/Algebra/Lie/Submodule/Finrank.lean`;
* `isIrreducible_iff_isAtom`, from `TauCeti/Algebra/Lie/Submodule/Atom.lean`;
* the abstract reduction from `homScalarOn` through
  `HasInvariantOutsideIrreducible.exists_isCompl`, from
  `TauCeti/Algebra/Lie/CompleteReducibility.lean`;
* `isTrivial_of_simple_of_double_action_zero`, specialized from
  `isTrivial_of_derivedSeries_one_eq_top_of_lie_lie_eq_zero` in
  `TauCeti/Algebra/Lie/Killing/Perfect.lean`;
* `injective_of_irreducible_of_ne_zero`, specialized to endomorphisms from the injective half of
  `LieModule.bijective_of_ne_zero` in `TauCeti/Algebra/Lie/Schur.lean`;
* `formTensorEquiv` and `formTensorEquiv_tmul_apply`, generalized from
  `tensorSquareEquivEnd` and `tensorSquareEquivEnd_tmul_apply` in
  `TauCeti/Analysis/InnerProductSpace/OrthonormalContraction.lean`;
* the restricted-action nontriviality opening and the inclusion/range/kernel-vector tail of
  `hasInvariantOutsideIrreducible_of_simple`, adapted from
  `hasInvariantOutsideIrreducible_of_isKilling` in
  `TauCeti/Algebra/Lie/HighestWeight/CompleteReducibility.lean`.

  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Released under Apache 2.0 license as described in the TauCeti LICENSE.
  Authors: The Tau Ceti contributors

The simple derived-ideal argument and Cartan trace-form proof (apart from the attributed
perfect-action helper), the inverse-form tensor and its Lie invariance and trace properties beyond
the attributed contraction equivalence, and `casimirHom_ne_zero_of_traceForm` are independently
implemented from the accepted numbered natural proof and public Mathlib APIs. The local trace-form
and inverse-tensor declarations replace the unavailable highest-weight Casimir inputs used by
TauCeti's outer proof skeleton.
-/

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

namespace Submission.CompleteReducibility

open LieModule Module

@[simp]
theorem finrank_toSubmodule {R L M : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] (N : LieSubmodule R L M) :
    finrank R N.toSubmodule = finrank R N :=
  rfl

theorem isIrreducible_iff_isAtom {R L M : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] (N : LieSubmodule R L M) :
    LieModule.IsIrreducible R L N ↔ IsAtom N := by
  constructor
  · intro hirr
    have hne : Nontrivial N := LieModule.nontrivial_of_isIrreducible R L N
    refine ⟨(LieSubmodule.nontrivial_iff_ne_bot R L M).1 hne, fun W hW ↦ ?_⟩
    have hcomap : W.comap N.incl ≠ ⊤ := fun hcon ↦
      absurd (le_antisymm hW.le (LieSubmodule.comap_incl_eq_top.1 hcon)) hW.ne
    have hbot := (IsSimpleOrder.eq_bot_or_eq_top (W.comap N.incl)).resolve_right hcomap
    rwa [LieSubmodule.comap_incl_eq_bot, inf_eq_right.2 hW.le] at hbot
  · intro hatom
    have : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot R L M).2 hatom.1
    refine LieModule.IsIrreducible.mk fun W hW ↦ ?_
    by_contra hne
    have hbot : W.map N.incl = ⊥ :=
      hatom.2 _ (LieSubmodule.map_incl_lt_iff_lt_top.2 (lt_top_iff_ne_top.2 hne))
    refine hW ((LieSubmodule.eq_bot_iff W).2 fun z hz ↦ ?_)
    have hmem : (z : M) ∈ W.map N.incl := ⟨z, hz, rfl⟩
    rw [hbot] at hmem
    exact Subtype.ext (by simpa using hmem)

universe v

/-! ### Endomorphisms acting on a submodule by a scalar -/

section Hom

variable {K : Type*} [CommRing K]
variable {L : Type*} [LieRing L] [LieAlgebra K L]
variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- The endomorphisms of `M` carrying `M` into `N` and acting on `N` by a scalar. It is a Lie
submodule of `M →ₗ[K] M` because bracketing with an element of `L` kills `N`. -/
def homScalarOn (N : LieSubmodule K L M) : LieSubmodule K L (M →ₗ[K] M) where
  carrier := {φ | (∀ m, φ m ∈ N) ∧ ∃ c : K, ∀ n ∈ N, φ n = c • n}
  zero_mem' := ⟨fun m ↦ by simp, 0, fun n _ ↦ by simp⟩
  add_mem' := by
    rintro φ ψ ⟨hφ, c, hc⟩ ⟨hψ, c', hc'⟩
    exact ⟨fun m ↦ N.add_mem (hφ m) (hψ m), c + c',
      fun n hn ↦ by simp [hc n hn, hc' n hn, add_smul]⟩
  smul_mem' := by
    rintro a φ ⟨hφ, c, hc⟩
    exact ⟨fun m ↦ N.smul_mem a (hφ m), a * c, fun n hn ↦ by simp [hc n hn, mul_smul]⟩
  lie_mem := by
    rintro x φ ⟨hφ, c, hc⟩
    refine ⟨fun m ↦ ?_, 0, fun n hn ↦ ?_⟩
    · rw [LieHom.lie_apply]
      exact N.sub_mem (N.lie_mem (hφ m)) (hφ _)
    · rw [LieHom.lie_apply, hc n hn, hc _ (N.lie_mem hn), lie_smul, sub_self, zero_smul]

/-- The endomorphisms of `M` carrying `M` into `N` and killing `N`, a Lie submodule of
`homScalarOn` that misses every projection onto a nonzero `N`. -/
def homVanishingOn (N : LieSubmodule K L M) : LieSubmodule K L (M →ₗ[K] M) where
  carrier := {φ | (∀ m, φ m ∈ N) ∧ ∀ n ∈ N, φ n = 0}
  zero_mem' := ⟨fun m ↦ by simp, fun n _ ↦ by simp⟩
  add_mem' := by
    rintro φ ψ ⟨hφ, hc⟩ ⟨hψ, hc'⟩
    exact ⟨fun m ↦ N.add_mem (hφ m) (hψ m), fun n hn ↦ by simp [hc n hn, hc' n hn]⟩
  smul_mem' := by
    rintro a φ ⟨hφ, hc⟩
    exact ⟨fun m ↦ N.smul_mem a (hφ m), fun n hn ↦ by simp [hc n hn]⟩
  lie_mem := by
    rintro x φ ⟨hφ, hc⟩
    refine ⟨fun m ↦ ?_, fun n hn ↦ ?_⟩
    · rw [LieHom.lie_apply]
      exact N.sub_mem (N.lie_mem (hφ m)) (hφ _)
    · rw [LieHom.lie_apply, hc n hn, hc _ (N.lie_mem hn), lie_zero, sub_zero]

/-- Membership in `homScalarOn`: land in `N`, and act on `N` by one scalar. -/
@[simp]
theorem mem_homScalarOn {N : LieSubmodule K L M} {φ : M →ₗ[K] M} :
    φ ∈ homScalarOn N ↔ (∀ m, φ m ∈ N) ∧ ∃ c : K, ∀ n ∈ N, φ n = c • n := (Iff.rfl)

/-- Membership in `homVanishingOn`: land in `N`, and vanish on `N`. -/
@[simp]
theorem mem_homVanishingOn {N : LieSubmodule K L M} {φ : M →ₗ[K] M} :
    φ ∈ homVanishingOn N ↔ (∀ m, φ m ∈ N) ∧ ∀ n ∈ N, φ n = 0 := (Iff.rfl)

/-- Vanishing on `N` is acting on `N` by the scalar `0`. -/
theorem homVanishingOn_le_homScalarOn (N : LieSubmodule K L M) :
    homVanishingOn (L := L) N ≤ homScalarOn N := by
  rintro φ ⟨hφ, hc⟩
  exact mem_homScalarOn.2 ⟨hφ, 0, fun n hn ↦ by rw [hc n hn, zero_smul]⟩

/-- **Bracketing an endomorphism acting scalarly on `N` with an element of `L` produces one
vanishing on `N`.** The bracket again lands in `N` and vanishes there. -/
theorem lie_mem_comap_homVanishingOn (N : LieSubmodule K L M) (x : L)
    (ψ : homScalarOn (L := L) N) :
    ⁅x, ψ⁆ ∈ (homVanishingOn N).comap (homScalarOn N).incl := by
  obtain ⟨hψ, c, hc⟩ := mem_homScalarOn.1 ψ.2
  simp only [LieSubmodule.mem_comap, LieSubmodule.incl_apply, LieSubmodule.coe_bracket]
  refine mem_homVanishingOn.2 ⟨fun m ↦ ?_, fun n hn ↦ ?_⟩
  · rw [LieHom.lie_apply]
    exact N.sub_mem (N.lie_mem (hψ m)) (hψ _)
  · rw [LieHom.lie_apply, hc n hn, hc _ (N.lie_mem hn), lie_smul, sub_self]

end Hom

/-! ### An equivariant projection splits off its image -/

section Projection

variable {K : Type*} [CommRing K]
variable {L : Type*} [LieRing L]
variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M]

/-- **A Lie submodule admitting an equivariant projection is a direct summand.** If an
`L`-equivariant linear endomorphism of `M` takes values in `N` and restricts to the identity on `N`,
then `N` has a complement, namely the kernel of that endomorphism. -/
theorem exists_isCompl_of_equivariant_projection {N : LieSubmodule K L M} {ψ : M →ₗ[K] M}
    (hψmem : ∀ m, ψ m ∈ N) (hψid : ∀ n ∈ N, ψ n = n)
    (hψlie : ∀ (x : L) (m : M), ψ ⁅x, m⁆ = ⁅x, ψ m⁆) :
    ∃ N' : LieSubmodule K L M, IsCompl N N' := by
  -- `ψ` corestricted to `N` is a Lie module hom, and a projection in Mathlib's sense.
  let g : M →ₗ⁅K,L⁆ M := { __ := ψ, map_lie' := fun {x m} ↦ hψlie x m }
  let f : M →ₗ⁅K,L⁆ N := LieModuleHom.codRestrict N g hψmem
  refine ⟨f.ker, ?_⟩
  rw [← LieSubmodule.isCompl_toSubmodule, LieModuleHom.ker_toSubmodule]
  exact LinearMap.isCompl_of_proj fun n ↦ Subtype.ext (hψid n n.2)

end Projection

/-! ### The irreducible input, and the induction that removes irreducibility -/

section Invariant

variable {K : Type*} [Field K]
variable {L : Type*} [LieRing L] [LieAlgebra K L]

variable (K L) in
/-- **The one representation-theoretic input of complete reducibility.** Whenever `L` carries a
finite-dimensional module `M` into a proper *irreducible* Lie submodule `N`, and acts nontrivially
somewhere on `M`, the module `M` has a nonzero `L`-invariant vector outside `N`.

A Casimir operator supplies this: it commutes with the action, its range lies in `N` because `L`
carries `M` into `N`, and it is injective on a nontrivial irreducible `N`, so it fails to be
surjective and hence, in finite dimension, fails to be injective; any nonzero kernel vector is
invariant and outside `N`.

`HasInvariantOutsideIrreducible.exists_isCompl` turns this into complete reducibility. -/
def HasInvariantOutsideIrreducible : Prop :=
  ∀ {M : Type v} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M],
    ∀ [FiniteDimensional K M] (N : LieSubmodule K L M), N ≠ ⊤ →
      (∀ (x : L) (m : M), ⁅x, m⁆ ∈ N) → (∃ (x : L) (m : M), ⁅x, m⁆ ≠ 0) →
      LieModule.IsIrreducible K L N → ∃ w : M, w ∉ N ∧ ∀ x : L, ⁅x, w⁆ = 0

/-- The inductive hypothesis of `HasInvariantOutsideIrreducible.exists_invariant_notMem`:
the conclusion for every module of dimension at most `d`. The induction changes the module, so the
bound has to be carried explicitly. -/
private def InvariantBelow (K : Type*) [Field K] (L : Type*) [LieRing L] [LieAlgebra K L]
    (d : ℕ) : Prop :=
  ∀ {M : Type v} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M],
    ∀ [FiniteDimensional K M] (N : LieSubmodule K L M), finrank K M ≤ d → N ≠ ⊤ →
      (∀ (x : L) (m : M), ⁅x, m⁆ ∈ N) → ∃ w : M, w ∉ N ∧ ∀ x : L, ⁅x, w⁆ = 0

/-- **In `M ⧸ W` the inductive hypothesis produces a vector outside `N` whose brackets land in
`W`.** This is the first half of the reducible step: the quotient by a nonzero `W ≤ N` is smaller,
so the induction applies to it, and pulling the resulting vector back along `W`-cosets turns
invariance in the quotient into `⁅L, v₀⁆ ⊆ W` upstairs. -/
private theorem exists_notMem_forall_lie_mem_of_le {d : ℕ} (ih : InvariantBelow.{v} K L d)
    {M : Type v} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    {N W : LieSubmodule K L M} [FiniteDimensional K (M ⧸ W)] (hquot : finrank K (M ⧸ W) ≤ d)
    (hN : N ≠ ⊤) (htriv : ∀ (x : L) (m : M), ⁅x, m⁆ ∈ N) (hWle : W ≤ N) :
    ∃ v₀ : M, v₀ ∉ N ∧ ∀ x : L, ⁅x, v₀⁆ ∈ W := by
  have hNq : N.map (LieSubmodule.Quotient.mk' W) ≠ ⊤ := by
    intro hcon
    refine hN ((LieSubmodule.toSubmodule_inj _ _).1 ?_)
    have hmap : Submodule.map (W : Submodule K M).mkQ (N : Submodule K M) = ⊤ := by
      have := congrArg LieSubmodule.toSubmodule hcon
      rwa [LieSubmodule.toSubmodule_map, LieSubmodule.top_toSubmodule] at this
    have hWN := (Submodule.map_mkQ_eq_top _ _).1 hmap
    rwa [sup_eq_right.2 ((LieSubmodule.toSubmodule_le_toSubmodule _ _).2 hWle)] at hWN
  obtain ⟨w, hwmem, hwinv⟩ := ih (N.map (LieSubmodule.Quotient.mk' W)) hquot hNq
    (by
      intro x q
      induction q using Quotient.inductionOn' with
      | h m => exact ⟨⁅x, m⁆, htriv x m, rfl⟩)
  obtain ⟨v₀, rfl⟩ := LieSubmodule.Quotient.surjective_mk' W w
  refine ⟨v₀, fun hc ↦ hwmem ⟨v₀, hc, rfl⟩, fun x ↦ ?_⟩
  rw [← LieSubmodule.Quotient.mk_eq_zero]
  simpa using hwinv x

/-- **The span of a Lie submodule and one extra vector is carried into that submodule**, provided
every bracket of the extra vector already lies in it. -/
private theorem lie_mem_of_mem_sup_span_singleton {M : Type v} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] {W : LieSubmodule K L M} {v₀ : M}
    (hv₀W : ∀ x : L, ⁅x, v₀⁆ ∈ W) (x : L) {m : M}
    (hm : m ∈ (W : Submodule K M) ⊔ Submodule.span K {v₀}) : ⁅x, m⁆ ∈ W := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hm
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [lie_add, lie_smul]
  exact W.add_mem (W.lie_mem hy) (W.smul_mem c (hv₀W x))

/-- **A vector of `W + K v₀` lying outside `W` lies outside `N`**, when `W ≤ N` and `v₀ ∉ N`. -/
private theorem notMem_of_mem_sup_span_singleton {M : Type v} [AddCommGroup M] [Module K M]
    {N W : Submodule K M} {v₀ p : M} (hWle : W ≤ N) (hv₀N : v₀ ∉ N)
    (hp : p ∈ W ⊔ Submodule.span K {v₀}) (hpW : p ∉ W) : p ∉ N := by
  intro hcon
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hp
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases eq_or_ne c 0 with rfl | hc0
  · exact hpW (by simpa [← hyz] using hy)
  · refine hv₀N ?_
    have hcv : c • v₀ ∈ N := by
      have hsub : c • v₀ = p - y := by rw [← hyz]; abel
      rw [hsub]
      exact N.sub_mem hcon (hWle hy)
    simpa [hc0] using N.smul_mem c⁻¹ hcv

/-- **A vector outside `N` whose brackets land in `W` upgrades to a genuinely invariant one.** This
is the second half of the reducible step. The span `W + K v₀` is carried into `W` by `L`, so it is a
Lie submodule; it has dimension at most `finrank W + 1`, so the induction applies to it with `W`
pulled back inside, and the vector it returns is invariant in `M` and still outside `N`. -/
private theorem exists_invariant_notMem_of_forall_lie_mem {d : ℕ} (ih : InvariantBelow.{v} K L d)
    {M : Type v} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    {N W : LieSubmodule K L M} [FiniteDimensional K W] {v₀ : M} (hWrank : finrank K W + 1 ≤ d)
    (hWle : W ≤ N) (hv₀N : v₀ ∉ N) (hv₀W : ∀ x : L, ⁅x, v₀⁆ ∈ W) :
    ∃ w : M, w ∉ N ∧ ∀ x : L, ⁅x, w⁆ = 0 := by
  let P : LieSubmodule K L M :=
    { __ := (W : Submodule K M) ⊔ Submodule.span K {v₀}
      lie_mem := fun {x m} hm ↦
        Submodule.mem_sup_left (lie_mem_of_mem_sup_span_singleton hv₀W _ hm) }
  have hPmem : ∀ m : M, m ∈ P ↔ m ∈ (W : Submodule K M) ⊔ Submodule.span K {v₀} :=
    fun _ ↦ Iff.rfl
  have hv₀P : v₀ ∈ P :=
    (hPmem _).2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₀))
  have hPrank : finrank K P ≤ d := by
    have hne : v₀ ≠ 0 := fun hc ↦ hv₀N (hc ▸ N.zero_mem)
    have hle := Submodule.finrank_add_le_finrank_add_finrank
      (W : Submodule K M) (Submodule.span K {v₀})
    rw [finrank_span_singleton hne] at hle
    have hP : finrank K (((W : Submodule K M) ⊔ Submodule.span K {v₀} :
        Submodule K M) : Type _) = finrank K P := by
      simpa only [P] using finrank_toSubmodule P
    have hw : finrank K ((W : Submodule K M) : Type _) = finrank K W :=
      finrank_toSubmodule W
    omega
  have : FiniteDimensional K P :=
    Submodule.finiteDimensional_sup (W : Submodule K M) (Submodule.span K {v₀})
  have hWcomap : W.comap P.incl ≠ ⊤ := by
    rw [Ne, LieSubmodule.comap_incl_eq_top]
    exact fun hc ↦ hv₀N (hWle (hc hv₀P))
  obtain ⟨p, hpmem, hpinv⟩ := ih (W.comap P.incl) hPrank hWcomap
    (fun x q ↦ lie_mem_of_mem_sup_span_singleton hv₀W x ((hPmem _).1 q.2))
  refine ⟨(p : M), notMem_of_mem_sup_span_singleton hWle hv₀N ((hPmem _).1 p.2) hpmem,
    fun x ↦ ?_⟩
  simpa only [LieSubmodule.coe_bracket, ZeroMemClass.coe_zero] using
    congrArg Subtype.val (hpinv x)

/-- **The reducible step.** If the proper submodule `N` admits a Lie submodule `W` that is neither
`⊥` nor `N`, then `M` has an invariant vector outside `N`.

The irreducible input is not used here; it enters only on the irreducible branch. -/
private theorem exists_invariant_notMem_of_ne_bot_of_ne_of_le {d : ℕ}
    (ih : InvariantBelow.{v} K L d)
    {M : Type v} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] {N W : LieSubmodule K L M} (hrank : finrank K M ≤ d + 1)
    (hN : N ≠ ⊤) (htriv : ∀ (x : L) (m : M), ⁅x, m⁆ ∈ N) (hWbot : W ≠ ⊥) (hWN : W ≠ N)
    (hWle : W ≤ N) : ∃ w : M, w ∉ N ∧ ∀ x : L, ⁅x, w⁆ = 0 := by
  -- The inductive hypothesis is used twice: on the quotient `M ⧸ W`, which is strictly smaller
  -- because `W` is nonzero, to get a vector outside `N` whose brackets land in `W`; and then,
  -- through `exists_invariant_notMem_of_forall_lie_mem`, on `W + K v₀`.
  have hNlt : finrank K N < finrank K M := Submodule.finrank_lt (fun hc ↦ hN
    ((LieSubmodule.toSubmodule_inj _ _).1 (by rw [hc, LieSubmodule.top_toSubmodule])))
  have hWnt : Nontrivial W := (LieSubmodule.nontrivial_iff_ne_bot K L _).2 hWbot
  have hWpos : 0 < finrank K W := finrank_pos_iff.2 hWnt
  have hWsub : (W : Submodule K M) < (N : Submodule K M) :=
    lt_of_le_of_ne ((LieSubmodule.toSubmodule_le_toSubmodule _ _).2 hWle)
      (fun hc ↦ hWN ((LieSubmodule.toSubmodule_inj _ _).1 hc))
  have hWlt : finrank K W < finrank K N := Submodule.finrank_lt_finrank_of_lt hWsub
  have hquot : finrank K (M ⧸ W) ≤ d := by
    -- There is no cross-type conversion here to justify. Mathlib *defines* the Lie-submodule
    -- quotient to be the submodule quotient, `HasQuotient M (LieSubmodule R L M)` being
    -- `⟨fun N => M ⧸ N.toSubmodule⟩` in `Mathlib/Algebra/Lie/Quotient.lean`, and `↥W` carries the
    -- submodule's own carrier. So the submodule rank identity *is* the identity for `M ⧸ W`;
    -- ascribing the type is what states it in that form.
    have hadd : finrank K (M ⧸ W) + finrank K W = finrank K M :=
      Submodule.finrank_quotient_add_finrank (W : Submodule K M)
    omega
  obtain ⟨v₀, hv₀N, hv₀W⟩ := exists_notMem_forall_lie_mem_of_le ih hquot hN htriv hWle
  exact exists_invariant_notMem_of_forall_lie_mem ih (by omega) hWle hv₀N hv₀W

/-- The inductive form of
`HasInvariantOutsideIrreducible.exists_invariant_notMem`, with the dimension of the ambient
module bounded by an explicit `d`, since the induction changes the module. -/
private theorem invariantBelow (h : HasInvariantOutsideIrreducible.{v} K L) (d : ℕ) :
    InvariantBelow.{v} K L d := by
  induction d with
  | zero =>
    intro M _ _ _ _ _ N hrank hN _
    refine absurd ((LieSubmodule.toSubmodule_inj _ _).1 ?_) hN
    rw [LieSubmodule.top_toSubmodule]
    refine Submodule.eq_top_of_finrank_eq ?_
    have := Submodule.finrank_le (N : Submodule K M)
    omega
  | succ d ih =>
    intro M _ _ _ _ _ N hrank hN htriv
    obtain ⟨u, hu⟩ : ∃ u : M, u ∉ N := by
      by_contra hcon
      push Not at hcon
      exact hN (eq_top_iff.2 fun w _ ↦ hcon w)
    by_cases hact : ∀ (x : L) (m : M), ⁅x, m⁆ = 0
    · exact ⟨u, hu, fun x ↦ hact x u⟩
    push Not at hact
    have hNbot : N ≠ ⊥ := by
      rintro rfl
      obtain ⟨x, m, hm⟩ := hact
      exact hm (by simpa using htriv x m)
    by_cases hred : ∃ W : LieSubmodule K L M, W ≠ ⊥ ∧ W ≠ N ∧ W ≤ N
    · -- `N` is reducible: pass to `M ⧸ W`, then to the submodule `W + K v₀`.
      obtain ⟨W, hWbot, hWN, hWle⟩ := hred
      exact exists_invariant_notMem_of_ne_bot_of_ne_of_le ih hrank hN htriv hWbot hWN hWle
    · -- `N` is irreducible: it is an atom, and the input supplies the invariant vector.
      push Not at hred
      have hatom : IsAtom N := ⟨hNbot, fun W hW ↦ by
        by_contra hb
        exact hred W hb hW.ne hW.le⟩
      exact h N hN htriv hact ((isIrreducible_iff_isAtom N).2 hatom)

variable {M : Type v} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- **An invariant vector outside a proper submodule, with no irreducibility hypothesis.** If `L`
carries a finite-dimensional module `M` into a proper Lie submodule `N`, then `M` has an invariant
vector outside `N`.

This is the load-bearing half of complete reducibility: applied inside the endomorphism module
`M →ₗ[K] M` it produces the equivariant projection onto an arbitrary submodule. -/
theorem HasInvariantOutsideIrreducible.exists_invariant_notMem
    (h : HasInvariantOutsideIrreducible.{v} K L) [FiniteDimensional K M]
    (N : LieSubmodule K L M) (hN : N ≠ ⊤) (htriv : ∀ (x : L) (m : M), ⁅x, m⁆ ∈ N) :
    ∃ w : M, w ∉ N ∧ ∀ x : L, ⁅x, w⁆ = 0 :=
  invariantBelow h (finrank K M) N le_rfl hN htriv

/-- **A nonzero Lie submodule admits an `L`-equivariant projection onto it.** There is a linear
endomorphism of `M` taking values in `N`, restricting to the identity on `N`, and commuting with the
action of `L`. -/
theorem HasInvariantOutsideIrreducible.exists_equivariant_projection
    (h : HasInvariantOutsideIrreducible.{v} K L) [FiniteDimensional K M]
    {N : LieSubmodule K L M} (hNbot : N ≠ ⊥) :
    ∃ ψ : M →ₗ[K] M, (∀ m, ψ m ∈ N) ∧ (∀ n ∈ N, ψ n = n) ∧
      ∀ (x : L) (m : M), ψ ⁅x, m⁆ = ⁅x, ψ m⁆ := by
  -- Run the previous step inside `M →ₗ[K] M`: a linear projection onto `N` acts on `N` by the
  -- scalar `1` but does not vanish on `N`, so `homVanishingOn N` is proper inside `homScalarOn N`.
  -- The invariant element returned outside it is equivariant and acts on `N` by a nonzero scalar,
  -- so rescaling turns it into a projection.
  obtain ⟨n₀, hn₀, hn₀0⟩ : ∃ n : M, n ∈ N ∧ n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hNbot ((LieSubmodule.eq_bot_iff _).2 hcon)
  -- A linear projection of `M` onto `N`, not yet equivariant.
  obtain ⟨π, hπmem, hπid⟩ : ∃ π : M →ₗ[K] M, (∀ m, π m ∈ N) ∧ ∀ n ∈ N, π n = n := by
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (N : Submodule K M)
    exact ⟨(N : Submodule K M).projection Q hQ, fun m ↦ Submodule.projection_apply_mem hQ m,
      fun n hn ↦ Submodule.projection_apply_of_mem_left hQ hn⟩
  have hπscal : π ∈ homScalarOn (L := L) N :=
    mem_homScalarOn.2 ⟨hπmem, 1, fun n hn ↦ by rw [hπid n hn, one_smul]⟩
  have hproper : (homVanishingOn N).comap (homScalarOn (L := L) N).incl ≠ ⊤ := by
    rw [Ne, LieSubmodule.comap_incl_eq_top]
    intro hcon
    exact hn₀0 ((hπid n₀ hn₀).symm.trans ((mem_homVanishingOn.1 (hcon hπscal)).2 n₀ hn₀))
  obtain ⟨φ, hφmem, hφinv⟩ :=
    h.exists_invariant_notMem ((homVanishingOn N).comap (homScalarOn (L := L) N).incl) hproper
      (lie_mem_comap_homVanishingOn N)
  rw [LieSubmodule.mem_comap, LieSubmodule.incl_apply] at hφmem
  obtain ⟨hφN, c, hc⟩ := mem_homScalarOn.1 φ.2
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hφmem (mem_homVanishingOn.2 ⟨hφN, fun n hn ↦ by rw [hc n hn, zero_smul]⟩)
  refine ⟨c⁻¹ • (φ : M →ₗ[K] M), fun m ↦ N.smul_mem _ (hφN m), fun n hn ↦ ?_, fun x m ↦ ?_⟩
  · simp [hc n hn, smul_smul, inv_mul_cancel₀ hc0]
  · have hzero : ⁅x, (φ : M →ₗ[K] M)⁆ = 0 := by
      simpa only [LieSubmodule.coe_bracket, ZeroMemClass.coe_zero] using
        congrArg Subtype.val (hφinv x)
    have happ := congrArg (fun g : M →ₗ[K] M ↦ g m) hzero
    simp only [LieHom.lie_apply, LinearMap.zero_apply, sub_eq_zero] at happ
    simp [← happ]

/-- **Complete reducibility.** Every Lie submodule of a finite-dimensional module has a complement,
so the module is a direct sum of irreducibles. -/
theorem HasInvariantOutsideIrreducible.exists_isCompl
    (h : HasInvariantOutsideIrreducible.{v} K L) [FiniteDimensional K M]
    (N : LieSubmodule K L M) : ∃ N' : LieSubmodule K L M, IsCompl N N' := by
  rcases eq_or_ne N ⊥ with rfl | hNbot
  · exact ⟨⊤, isCompl_bot_top⟩
  obtain ⟨ψ, hψmem, hψid, hψlie⟩ := h.exists_equivariant_projection hNbot
  exact exists_isCompl_of_equivariant_projection hψmem hψid hψlie

end Invariant

/-! ### Simple-algebra and trace-form input -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Simple-algebra structure and trace-form nondegeneracy -/

section SimpleTrace

variable {K G : Type*} [Field K] [LieRing G] [LieAlgebra K G]

/-- A simple nonabelian Lie algebra is generated by its brackets. -/
theorem derivedSeries_one_eq_top_of_simple [LieAlgebra.IsSimple K G] :
    LieAlgebra.derivedSeries K G 1 = ⊤ := by
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (LieAlgebra.derivedSeries K G 1) with hzero | htop
  · have habTop : IsLieAbelian (⊤ : LieIdeal K G) :=
      (LieAlgebra.abelian_iff_derived_one_eq_bot (⊤ : LieIdeal K G)).2 hzero
    have habG : IsLieAbelian G :=
      (lie_abelian_iff_equiv_lie_abelian (LieIdeal.topEquiv (R := K) (L := G))).1 habTop
    exfalso
    exact (LieAlgebra.IsSimple.non_abelian K) habG
  · exact htop

variable {V : Type*} [AddCommGroup V] [Module K V]
  [LieRingModule G V] [LieModule K G V]

/-- If every double action vanishes for a simple algebra, then the whole action vanishes.

This specializes TauCeti's perfect-algebra span-induction argument to the locally proved
`derivedSeries_one_eq_top_of_simple`. -/
theorem isTrivial_of_simple_of_double_action_zero [LieAlgebra.IsSimple K G]
    (hdouble : ∀ (x y : G) (v : V), ⁅x, ⁅y, v⁆⁆ = 0) : LieModule.IsTrivial G V := by
  refine ⟨fun {x v} ↦ ?_⟩
  have hcommutator (y z : G) : ⁅⁅y, z⁆, v⁆ = 0 := by
    rw [lie_lie, hdouble, hdouble, sub_zero]
  have hx : x ∈ Submodule.span K {b | ∃ y z : G, ⁅y, z⁆ = b} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq K G,
      derivedSeries_one_eq_top_of_simple (K := K) (G := G)]
    simp
  induction hx using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨y, z, rfl⟩ := hu
      exact hcommutator y z
  | zero => rw [zero_lie]
  | add u w _ _ hu hw => rw [add_lie, hu, hw, add_zero]
  | smul t u _ hu => rw [smul_lie, hu, smul_zero]

variable [CharZero K] [FiniteDimensional K G] [FiniteDimensional K V]

omit [FiniteDimensional K G] in
/-- The trace form of a faithful irreducible representation of a simple algebra is nondegenerate.
If its invariant radical were all of `G`, Cartan's public nilpotence criterion would make the
irreducible module nilpotent and hence trivial, contradicting faithfulness. -/
theorem traceForm_nondegenerate_of_simple_irreducible
    [LieAlgebra.IsSimple K G] [Nontrivial V] [LieModule.IsIrreducible K G V]
    (hfaith : Function.Injective (LieModule.toEnd K G V)) :
    (LieModule.traceForm K G V).Nondegenerate := by
  let B := LieModule.traceForm K G V
  let R : LieIdeal K G :=
    LieAlgebra.InvariantForm.orthogonal B (LieModule.traceForm_lieInvariant K G V) ⊤
  have hRbot : R = ⊥ := by
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top R with hbot | htop
    · exact hbot
    · have hBzero : LieModule.traceForm K G V = 0 := by
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro y
        have hyR : y ∈ R := by rw [htop]; exact LieSubmodule.mem_top y
        exact (LieAlgebra.InvariantForm.mem_orthogonal B
          (LieModule.traceForm_lieInvariant K G V) ⊤ y).1 hyR x (by simp)
      let D := LieAlgebra.derivedSeries K G 1
      let _ : LieModule.IsNilpotent D V :=
        LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero hBzero
      have hnil (x : G) : IsNilpotent (LieModule.toEnd K G V x) := by
        let dx : D :=
          ⟨x, by
            change x ∈ LieAlgebra.derivedSeries K G 1
            rw [derivedSeries_one_eq_top_of_simple (K := K) (G := G)]
            exact LieSubmodule.mem_top x⟩
        exact (LieModule.isNilpotent_iff_forall' (R := K)).1
          (show LieModule.IsNilpotent D V from inferInstance) dx
      let _ : LieModule.IsNilpotent G V :=
        (LieModule.isNilpotent_iff_forall' (R := K)).2 hnil
      have hfixed : Nontrivial (LieModule.maxTrivSubmodule K G V) :=
        LieModule.nontrivial_max_triv_of_isNilpotent K G V
      have hfixed_ne : LieModule.maxTrivSubmodule K G V ≠ ⊥ :=
        (LieSubmodule.nontrivial_iff_ne_bot K G _).1 hfixed
      have hfixed_top : LieModule.maxTrivSubmodule K G V = ⊤ :=
        (IsSimpleOrder.eq_bot_or_eq_top (LieModule.maxTrivSubmodule K G V)).resolve_left hfixed_ne
      have htrivial : LieModule.IsTrivial G V := by
        refine ⟨fun {x v} ↦ ?_⟩
        exact (LieModule.mem_maxTrivSubmodule K G V v).1
          (hfixed_top ▸ LieSubmodule.mem_top v) x
      let _ : Nontrivial G := LieAlgebra.IsSimple.nontrivial K G
      obtain ⟨x, hx⟩ : ∃ x : G, x ≠ 0 := exists_ne 0
      exfalso
      apply hx
      apply hfaith
      apply LinearMap.ext
      intro v
      simpa using htrivial.trivial x v
  change B.Nondegenerate
  constructor
  · intro x hx
    have hxR : x ∈ R :=
      (LieAlgebra.InvariantForm.mem_orthogonal B
        (LieModule.traceForm_lieInvariant K G V) ⊤ x).2 fun y _ ↦ by
          change LieModule.traceForm K G V y x = 0
          rw [LieModule.traceForm_comm]
          exact hx y
    rw [hRbot] at hxR
    exact hxR
  · intro y hy
    have hyR : y ∈ R :=
      (LieAlgebra.InvariantForm.mem_orthogonal B
        (LieModule.traceForm_lieInvariant K G V) ⊤ y).2 fun x _ ↦ hy x
    rw [hRbot] at hyR
    exact hyR

end SimpleTrace

/-! ### A form-parameterized Casimir operator

The contraction equivalence and its pure-tensor formula below are the attributed generalization of
TauCeti's orthonormal contraction. The inverse-form tensor, diagonal invariance, tensor action, and
trace argument are local implementations of the accepted natural proof. -/

section FormCasimir

open TensorProduct

variable {K G X : Type*} [Field K] [LieRing G] [LieAlgebra K G]
  [AddCommGroup X] [Module K X] [LieRingModule G X] [LieModule K G X]
  [FiniteDimensional K G]

/-- Lowering the first tensor index with `B` identifies `G ⊗ G` with `End(G)`. -/
noncomputable def formTensorEquiv (B : LinearMap.BilinForm K G) (hB : B.Nondegenerate) :
    G ⊗[K] G ≃ₗ[K] Module.End K G :=
  (TensorProduct.congr (B.toDual hB) (LinearEquiv.refl K G)).trans
    (dualTensorHomEquivOfBasis (Module.finBasis K G))

@[simp]
theorem formTensorEquiv_tmul_apply (B : LinearMap.BilinForm K G) (hB : B.Nondegenerate)
    (x y z : G) :
    formTensorEquiv B hB (x ⊗ₜ[K] y) z = B x z • y := by
  simp [formTensorEquiv, LinearEquiv.trans_apply, LinearMap.BilinForm.toDual_def]

/-- The inverse tensor of `B`, characterized as the tensor whose lowered-index map is `id`. -/
noncomputable def inverseFormTensor (B : LinearMap.BilinForm K G) (hB : B.Nondegenerate) :
    G ⊗[K] G :=
  (formTensorEquiv B hB).symm LinearMap.id

@[simp]
theorem formTensorEquiv_inverseFormTensor (B : LinearMap.BilinForm K G)
    (hB : B.Nondegenerate) :
    formTensorEquiv B hB (inverseFormTensor B hB) = LinearMap.id :=
  (formTensorEquiv B hB).apply_symm_apply LinearMap.id

/-- Infinitesimal diagonal adjoint action on a two-tensor. -/
def diagonalAdjoint (z : G) : Module.End K (G ⊗[K] G) :=
  (LieAlgebra.ad K G z).rTensor G + (LieAlgebra.ad K G z).lTensor G

omit [FiniteDimensional K G] in
@[simp]
theorem diagonalAdjoint_tmul (z x y : G) :
    diagonalAdjoint (K := K) z (x ⊗ₜ[K] y) =
      ⁅z, x⁆ ⊗ₜ[K] y + x ⊗ₜ[K] ⁅z, y⁆ := by
  simp [diagonalAdjoint]

theorem formTensorEquiv_adjoint_first
    (B : LinearMap.BilinForm K G) (hB : B.Nondegenerate) (hBinv : B.lieInvariant G)
    (z : G) (t : G ⊗[K] G) :
    formTensorEquiv B hB ((LieAlgebra.ad K G z).rTensor G t) =
      -(formTensorEquiv B hB t).comp (LieAlgebra.ad K G z) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      apply LinearMap.ext
      intro v
      simp [formTensorEquiv_tmul_apply, hBinv z x v]
  | add p q hp hq =>
      rw [map_add, map_add, hp, hq]
      ext v
      simp
      abel

theorem formTensorEquiv_adjoint_second
    (B : LinearMap.BilinForm K G) (hB : B.Nondegenerate) (z : G) (t : G ⊗[K] G) :
    formTensorEquiv B hB ((LieAlgebra.ad K G z).lTensor G t) =
      (LieAlgebra.ad K G z).comp (formTensorEquiv B hB t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      apply LinearMap.ext
      intro v
      simp [formTensorEquiv_tmul_apply]
  | add p q hp hq =>
      rw [map_add, map_add, hp, hq]
      ext v
      simp

/-- The inverse tensor of an invariant form is fixed by the diagonal adjoint action. -/
theorem diagonalAdjoint_inverseFormTensor_eq_zero
    (B : LinearMap.BilinForm K G) (hB : B.Nondegenerate) (hBinv : B.lieInvariant G)
    (z : G) : diagonalAdjoint (K := K) z (inverseFormTensor B hB) = 0 := by
  apply (formTensorEquiv B hB).injective
  rw [map_zero, diagonalAdjoint, LinearMap.add_apply, map_add,
    formTensorEquiv_adjoint_first B hB hBinv,
    formTensorEquiv_adjoint_second B hB,
    formTensorEquiv_inverseFormTensor]
  ext v
  simp

/-- Two action operators multiply to give the action of a pure two-tensor. -/
def tensorAction : G ⊗[K] G →ₗ[K] Module.End K X :=
  LinearMap.mul' K (Module.End K X) ∘ₗ
    TensorProduct.map (LieModule.toEnd K G X).toLinearMap
      (LieModule.toEnd K G X).toLinearMap

omit [FiniteDimensional K G] in
@[simp]
theorem tensorAction_tmul (x y : G) :
    tensorAction (K := K) (G := G) (X := X) (x ⊗ₜ[K] y) =
      LieModule.toEnd K G X x * LieModule.toEnd K G X y := by
  simp [tensorAction, LinearMap.mul'_apply]

omit [FiniteDimensional K G] in
@[simp]
theorem tensorAction_tmul_apply (x y : G) (m : X) :
    tensorAction (K := K) (G := G) (X := X) (x ⊗ₜ[K] y) m =
      ⁅x, ⁅y, m⁆⁆ := by
  simp [Module.End.mul_eq_comp]

omit [FiniteDimensional K G] in
/-- Tensor action intertwines the diagonal adjoint action and the commutator action. -/
theorem tensorAction_diagonalAdjoint (z : G) (t : G ⊗[K] G) :
    tensorAction (K := K) (G := G) (X := X) (diagonalAdjoint (K := K) z t) =
      ⁅LieModule.toEnd K G X z, tensorAction (K := K) (G := G) (X := X) t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp [diagonalAdjoint]
  | tmul x y =>
      simp only [diagonalAdjoint_tmul, map_add, tensorAction_tmul, LieHom.map_lie]
      simp only [Ring.lie_def]
      noncomm_ring
  | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq, lie_add]

/-- The Casimir action associated to `B`, defined without exposed dual-basis sums. -/
noncomputable def casimirEnd
    (B : LinearMap.BilinForm K G) (hB : B.Nondegenerate) : Module.End K X :=
  tensorAction (X := X) (inverseFormTensor B hB)

/-- The Casimir commutes with the action because its defining inverse tensor is invariant. -/
noncomputable def casimirHom
    (B : LinearMap.BilinForm K G) (hB : B.Nondegenerate)
    (hBinv : B.lieInvariant G) : X →ₗ⁅K,G⁆ X where
  toLinearMap := casimirEnd B hB
  map_lie' := by
    intro z m
    have htensor := tensorAction_diagonalAdjoint (K := K) (G := G) (X := X) z
      (inverseFormTensor B hB)
    rw [diagonalAdjoint_inverseFormTensor_eq_zero B hB hBinv, map_zero] at htensor
    have hcomm : ⁅LieModule.toEnd K G X z, casimirEnd (X := X) B hB⁆ = 0 := by
      simpa only [casimirEnd] using htensor.symm
    rw [Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp] at hcomm
    have happ := LinearMap.congr_fun hcomm m
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply] at happ
    have heq :
        LieModule.toEnd K G X z (casimirEnd (X := X) B hB m) =
          casimirEnd (X := X) B hB (LieModule.toEnd K G X z m) :=
      sub_eq_zero.mp happ
    exact heq.symm

theorem trace_tensorAction_eq_trace_formTensorEquiv
    [FiniteDimensional K X]
    (hB : (LieModule.traceForm K G X).Nondegenerate) (t : G ⊗[K] G) :
    LinearMap.trace K X (tensorAction (K := K) (G := G) (X := X) t) =
      LinearMap.trace K G (formTensorEquiv (LieModule.traceForm K G X) hB t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      rw [tensorAction_tmul]
      change LinearMap.trace K X
          ((LieModule.toEnd K G X x).comp (LieModule.toEnd K G X y)) =
        LinearMap.trace K G ((LieModule.traceForm K G X x).smulRight y)
      rw [LinearMap.trace_smulRight]
      rfl
  | add p q hp hq => simp [hp, hq]

/-- Contracting the inverse trace-form tensor has trace `dim G`. -/
theorem trace_casimirEnd [FiniteDimensional K X]
    (hB : (LieModule.traceForm K G X).Nondegenerate) :
    LinearMap.trace K X
        (casimirEnd (X := X) (LieModule.traceForm K G X) hB) =
      (Module.finrank K G : K) := by
  rw [casimirEnd, trace_tensorAction_eq_trace_formTensorEquiv hB,
    formTensorEquiv_inverseFormTensor, LinearMap.trace_id]

/-- The Casimir associated to a nondegenerate representation trace form is nonzero when the
acting algebra is nontrivial. -/
theorem casimirHom_ne_zero_of_traceForm [CharZero K] [FiniteDimensional K X] [Nontrivial G]
    (hB : (LieModule.traceForm K G X).Nondegenerate)
    (hBinv : (LieModule.traceForm K G X).lieInvariant G) :
    casimirHom (X := X) (LieModule.traceForm K G X) hB hBinv ≠ 0 := by
  intro hzero
  have hzeroTrace :
      LinearMap.trace K X
          (casimirEnd (X := X) (LieModule.traceForm K G X) hB) = 0 := by
    change LinearMap.trace K X
        (casimirHom (X := X) (LieModule.traceForm K G X) hB hBinv : X →ₗ[K] X) = 0
    rw [hzero]
    change LinearMap.trace K X (0 : X →ₗ[K] X) = 0
    exact map_zero _
  have hcast : (Module.finrank K G : K) = 0 :=
    (trace_casimirEnd (G := G) (X := X) hB).symm.trans hzeroTrace
  have hrank : Module.finrank K G ≠ 0 :=
    Nat.ne_of_gt (Module.finrank_pos (R := K) (M := G))
  apply hrank
  exact_mod_cast hcast

omit [FiniteDimensional K G] in
/-- A module inclusion commutes with every two-tensor action. -/
theorem tensorAction_incl
    {E : Type*} [AddCommGroup E] [Module K E] [LieRingModule G E] [LieModule K G E]
    (N : LieSubmodule K G E) (t : G ⊗[K] G) (n : N) :
    N.incl (tensorAction (K := K) (G := G) (X := N) t n) =
      tensorAction (K := K) (G := G) (X := E) t n := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add p q hp hq =>
      calc
        N.incl (tensorAction (X := N) (p + q) n) =
            N.incl (tensorAction (X := N) p n) +
              N.incl (tensorAction (X := N) q n) := by simp
        _ = tensorAction (X := E) p n + tensorAction (X := E) q n :=
          congrArg₂ (· + ·) hp hq
        _ = tensorAction (X := E) (p + q) n := by simp

omit [FiniteDimensional K G] in
/-- If one action lands in `N`, every two-tensor action lands in `N`. -/
theorem tensorAction_mem
    {E : Type*} [AddCommGroup E] [Module K E] [LieRingModule G E] [LieModule K G E]
    (N : LieSubmodule K G E) (t : G ⊗[K] G)
    (hact : ∀ (x : G) (m : E), ⁅x, m⁆ ∈ N) (m : E) :
    tensorAction (K := K) (G := G) (X := E) t m ∈ N := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      rw [tensorAction_tmul_apply]
      exact N.lie_mem (hact y m)
  | add p q hp hq =>
      rw [map_add, LinearMap.add_apply]
      exact N.add_mem hp hq

/-- The same Casimir tensor acts naturally on a submodule and its ambient module. -/
theorem casimirHom_incl
    {E : Type*} [AddCommGroup E] [Module K E] [LieRingModule G E] [LieModule K G E]
    (N : LieSubmodule K G E) (B : LinearMap.BilinForm K G) (hB : B.Nondegenerate)
    (hBinv : B.lieInvariant G) (n : N) :
    N.incl (casimirHom (X := N) B hB hBinv n) =
      casimirHom (X := E) B hB hBinv n := by
  exact tensorAction_incl N (inverseFormTensor B hB) n

/-- If every action lands in a Lie submodule, then so does the corresponding Casimir. -/
theorem casimirHom_mem
    {E : Type*} [AddCommGroup E] [Module K E] [LieRingModule G E] [LieModule K G E]
    (N : LieSubmodule K G E) (B : LinearMap.BilinForm K G) (hB : B.Nondegenerate)
    (hBinv : B.lieInvariant G)
    (hact : ∀ (x : G) (m : E), ⁅x, m⁆ ∈ N) (m : E) :
    casimirHom (X := E) B hB hBinv m ∈ N := by
  exact tensorAction_mem N (inverseFormTensor B hB) hact m

end FormCasimir

/-! ### A nonzero equivariant endomorphism of an irreducible module -/

section IrreducibleEndomorphism

variable {K L V : Type*} [CommRing K] [LieRing L]
  [AddCommGroup V] [Module K V] [LieRingModule L V]

/-- A nonzero equivariant endomorphism of an irreducible module is injective.

This is the injective half of TauCeti's `LieModule.bijective_of_ne_zero`, specialized to an
endomorphism. -/
theorem injective_of_irreducible_of_ne_zero [LieModule.IsIrreducible K L V]
    (f : V →ₗ⁅K,L⁆ V) (hf : f ≠ 0) : Function.Injective f := by
  apply (LieModuleHom.ker_eq_bot f).mp
  rcases IsSimpleOrder.eq_bot_or_eq_top f.ker with hker | hker
  · exact hker
  · exfalso
    apply hf
    ext v
    exact LieModuleHom.mem_ker.mp (hker ▸ LieSubmodule.mem_top v)

end IrreducibleEndomorphism

/-! ### The invariant-vector input for a simple complex Lie algebra -/

section Simple

variable {G : Type*} [LieRing G] [LieAlgebra ℂ G] [Module.Finite ℂ G]
  [LieAlgebra.IsSimple ℂ G]

/-- A simple complex Lie algebra supplies the invariant-vector input needed by the abstract
complete-reducibility argument.

The opening that proves the restricted action is nontrivial and the closing
inclusion/range/kernel-vector construction are adapted from TauCeti's
`hasInvariantOutsideIrreducible_of_isKilling`. The intervening faithful trace form, inverse-tensor
Casimir, and trace-to-nonzero step use the independent local implementations above; the
irreducible-endomorphism step uses the separately attributed TauCeti-derived helper above. -/
theorem hasInvariantOutsideIrreducible_of_simple :
    HasInvariantOutsideIrreducible ℂ G := by
  unfold HasInvariantOutsideIrreducible
  intro M _ _ _ _ _ N hN hactInto hact hirr
  have hactN : ¬ LieModule.IsTrivial G N := by
    intro hNtriv
    obtain ⟨x, m, hm⟩ := hact
    apply hm
    apply (isTrivial_of_simple_of_double_action_zero
      (K := ℂ) (G := G) (V := M) fun y z w ↦ ?_).trivial
    have hval := congrArg (Subtype.val : N → M)
      (hNtriv.trivial y (⟨⁅z, w⁆, hactInto z w⟩ : N))
    rw [LieSubmodule.coe_bracket] at hval
    simpa using hval
  let _ : LieModule.IsIrreducible ℂ G N := hirr
  have hker : LieModule.ker ℂ G N = ⊥ := by
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (LieModule.ker ℂ G N) with hk | hk
    · exact hk
    · exfalso
      apply hactN
      refine ⟨fun x n ↦ ?_⟩
      exact (LieModule.mem_ker ℂ G N x).mp (hk ▸ LieSubmodule.mem_top x) n
  let _ : LieModule.IsFaithful ℂ G N :=
    (LieModule.isFaithful_iff_ker_eq_bot ℂ G N).2 hker
  have hfaith : Function.Injective (LieModule.toEnd ℂ G N) :=
    LieModule.IsFaithful.injective_toEnd
  let _ : Nontrivial N := LieModule.nontrivial_of_isIrreducible ℂ G N
  let B : LinearMap.BilinForm ℂ G := LieModule.traceForm ℂ G N
  have hB : B.Nondegenerate := by
    change (LieModule.traceForm ℂ G N).Nondegenerate
    exact traceForm_nondegenerate_of_simple_irreducible hfaith
  have hBinv : B.lieInvariant G := by
    exact LieModule.traceForm_lieInvariant ℂ G N
  let CN : N →ₗ⁅ℂ,G⁆ N := casimirHom B hB hBinv
  let CM : M →ₗ⁅ℂ,G⁆ M := casimirHom B hB hBinv
  let _ : Nontrivial G := LieAlgebra.IsSimple.nontrivial ℂ G
  have hCNne : CN ≠ 0 := by
    simpa only [CN, B] using
      casimirHom_ne_zero_of_traceForm (G := G) (X := N) hB hBinv
  have hinjN : Function.Injective CN :=
    injective_of_irreducible_of_ne_zero CN hCNne
  have hinjOnN : ∀ w : M, w ∈ N → CM w = 0 → w = 0 := by
    intro w hw hw0
    let n : N := ⟨w, hw⟩
    have hnat : N.incl (CN n) = CM w := by
      simpa only [CN, CM, n] using
        casimirHom_incl N B hB hBinv n
    have hnzero : CN n = 0 := by
      apply Subtype.ext
      change N.incl (CN n) = (0 : M)
      rw [hnat, hw0]
    have hn : n = 0 := hinjN (by simpa using hnzero)
    exact congrArg Subtype.val hn
  have hrange (m : M) : CM m ∈ N := by
    simpa only [CM] using casimirHom_mem N B hB hBinv hactInto m
  have hnotinj : ¬ Function.Injective CM := by
    intro hi
    refine hN ((LieSubmodule.toSubmodule_inj _ _).1 ?_)
    rw [LieSubmodule.top_toSubmodule, eq_top_iff]
    intro m _
    obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 hi m
    exact hrange w
  obtain ⟨v, hvmem, hv0⟩ := (Submodule.ne_bot_iff _).1
    (fun hc ↦ hnotinj (LinearMap.ker_eq_bot.1 hc))
  have hv : CM v = 0 := hvmem
  refine ⟨v, fun hc ↦ hv0 (hinjOnN v hc hv), fun x ↦ ?_⟩
  apply hinjOnN _ (hactInto x v)
  calc
    CM ⁅x, v⁆ = ⁅x, CM v⁆ := LieModuleHom.map_lie CM x v
    _ = 0 := by rw [hv, lie_zero]

/-- Every Lie submodule of a finite-dimensional module over a simple complex Lie algebra has a
Lie-stable complement. -/
theorem exists_isCompl_of_simple
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule G M] [LieModule ℂ G M]
    [Module.Finite ℂ M] (N : LieSubmodule ℂ G M) :
    ∃ N' : LieSubmodule ℂ G M, IsCompl N N' :=
  HasInvariantOutsideIrreducible.exists_isCompl
    (hasInvariantOutsideIrreducible_of_simple (G := G)) N

end Simple

end Submission.CompleteReducibility
