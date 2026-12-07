import Mathlib

/-!
# `Submodule.IsLatticeOld`: the pre-2026-10-27 `Submodule.IsLattice`

Mathlib (2026-10-27) changed `Submodule.IsLattice A M` from "`M` is f.g. and its `A`-span is
`⊤`" to "`M` is f.g. and `R`-independent subsets of `M` are `A`-independent", and moved the
old meaning to `Submodule.IsFullLattice`, which `extends` the new `IsLattice`.
The two agree only when `A` is the fraction field of `R`.

This module restores the old definition verbatim (same binders, same `outParam`, same field
names and order, so `.1`/`.2`/`⟨_, _⟩`/`fg := ..`/`span_eq_top := ..` keep working) together
with every declaration of the old `Mathlib/Algebra/Module/Lattice.lean`, renamed
`IsLattice ↦ IsLatticeOld` and `extendOfIsLattice ↦ extendOfIsLatticeOld`, plus bridges to the
new `IsFullLattice`. Proofs are the old ones where they still compile.
-/

open Module
open scoped Pointwise

universe u

variable {R : Type*} [CommRing R]

namespace Submodule

/-- The old (Mathlib ≤ 2026-10) `Submodule.IsLattice`: `M` is finitely generated and spans `V`
as an `A`-module. -/
class IsLatticeOld (A : outParam Type*) [CommRing A] [Algebra R A]
    {V : Type*} [AddCommMonoid V] [Module R V] [Module A V] [IsScalarTower R A V]
    [IsScalarTower R A V] (M : Submodule R V) : Prop where
  fg : M.FG
  span_eq_top : Submodule.span A (M : Set V) = ⊤

namespace IsLatticeOld

section

variable (A : Type*) [CommRing A] [Algebra R A]
variable {V : Type*} [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
variable (M : Submodule R V)

/-- Any `R`-lattice is finite. -/
instance finite [IsLatticeOld A M] : Module.Finite R M := by
  rw [Module.Finite.iff_fg]
  exact IsLatticeOld.fg

set_option backward.isDefEq.respectTransparency false in
/-- The action of `Aˣ` on `R`-submodules of `V` preserves `IsLatticeOld`. -/
instance smul [IsLatticeOld A M] (a : Aˣ) : IsLatticeOld A (a • M : Submodule R V) where
  fg := by
    obtain ⟨s, rfl⟩ := IsLatticeOld.fg (M := M)
    rw [Submodule.smul_span]
    have : Finite (a • (s : Set V) : Set V) := Finite.Set.finite_image _ _
    exact Submodule.fg_span (Set.toFinite (a • (s : Set V)))
  span_eq_top := by
    rw [Submodule.coe_pointwise_smul, ← Submodule.smul_span, IsLatticeOld.span_eq_top]
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rw [show x = a • a⁻¹ • x by simp]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (by trivial)

lemma of_le_of_isLattice_of_fg {M N : Submodule R V} (hle : M ≤ N) [IsLatticeOld A M]
    (hfg : N.FG) : IsLatticeOld A N :=
  ⟨hfg, eq_top_iff.mpr <|
    le_trans (by rw [IsLatticeOld.span_eq_top]) (Submodule.span_mono hle)⟩

/-- The supremum of two lattices is a lattice. -/
instance sup (M N : Submodule R V) [IsLatticeOld A M] [IsLatticeOld A N] :
    IsLatticeOld A (M ⊔ N) :=
  of_le_of_isLattice_of_fg A le_sup_left (Submodule.FG.sup IsLatticeOld.fg IsLatticeOld.fg)

/-- Bridge: a full lattice in the new sense is an old lattice (no hypothesis on `A`). -/
theorem of_isFullLattice [IsFullLattice A M] : IsLatticeOld A M :=
  ⟨IsLattice.fg (A := A) M, IsFullLattice.span_eq_top⟩

end

section Field

variable {K : Type*} [Field K] [Algebra R K]
variable (K) {V : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

/-- Bridge: over a fraction field, old lattice ⇒ new full lattice. -/
theorem toIsFullLattice [IsFractionRing R K] (M : Submodule R V) [h : IsLatticeOld K M] :
    IsFullLattice K M :=
  { toIsLattice := IsLattice.of_fg K h.fg, span_eq_top := h.span_eq_top }

theorem iff_isFullLattice [IsFractionRing R K] (M : Submodule R V) :
    IsLatticeOld K M ↔ IsFullLattice K M :=
  ⟨fun _ => toIsFullLattice K M, fun _ => of_isFullLattice K M⟩

/-- Any basis of an `R`-lattice in `V` defines a `K`-basis of `V`. -/
noncomputable def _root_.Module.Basis.extendOfIsLatticeOld [IsFractionRing R K] {κ : Type*}
    {M : Submodule R V} [IsLatticeOld K M] (b : Basis κ R M) :
    Basis κ K V :=
  have := toIsFullLattice K M
  b.extendOfIsFullLattice K

@[simp]
lemma _root_.Module.Basis.extendOfIsLatticeOld_apply [IsFractionRing R K] {κ : Type*}
    {M : Submodule R V} [IsLatticeOld K M] (b : Basis κ R M) (k : κ) :
    b.extendOfIsLatticeOld K k = (b k).val := by
  simp [Basis.extendOfIsLatticeOld]

variable [IsDomain R]

/-- A finitely-generated `R`-submodule of `V` of rank at least the `K`-rank of `V`
is a lattice. -/
lemma of_rank_le [Module.Finite K V] [IsFractionRing R K] {M : Submodule R V}
    (hfg : M.FG) (hr : Module.rank K V ≤ Module.rank R M) : IsLatticeOld K M where
  fg := hfg
  span_eq_top := by
    simpa using Submodule.span_range_eq_top_of_injective_of_rank_le M.injective_subtype hr

variable [IsPrincipalIdealRing R]

/-- Any lattice over a PID is a free `R`-module. -/
instance free [Module.IsTorsionFree R K] (M : Submodule R V) [IsLatticeOld K M] :
    Module.Free R M := by
  have := Module.IsTorsionFree.trans_faithfulSMul R K V
  infer_instance

/-- Any lattice has `R`-rank equal to the `K`-rank of `V`. -/
lemma rank' [IsFractionRing R K] (M : Submodule R V) [IsLatticeOld K M] :
    Module.rank R M = Module.rank K V := by
  have := toIsFullLattice K M
  exact IsFullLattice.rank_eq K M

/-- Any `R`-lattice in `ι → K` has `#ι` as `R`-rank. -/
lemma rank_of_pi {ι : Type*} [Fintype ι] [IsFractionRing R K] (M : Submodule R (ι → K))
    [IsLatticeOld K M] : Module.rank R M = Fintype.card ι := by
  rw [IsLatticeOld.rank' K M]
  simp

/-- `Module.finrank` version of `IsLatticeOld.rank`. -/
lemma finrank_of_pi {ι : Type*} [Fintype ι] [IsFractionRing R K] (M : Submodule R (ι → K))
    [IsLatticeOld K M] : Module.finrank R M = Fintype.card ι :=
  Module.finrank_eq_of_rank_eq (IsLatticeOld.rank_of_pi K M)

/-- The intersection of two lattices is a lattice. -/
instance inf [Module.Finite K V] [IsFractionRing R K] (M N : Submodule R V)
    [IsLatticeOld K M] [IsLatticeOld K N] : IsLatticeOld K (M ⊓ N) := by
  have := toIsFullLattice K M
  have := toIsFullLattice K N
  exact of_isFullLattice K (M ⊓ N)

end Field

end IsLatticeOld

end Submodule
