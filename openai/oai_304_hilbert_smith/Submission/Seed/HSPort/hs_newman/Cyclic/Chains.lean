-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/Chains.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008 branch, commit ced747d, Chains.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Relative
public import Submission.Seed.HSPort.hs_newman.Cyclic.Localization
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
# Representatives of relative singular chains

The categorical relative complex is identified, degree by degree, with the
ordinary quotient of chains by chains supported in the subspace. This gives
representatives and the exact criterion for a relative chain to vanish.
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits Mathoverflow1973
open Set Function

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X : Type} [TopologicalSpace X]

/-- Chains supported in a subspace, expressed as the range of its inclusion. -/
@[expose] def chainSupport (U : Set X) (n : ℕ) : Submodule ℤ ((chains X).X n) :=
  LinearMap.range ((inclusion U).f n).hom

local instance chainQuotientModule (U : Set X) (n : ℕ) :
    Module ℤ ((chains X).X n ⧸ chainSupport U n) :=
  Submodule.Quotient.module _

/-- The quotient chain module with its quotient module structure. -/
@[expose] def chainQuotient (U : Set X) (n : ℕ) : ModuleCat ℤ :=
  ModuleCat.of ℤ ((chains X).X n ⧸ chainSupport U n)

/-- Evaluation of the relative chain cokernel is the quotient module. -/
def chainQuotientEquiv (U : Set X) (n : ℕ) :
    (complex U).X n ≃ₗ[ℤ] chainQuotient U n :=
  ((asIso (cokernelComparison (inclusion U)
      (HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) n))).symm ≪≫
    ModuleCat.cokernelIsoRangeQuotient ((inclusion U).f n)).toLinearEquiv

theorem chainQuotientEquiv_projection (U : Set X) (n : ℕ) (c : (chains X).X n) :
    chainQuotientEquiv U n (((projection U).f n).hom c) =
      (chainSupport U n).mkQ c := by
  let F := HomologicalComplex.eval (ModuleCat ℤ) (ComplexShape.down ℕ) n
  have h : F.map (cokernel.π (inclusion U)) ≫
      inv (cokernelComparison (inclusion U) F) ≫
        (ModuleCat.cokernelIsoRangeQuotient ((inclusion U).f n)).hom =
      ModuleCat.ofHom (chainSupport U n).mkQ := by
    rw [← π_comp_cokernelComparison, Category.assoc, IsIso.hom_inv_id_assoc]
    exact ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom ((inclusion U).f n)
  exact congrArg (fun f => f.hom c) h

/-- Every relative chain has an absolute chain representative. -/
theorem projection_surjective (U : Set X) (n : ℕ) :
    Surjective ((projection U).f n).hom := by
  intro a
  obtain ⟨c, hc⟩ := (chainSupport U n).mkQ_surjective (chainQuotientEquiv U n a)
  refine ⟨c, (chainQuotientEquiv U n).injective ?_⟩
  rw [chainQuotientEquiv_projection, hc]

/-- A chain vanishes in the relative quotient exactly when it is supported in
its subspace. -/
theorem projection_eq_zero_iff (U : Set X) (n : ℕ) (c : (chains X).X n) :
    ((projection U).f n).hom c = 0 ↔ c ∈ chainSupport U n := by
  rw [← (chainQuotientEquiv U n).map_eq_zero_iff, chainQuotientEquiv_projection]
  exact Submodule.Quotient.mk_eq_zero _

private theorem chainSupport_eq (U : Set X) (n : ℕ) :
    chainSupport U n = SingularMayerVietoris.supportedChainSubmodule U n :=
  SingularMayerVietoris.subtypeInclusion_chain_range U n

/-- Support is monotone in the subspace. -/
theorem chainSupport_mono {U V : Set X} (hUV : U ⊆ V) (n : ℕ) :
    chainSupport U n ≤ chainSupport V n := by
  rw [chainSupport_eq, chainSupport_eq]
  apply Submodule.span_mono
  rintro c ⟨σ, hσ, rfl⟩
  exact ⟨σ, hσ.trans hUV, rfl⟩

/-- A chain supported in two subspaces is supported in their intersection. -/
theorem chainSupport_inter (U V : Set X) (n : ℕ) :
    chainSupport (U ∩ V) n = chainSupport U n ⊓ chainSupport V n := by
  simp only [chainSupport_eq]
  exact (SingularMayerVietoris.supportedChainSubmodule_inf U V n).symm

/-- A singular chain carried by a subspace is already carried by a compact
subset of that subspace. -/
theorem exists_compact_chainSupport (U : Set X) (n : ℕ) (c : (chains X).X n)
    (hc : c ∈ chainSupport U n) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ c ∈ chainSupport K n := by
  rw [chainSupport_eq] at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨σ, hσ, rfl⟩ := hc
    let : CompactSpace (SimplexSet ℝ (Fin (n + 1))) := isCompact_iff_compactSpace.mp
      (isCompact_Icc.of_isClosed_subset (SimplexSet.isClosed _) (SimplexSet.subset_Icc _))
    refine ⟨range σ, isCompact_range σ.continuous, hσ, ?_⟩
    rw [chainSupport_eq]
    exact SingularMayerVietoris.simplexChain_mem_supported _ n σ Subset.rfl
  | zero => exact ⟨∅, isCompact_empty, empty_subset _, Submodule.zero_mem _⟩
  | add c d hc hd ihc ihd =>
    obtain ⟨K, hK, hKU, hcK⟩ := ihc
    obtain ⟨L, hL, hLU, hdL⟩ := ihd
    exact ⟨K ∪ L, hK.union hL, union_subset hKU hLU,
      (chainSupport (K ∪ L) n).add_mem
        (chainSupport_mono subset_union_left n hcK)
        (chainSupport_mono subset_union_right n hdL)⟩
  | smul r c hc ih =>
    obtain ⟨K, hK, hKU, hcK⟩ := ih
    exact ⟨K, hK, hKU, (chainSupport K n).smul_mem r hcK⟩

/-- A finite chain avoiding a set avoids some open neighborhood of the set. -/
theorem exists_open_chainSupport_compl [T2Space X] (K : Set X) (n : ℕ)
    (c : (chains X).X n) (hc : c ∈ chainSupport Kᶜ n) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ c ∈ chainSupport Vᶜ n := by
  obtain ⟨L, hL, hLK, hcL⟩ := exists_compact_chainSupport Kᶜ n c hc
  refine ⟨Lᶜ, hL.isClosed.isOpen_compl, ?_, ?_⟩
  · intro x hx hxL
    exact hLK hxL hx
  · simpa only [compl_compl] using hcL

theorem projection_boundary (U : Set X) (n : ℕ) (c : (chains X).X (n + 1)) :
    ((projection U).f n).hom (((chains X).d (n + 1) n).hom c) =
      ((complex U).d (n + 1) n).hom (((projection U).f (n + 1)).hom c) :=
  (congrArg (fun k => k.hom c) ((projection U).comm (n + 1) n)).symm

theorem map_projection_id (U V : Set X) (h : U ⊆ V) (n : ℕ) (c : (chains X).X n) :
    ((map (ContinuousMap.id X) U V h).f n).hom (((projection U).f n).hom c) =
      ((projection V).f n).hom c := by
  have he := projection_map (ContinuousMap.id X) U V h
  rw [chainMap_id, Category.id_comp] at he
  exact congrArg (fun k => (k.f n).hom c) he

private theorem relative_cycle_zero_iff (U V : Set X) (h : U ⊆ V) (n : ℕ)
    (z : SingularMayerVietoris.ModuleHomology.Cycle (complex U) n)
    (c : (chains X).X n) (hc : ((projection U).f n).hom c = z.val) :
    homologyMap (ContinuousMap.id X) U V h n
        (SingularMayerVietoris.ModuleHomology.cycleClass (complex U) n z) = 0 ↔
      ∃ b : (chains X).X (n + 1),
        ((chains X).d (n + 1) n).hom b - c ∈ chainSupport V n := by
  let m := map (ContinuousMap.id X) U V h
  have hm : (SingularMayerVietoris.ModuleHomology.mapCycles m n z).val =
      ((projection V).f n).hom c := by
    rw [SingularMayerVietoris.ModuleHomology.mapCycles_val, ← hc]
    exact map_projection_id U V h n c
  change (HomologicalComplex.homologyMap m n).hom
    (SingularMayerVietoris.ModuleHomology.cycleClass (complex U) n z) = 0 ↔ _
  rw [SingularMayerVietoris.ModuleHomology.homologyMap_cycleClass,
    SingularMayerVietoris.ModuleHomology.cycleClass_eq_zero_iff, hm]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨d, rfl⟩ := projection_surjective V (n + 1) b
    refine ⟨d, (projection_eq_zero_iff V n _).mp ?_⟩
    rw [map_sub, projection_boundary, hb, sub_self]
  · rintro ⟨b, hb⟩
    refine ⟨((projection V).f (n + 1)).hom b, ?_⟩
    have hz := (projection_eq_zero_iff V n _).mpr hb
    rw [map_sub, projection_boundary, sub_eq_zero] at hz
    exact hz

/-- If a supported relative class vanishes at one point, it vanishes at all
nearby points of its support. This uses only the finite support of a singular
chain and a bounding chain. -/
theorem exists_open_localizePoint_eq_zero [T2Space X] (K : Set X) (n : ℕ)
    (a : homology Kᶜ n) (x : X) (hx : x ∈ K)
    (ha : localizePoint x hx n a = 0) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ y (hy : y ∈ K), y ∈ V → localizePoint y hy n a = 0 := by
  obtain ⟨z, rfl⟩ := SingularMayerVietoris.ModuleHomology.cycleClass_surjective (complex Kᶜ) n a
  obtain ⟨c, hc⟩ := projection_surjective Kᶜ n z.val
  obtain ⟨b, hb⟩ := (relative_cycle_zero_iff Kᶜ ({x}ᶜ)
    (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) n z c hc).mp ha
  obtain ⟨V, hV, hxV, hbV⟩ := exists_open_chainSupport_compl {x} n
    (((chains X).d (n + 1) n).hom b - c) hb
  refine ⟨V, hV, hxV (mem_singleton x), ?_⟩
  intro y hy hyV
  apply (relative_cycle_zero_iff Kᶜ ({y}ᶜ)
    (compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) n z c hc).mpr
  refine ⟨b, chainSupport_mono ?_ n hbV⟩
  exact compl_subset_compl.mpr (singleton_subset_iff.mpr hyV)

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
