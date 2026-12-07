/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license; the bundled license is at
`THIRD_PARTY_LICENSES/TauCeti-LowDegree-Apache-2.0.txt`.
Authors: Codex

The low-degree Tate quotient constructions in this file are adapted from
`TauCeti/RepresentationTheory/Homological/TateCohomology/LowDegree.lean` at
revision `6efdf55ff8a3cf3a99c5726c7fae5144180b1986` (Apache-2.0). Relative to
that source, the declarations are placed in the selected-node namespace and
renamed, the degree-zero API is restricted to the quotient map needed here,
and new explicit bar-homotopy arguments prove coprime vanishing in degrees
`-2` and `-1` for arbitrary finite groups.
-/

import Mathlib

open Finsupp
open CategoryTheory CategoryTheory.Limits groupCohomology groupHomology LinearMap Rep
open scoped BigOperators

namespace Submission.ShafarevichKoch

noncomputable section

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [Fintype G]

/-- An explicit degree-one bar homotopy used to show that group-cardinality
multiplication kills integral group homology in degree one. -/
private def h1CardHomotopy (M : Rep ℤ G) :
    (G →₀ M) →ₗ[ℤ] (G × G →₀ M) :=
  (Finsupp.liftAddHom fun g => ∑ h : G, Finsupp.singleAddHom (g, h)).toIntLinearMap

private def cycleDefect (M : Rep ℤ G) (x : G →₀ M) : M :=
  x.sum (fun g a => M.ρ g⁻¹ a) - x.sum (fun _ a => a)

private lemma h1CardHomotopy_add (M : Rep ℤ G) (x y : G →₀ M) :
    h1CardHomotopy M (x + y) = h1CardHomotopy M x + h1CardHomotopy M y := by
  exact map_add (h1CardHomotopy M) x y

private lemma cycleDefect_add (M : Rep ℤ G) (x y : G →₀ M) :
    cycleDefect M (x + y) = cycleDefect M x + cycleDefect M y := by
  classical
  simp [cycleDefect, Finsupp.sum_add_index]
  abel

private lemma d_h1CardHomotopy_single (M : Rep ℤ G) (g : G) (a : M) :
    groupHomology.d₂₁ M (h1CardHomotopy M (single g a)) =
      Fintype.card G • single g a +
        ∑ h : G, single h (M.ρ g⁻¹ a - a) := by
  classical
  have hhom : h1CardHomotopy M (single g a) =
      ∑ h : G, single (g, h) a := by
    simp [h1CardHomotopy, Finsupp.liftAddHom_apply_single, AddMonoidHom.finsetSum_apply,
      Finsupp.singleAddHom_apply]
  rw [hhom, map_sum]
  calc
    (∑ h : G, groupHomology.d₂₁ M (single (g, h) a)) =
        ∑ h : G, (single h (M.ρ g⁻¹ a) - single (g * h) a +
          single g a) := by
      apply Finset.sum_congr rfl
      intro h _
      exact groupHomology.d₂₁_single (A := M) (g, h) a
    _ = Fintype.card G • single g a +
        ∑ h : G, single h (M.ρ g⁻¹ a - a) := by
      have hperm : (∑ h : G, single (g * h) a) =
          ∑ h : G, single h a :=
        Equiv.sum_comp (Equiv.mulLeft g) (fun h : G => single h a)
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hperm]
      simp only [Finset.sum_const]
      simp_rw [Finsupp.single_sub]
      rw [Finset.sum_sub_distrib]
      abel

private lemma d_h1CardHomotopy (M : Rep ℤ G) (x : G →₀ M) :
    groupHomology.d₂₁ M (h1CardHomotopy M x) =
      Fintype.card G • x + ∑ h : G, single h (cycleDefect M x) := by
  classical
  induction x using Finsupp.induction with
  | zero =>
      simp [h1CardHomotopy, cycleDefect]
  | @single_add g a x hg ha ih =>
      have hsingle : cycleDefect M (single g a) = M.ρ g⁻¹ a - a := by
        simp [cycleDefect]
      rw [h1CardHomotopy_add, map_add, d_h1CardHomotopy_single, ih,
        cycleDefect_add, hsingle]
      simp_rw [Finsupp.single_add]
      rw [nsmul_add, Finset.sum_add_distrib]
      abel

private lemma card_nsmul_mem_boundaries_of_cycle (M : Rep ℤ G)
    (x : G →₀ M) (hx : x ∈ groupHomology.cycles₁ M) :
    Fintype.card G • x ∈ groupHomology.boundaries₁ M := by
  classical
  rw [groupHomology.mem_cycles₁_iff] at hx
  refine ⟨h1CardHomotopy M x, ?_⟩
  rw [d_h1CardHomotopy]
  have hdefect : cycleDefect M x = 0 := sub_eq_zero.mpr hx
  simp [hdefect]

private lemma finsupp_nsmul_bijective (M : Rep ℤ G)
    (hbij : Function.Bijective (fun a : M => Fintype.card G • a)) :
    Function.Bijective (fun x : G →₀ M => Fintype.card G • x) := by
  have hmap := Finsupp.mapRange_bijective (α := G)
    (fun a : M => Fintype.card G • a)
    (nsmul_zero (Fintype.card G)) hbij
  convert hmap using 1

/-- If multiplication by the group order is invertible on the coefficient
module, integral group homology in degree one vanishes. -/
theorem isZero_groupHomology_H1_of_card_nsmul_bijective
    (M : Rep ℤ G)
    (hbij : Function.Bijective (fun a : M => Fintype.card G • a)) :
    CategoryTheory.Limits.IsZero (groupHomology.H1 M) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro u v
  have eq_zero : ∀ z : groupHomology.H1 M, z = 0 := by
    intro z
    induction z using groupHomology.H1_induction_on with
    | h x =>
        obtain ⟨y, hy⟩ := (finsupp_nsmul_bijective M hbij).2 x.1
        change Fintype.card G • y = x.1 at hy
        have hycycle : y ∈ groupHomology.cycles₁ M := by
          change (groupHomology.d₁₀ M).hom y = 0
          apply hbij.1
          change Fintype.card G • (groupHomology.d₁₀ M).hom y =
            Fintype.card G • (0 : M)
          rw [← map_nsmul (groupHomology.d₁₀ M).hom, hy]
          rw [nsmul_zero]
          change (groupHomology.d₁₀ M).hom x.1 = 0
          exact x.2
        rw [groupHomology.H1π_eq_zero_iff]
        rw [← hy]
        exact card_nsmul_mem_boundaries_of_cycle M y hycycle
  rw [eq_zero u, eq_zero v]

/-- The `-2` Tate group vanishes under the same coprimality hypothesis. -/
theorem isZero_tate_neg_two_of_card_nsmul_bijective
    (M : Rep ℤ G)
    (hbij : Function.Bijective (fun a : M => Fintype.card G • a)) :
    CategoryTheory.Limits.IsZero (tateCohomology M (-2)) := by
  exact (isZero_groupHomology_H1_of_card_nsmul_bijective M hbij).of_iso
    ((TateCohomology.isoGroupHomology (-2) 1 (by omega)).app M)

section DegreeZero

variable {R : Type} [CommRing R]

namespace Zero

private def shortComplex (M : Rep R G) : ShortComplex (ModuleCat R) :=
  .mk M.norm.asHom.toModuleCatHom (d₀₁ M) (norm_comp_d_eq_zero M)

private def isoShortComplex (M : Rep R G) :
    (tateComplex M).sc 0 ≅ shortComplex M := by
  have hnorm :
      (chainsIso₀ M).hom ≫ M.norm.asHom.toModuleCatHom =
        M.tateNorm ≫ (cochainsIso₀ M).hom := by
    simp only [Rep.tateNorm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (tateComplex M).isoSc' (-1) 0 1 (by simp) (by simp) ≪≫
    ShortComplex.isoMk (by exact chainsIso₀ M) (cochainsIso₀ M) (cochainsIso₁ M)
      hnorm (comp_d₀₁_eq M)

end Zero

/-- Degree-zero Tate cohomology as invariants modulo the norm image. -/
def tateH0IsoNormQuotient (M : Rep R G) :
    tateCohomology M 0 ≅ ModuleCat.of R
      (M.ρ.invariants ⧸ (range M.ρ.norm).submoduleOf M.ρ.invariants) := calc
  tateCohomology M 0 ≅ (Zero.shortComplex M).homology :=
    ShortComplex.homologyMapIso (Zero.isoShortComplex M)
  _ ≅ ModuleCat.of R (LinearMap.ker (d₀₁ M).hom ⧸ _) :=
    ShortComplex.moduleCatHomologyIso _
  _ ≅ ModuleCat.of R
      (M.ρ.invariants ⧸ (range M.ρ.norm).submoduleOf M.ρ.invariants) := by
    refine (Submodule.Quotient.equiv _ _
      (LinearEquiv.ofEq _ _ (d₀₁_ker_eq_invariants M)) ?_).toModuleIso
    refine Submodule.ext fun ⟨x, hx⟩ => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩
      exact ⟨y, congr(Subtype.val $hy)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨M.norm.asHom.hom y, norm_comp_d_eq_zero_apply _ y⟩, ⟨_, rfl⟩, rfl⟩

/-- The quotient map from invariant representatives to degree-zero Tate
cohomology. -/
def tateH0π (M : Rep R G) :
    ModuleCat.of R M.ρ.invariants ⟶ tateCohomology M 0 :=
  ModuleCat.ofHom
      (Submodule.mkQ ((range M.ρ.norm).submoduleOf M.ρ.invariants)) ≫
    (tateH0IsoNormQuotient M).inv

instance (M : Rep R G) : Epi (tateH0π M) :=
  have : Epi (ModuleCat.ofHom
      (Submodule.mkQ ((range M.ρ.norm).submoduleOf M.ρ.invariants))) :=
    (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
  inferInstanceAs <| Epi (_ ≫ _)

@[reassoc (attr := simp), elementwise (attr := simp)]
theorem tateH0π_comp_iso_hom (M : Rep R G) :
    tateH0π M ≫ (tateH0IsoNormQuotient M).hom =
      ModuleCat.ofHom
        (Submodule.mkQ ((range M.ρ.norm).submoduleOf M.ρ.invariants)) := by
  simp [tateH0π]

@[simp]
theorem tateH0π_eq_zero_iff {M : Rep R G} (y : M.ρ.invariants) :
    tateH0π M y = 0 ↔
      y ∈ (range M.ρ.norm).submoduleOf M.ρ.invariants := by
  rw [← Submodule.Quotient.mk_eq_zero, ← tateH0π_comp_iso_hom_apply]
  exact ((tateH0IsoNormQuotient M).toLinearEquiv.map_eq_zero_iff).symm

@[elab_as_elim]
theorem tateH0_induction_on {M : Rep R G}
    {C : tateCohomology M 0 → Prop} (x : tateCohomology M 0)
    (h : ∀ y : M.ρ.invariants, C (tateH0π M y)) : C x := by
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective
    ((range M.ρ.norm).submoduleOf M.ρ.invariants)
    ((tateH0IsoNormQuotient M).hom x)
  have hx : tateH0π M y = x := by
    apply (ModuleCat.mono_iff_injective (tateH0IsoNormQuotient M).hom).1 inferInstance
    rw [tateH0π_comp_iso_hom_apply]
    simpa only [Submodule.mkQ_apply] using hy
  exact hx ▸ h y

end DegreeZero

section NegativeOne

variable {R : Type} [CommRing R]

private lemma coinvariants_mk_norm (M : Rep R G) (y : M) :
    Representation.Coinvariants.mk M.ρ (M.ρ.norm y) =
      Fintype.card G • Representation.Coinvariants.mk M.ρ y := by
  classical
  change Representation.Coinvariants.mk M.ρ ((∑ g : G, M.ρ g) y) = _
  rw [LinearMap.sum_apply, map_sum]
  simp only [Representation.Coinvariants.mk_self_apply]
  rw [Finset.sum_const]
  simp

namespace NegOne

private def shortComplex (M : Rep R G) : ShortComplex (ModuleCat R) :=
  .mk (d₁₀ M) M.norm.asHom.toModuleCatHom (Rep.comp_eq_zero M)

private def isoShortComplex (M : Rep R G) :
    (tateComplex M).sc (-1) ≅ shortComplex M := by
  have hnorm :
      (chainsIso₀ M).hom ≫ M.norm.asHom.toModuleCatHom =
        M.tateNorm ≫ (cochainsIso₀ M).hom := by
    simp only [Rep.tateNorm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (tateComplex M).isoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
    ShortComplex.isoMk (chainsIso₁ M) (chainsIso₀ M) (cochainsIso₀ M)
      (comp_d₁₀_eq M) hnorm

end NegOne

/-- The concrete low-degree description of `Ĥ⁻¹`: norm-zero elements modulo
the augmentation submodule. -/
private def HNegOneIsoNormKernelQuotient (M : Rep R G) :
    tateCohomology M (-1) ≅ ModuleCat.of R
      (ker M.ρ.norm ⧸
        (Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm)) := calc
  tateCohomology M (-1) ≅ (NegOne.shortComplex M).homology :=
    ShortComplex.homologyMapIso (NegOne.isoShortComplex M)
  _ ≅ ModuleCat.of R (ker M.ρ.norm ⧸ _) :=
    ShortComplex.moduleCatHomologyIso _
  _ ≅ ModuleCat.of R
      (ker M.ρ.norm ⧸
        (Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm)) := by
    refine (Submodule.Quotient.equiv _ _ (LinearEquiv.refl R _) ?_).toModuleIso
    rw [← range_d₁₀_eq_coinvariantsKer]
    refine Submodule.ext fun ⟨x, hx⟩ => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩
      exact ⟨y, congr(Subtype.val $hy)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨d₁₀ M y,
        LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (Rep.comp_eq_zero M)) y⟩,
        ⟨_, rfl⟩, rfl⟩

private def HNegOneπ (M : Rep R G) :
    ModuleCat.of R (ker M.ρ.norm) ⟶ tateCohomology M (-1) :=
  ModuleCat.ofHom
      (Submodule.mkQ
        ((Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm))) ≫
    (HNegOneIsoNormKernelQuotient M).inv

@[reassoc (attr := simp), elementwise (attr := simp)]
private theorem HNegOneπ_comp_iso_hom (M : Rep R G) :
    HNegOneπ M ≫ (HNegOneIsoNormKernelQuotient M).hom =
      ModuleCat.ofHom
        (Submodule.mkQ
          ((Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm))) := by
  simp [HNegOneπ]

private theorem HNegOneπ_eq_zero_iff {M : Rep R G} (x : ker M.ρ.norm) :
    HNegOneπ M x = 0 ↔
      x ∈ (Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm) := by
  rw [← Submodule.Quotient.mk_eq_zero]
  rw [← HNegOneπ_comp_iso_hom_apply]
  exact ((HNegOneIsoNormKernelQuotient M).toLinearEquiv.map_eq_zero_iff).symm

@[elab_as_elim]
private theorem HNegOne_induction_on {M : Rep R G}
    {C : tateCohomology M (-1) → Prop} (x : tateCohomology M (-1))
    (h : ∀ y : ker M.ρ.norm, C (HNegOneπ M y)) : C x := by
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective
    ((Representation.Coinvariants.ker M.ρ).submoduleOf (ker M.ρ.norm))
    ((HNegOneIsoNormKernelQuotient M).hom x)
  have hx : HNegOneπ M y = x := by
    apply (ModuleCat.mono_iff_injective (HNegOneIsoNormKernelQuotient M).hom).1 inferInstance
    rw [HNegOneπ_comp_iso_hom_apply]
    simpa only [Submodule.mkQ_apply] using hy
  exact hx ▸ h y

/-- If multiplication by the group order is invertible on a representation,
its degree `-1` Tate cohomology vanishes. -/
theorem isZero_tate_neg_one_of_card_nsmul_bijective
    (M : Rep R G)
    (hbij : Function.Bijective (fun a : M => Fintype.card G • a)) :
    IsZero (tateCohomology M (-1)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro u v
  have eq_zero : ∀ z : tateCohomology M (-1), z = 0 := by
    intro z
    induction z using HNegOne_induction_on with
    | h x =>
        rw [HNegOneπ_eq_zero_iff]
        change x.1 ∈ Representation.Coinvariants.ker M.ρ
        rw [← Representation.Coinvariants.mk_eq_zero]
        obtain ⟨y, hy⟩ := hbij.2 x.1
        change Fintype.card G • y = x.1 at hy
        have hnormy : M.ρ.norm y = 0 := by
          apply hbij.1
          change Fintype.card G • M.ρ.norm y = Fintype.card G • (0 : M)
          rw [← map_nsmul, hy]
          simp
        rw [← hy, map_nsmul, ← coinvariants_mk_norm M y, hnormy, map_zero]
  rw [eq_zero u, eq_zero v]

end NegativeOne

end

end Submission.ShafarevichKoch
