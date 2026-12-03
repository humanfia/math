/-
Adapted from the shared own-tree o102 code of session x0358,
commit f3a8aa1b7332383147a07afa1b8d3d02b00a5783, file Submission/Lib/HS304RationalBar/FiniteStages.lean.
The author's original attribution comments are retained below.
This adaptation uses the published source while the shared-library intake is full.
-/
/-
Adapted from: here:o102
Developed on the o102 desk by session x0358.
-/
import Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar.ProjectionLow
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma exteriorBarHomologyMap_natural {W : Type} [AddCommGroup W] [Module R W]
    (l : V →ₗ[R] W) (n : ℕ) :
    ModuleCat.ofHom (exteriorBarHomologyMap (R := R) (V := V) n) ≫
        ModuleCat.ofHom (exteriorPower.map n l) =
      HomologicalComplex.homologyMap (additiveBarMap l) n ≫
        ModuleCat.ofHom (exteriorBarHomologyMap (R := R) (V := W) n) := by
  let K := groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative V) R)
  let L := groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative W) R)
  have hchain : ModuleCat.ofHom
        (multilinearBarEval (exteriorPower.ιMulti R n).toMultilinearMap) ≫
      ModuleCat.ofHom (exteriorPower.map n l) =
      (additiveBarMap l).f n ≫ ModuleCat.ofHom
        (multilinearBarEval (exteriorPower.ιMulti R n).toMultilinearMap) := by
    apply ModuleCat.hom_ext
    simpa [additiveBarMap, groupHomology.chainsMap_f,
      AddMonoidHom.toMultiplicative, Function.comp_def] using!
        exteriorBarEval_natural n l
  apply (cancel_epi (K.homologyπ n)).mp
  calc
    _ = (K.iCycles n ≫ ModuleCat.ofHom
        (multilinearBarEval (exteriorPower.ιMulti R n).toMultilinearMap)) ≫
        ModuleCat.ofHom (exteriorPower.map n l) := by
      rw [← Category.assoc, exteriorBarHomologyMap_comp_π]
    _ = K.iCycles n ≫ (additiveBarMap l).f n ≫ ModuleCat.ofHom
        (multilinearBarEval (exteriorPower.ιMulti R n).toMultilinearMap) := by
      rw [Category.assoc, hchain]
    _ = HomologicalComplex.cyclesMap (additiveBarMap l) n ≫
        (L.iCycles n ≫ ModuleCat.ofHom
          (multilinearBarEval (exteriorPower.ιMulti R n).toMultilinearMap)) := by
      rw [← HomologicalComplex.cyclesMap_i_assoc]
    _ = HomologicalComplex.cyclesMap (additiveBarMap l) n ≫
        (L.homologyπ n ≫ ModuleCat.ofHom
          (exteriorBarHomologyMap (R := R) (V := W) n)) := by
      rw [exteriorBarHomologyMap_comp_π]
    _ = _ := by rw [HomologicalComplex.homologyπ_naturality_assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma additiveBarMap_f_injective {W : Type} [AddCommGroup W] [Module R W]
    (l : V →ₗ[R] W) (hl : Function.Injective l) (n : ℕ) :
    Function.Injective ((additiveBarMap l).f n) := by
  have hf : Function.Injective
      (fun x : Multiplicative V => Multiplicative.ofAdd (l x.toAdd)) := by
    intro x y h
    apply Multiplicative.toAdd.injective
    apply hl
    exact congrArg Multiplicative.toAdd h
  have htuple : Function.Injective (fun u : Fin n → Multiplicative V =>
      (fun x => Multiplicative.ofAdd (l x.toAdd)) ∘ u) := hf.comp_left
  simpa [additiveBarMap, groupHomology.chainsMap, Rep.hom_id,
    Representation.IntertwiningMap.id] using!
    (Finsupp.mapDomain_injective (M := R) htuple)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma exists_finite_bar_lift
    (n : ℕ) (c : (Fin n → Multiplicative V) →₀ R) :
    ∃ W : Submodule R V, Module.Finite R W ∧
      ∃ cW : (Fin n → Multiplicative W) →₀ R,
        (additiveBarMap W.subtype).f n cW = c := by
  classical
  let s : Finset V := c.support.biUnion (fun t => Finset.univ.image (fun i => (t i).toAdd))
  let W : Submodule R V := Submodule.span R (s : Set V)
  let f := W.subtype.toAddMonoidHom.toMultiplicative
  have hf : Function.Injective f := by
    intro x y h
    apply Multiplicative.toAdd.injective
    exact Subtype.ext (congrArg Multiplicative.toAdd h)
  have hsupport (t : Fin n → Multiplicative V) (ht : t ∈ c.support) :
      t ∈ Set.range (fun u : Fin n → Multiplicative W => f ∘ u) := by
    have hi (i : Fin n) : (t i).toAdd ∈ W :=
      Submodule.subset_span (Finset.mem_biUnion.mpr
        ⟨t, ht, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    exact ⟨fun i => Multiplicative.ofAdd ⟨(t i).toAdd, hi i⟩, rfl⟩
  obtain ⟨cW, hcW⟩ := (Finsupp.mem_range_mapDomain_iff
    (fun u : Fin n → Multiplicative W => f ∘ u) hf.comp_left c).mpr (by
      intro t ht
      by_contra h
      exact ht (hsupport t (Finsupp.mem_support_iff.mpr h)))
  refine ⟨W, Module.Finite.span_finset R s, cW, ?_⟩
  simpa [additiveBarMap, groupHomology.chainsMap, f, Rep.hom_id,
    Representation.IntertwiningMap.id] using! hcW

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma exists_finite_bar_homology_lift (n : ℕ)
    (x : groupHomology (Rep.trivial R (Multiplicative V) R) n) :
    ∃ W : Submodule R V, Module.Finite R W ∧
      ∃ y : groupHomology (Rep.trivial R (Multiplicative W) R) n,
        HomologicalComplex.homologyMap (additiveBarMap W.subtype) n y = x := by
  classical
  let K := groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative V) R)
  have hπ : Function.Surjective (K.homologyπ n) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨z, hz⟩ := hπ x
  obtain ⟨W, hW, cW, hcW⟩ := exists_finite_bar_lift n (K.iCycles n z)
  let KW := groupHomology.inhomogeneousChains (Rep.trivial R (Multiplicative W) R)
  let F := additiveBarMap W.subtype
  let j := (ComplexShape.down ℕ).next n
  have hcycle : KW.d n j cW = 0 := by
    have hcomm := ConcreteCategory.congr_hom (F.comm n j) cW
    change K.d n j (F.f n cW) = F.f j (KW.d n j cW) at hcomm
    have hd := ConcreteCategory.congr_hom (K.iCycles_d n j) z
    change K.d n j (K.iCycles n z) = 0 at hd
    rw [hcW, hd] at hcomm
    apply additiveBarMap_f_injective W.subtype Subtype.val_injective j
    simpa only [map_zero] using hcomm.symm
  let zW := KW.cyclesMk cW j rfl hcycle
  have hiz : KW.iCycles n zW = cW := KW.i_cyclesMk cW j rfl hcycle
  have hcyc : HomologicalComplex.cyclesMap F n zW = z := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i F n) zW
    change K.iCycles n (HomologicalComplex.cyclesMap F n zW) = F.f n (KW.iCycles n zW) at hi
    rw [hiz, hcW] at hi
    exact hi
  refine ⟨W, hW, KW.homologyπ n zW, ?_⟩
  have hm := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality F n) zW
  change HomologicalComplex.homologyMap F n (KW.homologyπ n zW) =
    K.homologyπ n (HomologicalComplex.cyclesMap F n zW) at hm
  rw [hcyc, hz] at hm
  exact hm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Injectivity on all finite-dimensional subspaces implies injectivity for the
explicit exterior projection on an arbitrary rational vector space. -/
lemma exteriorBarHomologyMap_injective_of_finite
    (E : Type) [AddCommGroup E] [Module ℚ E] (n : ℕ)
    (hfinite : ∀ W : Submodule ℚ E, Module.Finite ℚ W →
      Function.Injective (exteriorBarHomologyMap (R := ℚ) (V := W) n)) :
    Function.Injective (exteriorBarHomologyMap (R := ℚ) (V := E) n) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨W, hW, y, hy⟩ := exists_finite_bar_homology_lift n x
  have hn := ConcreteCategory.congr_hom
    (exteriorBarHomologyMap_natural W.subtype n) y
  change exteriorPower.map n W.subtype
      (exteriorBarHomologyMap (R := ℚ) (V := W) n y) =
    exteriorBarHomologyMap (R := ℚ) (V := E) n
      (HomologicalComplex.homologyMap (additiveBarMap W.subtype) n y) at hn
  rw [hy, hx] at hn
  have hwey : exteriorBarHomologyMap (R := ℚ) (V := W) n y = 0 :=
    (exteriorPower.map_injective_field (n := n) Subtype.val_injective)
      (by simpa only [map_zero] using hn)
  have hy0 : y = 0 := hfinite W hW (by simpa only [map_zero] using hwey)
  rw [hy0, map_zero] at hy
  exact hy.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite-dimensional subspaces suffice to prove that the explicit exterior
projection is an isomorphism for an arbitrary rational vector space. -/
lemma exteriorBarHomologyMap_bijective_of_finite
    (E : Type) [AddCommGroup E] [Module ℚ E] (n : ℕ)
    (hfinite : ∀ W : Submodule ℚ E, Module.Finite ℚ W →
      Function.Bijective (exteriorBarHomologyMap (R := ℚ) (V := W) n)) :
    Function.Bijective (exteriorBarHomologyMap (R := ℚ) (V := E) n) := by
  classical
  constructor
  · exact exteriorBarHomologyMap_injective_of_finite E n (fun W hW => (hfinite W hW).1)
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← exteriorPower.ιMulti_span ℚ n E]
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    let W : Submodule ℚ E := Submodule.span ℚ (Set.range t)
    have hW : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ (Set.finite_range t)
    let tW : Fin n → W := fun i => ⟨t i, Submodule.subset_span (Set.mem_range_self i)⟩
    obtain ⟨y, hy⟩ := (hfinite W hW).2 (exteriorPower.ιMulti ℚ n tW)
    refine ⟨HomologicalComplex.homologyMap (additiveBarMap W.subtype) n y, ?_⟩
    have hn := ConcreteCategory.congr_hom
      (exteriorBarHomologyMap_natural W.subtype n) y
    change exteriorPower.map n W.subtype
        (exteriorBarHomologyMap (R := ℚ) (V := W) n y) =
      exteriorBarHomologyMap (R := ℚ) (V := E) n
        (HomologicalComplex.homologyMap (additiveBarMap W.subtype) n y) at hn
    rw [hy, exteriorPower.map_apply_ιMulti] at hn
    exact hn.symm

end Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar
