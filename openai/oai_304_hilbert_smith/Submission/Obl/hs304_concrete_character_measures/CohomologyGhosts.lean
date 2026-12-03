-- Adapted from this LOT tree, o216/x0776/1a6a97f7,
-- Submission/Obl/hs304_compact_character_class_covariance/Ghosts.lean.
-- Namespace adaptation only; original source credits retained.
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

noncomputable section

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A faithful zero-preserving functor reflects nilpotence of endomorphisms. -/
theorem functor_reflects_nilpotence {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] (F : A ⥤ B)
    [F.Faithful] [F.PreservesZeroMorphisms] (X : A) (f : End X)
    (hf : IsNilpotent (R := End (F.obj X)) (F.map f)) : IsNilpotent f := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, F.map_injective ?_⟩
  have hp := (F.mapEnd X).map_pow f n
  change F.map (f ^ n) = (F.mapEnd X f) ^ n at hp
  rw [hp, F.map_zero]
  exact hn

/-- There are no nonzero ghosts on an object concentrated in one degree. -/
theorem pure_ghost_eq_zero (X : DerivedCategory C) (n : ℤ) [X.IsGE n] [X.IsLE n]
    (f : X ⟶ X) (hf : (homologyFunctor C n).map f = 0) : f = 0 := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X n
  let F := singleFunctor C n
  let H := homologyFunctor C n
  change H.map f = 0 at hf
  obtain ⟨g, hg⟩ := F.map_surjective (e.inv ≫ f ≫ e.hom)
  haveI : (F ⋙ H).Faithful :=
    Functor.Faithful.of_iso (singleFunctorCompHomologyFunctorIso C n).symm
  have hg0 : g = 0 := by
    apply (F ⋙ H).map_injective
    change H.map (F.map g) = H.map (F.map 0)
    simp only [hg, H.map_comp, hf, comp_zero, zero_comp, F.map_zero, H.map_zero]
  rw [← cancel_epi e.inv, ← cancel_mono e.hom, comp_zero, zero_comp]
  rw [Category.assoc, ← hg, hg0, F.map_zero]

/-- Truncation above degree a preserves homology in every degree at most a. -/
theorem homology_truncLEι_isIso (X : DerivedCategory C) (a n : ℤ) (hn : n ≤ a) :
    IsIso ((homologyFunctor C n).map
      ((DerivedCategory.TStructure.t.truncLEι a).app X)) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let T := (t.triangleLEGT a).obj X
  have hT : T ∈ distTriang (DerivedCategory C) := t.triangleLEGT_distinguished a X
  haveI : T.obj₃.IsGE (a + 1) := by
    change t.IsGE ((t.truncGT a).obj X) (a + 1)
    infer_instance
  have hz := DerivedCategory.isZero_of_isGE T.obj₃ (a + 1) n (by lia)
  have hz' := DerivedCategory.isZero_of_isGE T.obj₃ (a + 1) (n - 1) (by lia)
  change IsIso ((homologyFunctor C n).map T.mor₁)
  haveI : Epi ((homologyFunctor C n).map T.mor₁) :=
    (HomologySequence.epi_homologyMap_mor₁_iff T hT n).mpr (hz.eq_of_tgt _ 0)
  haveI : Mono ((homologyFunctor C n).map T.mor₁) :=
    (HomologySequence.mono_homologyMap_mor₁_iff T hT (n - 1) n (by lia)).mpr
      (hz'.eq_of_src _ 0)
  exact isIso_of_mono_of_epi _

/-- A ghost remains a ghost after truncating from above. -/
theorem truncLE_map_ghost (X : DerivedCategory C) (a : ℤ) (f : X ⟶ X)
    (hf : ∀ r : ℤ, (homologyFunctor C r).map f = 0) :
    ∀ r : ℤ, (homologyFunctor C r).map
      ((DerivedCategory.TStructure.t.truncLE a).map f) = 0 := by
  let t := DerivedCategory.TStructure.t (C := C)
  intro r
  by_cases hr : r ≤ a
  · haveI := homology_truncLEι_isIso X a r hr
    apply (cancel_mono ((homologyFunctor C r).map ((t.truncLEι a).app X))).mp
    rw [zero_comp, ← Functor.map_comp, (t.truncLEι a).naturality,
      Functor.map_comp, Functor.id_map, hf r, comp_zero]
  · haveI : ((t.truncLE a).obj X).IsLE a := by
      change t.IsLE ((t.truncLE a).obj X) a
      infer_instance
    exact (DerivedCategory.isZero_of_isLE ((t.truncLE a).obj X) a r (by lia)).eq_of_src _ 0

/-- Truncation at degrees greater than a preserves homology above a. -/
theorem homology_truncGTπ_isIso (X : DerivedCategory C) (a n : ℤ) (hn : a < n) :
    IsIso ((homologyFunctor C n).map
      ((DerivedCategory.TStructure.t.truncGTπ a).app X)) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let T := (t.triangleLEGT a).obj X
  have hT : T ∈ distTriang (DerivedCategory C) := t.triangleLEGT_distinguished a X
  haveI : T.obj₁.IsLE a := by
    change t.IsLE ((t.truncLE a).obj X) a
    infer_instance
  have hz := DerivedCategory.isZero_of_isLE T.obj₁ a n hn
  have hz' := DerivedCategory.isZero_of_isLE T.obj₁ a (n + 1) (by lia)
  change IsIso ((homologyFunctor C n).map T.mor₂)
  haveI : Mono ((homologyFunctor C n).map T.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff T hT n).mpr (hz.eq_of_src _ 0)
  haveI : Epi ((homologyFunctor C n).map T.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T hT n (n + 1) rfl).mpr
      (hz'.eq_of_tgt _ 0)
  exact isIso_of_mono_of_epi _

/-- A ghost on an object bounded above at a+1 factors through its truncation
at a. -/
theorem ghost_factors_truncLE (X : DerivedCategory C) (a : ℤ) [X.IsLE (a + 1)]
    (f : X ⟶ X) (hf : ∀ r : ℤ, (homologyFunctor C r).map f = 0) :
    ∃ s : X ⟶ (DerivedCategory.TStructure.t.truncLE a).obj X,
      f = s ≫ (DerivedCategory.TStructure.t.truncLEι a).app X := by
  let t := DerivedCategory.TStructure.t (C := C)
  let Y := (t.truncGT a).obj X
  let g : Y ⟶ Y := (t.truncGT a).map f
  haveI : Y.IsGE (a + 1) := by
    change t.IsGE ((t.truncGT a).obj X) (a + 1)
    infer_instance
  haveI : Y.IsLE (a + 1) := by
    change t.IsLE ((t.truncGT a).obj X) (a + 1)
    dsimp only [CategoryTheory.Triangulated.TStructure.truncGT]
    infer_instance
  have hg : (homologyFunctor C (a + 1)).map g = 0 := by
    haveI := homology_truncGTπ_isIso X a (a + 1) (by lia)
    apply (cancel_epi ((homologyFunctor C (a + 1)).map ((t.truncGTπ a).app X))).mp
    rw [comp_zero, ← Functor.map_comp, ← (t.truncGTπ a).naturality,
      Functor.map_comp, Functor.id_map, hf (a + 1), zero_comp]
  have hg0 : g = 0 := pure_ghost_eq_zero Y (a + 1) g hg
  let T := (t.triangleLEGT a).obj X
  have hT : T ∈ distTriang (DerivedCategory C) := t.triangleLEGT_distinguished a X
  have hfg : f ≫ T.mor₂ = 0 := by
    change f ≫ (t.truncGTπ a).app X = 0
    rw [show f ≫ (t.truncGTπ a).app X = (t.truncGTπ a).app X ≫ g from
      (by simpa only [Functor.id_map] using (t.truncGTπ a).naturality f)]
    change (t.truncGTπ a).app X ≫ g = 0
    rw [hg0, comp_zero]
  exact Triangle.coyoneda_exact₂ T hT f hfg

/-- A ghost on an object with n+1 possible cohomology degrees vanishes after
n+1 compositions. -/
theorem ghost_pow_eq_zero (a : ℤ) (n : ℕ) (X : DerivedCategory C)
    [X.IsGE a] [X.IsLE (a + (n : ℤ))] (f : End X)
    (hf : ∀ r : ℤ, (homologyFunctor C r).map f = 0) : f ^ (n + 1) = 0 := by
  induction n generalizing X with
  | zero =>
    haveI : X.IsLE a := by simpa using (inferInstance : X.IsLE (a + (0 : ℤ)))
    simpa using pure_ghost_eq_zero X a f (hf a)
  | succ n ih =>
    let t := DerivedCategory.TStructure.t (C := C)
    let b := a + (n : ℤ)
    haveI : X.IsLE (b + 1) := by
      simpa only [b, Nat.cast_succ, add_assoc] using
        (inferInstance : X.IsLE (a + ((n + 1 : ℕ) : ℤ)))
    let L := (t.truncLE b).obj X
    let h : End L := (t.truncLE b).map f
    let i : L ⟶ X := (t.truncLEι b).app X
    haveI : L.IsGE a := by
      change t.IsGE ((t.truncLE b).obj X) a
      dsimp only [CategoryTheory.Triangulated.TStructure.truncLE]
      infer_instance
    haveI : L.IsLE (a + (n : ℤ)) := by
      change t.IsLE ((t.truncLE b).obj X) b
      infer_instance
    have hh : h ^ (n + 1) = 0 := ih L h (truncLE_map_ghost X b f hf)
    have hi : h ≫ i = i ≫ f := by
      simpa only [Functor.id_map] using (t.truncLEι b).naturality f
    have hpow (k : ℕ) : i ≫ f ^ k = (h ^ k) ≫ i := by
      induction k with
      | zero => simp only [pow_zero, End.one_def, Category.comp_id, Category.id_comp]
      | succ k hk =>
        calc
          i ≫ f ^ (k + 1) = (i ≫ f) ≫ f ^ k := by
            simp only [pow_succ, End.mul_def, Category.assoc]
          _ = (h ≫ i) ≫ f ^ k := by rw [hi]
          _ = h ≫ ((h ^ k) ≫ i) := by rw [Category.assoc, hk]
          _ = (h ^ (k + 1)) ≫ i := by
            simp only [pow_succ, End.mul_def, Category.assoc]
    obtain ⟨s, hs⟩ := ghost_factors_truncLE X b f hf
    change f ^ (n + 1 + 1) = 0
    calc
      f ^ (n + 1 + 1) = f ≫ f ^ (n + 1) := by rw [pow_succ]; rfl
      _ = s ≫ (i ≫ f ^ (n + 1)) := by rw [← Category.assoc, ← hs]
      _ = s ≫ ((h ^ (n + 1)) ≫ i) := by rw [hpow]
      _ = 0 := by rw [hh, zero_comp, comp_zero]

/-- Every cohomologically zero endomorphism of a bounded derived object is
nilpotent. -/
theorem ghost_isNilpotent (X : DerivedCategory C) (a b : ℤ) [X.IsGE a] [X.IsLE b]
    (f : End X) (hf : ∀ r : ℤ, (homologyFunctor C r).map f = 0) : IsNilpotent f := by
  let n := (b - a).toNat
  have hn : b ≤ a + (n : ℤ) := by dsimp only [n]; omega
  haveI : X.IsLE (a + (n : ℤ)) := DerivedCategory.TStructure.t.isLE_of_le X b _ hn
  exact ⟨n + 1, ghost_pow_eq_zero a n X f hf⟩

/-- The same nilpotence criterion on the actual bounded-below presentation,
with boundedness stated in terms of its cohomology objects. -/
theorem plus_ghost_isNilpotent (X : DerivedCategory.Plus C) (a b : ℤ)
    (hX : ∀ r : ℤ, r < a ∨ b < r → IsZero ((DerivedCategory.Plus.homologyFunctor C r).obj X))
    (f : End X) (hf : ∀ r : ℤ, (DerivedCategory.Plus.homologyFunctor C r).map f = 0) :
    IsNilpotent f := by
  let F := DerivedCategory.Plus.ι (C := C)
  haveI : (F.obj X).IsGE a :=
    (DerivedCategory.isGE_iff _ a).mpr (fun r hr => hX r (Or.inl hr))
  haveI : (F.obj X).IsLE b :=
    (DerivedCategory.isLE_iff _ b).mpr (fun r hr => hX r (Or.inr hr))
  have hg := ghost_isNilpotent (F.obj X) a b (F.map f) hf
  exact functor_reflects_nilpotence F X f hg

end
end Submission.Obl.hs304_concrete_character_measures
