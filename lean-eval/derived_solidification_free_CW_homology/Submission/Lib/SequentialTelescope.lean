-- Adapted from: here:o008
import Mathlib
import Submission.Lib.DerivedCoproducts

/-! Exact sequential telescope sequences and closure of triangulated properties under their derived images. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe w v u r

namespace Submission.Lib.SequentialTelescope

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CoproductsFromFiniteFiltered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The projections of a coproduct are jointly monic when the relevant filtered colimits
are exact. -/
lemma coproduct_proj_zero {J : Type w} [DecidableEq J]
    [HasColimitsOfShape (Finset (Discrete J)) C]
    [HasExactColimitsOfShape (Finset (Discrete J)) C]
    (X : J → C) [HasCoproduct X] {Z : C} (g : Z ⟶ ∐ X)
    (hg : ∀ j, g ≫ Limits.Sigma.π X j = 0) : g = 0 := by
  have hleg (S : Finset (Discrete J)) (a : S) :
      (finiteSubcoproductsCocone X).ι.app S ≫ Limits.Sigma.π X a.val.as =
        Limits.Sigma.π (fun b : S => X b.val.as) a := by
    apply Limits.Sigma.hom_ext
    intro b
    dsimp only [finiteSubcoproductsCocone]
    rw [Limits.Sigma.ι_desc_assoc]
    by_cases h : b = a
    · subst b
      simp
    · change _ = Limits.Sigma.ι (fun b : S => X b.val.as) b ≫
        Limits.Sigma.π (fun b : S => X b.val.as) a
      rw [Limits.Sigma.ι_π_of_ne _ h]
      apply Limits.Sigma.ι_π_of_ne
      intro he
      apply h
      exact Subtype.ext (Discrete.ext he)
  have h := (isColimitFiniteSubproductsCocone X).pullback_zero_ext
    (f := g) (g := 𝟙 (∐ X)) (fun S => ?_)
  · simpa using h
  · let l : (∐ fun b : S => X b.val.as) ⟶ ∐ X :=
      Limits.Sigma.desc (fun b => Limits.Sigma.ι X b.val.as)
    change pullback.snd l g ≫ g ≫ 𝟙 (∐ X) = 0
    rw [comp_id, ← pullback.condition]
    have hl : l = ∑ a ∈ S.attach,
        Limits.Sigma.π (fun b : S => X b.val.as) a ≫ Limits.Sigma.ι X a.val.as :=
      finiteSubcoproductsCocone_ι_app_eq_sum X S
    conv_lhs => arg 2; rw [hl]
    simp only [Preadditive.comp_sum, ← assoc]
    apply Finset.sum_eq_zero
    intro a ha
    have hp : l ≫ Limits.Sigma.π X a.val.as =
        Limits.Sigma.π (fun b : S => X b.val.as) a := hleg S a
    have he : pullback.fst l g ≫ Limits.Sigma.π (fun b : S => X b.val.as) a = 0 := by
      rw [← hp, ← assoc, pullback.condition, assoc, hg a.val.as, comp_zero]
    rw [he, zero_comp]


variable (F : ℕ ⥤ C) [HasCoproduct (fun n => F.obj n)]

/-- The forward shift on the coproduct of a sequence. -/
@[implicit_reducible]
def telescopeShift : (∐ fun n => F.obj n) ⟶ (∐ fun n => F.obj n) :=
  Limits.Sigma.desc (fun n => F.map (homOfLE (Nat.le_succ n)) ≫
    Limits.Sigma.ι (fun n => F.obj n) (n + 1))

/-- The differential presenting a sequential colimit. -/
@[implicit_reducible]
def telescopeMap : (∐ fun n => F.obj n) ⟶ (∐ fun n => F.obj n) :=
  𝟙 _ - telescopeShift F

@[reassoc]
lemma telescopeMap_ι (n : ℕ) :
    Limits.Sigma.ι (fun n => F.obj n) n ≫ telescopeMap F =
      Limits.Sigma.ι (fun n => F.obj n) n -
        F.map (homOfLE (Nat.le_succ n)) ≫ Limits.Sigma.ι (fun n => F.obj n) (n + 1) := by
  simp [telescopeMap, telescopeShift, Preadditive.comp_sub]

lemma telescopeMap_π_zero : telescopeMap F ≫ Limits.Sigma.π (fun n => F.obj n) 0 =
    Limits.Sigma.π (fun n => F.obj n) 0 := by
  apply Limits.Sigma.hom_ext
  intro n
  rw [telescopeMap_ι_assoc]
  simp [Preadditive.sub_comp, Limits.Sigma.ι_π_of_ne]

lemma telescopeMap_π_succ (n : ℕ) :
    telescopeMap F ≫ Limits.Sigma.π (fun n => F.obj n) (n + 1) =
      Limits.Sigma.π (fun n => F.obj n) (n + 1) -
        Limits.Sigma.π (fun n => F.obj n) n ≫ F.map (homOfLE (Nat.le_succ n)) := by
  apply Limits.Sigma.hom_ext
  intro k
  rw [telescopeMap_ι_assoc]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, assoc]
  by_cases h : k = n
  · subst k
    simp [Limits.Sigma.ι_π_of_ne]
  · have h' : k + 1 ≠ n + 1 := by omega
    rw [Limits.Sigma.ι_π_of_ne _ h', Limits.Sigma.ι_π_of_ne_assoc _ h,
      comp_zero, zero_comp, sub_zero]

/-- The sequential telescope differential is monic in an AB5 category. -/
lemma telescopeMap_mono
    [HasColimitsOfShape (Finset (Discrete ℕ)) C]
    [HasExactColimitsOfShape (Finset (Discrete ℕ)) C] : Mono (telescopeMap F) := by
  apply Preadditive.mono_of_cancel_zero
  intro Z g hg
  apply coproduct_proj_zero (fun n => F.obj n) g
  intro n
  induction n with
  | zero =>
    have h := congrArg (fun f => f ≫ Limits.Sigma.π (fun n => F.obj n) 0) hg
    simpa only [assoc, telescopeMap_π_zero, zero_comp] using h
  | succ n hn =>
    have h := congrArg (fun f => f ≫ Limits.Sigma.π (fun n => F.obj n) (n + 1)) hg
    rw [assoc, telescopeMap_π_succ] at h
    simpa only [Preadditive.comp_sub, ← assoc, hn, zero_comp, sub_zero] using h

/-- Compatibility with successor maps implies compatibility with every map of a sequence. -/
lemma sequenceCocone_naturality {Y : C} (p : ∀ n, F.obj n ⟶ Y)
    (hp : ∀ n, F.map (homOfLE (Nat.le_succ n)) ≫ p (n + 1) = p n)
    {n m : ℕ} (f : n ⟶ m) : F.map f ≫ p m = p n := by
  have hnm : n ≤ m := leOfHom f
  rw [Subsingleton.elim f (homOfLE hnm)]
  clear f
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [show homOfLE (Nat.le_step hnm) =
      homOfLE hnm ≫ homOfLE (Nat.le_succ m) from Subsingleton.elim _ _,
      F.map_comp, assoc, hp, ih]

/-- A map killed by the telescope differential supplies a cocone on the sequence. -/
@[implicit_reducible]
def telescopeCocone {Y : C} (p : (∐ fun n => F.obj n) ⟶ Y)
    (hp : telescopeMap F ≫ p = 0) : Cocone F where
  pt := Y
  ι :=
    { app n := Limits.Sigma.ι (fun n => F.obj n) n ≫ p
      naturality n m f := by
        have hp' (n : ℕ) : F.map (homOfLE (Nat.le_succ n)) ≫
            (Limits.Sigma.ι (fun n => F.obj n) (n + 1) ≫ p) =
              Limits.Sigma.ι (fun n => F.obj n) n ≫ p := by
          have h := congrArg (fun a => Limits.Sigma.ι (fun n => F.obj n) n ≫ a) hp
          rw [← assoc, telescopeMap_ι, Preadditive.sub_comp, comp_zero, sub_eq_zero] at h
          simpa only [assoc] using h.symm
        exact (sequenceCocone_naturality F
          (fun n => Limits.Sigma.ι (fun n => F.obj n) n ≫ p) hp' f).trans
            (comp_id (Limits.Sigma.ι (fun n => F.obj n) n ≫ p)).symm }

variable (s : Cocone F)

/-- The map from the coproduct to the point of a cocone. -/
@[implicit_reducible]
def telescopeToCocone : (∐ fun n => F.obj n) ⟶ s.pt :=
  Limits.Sigma.desc (fun n => s.ι.app n)

lemma telescopeMap_toCocone : telescopeMap F ≫ telescopeToCocone F s = 0 := by
  apply Limits.Sigma.hom_ext
  intro n
  rw [telescopeMap_ι_assoc]
  simp only [Preadditive.sub_comp, telescopeToCocone, Limits.Sigma.ι_desc, assoc,
    Limits.Sigma.ι_desc, comp_zero]
  rw [s.w (homOfLE (Nat.le_succ n)), sub_self]

/-- A sequential colimit is the cokernel of its telescope differential. -/
@[implicit_reducible]
def telescopeCokernelIsColimit (hs : IsColimit s) :
    IsColimit (CokernelCofork.ofπ (telescopeToCocone F s) (telescopeMap_toCocone F s)) := by
  refine Cofork.IsColimit.mk _
    (fun t => hs.desc (telescopeCocone F t.π (CokernelCofork.condition t))) ?_ ?_
  · intro t
    apply Limits.Sigma.hom_ext
    intro n
    simp only [Cofork.π_ofπ, telescopeToCocone, Limits.Sigma.ι_desc_assoc,
      hs.fac, telescopeCocone]
  · intro t m hm
    apply hs.hom_ext
    intro n
    change telescopeToCocone F s ≫ m = t.π at hm
    have h := congrArg (fun a => Limits.Sigma.ι (fun n => F.obj n) n ≫ a) hm
    simpa only [← assoc, telescopeToCocone, Limits.Sigma.ι_desc, hs.fac, telescopeCocone] using h

/-- The short complex which presents a sequential colimit by coproducts. -/
@[implicit_reducible]
def telescopeShortComplex : ShortComplex C :=
  ShortComplex.mk (telescopeMap F) (telescopeToCocone F s) (telescopeMap_toCocone F s)

lemma telescopeShortComplex_shortExact
    [HasColimitsOfShape (Finset (Discrete ℕ)) C]
    [HasExactColimitsOfShape (Finset (Discrete ℕ)) C] (hs : IsColimit s) :
    (telescopeShortComplex F s).ShortExact := by
  have hm : Mono (telescopeShortComplex F s).f := telescopeMap_mono F
  have h := telescopeCokernelIsColimit F s hs
  have hepi : Epi (telescopeShortComplex F s).g := Cofork.IsColimit.epi h
  exact { exact := ShortComplex.exact_of_g_is_cokernel (telescopeShortComplex F s) h }


/-- A triangulated property closed under countable coproducts is closed under the image
of sequential colimits of complexes in an abelian category with the stated exact colimits. -/
lemma prop_derived_sequential_colimit
    [HasDerivedCategory.{r} C]
    [HasCoproductsOfShape ℕ C] [HasExactColimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape (Finset (Discrete ℕ)) C]
    [HasExactColimitsOfShape (Finset (Discrete ℕ)) C]
    (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] [P.IsClosedUnderColimitsOfShape (Discrete ℕ)]
    (F : ℕ ⥤ CochainComplex C ℤ) {s : Cocone F} (hs : IsColimit s)
    (hF : ∀ n, P (DerivedCategory.Q.obj (F.obj n))) : P (DerivedCategory.Q.obj s.pt) := by
  have := Submission.Lib.DerivedCoproducts.Q_preservesCoproducts (C := C) (J := ℕ)
  have hsum : P (DerivedCategory.Q.obj (∐ fun n => F.obj n)) :=
    P.prop_of_isColimit
      (isColimitOfHasCoproductOfPreservesColimit DerivedCategory.Q (fun n => F.obj n))
      (fun n => hF n.as)
  let h := telescopeShortComplex_shortExact F s hs
  exact P.ext_of_isTriangulatedClosed₃ _ (DerivedCategory.triangleOfSES_distinguished h)
    hsum hsum


end Submission.Lib.SequentialTelescope
