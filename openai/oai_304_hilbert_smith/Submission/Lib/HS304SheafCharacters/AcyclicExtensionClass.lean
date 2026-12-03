-- Adapted from: here:o004
import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Acyclicity from a class stable under injective resolutions

An isomorphism-stable class containing injectives and closed under short
exact quotients is acyclic for a functor that preserves short exact
sequences whose first object is in that class.
-/

namespace Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- The consecutive cycle sequence of a cochain complex. -/
def cochainCycleSequence (L : CochainComplex C ℕ) (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (L.iCycles n) (L.toCycles n (n + 1)) (by
    rw [← cancel_mono (L.iCycles (n + 1)), Category.assoc,
      HomologicalComplex.toCycles_i, HomologicalComplex.iCycles_d, zero_comp])

/-- Positive exactness makes the consecutive cycle sequence short exact. -/
theorem cochainCycleSequence_shortExact (L : CochainComplex C ℕ) (n : ℕ)
    (hn : L.ExactAt (n + 1)) : (cochainCycleSequence L n).ShortExact := by
  have hex : (L.sc' n (n + 1) (n + 2)).Exact :=
    (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp)
      (by simp only [CochainComplex.next]; rfl)).mp hn
  let e := L.cyclesIsoSc' n (n + 1) (n + 2) (by simp) (by simp)
  have he : L.toCycles n (n + 1) = (L.sc' n (n + 1) (n + 2)).toCycles ≫ e.inv := by
    rw [← L.toCycles_cyclesIsoSc'_hom n (n + 1) (n + 2) (by simp) (by simp)]
    change L.toCycles n (n + 1) = (L.toCycles n (n + 1) ≫ e.hom) ≫ e.inv
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : Epi (L.sc' n (n + 1) (n + 2)).toCycles := hex.epi_toCycles
  have : Epi (L.toCycles n (n + 1)) := by rw [he]; infer_instance
  let A := ShortComplex.mk (L.iCycles n) (L.d n (n + 1)) (L.iCycles_d n (n + 1))
  let φ : cochainCycleSequence L n ⟶ A :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := L.iCycles (n + 1)
      comm₁₂ := by simp [cochainCycleSequence, A]
      comm₂₃ := by simp [cochainCycleSequence, A] }
  have hA : A.Exact := ShortComplex.exact_of_f_is_kernel A
    (L.cyclesIsKernel n (n + 1) (by simp))
  exact
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hA
      mono_f := by dsimp [cochainCycleSequence]; infer_instance
      epi_g := by dsimp [cochainCycleSequence]; infer_instance }

/-- A class that is preserved along an injective resolution contains all
its cycle objects. -/
theorem injectiveResolution_cycles_property (P : C → Prop)
    (hiso : ∀ {A B : C}, (A ≅ B) → P A → P B)
    (hinj : ∀ A : C, Injective A → P A)
    (hquot : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    {A : C} (I : InjectiveResolution A) (hA : P A) :
    ∀ n : ℕ, P (I.cocomplex.cycles n) := by
  intro n
  induction n with
  | zero =>
    exact hiso (IsLimit.conePointUniqueUpToIso I.isLimitKernelFork
      (I.cocomplex.cyclesIsKernel 0 1 (by simp))) hA
  | succ n ih =>
    exact hquot (cochainCycleSequence I.cocomplex n)
      (cochainCycleSequence_shortExact _ _ (I.cocomplex_exactAt_succ n)) ih
      (hinj (I.cocomplex.X n) inferInstance)

/-- If the consecutive cycle sequences remain short exact, then the
mapped resolution is exact in positive degrees. -/
theorem mapped_resolution_exactAt_succ (F : C ⥤ D) [F.Additive]
    {A : C} (I : InjectiveResolution A)
    (hmap : ∀ n : ℕ, ((cochainCycleSequence I.cocomplex n).map F).ShortExact)
    (n : ℕ) : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).ExactAt (n + 1) := by
  let L := I.cocomplex
  have hepi : Epi (F.map (L.toCycles n (n + 1))) := (hmap n).epi_g
  have hmono : Mono (F.map (L.iCycles (n + 2))) := (hmap (n + 2)).mono_f
  let S := ShortComplex.mk (F.map (L.d n (n + 1)))
    (F.map (L.toCycles (n + 1) (n + 2))) (by
      have hz : L.d n (n + 1) ≫ L.toCycles (n + 1) (n + 2) = 0 := by
        rw [← cancel_mono (L.iCycles (n + 2)), Category.assoc,
          HomologicalComplex.toCycles_i, HomologicalComplex.d_comp_d, zero_comp]
      simpa only [Functor.map_comp, Functor.map_zero] using congrArg F.map hz)
  let φ : S ⟶ (cochainCycleSequence L (n + 1)).map F :=
    { τ₁ := F.map (L.toCycles n (n + 1))
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [S, cochainCycleSequence, ← F.map_comp]
      comm₂₃ := by simp [S, cochainCycleSequence] }
  have hS : S.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
    (hmap (n + 1)).exact
  let T := (L.sc' n (n + 1) (n + 2)).map F
  let ψ : S ⟶ T :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := F.map (L.iCycles (n + 2))
      comm₁₂ := by simp [S, T]
      comm₂₃ := by simp [S, T, ← F.map_comp] }
  apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp)
    (by simp only [CochainComplex.next]; rfl)).mpr
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mp hS

/-- An injective-stable class with short-exact quotient closure is
acyclic whenever those short exact sequences are preserved. -/
theorem rightDerived_isZero_of_extensionClass [HasInjectiveResolutions C]
    (F : C ⥤ D) [F.Additive] (P : C → Prop)
    (hiso : ∀ {A B : C}, (A ≅ B) → P A → P B)
    (hinj : ∀ A : C, Injective A → P A)
    (hquot : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (hmap : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → (S.map F).ShortExact)
    (A : C) (hA : P A) (n : ℕ) : IsZero ((F.rightDerived (n + 1)).obj A) := by
  let I := injectiveResolution A
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj F (n + 1))
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
  apply mapped_resolution_exactAt_succ F I _ n
  intro k
  exact hmap _ (cochainCycleSequence_shortExact _ _ (I.cocomplex_exactAt_succ k))
    (injectiveResolution_cycles_property P hiso hinj hquot I hA k)

end

end Submission.Lib.HS304SheafCharacters
