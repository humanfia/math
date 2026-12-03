import Mathlib

-- Adapted from LOT o134, session x0481, commit e006383,
-- Submission/Obl/hs304_even_doldkan_exterior_acyclic/ChainHomotopy.lean.

/-!
Over a division ring a chain map inducing zero in homology is null homotopic.
Choose inner inverses to the differentials. The map `1 - (ds + sd)` has image in cycles
and kills boundaries; sandwiching a homology-zero map between two such maps is zero.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Submission.Obl.hs304_simplicial_tensor_homology_congruence

universe u v w

variable {F : Type u} [DivisionRing F]

/-- Every linear map over a division ring admits an inner inverse. -/
lemma exists_linearInnerInverse {M N : Type v} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (f : M →ₗ[F] N) :
    ∃ s : N →ₗ[F] M, f.comp (s.comp f) = f := by
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s, hs⟩ := r.exists_extend
  refine ⟨s, ?_⟩
  apply LinearMap.ext
  intro x
  have hsx := LinearMap.congr_fun hs (f.rangeRestrict x)
  have hrx := congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict x))
  change s (f x) = r (f.rangeRestrict x) at hsx
  change f (r (f.rangeRestrict x)) = f x at hrx
  change f (s (f x)) = f x
  rw [hsx, hrx]

/-- A chosen inner inverse of a morphism of vector spaces. -/
def linearInnerInverse {M N : ModuleCat.{v} F} (f : M ⟶ N) : N ⟶ M :=
  ModuleCat.ofHom (exists_linearInnerInverse f.hom).choose

@[reassoc (attr := simp)]
lemma linearInnerInverse_condition {M N : ModuleCat.{v} F} (f : M ⟶ N) :
    f ≫ linearInnerInverse f ≫ f = f :=
  ModuleCat.hom_ext (exists_linearInnerInverse f.hom).choose_spec

variable {ι : Type w} {c : ComplexShape ι}

/-- The homotopy formed from chosen inner inverses of all the differentials. -/
def inverseDifferential {K : HomologicalComplex (ModuleCat.{v} F) c}
    (i j : ι) (_hij : c.Rel j i) : K.X i ⟶ K.X j :=
  linearInnerInverse (K.d j i)

/-- An endomorphism homotopic to the identity which lands in cycles and kills boundaries. -/
def cycleProjection (K : HomologicalComplex (ModuleCat.{v} F) c) : K ⟶ K :=
  𝟙 K - Homotopy.nullHomotopicMap' (inverseDifferential (K := K))

/-- The chosen cycle projection is homotopic to the identity. -/
def cycleProjectionHomotopy (K : HomologicalComplex (ModuleCat.{v} F) c) :
    Homotopy (cycleProjection K) (𝟙 K) := by
  simpa [cycleProjection, sub_eq_add_neg] using
    Homotopy.add (Homotopy.refl (𝟙 K))
      ((Homotopy.nullHomotopy' (inverseDifferential (K := K))).smul (-1 : ℤ))

@[reassoc (attr := simp)]
lemma cycleProjection_comp_d (K : HomologicalComplex (ModuleCat.{v} F) c) (i j : ι) :
    (cycleProjection K).f i ≫ K.d i j = 0 := by
  classical
  by_cases hij : c.Rel i j
  · let s : ∀ i j : ι, K.X i ⟶ K.X j :=
      fun i j => if h : c.Rel j i then inverseDifferential i j h else 0
    have hs : s j i = linearInnerInverse (K.d i j) := by
      simp [s, hij, inverseDifferential]
    have hprev : prevD i s ≫ K.d i j = 0 := by
      simp [prevD, Category.assoc, d_comp_d]
    change (𝟙 (K.X i) - (dNext i s + prevD i s)) ≫ K.d i j = 0
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.add_comp,
      hprev, add_zero, dNext_eq s hij, Category.assoc, hs,
      linearInnerInverse_condition, sub_self]
  · rw [K.shape i j hij, comp_zero]

@[reassoc (attr := simp)]
lemma d_comp_cycleProjection (K : HomologicalComplex (ModuleCat.{v} F) c) (i j : ι) :
    K.d i j ≫ (cycleProjection K).f j = 0 := by
  classical
  by_cases hij : c.Rel i j
  · let s : ∀ i j : ι, K.X i ⟶ K.X j :=
      fun i j => if h : c.Rel j i then inverseDifferential i j h else 0
    have hs : s j i = linearInnerInverse (K.d i j) := by
      simp [s, hij, inverseDifferential]
    have hnext : K.d i j ≫ dNext j s = 0 := by
      simp [dNext, d_comp_d_assoc]
    change K.d i j ≫ (𝟙 (K.X j) - (dNext j s + prevD j s)) = 0
    rw [Preadditive.comp_sub, Category.comp_id, Preadditive.comp_add,
      hnext, zero_add, prevD_eq s hij, hs,
      linearInnerInverse_condition, sub_self]
  · rw [K.shape i j hij, zero_comp]

/-- A homology-zero morphism vanishes when precomposed with a map into cycles and
postcomposed with a map killing boundaries. -/
lemma shortComplex_homology_sandwich_eq_zero
    {C : Type*} [Category* C] [Abelian C]
    {S T : ShortComplex C} (φ : S ⟶ T) (hφ : ShortComplex.homologyMap φ = 0)
    {U V : C} (a : U ⟶ S.X₂) (ha : a ≫ S.g = 0)
    (b : T.X₂ ⟶ V) (hb : T.f ≫ b = 0) :
    a ≫ φ.τ₂ ≫ b = 0 := by
  let a' := S.liftCycles a ha
  let b' := T.descOpcycles b hb
  calc
    a ≫ φ.τ₂ ≫ b = a' ≫ (S.iCycles ≫ φ.τ₂ ≫ T.pOpcycles) ≫ b' := by
      simp [a', b']
    _ = a' ≫ (S.homologyπ ≫ ShortComplex.homologyMap φ ≫ T.homologyι) ≫ b' := by
      rw [ShortComplex.π_homologyMap_ι]
    _ = 0 := by simp [hφ]

lemma cycleProjection_sandwich_eq_zero
    {K L : HomologicalComplex (ModuleCat.{v} F) c} (f : K ⟶ L)
    (hf : ∀ n, homologyMap f n = 0) :
    cycleProjection K ≫ f ≫ cycleProjection L = 0 := by
  ext n : 1
  exact shortComplex_homology_sandwich_eq_zero
    ((shortComplexFunctor (ModuleCat.{v} F) c n).map f) (hf n)
    ((cycleProjection K).f n) (cycleProjection_comp_d K n (c.next n))
    ((cycleProjection L).f n) (d_comp_cycleProjection L (c.prev n) n)

/-- Over a division ring, a map inducing zero on every homology object is null homotopic. -/
def nullHomotopyOfHomologyMapEqZero
    {K L : HomologicalComplex (ModuleCat.{v} F) c} (f : K ⟶ L)
    (hf : ∀ n, homologyMap f n = 0) : Homotopy f 0 := by
  have h := (Homotopy.compLeftId (cycleProjectionHomotopy L)
      (cycleProjection K ≫ f)).trans
    (Homotopy.compRightId (cycleProjectionHomotopy K) f)
  have hz : (cycleProjection K ≫ f) ≫ cycleProjection L = 0 := by
    simpa only [Category.assoc] using cycleProjection_sandwich_eq_zero f hf
  exact h.symm.trans (Homotopy.ofEq hz)

/-- Homology is faithful on the homotopy category of vector-space complexes. -/
def homotopyOfHomologyMapEq
    {K L : HomologicalComplex (ModuleCat.{v} F) c} (f g : K ⟶ L)
    (h : ∀ n, homologyMap f n = homologyMap g n) : Homotopy f g := by
  apply Homotopy.equivSubZero.symm.toFun
  apply nullHomotopyOfHomologyMapEqZero
  intro n
  change (homologyFunctor (ModuleCat.{v} F) c n).map (f - g) = 0
  rw [Functor.map_sub]
  exact sub_eq_zero.mpr (h n)

end Submission.Obl.hs304_simplicial_tensor_homology_congruence
