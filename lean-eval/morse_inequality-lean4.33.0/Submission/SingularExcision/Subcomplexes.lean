import Submission.SingularExcision.Definitions

/-!
# Basis-supported singular-chain subcomplexes

Basis support, cover-bounded singular chains, diameter-bounded chains, and their functorial maps.
-/

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

universe u v w

/-! ## Basis-supported submodules -/

/-- The submodule spanned by the elements of a basis indexed by a set. -/
def spannedBySat (R : Type u) [Semiring R] (M : Type v) [AddCommMonoid M] [Module R M]
    {ι : Type w} (b : Module.Basis ι R M) (s : Set ι) : Submodule R M :=
  Submodule.span R (Set.image (fun i : ι ↦ (b i : M)) s)

lemma Module.Basis.mem_spannedBySat {R : Type u} [Semiring R] {M : Type v}
    [AddCommMonoid M] [Module R M] {ι : Type w} (b : Module.Basis ι R M) {s : Set ι}
    {x : M} :
    x ∈ spannedBySat R M b s ↔ ∀ i, b.repr x i ≠ 0 → i ∈ s := by
  rw [spannedBySat, b.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff]

namespace ModuleCat

/-!
The following construction packages a degreewise family of compatible submodules as a concrete
subtype chain complex. This representation keeps the inclusions and their degreewise linear maps
definitionally transparent for the barycentric-subdivision arguments below.
-/

/-- The homological subcomplex whose `i`th object is a chosen submodule `S i`, assuming the
differentials of `C` send `S i` into `S j` whenever the complex shape allows a differential. -/
def subcomplexOfCompatibleSubmodules {R : Type u} [Ring R] {ι : Type v}
    {c : ComplexShape ι} (C : HomologicalComplex (ModuleCat.{w} R) c)
    (S : ∀ i, Submodule R (C.X i))
    (hS : ∀ i j, c.Rel i j → Submodule.map (C.d i j).hom (S i) ≤ S j) :
    HomologicalComplex (ModuleCat.{w} R) c where
  X i := ModuleCat.of R (S i)
  d i j := ModuleCat.ofHom <|
    ((C.d i j).hom.domRestrict (S i)).codRestrict (S j) (by
      intro x
      by_cases hij : c.Rel i j
      · exact hS i j hij (Submodule.mem_map_of_mem x.property)
      · simp [C.shape i j hij])
  shape i j hij := by
    ext x
    change (C.d i j).hom (x : C.X i) = 0
    rw [C.shape i j hij]
    rfl
  d_comp_d' i j k hij hjk := by
    ext x
    have h := congrArg (fun f : C.X i ⟶ C.X k ↦ f.hom (x : C.X i)) (C.d_comp_d i j k)
    exact h

/-- The inclusion of a compatible-submodule subcomplex into the ambient complex. -/
def subcomplexOfCompatibleSubmodulesInclusion {R : Type u} [Ring R] {ι : Type v}
    {c : ComplexShape ι} (C : HomologicalComplex (ModuleCat.{w} R) c)
    (S : ∀ i, Submodule R (C.X i))
    (hS : ∀ i j, c.Rel i j → Submodule.map (C.d i j).hom (S i) ≤ S j) :
    subcomplexOfCompatibleSubmodules C S hS ⟶ C where
  f i := ModuleCat.ofHom (S i).subtype
  comm' i j _ := by
    ext x
    rfl

end ModuleCat

/-! ## Chain subcomplexes spanned by compatible basis subsets -/

/-- The chain subcomplex spanned in each degree by a chosen set of basis elements. -/
def subcomplexSpannedBy (R : Type u) [Ring R] {ι' : Type v} {c : ComplexShape ι'}
    (C : HomologicalComplex (ModuleCat.{w} R) c)
    {ι : ι' → Type*} (b : ∀ i, Module.Basis (ι i) R (C.X i))
    (s : ∀ i, Set (ι i))
    (s_mono : ∀ i j, c.Rel i j →
      Submodule.map (C.d i j).hom (spannedBySat R (C.X i) (b i) (s i)) ≤
        spannedBySat R (C.X j) (b j) (s j)) :
    HomologicalComplex (ModuleCat.{w} R) c :=
  ModuleCat.subcomplexOfCompatibleSubmodules C
    (fun i ↦ spannedBySat R (C.X i) (b i) (s i)) s_mono

/- The canonical inclusion of a basis-spanned subcomplex into the ambient complex. -/
/-- A chain map between subcomplexes spanned by compatible families of basis elements. -/
def subcomplexSpannedByMap (R : Type u) [Ring R] {ι' : Type v}
    {c : ComplexShape ι'} (C₁ C₂ : HomologicalComplex (ModuleCat.{w} R) c)
    (f : C₁ ⟶ C₂) {ι₁ ι₂ : ι' → Type*}
    (b₁ : ∀ i, Module.Basis (ι₁ i) R (C₁.X i))
    (b₂ : ∀ i, Module.Basis (ι₂ i) R (C₂.X i))
    (s₁ : ∀ i, Set (ι₁ i)) (s₂ : ∀ i, Set (ι₂ i))
    (s₁_mono : ∀ i j, c.Rel i j →
      Submodule.map (C₁.d i j).hom (spannedBySat R (C₁.X i) (b₁ i) (s₁ i)) ≤
        spannedBySat R (C₁.X j) (b₁ j) (s₁ j))
    (s₂_mono : ∀ i j, c.Rel i j →
      Submodule.map (C₂.d i j).hom (spannedBySat R (C₂.X i) (b₂ i) (s₂ i)) ≤
        spannedBySat R (C₂.X j) (b₂ j) (s₂ j))
    (hcompat : ∀ i ℓ, ℓ ∈ s₁ i →
      (f.f i).hom (b₁ i ℓ) ∈ spannedBySat R (C₂.X i) (b₂ i) (s₂ i)) :
    subcomplexSpannedBy R C₁ b₁ s₁ s₁_mono ⟶
      subcomplexSpannedBy R C₂ b₂ s₂ s₂_mono where
  f i := ModuleCat.ofHom <|
    ((f.f i).hom.domRestrict (spannedBySat R (C₁.X i) (b₁ i) (s₁ i))).codRestrict
      (spannedBySat R (C₂.X i) (b₂ i) (s₂ i)) (by
        intro x
        exact (Submodule.map_span_le (f.f i).hom
            (Set.image (fun ℓ : ι₁ i ↦ (b₁ i ℓ : C₁.X i)) (s₁ i))
            (spannedBySat R (C₂.X i) (b₂ i) (s₂ i))).mpr
          (by
            rintro y ⟨ℓ, hℓ, rfl⟩
            exact hcompat i ℓ hℓ)
          (Submodule.mem_map_of_mem x.property))
  comm' i j _ := by
    ext x
    apply Subtype.ext
    dsimp [subcomplexSpannedBy, ModuleCat.subcomplexOfCompatibleSubmodules] at x ⊢
    exact congrArg (fun g : C₁.X i ⟶ C₂.X j ↦ g.hom (x : C₁.X i)) (f.comm i j)

lemma subcomplexSpannedByMap_injective (R : Type u) [Ring R] {ι' : Type v}
    {c : ComplexShape ι'} (C₁ C₂ : HomologicalComplex (ModuleCat.{w} R) c)
    (f : C₁ ⟶ C₂) {ι₁ ι₂ : ι' → Type*}
    (b₁ : ∀ i, Module.Basis (ι₁ i) R (C₁.X i))
    (b₂ : ∀ i, Module.Basis (ι₂ i) R (C₂.X i))
    (s₁ : ∀ i, Set (ι₁ i)) (s₂ : ∀ i, Set (ι₂ i))
    (s₁_mono : ∀ i j, c.Rel i j →
      Submodule.map (C₁.d i j).hom (spannedBySat R (C₁.X i) (b₁ i) (s₁ i)) ≤
        spannedBySat R (C₁.X j) (b₁ j) (s₁ j))
    (s₂_mono : ∀ i j, c.Rel i j →
      Submodule.map (C₂.d i j).hom (spannedBySat R (C₂.X i) (b₂ i) (s₂ i)) ≤
        spannedBySat R (C₂.X j) (b₂ j) (s₂ j))
    (hcompat : ∀ i ℓ, ℓ ∈ s₁ i →
      (f.f i).hom (b₁ i ℓ) ∈ spannedBySat R (C₂.X i) (b₂ i) (s₂ i))
    (hinj : ∀ n, Function.Injective (f.f n).hom) :
    ∀ n, Function.Injective
      ((subcomplexSpannedByMap R C₁ C₂ f b₁ b₂ s₁ s₂ s₁_mono s₂_mono hcompat).f n).hom := by
  intro n x y hxy
  apply Subtype.ext
  exact hinj n (congrArg Subtype.val hxy)

/-! ## Singular chain subcomplexes bounded by a cover -/

/-- The standard basis of a singular chain group, indexed by singular simplices. -/
abbrev singularChainComplexBasis (R : Type u) [Ring R] (X : TopCat.{u}) (n : ℕ) :
    Module.Basis ((TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) R
      (((singularChainComplex R).obj X).X n) :=
  Finsupp.basisSingleOne

@[simp]
lemma singularChainComplexBasis_apply (R : Type u) [Ring R] (X : TopCat.{u}) (n : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) :
    singularChainComplexBasis R X n σ = simplexToChain σ R := rfl

/-- A singular simplex is bounded by a family of subsets when its image lands in one member. -/
def singularSimplexBoundedBy {X : TopCat.{u}} (cov : Set (Set X)) (n : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) : Prop :=
  ∃ s, s ∈ cov ∧ Set.range ((TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)) σ) ⊆ s

/-- The submodule spanned by singular simplices whose ranges lie in members of a cover. -/
def boundedBySubmodule (R : Type u) [Ring R] {X : TopCat.{u}} (cov : Set (Set X)) (n : ℕ) :
    Submodule R (((singularChainComplex R).obj X).X n) :=
  spannedBySat R (((singularChainComplex R).obj X).X n)
    (singularChainComplexBasis R X n)
    { σ | singularSimplexBoundedBy cov n σ }

lemma boundedBySubcomplex_compat (R : Type u) [Ring R] {X : TopCat.{u}}
    (cov : Set (Set X)) (i j : ℕ) :
    Submodule.map (((singularChainComplex R).obj X).d i j).hom (boundedBySubmodule R cov i) ≤
      boundedBySubmodule R cov j := by
  by_cases hrel : (ComplexShape.down ℕ).Rel i j
  · rw [ComplexShape.down_Rel] at hrel
    subst i
    rw [boundedBySubmodule, boundedBySubmodule, spannedBySat, spannedBySat]
    refine (Submodule.map_span_le (((singularChainComplex R).obj X).d (j + 1) j).hom
      (Set.image (fun σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋j + 1⦌) ↦
        (singularChainComplexBasis R X (j + 1) σ :
          ((singularChainComplex R).obj X).X (j + 1)))
        {σ | singularSimplexBoundedBy cov (j + 1) σ})
      (Submodule.span R
        (Set.image (fun σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋j⦌) ↦
          (singularChainComplexBasis R X j σ :
            ((singularChainComplex R).obj X).X j))
          {σ | singularSimplexBoundedBy cov j σ}))).mpr ?_
    rintro y ⟨σ, hσ, rfl⟩
    change (((singularChainComplex R).obj X).d (j + 1) j).hom
        (singularChainComplexBasis R X (j + 1) σ) ∈
      Submodule.span R
        (Set.image (fun σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋j⦌) ↦
          (singularChainComplexBasis R X j σ :
            ((singularChainComplex R).obj X).X j))
          {σ | singularSimplexBoundedBy cov j σ})
    rw [singularChainComplexBasis_apply, singularChainComplex_differential_desc]
    refine Submodule.sum_mem _ ?_
    intro k _
    refine zsmul_mem ?_ _
    refine Submodule.subset_span ?_
    rw [← singularChainComplexBasis_apply]
    apply Set.mem_image_of_mem
    rcases hσ with ⟨s, hs, hσs⟩
    refine ⟨s, hs, ?_⟩
    rintro y ⟨z, rfl⟩
    exact hσs ⟨stdSimplex.map k.succAbove z, by simp⟩
  · rw [((singularChainComplex R).obj X).shape i j hrel]
    simp

/-- The singular-chain subcomplex consisting of chains subordinate to a family of sets. -/
def boundedBySubcomplex (R : Type u) [Ring R] {X : TopCat.{u}}
    (cov : Set (Set X)) : ChainComplex (ModuleCat.{u} R) ℕ :=
  @subcomplexSpannedBy R _ ℕ (ComplexShape.down ℕ)
    ((singularChainComplex R).obj X)
    (fun n ↦ (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌))
    (fun n ↦ singularChainComplexBasis R X n)
    (fun n ↦ { σ | singularSimplexBoundedBy cov n σ })
    (fun i j _ ↦ boundedBySubcomplex_compat R cov i j)

lemma boundedBySubmodule_mono_of_refinement (R : Type u) [Ring R] {X : TopCat.{u}}
    (cov cov' : Set (Set X))
    (h : ∀ s, s ∈ cov → ∃ s', s' ∈ cov' ∧ s ⊆ s') (n : ℕ) :
    boundedBySubmodule R cov n ≤ boundedBySubmodule R cov' n := by
  rw [boundedBySubmodule, boundedBySubmodule, spannedBySat, spannedBySat]
  refine Submodule.span_mono ?_
  apply Set.image_mono
  intro σ hσ
  rcases hσ with ⟨s, hs, hσs⟩
  rcases h s hs with ⟨t, ht, hst⟩
  exact ⟨t, ht, hσs.trans hst⟩

/- handles both intersecting a cover with a subset and refining covers -/
def boundedBySubcomplexMap (R : Type u) [Ring R] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (covX : Set (Set X)) (covY : Set (Set Y))
    (H : ∀ s, s ∈ covX → ∃ t, t ∈ covY ∧ f '' s ⊆ t) :
    boundedBySubcomplex R covX ⟶ boundedBySubcomplex R covY :=
  subcomplexSpannedByMap R _ _ ((singularChainComplex R).map f)
    (fun n ↦ singularChainComplexBasis R X n)
    (fun n ↦ singularChainComplexBasis R Y n)
    (fun n ↦ { σ | singularSimplexBoundedBy covX n σ })
    (fun n ↦ { σ | singularSimplexBoundedBy covY n σ })
    (fun i j _ ↦ boundedBySubcomplex_compat R covX i j)
    (fun i j _ ↦ boundedBySubcomplex_compat R covY i j)
    (by
      intro n σ hσ
      rw [singularChainComplexBasis_apply, singularChainComplex_map,
        ← singularChainComplexBasis_apply]
      change singularChainComplexBasis R Y n
          ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌) σ) ∈ boundedBySubmodule R covY n
      rw [boundedBySubmodule, spannedBySat]
      refine Submodule.subset_span ?_
      apply Set.mem_image_of_mem
      rcases hσ with ⟨s, hs, hσs⟩
      rcases H s hs with ⟨t, ht, hst⟩
      refine ⟨t, ht, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      have hmap :
          (Y.toSSetObjEquiv (Opposite.op ⦋n⦌)
              (((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌)) σ)) x =
            f ((X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) x) := by
        dsimp [TopCat.toSSet]
        rw [CategoryTheory.Presheaf.restrictedULiftYoneda_map_app]
        rfl
      refine hst ⟨(X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) x,
        hσs ⟨x, rfl⟩, ?_⟩
      exact hmap.symm)

lemma boundedBySubcomplexMap_comp (R : Type u) [Ring R] {X Y Z : TopCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (covX : Set (Set X)) (covY : Set (Set Y))
    (covZ : Set (Set Z))
    (H : ∀ s, s ∈ covX → ∃ t, t ∈ covY ∧ f '' s ⊆ t)
    (H' : ∀ t, t ∈ covY → ∃ u, u ∈ covZ ∧ g '' t ⊆ u) :
    boundedBySubcomplexMap R f covX covY H ≫
      boundedBySubcomplexMap R g covY covZ H' =
      boundedBySubcomplexMap R (f ≫ g) covX covZ
        (by
          intro s hs
          rcases H s hs with ⟨t, ht, hst⟩
          rcases H' t ht with ⟨u, hu, htu⟩
          refine ⟨u, hu, ?_⟩
          rintro z ⟨x, hx, rfl⟩
          exact htu ⟨f x, hst ⟨x, hx, rfl⟩, rfl⟩) := by
  delta boundedBySubcomplexMap
  ext n : 2
  simp only [Functor.map_comp]
  ext x
  apply Subtype.ext
  rfl

lemma boundedBySubcomplexMap_mono (R : Type u) [Ring R] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (hf : Function.Injective f) (covX : Set (Set X)) (covY : Set (Set Y))
    (H : ∀ s, s ∈ covX → ∃ t, t ∈ covY ∧ f '' s ⊆ t) :
    Mono (boundedBySubcomplexMap R f covX covY H) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  rw [ModuleCat.mono_iff_injective]
  delta boundedBySubcomplexMap
  exact subcomplexSpannedByMap_injective R _ _ ((singularChainComplex R).map f)
    (fun n ↦ singularChainComplexBasis R X n)
    (fun n ↦ singularChainComplexBasis R Y n)
    (fun n ↦ { σ | singularSimplexBoundedBy covX n σ })
    (fun n ↦ { σ | singularSimplexBoundedBy covY n σ })
    (fun i j _ ↦ boundedBySubcomplex_compat R covX i j)
    (fun i j _ ↦ boundedBySubcomplex_compat R covY i j)
    (by
      intro n σ hσ
      rw [singularChainComplexBasis_apply, singularChainComplex_map,
        ← singularChainComplexBasis_apply]
      change singularChainComplexBasis R Y n
          ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌) σ) ∈ boundedBySubmodule R covY n
      rw [boundedBySubmodule, spannedBySat]
      refine Submodule.subset_span ?_
      apply Set.mem_image_of_mem
      rcases hσ with ⟨s, hs, hσs⟩
      rcases H s hs with ⟨t, ht, hst⟩
      refine ⟨t, ht, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      have hmap :
          (Y.toSSetObjEquiv (Opposite.op ⦋n⦌)
              (((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌)) σ)) x =
            f ((X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) x) := by
        dsimp [TopCat.toSSet]
        rw [CategoryTheory.Presheaf.restrictedULiftYoneda_map_app]
        rfl
      refine hst ⟨(X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) x,
        hσs ⟨x, rfl⟩, ?_⟩
      exact hmap.symm)
    (singularChainComplex_map_injective R f hf) n

/-- The metric diameter, packaged as a nonnegative real. -/
def metricDiamNNReal {X : Type u} [PseudoMetricSpace X] (s : Set X) : NNReal :=
  ⟨Metric.diam s, Metric.diam_nonneg⟩

def boundedDiamCover (X : Type u) [PseudoMetricSpace X] (ε : NNReal) :
    Set (Set (TopCat.of X)) :=
  { S | Bornology.IsBounded S ∧ Metric.diam S ≤ (ε : ℝ) }

def boundedDiamSubmodule (R : Type u) [Ring R] (X : Type u) [PseudoMetricSpace X]
    (ε : NNReal) (n : ℕ) :
    Submodule R (((singularChainComplex R).obj (TopCat.of X)).X n) :=
  boundedBySubmodule R (boundedDiamCover X ε) n

lemma boundedDiamSubmodule_mono (R : Type u) [Ring R] {X : Type u}
    [PseudoMetricSpace X] (ε δ : NNReal) (h : ε ≤ δ) (n : ℕ) :
    boundedDiamSubmodule R X ε n ≤ boundedDiamSubmodule R X δ n := by
  dsimp only [boundedDiamSubmodule]
  apply boundedBySubmodule_mono_of_refinement
  rintro s ⟨hs₁, hs₂⟩
  exact ⟨s, ⟨hs₁, hs₂.trans (by exact_mod_cast h)⟩, subset_rfl⟩

def subsetSubmodule (R : Type u) [Ring R] (X : Type u)
    [TopologicalSpace X] (S : Set X) (n : ℕ) :
    Submodule R (((singularChainComplex R).obj (TopCat.of X)).X n) :=
  boundedBySubmodule R ({S} : Set (Set (TopCat.of X))) n

lemma subsetSubmodule_mono (R : Type u) [Ring R] {X : Type u}
    [TopologicalSpace X] (S T : Set X) (h : S ⊆ T) (n : ℕ) :
    subsetSubmodule R X S n ≤ subsetSubmodule R X T n := by
  dsimp only [subsetSubmodule]
  apply boundedBySubmodule_mono_of_refinement
  intro s hs
  rw [Set.mem_singleton_iff] at hs
  subst hs
  exact ⟨T, Set.mem_singleton T, h⟩

lemma subsetSubmodule_le_boundedBySubmodule (R : Type u) [Ring R] {X : Type u}
    [TopologicalSpace X] (cov : Set (Set X)) (s : Set X) (hs : s ∈ cov) (n : ℕ) :
    subsetSubmodule R X s n ≤ boundedBySubmodule R cov n := by
  dsimp only [subsetSubmodule]
  apply boundedBySubmodule_mono_of_refinement
  intro t ht
  rw [Set.mem_singleton_iff] at ht
  subst ht
  exact ⟨t, hs, subset_rfl⟩

lemma subsetSubmodule_univ (R : Type u) [Ring R] {X : Type u} [TopologicalSpace X] (n : ℕ) :
    subsetSubmodule R X Set.univ n = ⊤ := by
  rw [subsetSubmodule, boundedBySubmodule, spannedBySat]
  have hset :
      (fun σ ↦ singularChainComplexBasis R (TopCat.of X) n σ) ''
          {σ | singularSimplexBoundedBy ({Set.univ} : Set (Set (TopCat.of X))) n σ} =
        Set.range (singularChainComplexBasis R (TopCat.of X) n) := by
    ext x
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ, rfl⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨σ, ?_, rfl⟩
      exact ⟨Set.univ, Set.mem_singleton Set.univ, Set.subset_univ _⟩
  rw [hset]
  exact (singularChainComplexBasis R (TopCat.of X) n).span_eq

lemma singularChainComplex_map_subsetSubmodule (R : Type u) [Ring R]
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (f : TopCat.of X ⟶ TopCat.of Y) (n : ℕ) :
    Submodule.map (((singularChainComplex R).map f).f n).hom (subsetSubmodule R X S n) ≤
      subsetSubmodule R Y (f '' S) n := by
  rw [subsetSubmodule, subsetSubmodule, boundedBySubmodule, boundedBySubmodule,
    spannedBySat, spannedBySat]
  refine (Submodule.map_span_le (((singularChainComplex R).map f).f n).hom
      (Set.image (fun σ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌) ↦
        (singularChainComplexBasis R (TopCat.of X) n σ :
          ((singularChainComplex R).obj (TopCat.of X)).X n))
        {σ | singularSimplexBoundedBy ({S} : Set (Set (TopCat.of X))) n σ})
      (Submodule.span R
        (Set.image (fun σ : (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op ⦋n⦌) ↦
          (singularChainComplexBasis R (TopCat.of Y) n σ :
            ((singularChainComplex R).obj (TopCat.of Y)).X n))
          {σ | singularSimplexBoundedBy ({f '' S} : Set (Set (TopCat.of Y))) n σ}))).mpr ?_
  rintro y ⟨σ, hσ, rfl⟩
  change (((singularChainComplex R).map f).f n).hom
      (singularChainComplexBasis R (TopCat.of X) n σ) ∈
    Submodule.span R
      (Set.image (fun σ : (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op ⦋n⦌) ↦
        (singularChainComplexBasis R (TopCat.of Y) n σ :
          ((singularChainComplex R).obj (TopCat.of Y)).X n))
        {σ | singularSimplexBoundedBy ({f '' S} : Set (Set (TopCat.of Y))) n σ})
  rw [singularChainComplexBasis_apply, singularChainComplex_map,
    ← singularChainComplexBasis_apply]
  refine Submodule.subset_span ?_
  apply Set.mem_image_of_mem
  rcases hσ with ⟨s, hs, hσs⟩
  rw [Set.mem_singleton_iff] at hs
  refine ⟨f '' S, Set.mem_singleton _, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hmap :
      ((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)
          (((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌)) σ)) x =
        f (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌) σ) x) := by
    dsimp [TopCat.toSSet]
    rw [CategoryTheory.Presheaf.restrictedULiftYoneda_map_app]
    rfl
  refine ⟨((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌) σ) x,
    hs ▸ hσs ⟨x, rfl⟩, ?_⟩
  exact hmap.symm

end

end Submission.SingularExcision
