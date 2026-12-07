import Submission.SingularExcision.Affine

/-!
# The barycentric subdivision operator

The natural subdivision operator in a fixed degree and the diameter-contraction estimates needed
for covers.
-/

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

universe u v w

/-! ## Barycentric subdivision in a fixed degree -/

/-- The continuous map represented by a singular simplex. -/
def singularSimplexTopMap {X : TopCat.{u}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) :
    SimplexCategory.toTop.obj ⦋n⦌ ⟶ X :=
  σ.down

lemma singularSimplexTopMap_naturality {X Y : TopCat.{u}} {n : ℕ} (f : X ⟶ Y)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) :
    singularSimplexTopMap ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌) σ) =
      singularSimplexTopMap σ ≫ f := by
  rfl

/-- The identity map of the standard `n`-simplex, viewed as a singular `n`-simplex. -/
def standardSimplexIdentity (n : ℕ) :
    (TopCat.toSSet.obj (SimplexCategory.toTop.obj ⦋n⦌)).obj
      (Opposite.op ⦋n⦌) :=
  ULift.up (𝟙 _)

@[simp]
lemma singularSimplexTopMap_standardSimplexIdentity (n : ℕ) :
    singularSimplexTopMap (standardSimplexIdentity n) =
      𝟙 (SimplexCategory.toTop.obj ⦋n⦌) := rfl

/-- The barycenter of the lifted standard simplex used by `SimplexCategory.toTop`. -/
def liftedStandardSimplexBarycenter (n : ℕ) :
    SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
  ULift.up (Submission.simplexHomeo _ (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))))

/-- The straight-line contraction of the lifted standard simplex to its barycenter. -/
def liftedStandardSimplexContraction (n : ℕ) :
    TopCat.Homotopy (𝟙 (SimplexCategory.toTop.{u}.obj ⦋n⦌))
      (TopCat.ofHom (ContinuousMap.const _ (liftedStandardSimplexBarycenter n))) where
  toFun p :=
    ULift.up (Submission.simplexHomeo _ ((convexContraction
      (convex_stdSimplex ℝ (Fin (n + 1)))
      (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))))
        (p.1, (Submission.simplexHomeo _).symm p.2.down)))
  continuous_toFun :=
    continuous_uliftUp.comp ((Submission.simplexHomeo _).continuous.comp
      ((convexContraction
      (convex_stdSimplex ℝ (Fin (n + 1)))
      (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1)))).continuous.comp
        (continuous_fst.prodMk ((Submission.simplexHomeo _).symm.continuous.comp
          (continuous_uliftDown.comp continuous_snd)))))
  map_zero_left x := by
    apply ULift.ext
    change Submission.simplexHomeo _ ((convexContraction
      (convex_stdSimplex ℝ (Fin (n + 1)))
      (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))))
        (0, (Submission.simplexHomeo _).symm x.down)) = x.down
    exact (congrArg (Submission.simplexHomeo _) ((convexContraction
      (convex_stdSimplex ℝ (Fin (n + 1)))
      (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1)))).map_zero_left _)).trans
      ((Submission.simplexHomeo _).apply_symm_apply _)
  map_one_left x := by
    apply ULift.ext
    change Submission.simplexHomeo _ ((convexContraction
      (convex_stdSimplex ℝ (Fin (n + 1)))
      (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))))
        (1, (Submission.simplexHomeo _).symm x.down)) = _
    exact congrArg (Submission.simplexHomeo _) ((convexContraction
      (convex_stdSimplex ℝ (Fin (n + 1)))
      (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1)))).map_one_left _)

/-- An affine simplex intertwines the straight-line contractions to the barycenters of its
domain and its vertices. -/
lemma singularSimplexTopMap_affineContraction
    {ι : Type u} [Fintype ι] {D : Set (ι → ℝ)}
    (hConvex : Convex ℝ D) {n : ℕ}
    (vertices : Fin (n + 1) → D)
    (t : unitInterval) (x : SimplexCategory.toTop.obj ⦋n⦌) :
    singularSimplexTopMap
        ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
          (singularSimplexOfVertices hConvex vertices))
        ((liftedStandardSimplexContraction n) (t, x)) =
      (convexContraction hConvex (Convex.barycenter' hConvex vertices))
        (t, singularSimplexTopMap
          ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
            (singularSimplexOfVertices hConvex vertices)) x) := by
  let f : SimplexCategory.toTop.obj ⦋n⦌ ⟶ TopCat.of D :=
    singularSimplexTopMap
      ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
        (singularSimplexOfVertices hConvex vertices))
  let p : stdSimplex ℝ (Fin (n + 1)) := (Submission.simplexHomeo _).symm x.down
  have hx : x = ULift.up (Submission.simplexHomeo _ p) := by
    cases x
    exact congrArg ULift.up ((Submission.simplexHomeo _).apply_symm_apply _).symm
  have hcon :
      (liftedStandardSimplexContraction n) (t, ULift.up (Submission.simplexHomeo _ p)) =
        ULift.up (Submission.simplexHomeo _ ((convexContraction
          (convex_stdSimplex ℝ (Fin (n + 1)))
          (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1)))) (t, p))) := by
    change ULift.up (Submission.simplexHomeo _ ((convexContraction
          (convex_stdSimplex ℝ (Fin (n + 1)))
          (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))))
        (t, (Submission.simplexHomeo _).symm (Submission.simplexHomeo _ p)))) = _
    rw [Homeomorph.symm_apply_apply]
  have happ (q : stdSimplex ℝ (Fin (n + 1))) :
      f (ULift.up (Submission.simplexHomeo _ q)) =
        singularSimplexOfVertices hConvex vertices q := by
    change singularSimplexOfVertices hConvex vertices
      ((Submission.simplexHomeo _).symm (Submission.simplexHomeo _ q)) = _
    rw [Homeomorph.symm_apply_apply]
  change f ((liftedStandardSimplexContraction n) (t, x)) =
    (convexContraction hConvex (Convex.barycenter' hConvex vertices)) (t, f x)
  rw [hx]
  have hleft :
      f ((liftedStandardSimplexContraction n) (t, ULift.up (Submission.simplexHomeo _ p))) =
        singularSimplexOfVertices hConvex vertices
          ((convexContraction
            (convex_stdSimplex ℝ (Fin (n + 1)))
            (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1)))) (t, p)) :=
    (congrArg (fun y ↦ f y) hcon).trans (happ _)
  have hgeom :
      singularSimplexOfVertices hConvex vertices
          ((convexContraction
            (convex_stdSimplex ℝ (Fin (n + 1)))
            (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1)))) (t, p)) =
        (convexContraction hConvex (Convex.barycenter' hConvex vertices))
          (t, singularSimplexOfVertices hConvex vertices p) := by
    have hs (q : stdSimplex ℝ (Fin (n + 1))) :
        ((singularSimplexOfVertices hConvex vertices q : D) : ι → ℝ) =
          ∑ i, q i • (vertices i : ι → ℝ) := by
      rfl
    have hcs (q : stdSimplex ℝ (Fin (n + 1))) :
        (((convexContraction
            (convex_stdSimplex ℝ (Fin (n + 1)))
            (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1)))) (t, q) :
            stdSimplex ℝ (Fin (n + 1))) : Fin (n + 1) → ℝ) =
          AffineMap.lineMap (q : Fin (n + 1) → ℝ)
            (stdSimplex.barycenter : Fin (n + 1) → ℝ) (t : ℝ) := by
      rfl
    have hcD (y : D) :
        (((convexContraction hConvex (Convex.barycenter' hConvex vertices))
            (t, y) : D) : ι → ℝ) =
          AffineMap.lineMap (y : ι → ℝ)
            (Convex.barycenter' hConvex vertices : ι → ℝ) (t : ℝ) := by
      rfl
    apply Subtype.ext
    rw [hs, hcD, hs, hcs]
    rw [show (Convex.barycenter' hConvex vertices : ι → ℝ) =
      ∑ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))) i •
        (vertices i : ι → ℝ) by rfl]
    ext j
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact hleft.trans (hgeom.trans
    (congrArg (fun z ↦
      (convexContraction hConvex (Convex.barycenter' hConvex vertices)) (t, z))
      (happ p).symm))

/-- The geometric cone linear map, with its source and target expressed using a `TopCat`
object rather than a chosen presentation as `TopCat.of`. -/
def coneConstructionHomTopCat {X : TopCat.{u}} (x₀ : X)
    (H : TopCat.Homotopy (𝟙 X) (TopCat.ofHom (ContinuousMap.const X x₀)))
    (R : Type u) [Ring R] (n : ℕ) :
    ((TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌) →₀ R) →ₗ[R]
      ((TopCat.toSSet.obj X).obj (Opposite.op ⦋n + 1⦌) →₀ R) :=
  coneConstructionHom x₀ H R n

lemma coneConstructionHom_naturality_affineSimplex
    (R : Type u) [CommRing R]
    {ι : Type u} [Fintype ι] {D : Set (ι → ℝ)}
    (hConvex : Convex ℝ D) {n : ℕ} (k : ℕ)
    (vertices : Fin (n + 1) → D) :
    ModuleCat.ofHom
        (coneConstructionHomTopCat (liftedStandardSimplexBarycenter n)
          (liftedStandardSimplexContraction n) R k) ≫
      ((singularChainComplex R).map
        (singularSimplexTopMap
          ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
            (singularSimplexOfVertices hConvex vertices)))).f (k + 1) =
    ((singularChainComplex R).map
        (singularSimplexTopMap
          ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
            (singularSimplexOfVertices hConvex vertices)))).f k ≫
      ModuleCat.ofHom
        (coneConstructionHom (Convex.barycenter' hConvex vertices)
          (convexContraction hConvex (Convex.barycenter' hConvex vertices)) R k) := by
  exact coneConstructionHom_naturality
    (liftedStandardSimplexBarycenter n) (liftedStandardSimplexContraction n)
    (Convex.barycenter' hConvex vertices)
    (convexContraction hConvex (Convex.barycenter' hConvex vertices))
    (singularSimplexTopMap
      ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
        (singularSimplexOfVertices hConvex vertices))).hom
    (singularSimplexTopMap_affineContraction hConvex vertices) R k

lemma coneConstructionHom_mem_boundedDiamSubmodule
    (R : Type u) [Ring R]
    {ι : Type u} [Fintype ι] {D : Set (ι → ℝ)}
    (hConvex : Convex ℝ D) (n : ℕ) (δ : NNReal)
    (b : D) (S : Set D) (Hb : ∀ x ∈ S, dist b x ≤ δ)
    (C : ↥(boundedDiamSubmodule R D δ n ⊓
      subsetSubmodule R D S n ⊓ affineSubmodule hConvex R n)) :
    coneConstructionHom b (convexContraction hConvex b) R n C.val ∈
      boundedDiamSubmodule R D δ (n + 1) ⊓ affineSubmodule hConvex R (n + 1) := by
  classical
  rcases C with ⟨c, hc⟩
  have hcB : c ∈ boundedDiamSubmodule R D δ n := hc.1.1
  have hcS : c ∈ subsetSubmodule R D S n := hc.1.2
  have hcA : c ∈ affineSubmodule hConvex R n := hc.2
  have hcB' := hcB
  rw [boundedDiamSubmodule, boundedBySubmodule] at hcB'
  have hBmem :=
    (Module.Basis.mem_spannedBySat
      (singularChainComplexBasis R (TopCat.of D) n)).mp hcB'
  have hcS' := hcS
  rw [subsetSubmodule, boundedBySubmodule] at hcS'
  have hSmem :=
    (Module.Basis.mem_spannedBySat
      (singularChainComplexBasis R (TopCat.of D) n)).mp hcS'
  have hcA' := hcA
  rw [affineSubmodule] at hcA'
  have hAmem :=
    (Module.Basis.mem_spannedBySat
      (singularChainComplexBasis R (TopCat.of D) n)).mp hcA'
  have hBsupport
      (σ : (TopCat.toSSet.obj (TopCat.of D)).obj (Opposite.op ⦋n⦌))
      (hσ : σ ∈ (show (TopCat.toSSet.obj (TopCat.of D)).obj
        (Opposite.op ⦋n⦌) →₀ R from c).support) :
      singularSimplexBoundedBy (boundedDiamCover D δ) n σ := by
    apply hBmem σ
    exact Finsupp.mem_support_iff.mp hσ
  have hSsupport
      (σ : (TopCat.toSSet.obj (TopCat.of D)).obj (Opposite.op ⦋n⦌))
      (hσ : σ ∈ (show (TopCat.toSSet.obj (TopCat.of D)).obj
        (Opposite.op ⦋n⦌) →₀ R from c).support) :
      singularSimplexBoundedBy ({S} : Set (Set (TopCat.of D))) n σ := by
    apply hSmem σ
    exact Finsupp.mem_support_iff.mp hσ
  have hAsupport
      (σ : (TopCat.toSSet.obj (TopCat.of D)).obj (Opposite.op ⦋n⦌))
      (hσ : σ ∈ (show (TopCat.toSSet.obj (TopCat.of D)).obj
        (Opposite.op ⦋n⦌) →₀ R from c).support) :
      affineSingularSimplex hConvex n σ := by
    apply hAmem σ
    exact Finsupp.mem_support_iff.mp hσ
  have hconeProps
      (σ : (TopCat.toSSet.obj (TopCat.of D)).obj (Opposite.op ⦋n⦌))
      (hσ : σ ∈ (show (TopCat.toSSet.obj (TopCat.of D)).obj
        (Opposite.op ⦋n⦌) →₀ R from c).support) :
      singularSimplexBoundedBy (boundedDiamCover D δ) (n + 1)
          (coneConstructionSimplex b (convexContraction hConvex b) σ) ∧
        affineSingularSimplex hConvex (n + 1)
          (coneConstructionSimplex b (convexContraction hConvex b) σ) := by
    rcases hBsupport σ hσ with ⟨s, hs, hσs⟩
    rcases hSsupport σ hσ with ⟨T, hT, hσT⟩
    rw [Set.mem_singleton_iff] at hT
    subst T
    rcases hAsupport σ hσ with ⟨vs, hvs⟩
    have hvertexRange (i : Fin (n + 1)) :
        vs i ∈ Set.range
          ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)) σ) := by
      refine ⟨stdSimplex.vertex i, ?_⟩
      rw [hvs, singularSimplexOfVertices_apply_vertex]
    have hconeEq :
        (Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n + 1⦌))
            (coneConstructionSimplex b
              (convexContraction hConvex b) σ) =
          singularSimplexOfVertices hConvex (Fin.cons b vs) := by
      simp [coneConstructionSimplex, hvs, coneConstructionLiftSimplex_singularSimplexOfVertices]
    have hdiam :
        Metric.diam (Set.range
          (singularSimplexOfVertices hConvex (Fin.cons b vs))) ≤ (δ : ℝ) := by
      rw [affineSimplex_diam]
      apply ciSup_le
      intro i
      apply ciSup_le
      intro j
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · refine Fin.cases ?_ (fun j ↦ ?_) j
        · simp
        · simpa using Hb (vs j) (hσT (hvertexRange j))
      · refine Fin.cases ?_ (fun j ↦ ?_) j
        · rw [dist_comm]
          exact Hb (vs i) (hσT (hvertexRange i))
        · exact (Metric.dist_le_diam_of_mem hs.1
            (hσs (hvertexRange i)) (hσs (hvertexRange j))).trans hs.2
    constructor
    · refine ⟨Set.range
        (singularSimplexOfVertices hConvex (Fin.cons b vs)), ?_, ?_⟩
      · exact ⟨singularSimplexOfVertices_isBounded hConvex (Fin.cons b vs), hdiam⟩
      · rw [hconeEq]
    · exact ⟨Fin.cons b vs, hconeEq⟩
  have hpreimage
      (τ : (TopCat.toSSet.obj (TopCat.of D)).obj (Opposite.op ⦋n + 1⦌))
      (hτ : (singularChainComplexBasis R (TopCat.of D) (n + 1)).repr
        (coneConstructionHom b (convexContraction hConvex b) R n c) τ ≠ 0) :
      ∃ σ ∈ (show (TopCat.toSSet.obj (TopCat.of D)).obj
          (Opposite.op ⦋n⦌) →₀ R from c).support,
        coneConstructionSimplex b (convexContraction hConvex b) σ = τ := by
    change
      ((Finsupp.lmapDomain R R
        (coneConstructionSimplex b (convexContraction hConvex b)))
        (show (TopCat.toSSet.obj (TopCat.of D)).obj
          (Opposite.op ⦋n⦌) →₀ R from c)) τ ≠ 0 at hτ
    rw [Finsupp.lmapDomain_apply] at hτ
    have hτsupp := Finsupp.mem_support_iff.mpr hτ
    have himg := Finsupp.mapDomain_support hτsupp
    rcases Finset.mem_image.mp himg with ⟨σ, hσ, hστ⟩
    exact ⟨σ, hσ, hστ⟩
  constructor
  · rw [boundedDiamSubmodule, boundedBySubmodule]
    apply (Module.Basis.mem_spannedBySat
      (singularChainComplexBasis R (TopCat.of D) (n + 1))).mpr
    intro τ hτ
    rcases hpreimage τ hτ with ⟨σ, hσ, rfl⟩
    exact (hconeProps σ hσ).1
  · rw [affineSubmodule]
    apply (Module.Basis.mem_spannedBySat
      (singularChainComplexBasis R (TopCat.of D) (n + 1))).mpr
    intro τ hτ
    rcases hpreimage τ hτ with ⟨σ, hσ, rfl⟩
    exact (hconeProps σ hσ).2

/-- Extend a chain on the standard `n`-simplex naturally over all singular `n`-simplices. -/
def singularChainEndomorphismOfStandardChain (R : Type u) [Ring R] (n : ℕ)
    (c : ((singularChainComplex R).obj (SimplexCategory.toTop.obj ⦋n⦌)).X n) :
    (singularChainComplex R ⋙
        HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) n) ⟶
      (singularChainComplex R ⋙
        HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) n) where
  app X := ModuleCat.ofHom <|
    (singularChainComplexBasis R X n).constr ℕ (fun σ ↦
      (((singularChainComplex R).map (singularSimplexTopMap σ)).f n).hom c)
  naturality X Y f := by
    apply ModuleCat.hom_ext
    apply (singularChainComplexBasis R _ n).ext
    intro σ
    change ((singularChainComplexBasis R Y n).constr ℕ (fun τ ↦
          (((singularChainComplex R).map (singularSimplexTopMap τ)).f n).hom c))
        ((((singularChainComplex R).map f).f n).hom
          (singularChainComplexBasis R X n σ)) =
      (((singularChainComplex R).map f).f n).hom
        (((singularChainComplexBasis R X n).constr ℕ (fun τ ↦
          (((singularChainComplex R).map (singularSimplexTopMap τ)).f n).hom c))
          (singularChainComplexBasis R X n σ))
    rw [Module.Basis.constr_basis, singularChainComplexBasis_apply,
      singularChainComplex_map, ← singularChainComplexBasis_apply,
      Module.Basis.constr_basis, singularSimplexTopMap_naturality]
    have h := congrArg (fun k ↦ (k.f n).hom c)
      ((singularChainComplex R).map_comp (singularSimplexTopMap σ) f)
    simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] using h

@[simp]
lemma singularChainEndomorphismOfStandardChain_apply_simplex
    (R : Type u) [Ring R] (n : ℕ)
    (c : ((singularChainComplex R).obj
      (SimplexCategory.toTop.obj ⦋n⦌)).X n)
    (X : TopCat.{u})
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) :
    ((singularChainEndomorphismOfStandardChain R n c).app X).hom
        (simplexToChain σ R) =
      (((singularChainComplex R).map (singularSimplexTopMap σ)).f n).hom c := by
  change (singularChainComplexBasis R X n).constr ℕ (fun τ ↦
      (((singularChainComplex R).map (singularSimplexTopMap τ)).f n).hom c)
      (singularChainComplexBasis R X n σ) = _
  rw [Module.Basis.constr_basis]

/-- The barycentric subdivision endomorphism in a fixed chain degree. -/
def barycentricSubdivisionInDeg (R : Type u) [CommRing R] :
    (n : ℕ) →
      (singularChainComplex R ⋙
          HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) n) ⟶
        (singularChainComplex R ⋙
          HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) n) :=
  fun n ↦
    match n with
    | 0 => 𝟙 _
    | n + 1 =>
        singularChainEndomorphismOfStandardChain R (n + 1) <|
          coneConstructionHom (liftedStandardSimplexBarycenter (n + 1))
            (liftedStandardSimplexContraction (n + 1))
            R n <|
              ((barycentricSubdivisionInDeg R n).app
                (SimplexCategory.toTop.obj ⦋n + 1⦌)).hom <|
                (((singularChainComplex R).obj
                  (SimplexCategory.toTop.obj ⦋n + 1⦌)).d (n + 1) n).hom
                  (simplexToChain (standardSimplexIdentity (n + 1)) R)
termination_by n => n

lemma barycentricSubdivisionInDeg_subsetSubmodule (R : Type u) [CommRing R]
    {X : Type u} [TopologicalSpace X] (S : Set X) (n : ℕ) :
    Submodule.map ((barycentricSubdivisionInDeg R n).app (TopCat.of X)).hom
        (subsetSubmodule R X S n) ≤
      subsetSubmodule R X S n := by
  rw [subsetSubmodule, boundedBySubmodule, spannedBySat]
  refine (Submodule.map_span_le
    ((barycentricSubdivisionInDeg R n).app (TopCat.of X)).hom
    _ _).mpr ?_
  rintro _ ⟨σ, hσ, rfl⟩
  cases n with
  | zero =>
      rw [barycentricSubdivisionInDeg]
      change simplexToChain σ R ∈
        Submodule.span R
          ((fun τ ↦ (simplexToChain τ R :
            ((singularChainComplex R).obj (TopCat.of X)).X 0)) ''
            {τ | singularSimplexBoundedBy ({S} : Set (Set (TopCat.of X))) 0 τ})
      exact Submodule.subset_span ⟨σ, hσ, rfl⟩
  | succ n =>
      let c : ((singularChainComplex R).obj
          (SimplexCategory.toTop.obj ⦋n + 1⦌)).X (n + 1) :=
        coneConstructionHom (liftedStandardSimplexBarycenter (n + 1))
          (liftedStandardSimplexContraction (n + 1)) R n
            (((barycentricSubdivisionInDeg R n).app
              (SimplexCategory.toTop.obj ⦋n + 1⦌)).hom
              ((((singularChainComplex R).obj
                (SimplexCategory.toTop.obj ⦋n + 1⦌)).d (n + 1) n).hom
                (simplexToChain (standardSimplexIdentity (n + 1)) R)))
      rw [barycentricSubdivisionInDeg]
      change ((singularChainEndomorphismOfStandardChain R (n + 1) c).app
        (TopCat.of X)).hom (simplexToChain σ R) ∈ _
      rw [singularChainEndomorphismOfStandardChain_apply_simplex]
      have hmap := singularChainComplex_map_subsetSubmodule R
        (SimplexCategory.toTop.obj ⦋n + 1⦌) X Set.univ
        (singularSimplexTopMap σ) (n + 1)
      have hc : c ∈ subsetSubmodule R
          (SimplexCategory.toTop.obj ⦋n + 1⦌) Set.univ (n + 1) := by
        rw [subsetSubmodule_univ]
        exact Submodule.mem_top
      have hcmap :
          (((singularChainComplex R).map (singularSimplexTopMap σ)).f (n + 1)).hom c ∈
            subsetSubmodule R X (singularSimplexTopMap σ '' Set.univ) (n + 1) :=
        hmap ⟨c, hc, rfl⟩
      apply subsetSubmodule_mono R
        (singularSimplexTopMap σ '' Set.univ) S _ (n + 1) hcmap
      rcases hσ with ⟨T, hT, hσT⟩
      rw [Set.mem_singleton_iff] at hT
      subst T
      rintro y ⟨x, _hx, rfl⟩
      apply hσT
      refine ⟨(Submission.simplexHomeo _).symm x.down, ?_⟩
      rw [Submission.legacyObjEquiv_apply, Homeomorph.apply_symm_apply]
      rfl

lemma barycentricSubdivisionInDeg_simplex_mem_subsetSubmodule (R : Type u) [CommRing R]
    (X : Type u) [TopologicalSpace X] (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    ((barycentricSubdivisionInDeg R n).app (TopCat.of X)).hom
        (simplexToChain
          ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ) R) ∈
      subsetSubmodule R X (Set.range σ) n := by
  let τ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌) :=
    (Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ
  have hτ : simplexToChain τ R ∈
      subsetSubmodule R X (Set.range σ) n := by
    rw [subsetSubmodule, boundedBySubmodule, spannedBySat]
    refine Submodule.subset_span ?_
    rw [← singularChainComplexBasis_apply]
    refine ⟨τ, ?_, rfl⟩
    refine ⟨Set.range σ, Set.mem_singleton _, ?_⟩
    simp [τ]
  exact barycentricSubdivisionInDeg_subsetSubmodule R (Set.range σ) n
    ⟨simplexToChain τ R, hτ, rfl⟩

lemma barycentricSubdivisionInDeg_succ_apply_standardSimplexIdentity
    (R : Type u) [CommRing R] (n : ℕ) :
    ((barycentricSubdivisionInDeg R (n + 1)).app
      (SimplexCategory.toTop.obj ⦋n + 1⦌)).hom
        (simplexToChain (standardSimplexIdentity (n + 1)) R) =
      coneConstructionHom (liftedStandardSimplexBarycenter (n + 1))
        (liftedStandardSimplexContraction (n + 1)) R n
          (((barycentricSubdivisionInDeg R n).app
            (SimplexCategory.toTop.obj ⦋n + 1⦌)).hom
            ((((singularChainComplex R).obj
              (SimplexCategory.toTop.obj ⦋n + 1⦌)).d (n + 1) n).hom
              (simplexToChain (standardSimplexIdentity (n + 1)) R))) := by
  let c : ((singularChainComplex R).obj
      (SimplexCategory.toTop.obj ⦋n + 1⦌)).X (n + 1) :=
    coneConstructionHom (liftedStandardSimplexBarycenter (n + 1))
      (liftedStandardSimplexContraction (n + 1)) R n
        (((barycentricSubdivisionInDeg R n).app
          (SimplexCategory.toTop.obj ⦋n + 1⦌)).hom
          ((((singularChainComplex R).obj
            (SimplexCategory.toTop.obj ⦋n + 1⦌)).d (n + 1) n).hom
            (simplexToChain (standardSimplexIdentity (n + 1)) R)))
  rw [barycentricSubdivisionInDeg]
  change ((singularChainEndomorphismOfStandardChain R (n + 1) c).app
    (SimplexCategory.toTop.obj ⦋n + 1⦌)).hom
      (simplexToChain (standardSimplexIdentity (n + 1)) R) = c
  rw [singularChainEndomorphismOfStandardChain_apply_simplex,
    singularSimplexTopMap_standardSimplexIdentity,
    (singularChainComplex R).map_id]
  rfl

/-- The recursive cone formula for barycentric subdivision, transported from the standard
simplex to an affine simplex. -/
lemma barycentricSubdivisionInDeg_succ_apply_affineSimplex
    (R : Type u) [CommRing R]
    {ι : Type u} [Fintype ι] {D : Set (ι → ℝ)}
    (hConvex : Convex ℝ D) (n : ℕ)
    (vertices : Fin (n + 2) → D) :
    ((barycentricSubdivisionInDeg R (n + 1)).app (TopCat.of D)).hom
        (simplexToChain
          ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n + 1⦌)).symm
            (singularSimplexOfVertices hConvex vertices)) R) =
      coneConstructionHom (Convex.barycenter' hConvex vertices)
        (convexContraction hConvex (Convex.barycenter' hConvex vertices)) R n
        (((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
          ((((singularChainComplex R).obj (TopCat.of D)).d (n + 1) n).hom
            (simplexToChain
              ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n + 1⦌)).symm
                (singularSimplexOfVertices hConvex vertices)) R))) := by
  let S : TopCat.{u} := SimplexCategory.toTop.obj ⦋n + 1⦌
  let τ : (TopCat.toSSet.obj (TopCat.of D)).obj (Opposite.op ⦋n + 1⦌) :=
    ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n + 1⦌)).symm
      (singularSimplexOfVertices hConvex vertices))
  let f : S ⟶ TopCat.of D := singularSimplexTopMap τ
  let e : ((singularChainComplex R).obj S).X (n + 1) :=
    simplexToChain (standardSimplexIdentity (n + 1)) R
  let z : ((singularChainComplex R).obj S).X n :=
    (((singularChainComplex R).obj S).d (n + 1) n).hom e
  have hmap_e : ((((singularChainComplex R).map f).f (n + 1)).hom e) =
      simplexToChain τ R := by
    dsimp [f, e]
    change Finsupp.mapDomain
        ((TopCat.toSSet.map (singularSimplexTopMap τ)).app (Opposite.op ⦋n + 1⦌))
        (Finsupp.single (standardSimplexIdentity (n + 1)) 1) =
      Finsupp.single τ 1
    rw [Finsupp.mapDomain_single]
    rfl
  have hsdTop :
      ((barycentricSubdivisionInDeg R (n + 1)).app (TopCat.of D)).hom
          ((((singularChainComplex R).map f).f (n + 1)).hom e) =
        (((singularChainComplex R).map f).f (n + 1)).hom
          (((barycentricSubdivisionInDeg R (n + 1)).app S).hom e) := by
    have h := congrArg (fun k ↦ k.hom e)
      ((barycentricSubdivisionInDeg R (n + 1)).naturality f)
    exact h
  have hsdLower :
      (((singularChainComplex R).map f).f n).hom
          (((barycentricSubdivisionInDeg R n).app S).hom z) =
        ((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
          ((((singularChainComplex R).map f).f n).hom z) := by
    have h := congrArg (fun k ↦ k.hom z)
      ((barycentricSubdivisionInDeg R n).naturality f)
    exact h.symm
  have hboundary :
      ((((singularChainComplex R).map f).f n).hom z) =
        (((singularChainComplex R).obj (TopCat.of D)).d (n + 1) n).hom
          (simplexToChain τ R) := by
    have h := congrArg (fun k ↦ k.hom e)
      (((singularChainComplex R).map f).comm (n + 1) n)
    change (((singularChainComplex R).obj (TopCat.of D)).d (n + 1) n).hom
        ((((singularChainComplex R).map f).f (n + 1)).hom e) =
      (((singularChainComplex R).map f).f n).hom z at h
    exact h.symm.trans (congrArg
      (fun c ↦ (((singularChainComplex R).obj (TopCat.of D)).d (n + 1) n).hom c)
      hmap_e)
  have hcone :
      (((singularChainComplex R).map f).f (n + 1)).hom
          (coneConstructionHomTopCat (liftedStandardSimplexBarycenter (n + 1))
            (liftedStandardSimplexContraction (n + 1)) R n
            (((barycentricSubdivisionInDeg R n).app S).hom z)) =
        coneConstructionHom (Convex.barycenter' hConvex vertices)
          (convexContraction hConvex (Convex.barycenter' hConvex vertices)) R n
          ((((singularChainComplex R).map f).f n).hom
            (((barycentricSubdivisionInDeg R n).app S).hom z)) := by
    have h := congrArg (fun k ↦ k.hom
      (((barycentricSubdivisionInDeg R n).app S).hom z))
      (coneConstructionHom_naturality_affineSimplex R hConvex n vertices)
    exact h
  change ((barycentricSubdivisionInDeg R (n + 1)).app (TopCat.of D)).hom
      (simplexToChain τ R) = _
  calc
    _ = (((singularChainComplex R).map f).f (n + 1)).hom
          (((barycentricSubdivisionInDeg R (n + 1)).app S).hom e) := by
      exact (congrArg
        (fun c ↦ ((barycentricSubdivisionInDeg R (n + 1)).app
          (TopCat.of D)).hom c)
        hmap_e.symm).trans hsdTop
    _ = (((singularChainComplex R).map f).f (n + 1)).hom
          (coneConstructionHomTopCat (liftedStandardSimplexBarycenter (n + 1))
            (liftedStandardSimplexContraction (n + 1)) R n
            (((barycentricSubdivisionInDeg R n).app S).hom z)) := by
      congr 1
      exact barycentricSubdivisionInDeg_succ_apply_standardSimplexIdentity R n
    _ = _ := by
      have h₁ := congrArg
        (coneConstructionHom (Convex.barycenter' hConvex vertices)
          (convexContraction hConvex
            (Convex.barycenter' hConvex vertices)) R n)
        hsdLower
      have h₂ := congrArg
        (fun c ↦ coneConstructionHom (Convex.barycenter' hConvex vertices)
          (convexContraction hConvex
            (Convex.barycenter' hConvex vertices)) R n
          (((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom c))
        hboundary
      exact hcone.trans (h₁.trans h₂)

lemma barycentricSubdivisionInDeg_affineSimplex_mem_boundedDiamSubmodule
    (R : Type u) [CommRing R]
    {ι : Type u} [Fintype ι] {D : Set (ι → ℝ)}
    (hConvex : Convex ℝ D) {n : ℕ}
    (vertices : Fin (n + 1) → D) :
    ((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
        (simplexToChain
          ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
            (singularSimplexOfVertices hConvex vertices)) R :
          ((singularChainComplex R).obj (TopCat.of D)).X n) ∈
      boundedDiamSubmodule R D
          ((n : NNReal) / (n + 1 : NNReal) *
            metricDiamNNReal (Set.range vertices)) n ⊓
        affineSubmodule hConvex R n := by
  induction n with
  | zero =>
      let τ : (TopCat.toSSet.obj (TopCat.of D)).obj (Opposite.op ⦋0⦌) :=
        ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋0⦌)).symm
          (singularSimplexOfVertices hConvex vertices))
      have hBound :
          (simplexToChain τ R :
            ((singularChainComplex R).obj (TopCat.of D)).X 0) ∈
            boundedDiamSubmodule R D 0 0 := by
        rw [boundedDiamSubmodule, boundedBySubmodule, spannedBySat]
        refine Submodule.subset_span ?_
        rw [← singularChainComplexBasis_apply]
        apply Set.mem_image_of_mem
        refine ⟨Set.range (singularSimplexOfVertices hConvex vertices), ?_, ?_⟩
        · constructor
          · exact singularSimplexOfVertices_isBounded hConvex vertices
          · have hsub :
                (Set.range
                  (singularSimplexOfVertices hConvex vertices)).Subsingleton := by
              rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
              have hsub1 : Subsingleton (stdSimplex ℝ (Fin 1)) := inferInstance
              exact congrArg _ (@Subsingleton.elim _ hsub1 p q)
            rw [Metric.diam_subsingleton hsub]
            rfl
        · simp [τ]
      have hAffine :
          (simplexToChain τ R :
            ((singularChainComplex R).obj (TopCat.of D)).X 0) ∈
            affineSubmodule hConvex R 0 := by
        rw [affineSubmodule, spannedBySat]
        refine Submodule.subset_span ?_
        rw [← singularChainComplexBasis_apply]
        apply Set.mem_image_of_mem
        exact ⟨vertices, by simp [τ]⟩
      rw [barycentricSubdivisionInDeg]
      change (simplexToChain τ R :
          ((singularChainComplex R).obj (TopCat.of D)).X 0) ∈ _
      constructor
      · simp only [Nat.cast_zero, zero_div, zero_mul]
        change (simplexToChain τ R :
            ((singularChainComplex R).obj (TopCat.of D)).X 0) ∈
          boundedDiamSubmodule R D 0 0
        exact hBound
      · change (simplexToChain τ R :
            ((singularChainComplex R).obj (TopCat.of D)).X 0) ∈
          affineSubmodule hConvex R 0
        exact hAffine
  | succ n ih =>
      let τ : (TopCat.toSSet.obj (TopCat.of D)).obj (Opposite.op ⦋n + 1⦌) :=
        ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n + 1⦌)).symm
          (singularSimplexOfVertices hConvex vertices))
      let δfull : NNReal :=
        (n + 1 : NNReal) / ((n + 1 : NNReal) + 1) *
          metricDiamNNReal (Set.range vertices)
      have hδfull_coe :
          (δfull : ℝ) =
            (n + 1 : ℝ) / (n + 1 + 1) *
              Metric.diam (Set.range vertices) := by
        rfl
      have hcenter :
          ∀ x ∈ Set.range (singularSimplexOfVertices hConvex vertices),
            dist (Convex.barycenter' hConvex vertices) x ≤ (δfull : ℝ) := by
        rintro x ⟨w, rfl⟩
        refine (affineSimplex_dist_maximized hConvex vertices
          (Convex.barycenter' hConvex vertices) w).trans ?_
        apply ciSup_le
        intro i
        rw [hδfull_coe]
        simpa only [Nat.cast_add, Nat.cast_one] using
          (barycenter_dist_vertex_bound hConvex vertices i)
      have hface (k : Fin (n + 2)) :
          ((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
              (simplexToChain
                ((TopCat.toSSet.obj (TopCat.of D)).δ k τ) R :
                ((singularChainComplex R).obj (TopCat.of D)).X n) ∈
            boundedDiamSubmodule R D δfull n ⊓
              subsetSubmodule R D
                (Set.range (singularSimplexOfVertices hConvex vertices)) n ⊓
              affineSubmodule hConvex R n := by
        have hi := ih (vertices ∘ k.succAbove)
        have hratio :
            (n : NNReal) / (n + 1) ≤
              (n + 1 : NNReal) / ((n + 1 : NNReal) + 1) := by
          rw [← NNReal.coe_le_coe]
          change (n : ℝ) / (n + 1) ≤ (n + 1 : ℝ) / (n + 1 + 1)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hvertices :
            Set.range (vertices ∘ k.succAbove) ⊆ Set.range vertices :=
          Set.range_comp_subset_range k.succAbove vertices
        have hdiam :
            metricDiamNNReal (Set.range (vertices ∘ k.succAbove)) ≤
              metricDiamNNReal (Set.range vertices) := by
          exact Metric.diam_mono hvertices
            (Set.Finite.isBounded (Set.finite_range vertices))
        have hδ :
            (n : NNReal) / (n + 1) *
                metricDiamNNReal (Set.range (vertices ∘ k.succAbove)) ≤ δfull := by
          dsimp [δfull]
          exact mul_le_mul hratio hdiam (by exact bot_le) (by exact bot_le)
        have hBound :
            ((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
                (simplexToChain
                  ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
                    (singularSimplexOfVertices hConvex
                      (vertices ∘ k.succAbove))) R) ∈
              boundedDiamSubmodule R D δfull n :=
          boundedDiamSubmodule_mono R _ _ hδ n hi.1
        have hsimplexRange :
            Set.range (singularSimplexOfVertices hConvex
                (vertices ∘ k.succAbove)) ⊆
              Set.range (singularSimplexOfVertices hConvex vertices) := by
          rintro y ⟨x, rfl⟩
          refine ⟨stdSimplex.map k.succAbove x, ?_⟩
          have h := congrArg (fun f ↦ f x)
            (SimplexCategory.singularSimplexOfVertices_comp_map hConvex
              (SimplexCategory.δ k) vertices)
          exact h
        have hSubset :
            ((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
                (simplexToChain
                  ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
                    (singularSimplexOfVertices hConvex
                      (vertices ∘ k.succAbove))) R) ∈
              subsetSubmodule R D
                (Set.range (singularSimplexOfVertices hConvex vertices)) n :=
          subsetSubmodule_mono R _ _ hsimplexRange n
            (barycentricSubdivisionInDeg_simplex_mem_subsetSubmodule R D n
              (singularSimplexOfVertices hConvex
                (vertices ∘ k.succAbove)))
        rw [singularSimplexOfVertices_face hConvex vertices k]
        exact ⟨⟨hBound, hSubset⟩, hi.2⟩
      let c : ((singularChainComplex R).obj (TopCat.of D)).X n :=
        ((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
          ((((singularChainComplex R).obj (TopCat.of D)).d (n + 1) n).hom
            (simplexToChain τ R))
      have hc :
          c ∈ boundedDiamSubmodule R D δfull n ⊓
            subsetSubmodule R D
              (Set.range (singularSimplexOfVertices hConvex vertices)) n ⊓
            affineSubmodule hConvex R n := by
        let P : Submodule R (((singularChainComplex R).obj (TopCat.of D)).X n) :=
          boundedDiamSubmodule R D δfull n ⊓
            subsetSubmodule R D
              (Set.range (singularSimplexOfVertices hConvex vertices)) n ⊓
            affineSubmodule hConvex R n
        let sd : (((singularChainComplex R).obj (TopCat.of D)).X n) →ₗ[R]
            (((singularChainComplex R).obj (TopCat.of D)).X n) :=
          ((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
        change ((((singularChainComplex R).obj (TopCat.of D)).d
          (n + 1) n).hom (simplexToChain τ R)) ∈ P.comap sd
        rw [singularChainComplex_differential_desc]
        refine Submodule.sum_mem _ ?_
        intro k _
        let faceChain : ((singularChainComplex R).obj (TopCat.of D)).X n :=
          simplexToChain ((TopCat.toSSet.obj (TopCat.of D)).δ k τ) R
        change sd (((-1 : ℤ) ^ (k : ℕ)) • faceChain) ∈ P
        rw [map_zsmul]
        refine zsmul_mem ?_ _
        change ((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
          (simplexToChain ((TopCat.toSSet.obj (TopCat.of D)).δ k τ) R) ∈ _
        exact hface k
      have hcone := coneConstructionHom_mem_boundedDiamSubmodule
        R hConvex n δfull (Convex.barycenter' hConvex vertices)
        (Set.range (singularSimplexOfVertices hConvex vertices))
        hcenter ⟨c, hc⟩
      rw [barycentricSubdivisionInDeg_succ_apply_affineSimplex]
      change (coneConstructionHom (Convex.barycenter' hConvex vertices)
          (convexContraction hConvex
            (Convex.barycenter' hConvex vertices)) R n c :
          ((singularChainComplex R).obj (TopCat.of D)).X (n + 1)) ∈ _
      simpa only [δfull, Nat.cast_add, Nat.cast_one] using hcone

lemma barycentricSubdivisionInDeg_map_boundedDiamSubmodule
    (R : Type u) [CommRing R]
    {ι : Type u} [Fintype ι] {D : Set (ι → ℝ)}
    (hConvex : Convex ℝ D) (n : ℕ) (δ : NNReal) :
    Submodule.map
        ((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
        (boundedDiamSubmodule R D δ n ⊓ affineSubmodule hConvex R n) ≤
      boundedDiamSubmodule R D
          ((n : NNReal) / (n + 1 : NNReal) * δ) n ⊓
        affineSubmodule hConvex R n := by
  let b := singularChainComplexBasis R (TopCat.of D) n
  let good :
      Set ((TopCat.toSSet.obj (TopCat.of D)).obj (Opposite.op ⦋n⦌)) :=
    {σ | singularSimplexBoundedBy (boundedDiamCover D δ) n σ ∧
      affineSingularSimplex hConvex n σ}
  have hsource :
      boundedDiamSubmodule R D δ n ⊓ affineSubmodule hConvex R n ≤
        spannedBySat R
          (((singularChainComplex R).obj (TopCat.of D)).X n) b good := by
    intro c hc
    apply (Module.Basis.mem_spannedBySat b).mpr
    intro σ hσ
    constructor
    · have hcBound := hc.1
      rw [boundedDiamSubmodule, boundedBySubmodule] at hcBound
      exact
        ((Module.Basis.mem_spannedBySat
          (singularChainComplexBasis R (TopCat.of D) n)).mp hcBound) σ hσ
    · have hcAffine := hc.2
      rw [affineSubmodule] at hcAffine
      exact
        ((Module.Basis.mem_spannedBySat
          (singularChainComplexBasis R (TopCat.of D) n)).mp hcAffine) σ hσ
  refine (Submodule.map_mono hsource).trans ?_
  rw [spannedBySat]
  refine (Submodule.map_span_le
    ((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
    ((fun σ ↦ (b σ :
      ((singularChainComplex R).obj (TopCat.of D)).X n)) '' good)
    (boundedDiamSubmodule R D
        ((n : NNReal) / (n + 1 : NNReal) * δ) n ⊓
      affineSubmodule hConvex R n)).mpr ?_
  rintro _ ⟨σ, ⟨hσBound, hσAffine⟩, rfl⟩
  rcases hσBound with ⟨s, hs, hσs⟩
  rcases hs with ⟨hsBound, hsDiam⟩
  rcases hσAffine with ⟨vertices, hvertices⟩
  have hσeq :
      σ =
        (Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
          (singularSimplexOfVertices hConvex vertices) := by
    apply (Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).injective
    simpa only [Equiv.apply_symm_apply] using hvertices
  have hverticesRange : Set.range vertices ⊆ s := by
    rintro y ⟨i, rfl⟩
    apply hσs
    rw [hvertices]
    exact vertices_apply_mem_range_singularSimplexOfVertices hConvex vertices i
  have hdiamReal :
      Metric.diam (Set.range vertices) ≤ (δ : ℝ) :=
    (Metric.diam_mono hverticesRange hsBound).trans hsDiam
  have hdiam :
      metricDiamNNReal (Set.range vertices) ≤ δ := by
    rw [← NNReal.coe_le_coe]
    exact hdiamReal
  have hscaled :
      (n : NNReal) / (n + 1 : NNReal) *
          metricDiamNNReal (Set.range vertices) ≤
        (n : NNReal) / (n + 1 : NNReal) * δ :=
    mul_le_mul_of_nonneg_left hdiam (by exact bot_le)
  change ((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
      (singularChainComplexBasis R (TopCat.of D) n σ) ∈ _
  rw [singularChainComplexBasis_apply, hσeq]
  have hmain :=
    barycentricSubdivisionInDeg_affineSimplex_mem_boundedDiamSubmodule R hConvex vertices
  exact
    ⟨boundedDiamSubmodule_mono R _ _ hscaled n hmain.1,
      hmain.2⟩

lemma barycentricSubdivisionInDeg_iterate_affineSimplex_mem_boundedDiamSubmodule
    (R : Type u) [CommRing R]
    {ι : Type u} [Fintype ι] {D : Set (ι → ℝ)}
    (hConvex : Convex ℝ D) {n : ℕ}
    (vertices : Fin (n + 1) → D) (k : ℕ) :
    (((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom)^[k]
        (simplexToChain
          ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
            (singularSimplexOfVertices hConvex vertices)) R :
          ((singularChainComplex R).obj (TopCat.of D)).X n) ∈
      boundedDiamSubmodule R D
          (((n : NNReal) / (n + 1 : NNReal)) ^ k *
            metricDiamNNReal (Set.range vertices)) n ⊓
        affineSubmodule hConvex R n := by
  let τ : (TopCat.toSSet.obj (TopCat.of D)).obj (Opposite.op ⦋n⦌) :=
    ((Submission.legacyObjEquiv (TopCat.of D) (Opposite.op ⦋n⦌)).symm
      (singularSimplexOfVertices hConvex vertices))
  let sd : ((singularChainComplex R).obj (TopCat.of D)).X n →ₗ[R]
      ((singularChainComplex R).obj (TopCat.of D)).X n :=
    ((barycentricSubdivisionInDeg R n).app (TopCat.of D)).hom
  let chain : ((singularChainComplex R).obj (TopCat.of D)).X n :=
    simplexToChain τ R
  change sd^[k] chain ∈ _
  have hBound :
      chain ∈
        boundedDiamSubmodule R D
          (metricDiamNNReal (Set.range vertices)) n := by
    change (simplexToChain τ R :
      ((singularChainComplex R).obj (TopCat.of D)).X n) ∈ _
    rw [boundedDiamSubmodule, boundedBySubmodule, spannedBySat]
    refine Submodule.subset_span ?_
    rw [← singularChainComplexBasis_apply]
    apply Set.mem_image_of_mem
    refine ⟨Set.range (singularSimplexOfVertices hConvex vertices),
      ⟨singularSimplexOfVertices_isBounded hConvex vertices, ?_⟩, ?_⟩
    · rw [affineSimplex_diam]
      apply ciSup_le
      intro i
      apply ciSup_le
      intro j
      exact Metric.dist_le_diam_of_mem
        (Set.Finite.isBounded (Set.finite_range vertices))
        (Set.mem_range_self i) (Set.mem_range_self j)
    simp [τ]
  have hAffine :
      chain ∈ affineSubmodule hConvex R n := by
    change (simplexToChain τ R :
      ((singularChainComplex R).obj (TopCat.of D)).X n) ∈ _
    rw [affineSubmodule, spannedBySat]
    refine Submodule.subset_span ?_
    rw [← singularChainComplexBasis_apply]
    apply Set.mem_image_of_mem
    exact ⟨vertices, by simp [τ]⟩
  induction k with
  | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, one_mul]
      constructor
      · change chain ∈
          boundedDiamSubmodule R D
            (metricDiamNNReal (Set.range vertices)) n
        exact hBound
      · change chain ∈ affineSubmodule hConvex R n
        exact hAffine
  | succ k ih =>
      rw [Function.iterate_succ_apply' sd k chain]
      have himage :
          sd
              (sd^[k]
                chain) ∈
            Submodule.map
              sd
              (boundedDiamSubmodule R D
                  (((n : NNReal) / (n + 1 : NNReal)) ^ k *
                    metricDiamNNReal (Set.range vertices)) n ⊓
                affineSubmodule hConvex R n) :=
        Submodule.mem_map_of_mem ih
      have hstep :=
        barycentricSubdivisionInDeg_map_boundedDiamSubmodule R hConvex n
          (((n : NNReal) / (n + 1 : NNReal)) ^ k *
            metricDiamNNReal (Set.range vertices)) himage
      change sd (sd^[k] chain) ∈
        boundedDiamSubmodule R D
            ((n : NNReal) / (n + 1 : NNReal) *
              (((n : NNReal) / (n + 1 : NNReal)) ^ k *
                metricDiamNNReal (Set.range vertices))) n ⊓
          affineSubmodule hConvex R n at hstep
      simpa only [τ, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hstep

end

end Submission.SingularExcision
