import Mathlib

namespace Submission.Obl.hs304_locally_finite_cover_rational_homology

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section

abbrev chainFunctor : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)

abbrev simplex (X : TopCat.{0}) (n : ℕ) :=
  C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)

abbrev simplexEquiv (X : TopCat.{0}) (n : ℕ) :=
  TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)

def generator (X : TopCat.{0}) (n : ℕ) (σ : simplex X n) :
    ℚ →ₗ[ℚ] (chainFunctor.obj X).X n :=
  ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℚ ℚ)
    ((simplexEquiv X n).symm σ)).hom

def chainToFree (X : TopCat.{0}) (n : ℕ) :
    (chainFunctor.obj X).X n →ₗ[ℚ] (simplex X n →₀ ℚ) :=
  (Limits.Sigma.desc (fun s : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌) =>
    ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) ((simplexEquiv X n) s))) :
    (chainFunctor.obj X).X n ⟶ ModuleCat.of ℚ (simplex X n →₀ ℚ)).hom

def freeToChain (X : TopCat.{0}) (n : ℕ) :
    (simplex X n →₀ ℚ) →ₗ[ℚ] (chainFunctor.obj X).X n :=
  Finsupp.lsum ℚ (generator X n)

@[simp] lemma chainToFree_generator (X : TopCat.{0}) (n : ℕ) (σ : simplex X n) (r : ℚ) :
    chainToFree X n (generator X n σ r) = Finsupp.single σ r := by
  have he := Limits.Sigma.ι_comp_desc
    (fun s : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌) =>
      ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) ((simplexEquiv X n) s)))
    ((simplexEquiv X n).symm σ)
  have he' := congrArg (fun f => ModuleCat.Hom.hom f r) he
  change chainToFree X n (generator X n σ r) =
    Finsupp.single ((simplexEquiv X n) ((simplexEquiv X n).symm σ)) r at he'
  simpa only [Equiv.apply_symm_apply] using he' 

@[simp] lemma freeToChain_single (X : TopCat.{0}) (n : ℕ) (σ : simplex X n) (r : ℚ) :
    freeToChain X n (Finsupp.single σ r) = generator X n σ r := by
  simp [freeToChain]

lemma generator_ext (X : TopCat.{0}) (n : ℕ) {M : Type} [AddCommGroup M] [Module ℚ M]
    {f g : (chainFunctor.obj X).X n →ₗ[ℚ] M}
    (h : ∀ σ r, f (generator X n σ r) = g (generator X n σ r)) : f = g := by
  have hh : (ModuleCat.ofHom f : (chainFunctor.obj X).X n ⟶ ModuleCat.of ℚ M) =
      ModuleCat.ofHom g := by
    apply SSet.chainComplex_hom_ext
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    convert h ((simplexEquiv X n) s) r using 1 <;>
      simp only [generator, Equiv.symm_apply_apply, ModuleCat.hom_comp,
        ModuleCat.hom_ofHom, LinearMap.comp_apply] <;> rfl
  exact congrArg ModuleCat.Hom.hom hh

def chainFreeEquiv (X : TopCat.{0}) (n : ℕ) :
    (chainFunctor.obj X).X n ≃ₗ[ℚ] (simplex X n →₀ ℚ) :=
  LinearEquiv.ofLinearMap (chainToFree X n) (freeToChain X n)
    (by ext σ r; simp)
    (by apply generator_ext; intro σ r; simp)

@[simp] lemma chainFreeEquiv_generator (X : TopCat.{0}) (n : ℕ) (σ : simplex X n) (r : ℚ) :
    chainFreeEquiv X n (generator X n σ r) = Finsupp.single σ r :=
  chainToFree_generator X n σ r

@[simp] lemma chainFreeEquiv_symm_single (X : TopCat.{0}) (n : ℕ) (σ : simplex X n) (r : ℚ) :
    (chainFreeEquiv X n).symm (Finsupp.single σ r) = generator X n σ r :=
  freeToChain_single X n σ r

@[simp] lemma simplexEquiv_map {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (s : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) :
    (simplexEquiv Y n) ((TopCat.toSSet.map f).app _ s) = f.hom.comp ((simplexEquiv X n) s) := rfl

@[simp] lemma chainMap_generator {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (σ : simplex X n) (r : ℚ) :
    (chainFunctor.map f).f n (generator X n σ r) = generator Y n (f.hom.comp σ) r := by
  have he := SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
    (TopCat.toSSet.map f) (ModuleCat.of ℚ ℚ) ((simplexEquiv X n).symm σ)
  have hi : (TopCat.toSSet.map f).app _ ((simplexEquiv X n).symm σ) =
      (simplexEquiv Y n).symm (f.hom.comp σ) := by
    apply (simplexEquiv Y n).injective
    simp
  have he' := congrArg (fun f => ModuleCat.Hom.hom f r) he
  change (chainFunctor.map f).f n (generator X n σ r) =
    ((TopCat.toSSet.obj Y).ιChainComplex (R := ModuleCat.of ℚ ℚ)
      ((TopCat.toSSet.map f).app _ ((simplexEquiv X n).symm σ))).hom r at he'
  convert he' using 1 <;> simp only [generator, hi] <;> rfl 

lemma chainFreeEquiv_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (chainFreeEquiv Y n).toLinearMap.comp ((chainFunctor.map f).f n).hom =
      (Finsupp.lmapDomain ℚ ℚ (fun σ : simplex X n => f.hom.comp σ)).comp
        (chainFreeEquiv X n).toLinearMap := by
  apply generator_ext
  intro σ r
  simp

variable {C W : TopCat.{0}} (p : C(W, C))

def deckMap (g : deck (p : W → C)) : W ⟶ W :=
  TopCat.ofHom ((g : W ≃ₜ W) : C(W, W))

lemma deckMap_one : deckMap p 1 = 𝟙 W := rfl
lemma deckMap_mul (g h : deck (p : W → C)) :
    deckMap p (g * h) = deckMap p h ≫ deckMap p g := rfl

/-- Singular chains carry the natural deck representation. -/
def chainRepresentation (n : ℕ) :
    Representation ℚ (deck (p : W → C)) ((chainFunctor.obj W).X n) where
  toFun g := ((chainFunctor.map (deckMap p g)).f n).hom
  map_one' := by
    change ((chainFunctor.map (𝟙 W)).f n).hom = LinearMap.id
    simp
  map_mul' g h := by
    change ((chainFunctor.map (deckMap p (g * h))).f n).hom =
      (((chainFunctor.map (deckMap p g)).f n).hom).comp
        (((chainFunctor.map (deckMap p h)).f n).hom)
    rw [deckMap_mul, chainFunctor.map_comp]
    rfl

/-- The rational singular chain complex, retaining its deck group action. -/
def deckComplex : ChainComplex (Rep.{0} ℚ (deck (p : W → C))) ℕ where
  X n := Rep.of (chainRepresentation p n)
  d i j := Rep.ofHom
    { toLinearMap := ((chainFunctor.obj W).d i j).hom
      isIntertwining' g := by
        exact congrArg ModuleCat.Hom.hom ((chainFunctor.map (deckMap p g)).comm i j) }
  shape i j hij := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    exact congrArg ModuleCat.Hom.hom ((chainFunctor.obj W).shape i j hij)
  d_comp_d' i j k hij hjk := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    exact congrArg ModuleCat.Hom.hom ((chainFunctor.obj W).d_comp_d i j k)

lemma deckComplex_forget :
    ((forget₂ (Rep.{0} ℚ (deck (p : W → C))) (ModuleCat ℚ)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (deckComplex p) = chainFunctor.obj W := rfl

end
end Submission.Obl.hs304_locally_finite_cover_rational_homology
