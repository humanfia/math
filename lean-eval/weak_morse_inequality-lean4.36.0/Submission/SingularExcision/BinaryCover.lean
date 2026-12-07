import Submission.SingularExcision.Bridge

/-!
# Binary-open-cover excision

This file proves the chain-level two-set excision square for concrete real singular chains.
-/

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Submission.RelativeSingular
open scoped Simplicial

universe u

private def setInclusion {X : Type u} [TopologicalSpace X] {S T : Set X}
    (h : S ⊆ T) : TopCat.of S ⟶ TopCat.of T :=
  TopCat.ofHom (ContinuousMap.inclusion h)

private def setSubtypeVal {X : Type u} [TopologicalSpace X] (S : Set X) :
    TopCat.of S ⟶ TopCat.of X :=
  TopCat.ofHom
    { toFun := Subtype.val
      continuous_toFun := continuous_subtype_val }
/-! ## The degreewise module pushout -/

/-- The intersection/sum square of two submodules is a pushout. -/
private lemma submoduleInfSup_isPushout
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (P Q : Submodule R M) :
    IsPushout
      (ModuleCat.ofHom (Submodule.inclusion (show P ⊓ Q ≤ P from inf_le_left)) :
        ModuleCat.of R ↥(P ⊓ Q) ⟶ ModuleCat.of R ↥P)
      (ModuleCat.ofHom (Submodule.inclusion (show P ⊓ Q ≤ Q from inf_le_right)) :
        ModuleCat.of R ↥(P ⊓ Q) ⟶ ModuleCat.of R ↥Q)
      (ModuleCat.ofHom (Submodule.inclusion (show P ≤ P ⊔ Q from le_sup_left)) :
        ModuleCat.of R ↥P ⟶ ModuleCat.of R ↥(P ⊔ Q))
      (ModuleCat.ofHom (Submodule.inclusion (show Q ≤ P ⊔ Q from le_sup_right)) :
        ModuleCat.of R ↥Q ⟶ ModuleCat.of R ↥(P ⊔ Q)) := by
  let f : ModuleCat.of R ↥(P ⊓ Q) ⟶ ModuleCat.of R ↥P :=
    ModuleCat.ofHom (Submodule.inclusion inf_le_left)
  let g : ModuleCat.of R ↥(P ⊓ Q) ⟶ ModuleCat.of R ↥Q :=
    ModuleCat.ofHom (Submodule.inclusion inf_le_right)
  let i : ModuleCat.of R ↥P ⟶ ModuleCat.of R ↥(P ⊔ Q) :=
    ModuleCat.ofHom (Submodule.inclusion le_sup_left)
  let j : ModuleCat.of R ↥Q ⟶ ModuleCat.of R ↥(P ⊔ Q) :=
    ModuleCat.ofHom (Submodule.inclusion le_sup_right)
  change IsPushout f g i j
  let t : PushoutCocone f g := PushoutCocone.mk i j (by ext x; rfl)
  have ht : IsColimit t := by
    apply PushoutCocone.isColimitAux'
    intro c
    let addMaps (y : P) (z : Q) : c.pt := c.inl y + c.inr z
    have addMaps_eq (y y' : P) (z z' : Q)
        (h : (y : M) + z = y' + z') : addMaps y z = addMaps y' z' := by
      have hd : (y : M) - y' = z' - z :=
        sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h)
      have hmem : (y : M) - y' ∈ P ⊓ Q := by
        refine ⟨P.sub_mem y.property y'.property, ?_⟩
        rw [hd]
        exact Q.sub_mem z'.property z.property
      have hc : c.inl ⟨(y : M) - y', hmem.1⟩ =
          c.inr ⟨(y : M) - y', hmem.2⟩ := by
        change (f ≫ c.inl) ⟨(y : M) - y', hmem⟩ =
          (g ≫ c.inr) ⟨(y : M) - y', hmem⟩
        rw [c.condition]
      dsimp [addMaps]
      rw [← eq_sub_iff_add_eq, add_sub_assoc, add_comm, ← sub_eq_iff_eq_add]
      rw [← map_sub, ← map_sub]
      calc
        c.inl (y - y') = c.inl ⟨(y : M) - y', hmem.1⟩ := by congr 1
        _ = c.inr ⟨(y : M) - y', hmem.2⟩ := hc
        _ = c.inr (z' - z) := by
          congr 1
          apply Subtype.ext
          exact hd
    let descFun (x : ↥(P ⊔ Q)) : c.pt :=
      let h := Submodule.mem_sup.mp x.property
      addMaps ⟨h.choose, h.choose_spec.1⟩
        ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩
    have descFun_eq (x : ↥(P ⊔ Q)) (y : P) (z : Q)
        (h : (x : M) = y + z) : descFun x = addMaps y z := by
      dsimp [descFun]
      apply addMaps_eq
      exact (Submodule.mem_sup.mp x.property).choose_spec.2.choose_spec.2.trans h
    let desc : ModuleCat.of R ↥(P ⊔ Q) ⟶ c.pt := ModuleCat.ofHom
      { toFun := descFun
        map_add' := by
          intro x x'
          rcases Submodule.mem_sup.mp x.property with ⟨y, hy, z, hz, h⟩
          rcases Submodule.mem_sup.mp x'.property with ⟨y', hy', z', hz', h'⟩
          rw [descFun_eq x ⟨y, hy⟩ ⟨z, hz⟩ h.symm,
            descFun_eq x' ⟨y', hy'⟩ ⟨z', hz'⟩ h'.symm,
            descFun_eq (x + x') ⟨y + y', P.add_mem hy hy'⟩
              ⟨z + z', Q.add_mem hz hz'⟩]
          · dsimp [addMaps]
            change c.inl (⟨y, hy⟩ + ⟨y', hy'⟩) +
                c.inr (⟨z, hz⟩ + ⟨z', hz'⟩) =
              (c.inl ⟨y, hy⟩ + c.inr ⟨z, hz⟩) +
                (c.inl ⟨y', hy'⟩ + c.inr ⟨z', hz'⟩)
            rw [map_add, map_add]
            abel
          · change (x : M) + x' = (y + y') + (z + z')
            rw [← h, ← h']
            abel
        map_smul' := by
          intro r x
          rcases Submodule.mem_sup.mp x.property with ⟨y, hy, z, hz, h⟩
          rw [descFun_eq x ⟨y, hy⟩ ⟨z, hz⟩ h.symm,
            descFun_eq (r • x) ⟨r • y, P.smul_mem r hy⟩
              ⟨r • z, Q.smul_mem r hz⟩]
          · dsimp [addMaps]
            change c.inl (r • ⟨y, hy⟩) + c.inr (r • ⟨z, hz⟩) =
              r • (c.inl ⟨y, hy⟩ + c.inr ⟨z, hz⟩)
            rw [map_smul, map_smul, smul_add]
          · change r • (x : M) = r • y + r • z
            rw [← smul_add, h] }
    refine ⟨desc, ?_, ?_, ?_⟩
    · ext x
      change descFun (i x) = c.inl x
      rw [descFun_eq (i x) x 0]
      · simp [addMaps]
      · change (x : M) = (x : M) + 0
        simp
    · ext x
      change descFun (j x) = c.inr x
      rw [descFun_eq (j x) 0 x]
      · simp [addMaps]
      · change (x : M) = 0 + (x : M)
        simp
    · intro m hm_i hm_j
      dsimp [t] at m hm_i hm_j
      change (ModuleCat.of R ↥(P ⊔ Q) ⟶ c.pt) at m
      change i ≫ m = c.inl at hm_i
      change j ≫ m = c.inr at hm_j
      ext x
      rcases Submodule.mem_sup.mp x.property with ⟨y, hy, z, hz, h⟩
      have hx : x = i ⟨y, hy⟩ + j ⟨z, hz⟩ := by
        apply Subtype.ext
        exact h.symm
      calc
        m x = m (i ⟨y, hy⟩ + j ⟨z, hz⟩) := congrArg m hx
        _ = m (i ⟨y, hy⟩) + m (j ⟨z, hz⟩) := by
          exact map_add (ConcreteCategory.hom m) _ _
        _ = (i ≫ m) ⟨y, hy⟩ + (j ≫ m) ⟨z, hz⟩ := rfl
        _ = c.inl ⟨y, hy⟩ + c.inr ⟨z, hz⟩ := by
          rw [hm_i, hm_j]
        _ = descFun x := by
          rw [descFun_eq x ⟨y, hy⟩ ⟨z, hz⟩ h.symm]
  exact IsPushout.of_isColimit ht

/-- A commutative square of modules embedded in a common ambient module is
a pushout when its four ranges are an intersection and a sum. -/
private lemma moduleCat_isPushout_of_ranges
    {R : Type u} [Ring R]
    {X A B Y U : ModuleCat.{u} R}
    {f : X ⟶ A} {g : X ⟶ B} {h : A ⟶ Y} {k : B ⟶ Y}
    (ix : X ⟶ U) (ia : A ⟶ U) (ib : B ⟶ U) (iy : Y ⟶ U)
    (hix : Function.Injective ix) (hia : Function.Injective ia)
    (hib : Function.Injective ib) (hiy : Function.Injective iy)
    (hf : f ≫ ia = ix) (hg : g ≫ ib = ix)
    (hh : h ≫ iy = ia) (hk : k ≫ iy = ib)
    (H : LinearMap.range ix.hom =
      LinearMap.range ia.hom ⊓ LinearMap.range ib.hom)
    (H' : LinearMap.range iy.hom =
      LinearMap.range ia.hom ⊔ LinearMap.range ib.hom) :
    IsPushout f g h k := by
  let P := LinearMap.range ia.hom
  let Q := LinearMap.range ib.hom
  let ix' : X →ₗ[R] ↥(P ⊓ Q) := ix.hom.codRestrict (P ⊓ Q) (by
    intro x
    rw [← H]
    exact LinearMap.mem_range_self ix.hom x)
  have hix'_bij : Function.Bijective ix' := by
    constructor
    · intro x y hxy
      apply hix
      exact congrArg Subtype.val hxy
    · intro z
      have hz : (z : U) ∈ LinearMap.range ix.hom := by
        rw [H]
        exact z.property
      rcases hz with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      apply Subtype.ext
      exact hx
  let iy' : Y →ₗ[R] ↥(P ⊔ Q) := iy.hom.codRestrict (P ⊔ Q) (by
    intro y
    rw [← H']
    exact LinearMap.mem_range_self iy.hom y)
  have hiy'_bij : Function.Bijective iy' := by
    constructor
    · intro x y hxy
      apply hiy
      exact congrArg Subtype.val hxy
    · intro z
      have hz : (z : U) ∈ LinearMap.range iy.hom := by
        rw [H']
        exact z.property
      rcases hz with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      apply Subtype.ext
      exact hy
  let eX : X ≅ ModuleCat.of R ↥(P ⊓ Q) :=
    (LinearEquiv.ofBijective ix' hix'_bij).toModuleIso
  let eA : A ≅ ModuleCat.of R ↥P :=
    (LinearEquiv.ofInjective ia.hom hia).toModuleIso
  let eB : B ≅ ModuleCat.of R ↥Q :=
    (LinearEquiv.ofInjective ib.hom hib).toModuleIso
  let eY : Y ≅ ModuleCat.of R ↥(P ⊔ Q) :=
    (LinearEquiv.ofBijective iy' hiy'_bij).toModuleIso
  apply (submoduleInfSup_isPushout P Q).of_iso' eX eA eB eY
  · ext x
    simpa [eX, eA, ix'] using (ConcreteCategory.congr_hom hf x).symm
  · ext x
    simpa [eX, eB, ix'] using (ConcreteCategory.congr_hom hg x).symm
  · ext x
    simpa [eA, eY, iy'] using (ConcreteCategory.congr_hom hh x).symm
  · ext x
    simpa [eB, eY, iy'] using (ConcreteCategory.congr_hom hk x).symm

/-- Pushouts of chain complexes can be checked degreewise.  This local
version avoids introducing any general excision API. -/
private lemma homologicalComplex_isPushout_of_components
    {V : Type u} [Category V] [HasZeroMorphisms V]
    {ι : Type*} {c : ComplexShape ι}
    {W X Y Z : HomologicalComplex V c}
    (f : W ⟶ X) (g : W ⟶ Y) (h : X ⟶ Z) (k : Y ⟶ Z)
    (H : ∀ n, IsPushout (f.f n) (g.f n) (h.f n) (k.f n)) :
    IsPushout f g h k := by
  have w : f ≫ h = g ≫ k := by
    ext n
    exact (H n).w
  let t : PushoutCocone f g := PushoutCocone.mk h k w
  change IsPushout f g t.inl t.inr
  apply IsPushout.of_isColimit
  apply PushoutCocone.isColimitAux'
  intro s
  have sw (n : ι) : f.f n ≫ s.inl.f n = g.f n ≫ s.inr.f n := by
    simpa only [← HomologicalComplex.comp_f] using
      congrArg (fun m ↦ m.f n) s.condition
  let desc : Z ⟶ s.pt :=
    { f := fun n ↦ (H n).desc (s.inl.f n) (s.inr.f n) (sw n)
      comm' := by
        intro i j hij
        apply (H i).hom_ext
        · rw [← Category.assoc, (H i).inl_desc]
          rw [s.inl.comm]
          rw [← Category.assoc, h.comm]
          rw [Category.assoc, (H j).inl_desc]
        · rw [← Category.assoc, (H i).inr_desc]
          rw [s.inr.comm]
          rw [← Category.assoc, k.comm]
          rw [Category.assoc, (H j).inr_desc] }
  refine ⟨desc, ?_, ?_, ?_⟩
  · ext n
    exact (H n).inl_desc _ _ _
  · ext n
    exact (H n).inr_desc _ _ _
  · intro m hm_h hm_k
    dsimp [t] at m hm_h hm_k
    change (Z ⟶ s.pt) at m
    change h ≫ m = s.inl at hm_h
    change k ≫ m = s.inr at hm_k
    ext n
    apply (H n).hom_ext
    · have hm_h_n := congrArg (fun a ↦ a.f n) hm_h
      change h.f n ≫ m.f n = s.inl.f n at hm_h_n
      change h.f n ≫ m.f n = h.f n ≫ desc.f n
      exact hm_h_n.trans ((H n).inl_desc _ _ _).symm
    · have hm_k_n := congrArg (fun a ↦ a.f n) hm_k
      change k.f n ≫ m.f n = s.inr.f n at hm_k_n
      change k.f n ≫ m.f n = k.f n ≫ desc.f n
      exact hm_k_n.trans ((H n).inr_desc _ _ _).symm

/-! ## Ranges of the four singular-chain subcomplexes -/

/-- Intersections of submodules spanned by two subsets of the same basis are
spanned by the intersection of the index sets. -/
private lemma inf_span_basis_images
    {R : Type u} [Semiring R] {M : Type u} [AddCommMonoid M] [Module R M]
    {ι : Type u} (b : Module.Basis ι R M) (S T : Set ι) :
    Submodule.span R (b '' S) ⊓ Submodule.span R (b '' T) =
      Submodule.span R (b '' (S ∩ T)) := by
  ext x
  rw [Submodule.mem_inf, b.mem_span_image, b.mem_span_image,
    b.mem_span_image]
  exact Set.subset_inter_iff.symm

/-- Singular chains on a subspace, with a cover containing `univ`, have
precisely the range spanned by simplices supported in that subspace. -/
private lemma range_singularChainComplex_map_inclusion
    {X : Type u} [TopologicalSpace X]
    (R : Type u) [Ring R] (S T : Set X) (hST : S ⊆ T)
    (cov : Set (Set S)) (huniv : Set.univ ∈ cov) (n : ℕ) :
    LinearMap.range
      (((((singularChainComplex R).map
          (TopCat.ofHom (ContinuousMap.inclusion hST))).f n).hom).domRestrict
        (boundedBySubmodule R cov n)) =
      subsetSubmodule R T (Subtype.val ⁻¹' S) n := by
  rw [LinearMap.range_domRestrict]
  rw [boundedBySubmodule, spannedBySat, LinearMap.map_span]
  rw [subsetSubmodule, boundedBySubmodule, spannedBySat]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨σ, hσ, rfl⟩, rfl⟩
    change (((singularChainComplex R).map
      (TopCat.ofHom (ContinuousMap.inclusion hST))).f n).hom
        (simplexToChain σ R) ∈ _
    rw [singularChainComplex_map, ← singularChainComplexBasis_apply]
    refine ⟨_, ?_, rfl⟩
    refine ⟨Subtype.val ⁻¹' S, Set.mem_singleton _, ?_⟩
    rintro _ ⟨p, rfl⟩
    change ((Submission.legacyObjEquiv (TopCat.of T) (Opposite.op ⦋n⦌)
      (((TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hST))).app
        (Opposite.op ⦋n⦌)) σ)) p).1 ∈ S
    change ((Submission.legacyObjEquiv (TopCat.of S) (Opposite.op ⦋n⦌) σ) p).1 ∈ S
    exact ((Submission.legacyObjEquiv (TopCat.of S) (Opposite.op ⦋n⦌) σ) p).property
  · rintro ⟨τ, hτ, rfl⟩
    rcases hτ with ⟨s, hs, hτs⟩
    rw [Set.mem_singleton_iff] at hs
    subst s
    let τc := Submission.legacyObjEquiv (TopCat.of T) (Opposite.op ⦋n⦌) τ
    let lift : C(stdSimplex ℝ (Fin (n + 1)), S) :=
      { toFun := fun p ↦ ⟨(τc p).1, hτs ⟨p, rfl⟩⟩
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact continuous_subtype_val.comp τc.continuous }
    let σ := (Submission.legacyObjEquiv (TopCat.of S) (Opposite.op ⦋n⦌)).symm lift
    refine ⟨singularChainComplexBasis R (TopCat.of S) n σ, ?_, ?_⟩
    · exact ⟨σ, ⟨Set.univ, huniv, Set.subset_univ _⟩, rfl⟩
    · change (((singularChainComplex R).map
        (TopCat.ofHom (ContinuousMap.inclusion hST))).f n).hom
          (simplexToChain σ R) = simplexToChain τ R
      rw [singularChainComplex_map]
      congr 1
      apply (Submission.legacyObjEquiv _ (Opposite.op ⦋n⦌)).injective
      apply ContinuousMap.ext
      intro p
      refine (Submission.legacyObjEquiv_map_app _ _ σ p).trans ?_
      rw [show Submission.legacyObjEquiv _ _ σ = lift from Equiv.apply_symm_apply _ _]
      rfl

/-- Chains on a subspace, with a cover containing `univ`, map to precisely the chains in the
ambient space supported in that subspace. -/
private lemma range_singularChainComplex_map_subtypeVal
    {X : Type u} [TopologicalSpace X]
    (R : Type u) [Ring R] (S : Set X)
    (cov : Set (Set S)) (huniv : Set.univ ∈ cov) (n : ℕ) :
    LinearMap.range
      (((((singularChainComplex R).map (setSubtypeVal S)).f n).hom).domRestrict
        (boundedBySubmodule R cov n)) =
      subsetSubmodule R X S n := by
  rw [LinearMap.range_domRestrict]
  rw [boundedBySubmodule, spannedBySat, LinearMap.map_span]
  rw [subsetSubmodule, boundedBySubmodule, spannedBySat]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨σ, hσ, rfl⟩, rfl⟩
    change (((singularChainComplex R).map (setSubtypeVal S)).f n).hom
        (simplexToChain σ R) ∈ _
    rw [singularChainComplex_map, ← singularChainComplexBasis_apply]
    refine ⟨_, ?_, rfl⟩
    refine ⟨S, Set.mem_singleton _, ?_⟩
    rintro _ ⟨p, rfl⟩
    change ((Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)
      (((TopCat.toSSet.map (setSubtypeVal S)).app (Opposite.op ⦋n⦌)) σ)) p) ∈ S
    change ((Submission.legacyObjEquiv (TopCat.of S) (Opposite.op ⦋n⦌) σ) p).1 ∈ S
    exact ((Submission.legacyObjEquiv (TopCat.of S) (Opposite.op ⦋n⦌) σ) p).property
  · rintro ⟨τ, hτ, rfl⟩
    rcases hτ with ⟨s, hs, hτs⟩
    rw [Set.mem_singleton_iff] at hs
    subst s
    let τc := Submission.legacyObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) τ
    let lift : C(stdSimplex ℝ (Fin (n + 1)), S) :=
      { toFun := fun p ↦ ⟨τc p, hτs ⟨p, rfl⟩⟩
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact τc.continuous }
    let σ := (Submission.legacyObjEquiv (TopCat.of S) (Opposite.op ⦋n⦌)).symm lift
    refine ⟨singularChainComplexBasis R (TopCat.of S) n σ, ?_, ?_⟩
    · exact ⟨σ, ⟨Set.univ, huniv, Set.subset_univ _⟩, rfl⟩
    · change (((singularChainComplex R).map (setSubtypeVal S)).f n).hom
          (simplexToChain σ R) = simplexToChain τ R
      rw [singularChainComplex_map]
      congr 1
      apply (Submission.legacyObjEquiv _ (Opposite.op ⦋n⦌)).injective
      apply ContinuousMap.ext
      intro p
      refine (Submission.legacyObjEquiv_map_app _ _ σ p).trans ?_
      rw [show Submission.legacyObjEquiv _ _ σ = lift from Equiv.apply_symm_apply _ _]
      rfl

/-- Basis-supported chains in an intersection are the intersection of the
two basis-supported submodules. -/
private lemma subsetSubmodule_inter
    {X : Type u} [TopologicalSpace X]
    (R : Type u) [Ring R] [Nontrivial R] (S T : Set X) (n : ℕ) :
    subsetSubmodule R X (S ∩ T) n =
      subsetSubmodule R X S n ⊓ subsetSubmodule R X T n := by
  rw [subsetSubmodule, subsetSubmodule, subsetSubmodule,
    boundedBySubmodule, boundedBySubmodule, boundedBySubmodule,
    spannedBySat, spannedBySat, spannedBySat]
  rw [inf_span_basis_images
    (singularChainComplexBasis R (TopCat.of X) n)]
  congr 1
  rw [Set.image_eq_image (singularChainComplexBasis R (TopCat.of X) n).injective]
  ext σ
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨s, hs, hsub⟩
    rw [Set.mem_singleton_iff] at hs
    subst s
    exact ⟨⟨S, Set.mem_singleton _, hsub.trans Set.inter_subset_left⟩,
      ⟨T, Set.mem_singleton _, hsub.trans Set.inter_subset_right⟩⟩
  · rintro ⟨⟨s, hs, hsubS⟩, ⟨t, ht, hsubT⟩⟩
    rw [Set.mem_singleton_iff] at hs ht
    subst s
    subst t
    exact ⟨S ∩ T, Set.mem_singleton _,
      fun x hx ↦ ⟨hsubS hx, hsubT hx⟩⟩

private lemma range_boundedBySubcomplexInclusion {X : TopCat}
    (R : Type) [CommRing R] (cov : Set (Set X)) (n : ℕ) :
    LinearMap.range ((boundedBySubcomplexInclusion R cov).f n).hom =
      boundedBySubmodule R cov n := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

private lemma boundedBySubmodule_sup {X : TopCat} (R : Type) [CommRing R]
    (cov cov' : Set (Set X)) (n : ℕ) :
    boundedBySubmodule R cov n ⊔ boundedBySubmodule R cov' n =
      boundedBySubmodule R (cov ∪ cov') n := by
  rw [boundedBySubmodule, boundedBySubmodule, boundedBySubmodule,
    spannedBySat, spannedBySat, spannedBySat, ← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by
        rcases hi with ⟨s, hs, hsub⟩
        exact ⟨s, Or.inl hs, hsub⟩, rfl⟩
    · exact ⟨i, by
        rcases hi with ⟨s, hs, hsub⟩
        exact ⟨s, Or.inr hs, hsub⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rcases hi with ⟨s, hs | hs, hsub⟩
    · exact Or.inl ⟨i, ⟨s, hs, hsub⟩, rfl⟩
    · exact Or.inr ⟨i, ⟨s, hs, hsub⟩, rfl⟩

/-! ## The binary cover of a union -/

/-- The source pair `(B, A ∩ B)` in binary-cover excision. -/
abbrev binarySourcePair {X : Type} [TopologicalSpace X] (A B : Set X) : Arrow TopCat :=
  Arrow.mk (setInclusion (Set.inter_subset_right : A ∩ B ⊆ B))

/-- The target pair `(X, A)` in binary-cover excision. -/
abbrev binaryTargetPair {X : Type} [TopologicalSpace X] (A : Set X) : Arrow TopCat :=
  Arrow.mk (setSubtypeVal A)

/-- The inclusion of pairs `(B, A ∩ B) ⟶ (X, A)`. -/
def binaryPairMap {X : Type} [TopologicalSpace X] (A B : Set X) :
    binarySourcePair A B ⟶ binaryTargetPair A :=
  Arrow.homMk (setInclusion (Set.inter_subset_left : A ∩ B ⊆ A))
    (setSubtypeVal B) (by ext x; rfl)

/-- The trivial cover on the source `B`. -/
def binarySourceCover {X : Type} [TopologicalSpace X] (B : Set X) :
    Set (Set B) := {Set.univ}

/-- The two-member cover `{A, B}` on the target `X`. -/
def binaryTargetCover {X : Type} [TopologicalSpace X] (A B : Set X) :
    Set (Set X) := {A, B}

lemma binaryCoverRefinement {X : Type} [TopologicalSpace X] (A B : Set X) :
    ∀ s, s ∈ binarySourceCover B →
      ∃ t, t ∈ binaryTargetCover A B ∧
        (binaryPairMap A B).right '' s ⊆ t := by
  intro s hs
  have hs' : s = Set.univ := by simpa [binarySourceCover] using hs
  subst s
  refine ⟨B, by simp [binaryTargetCover], ?_⟩
  rintro _ ⟨x, -, rfl⟩
  change B at x
  change (x : X) ∈ B
  exact x.property

lemma binaryTargetCover_isOpen {X : Type} [TopologicalSpace X]
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) :
    ∀ s, s ∈ binaryTargetCover A B → IsOpen s := by
  intro s hs
  simp only [binaryTargetCover, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl
  · exact hA
  · exact hB

lemma binaryTargetCover_covers {X : Type} [TopologicalSpace X]
    {A B : Set X} (hAB : A ∪ B = Set.univ) :
    ⋃₀ binaryTargetCover A B = Set.univ := by
  rw [binaryTargetCover, Set.sUnion_insert, Set.sUnion_singleton, hAB]

private def binarySourceUnderCoverInclusion
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    boundedBySubcomplex ℝ
        (pullbackFamilyOfSets (binarySourceCover B) (binarySourcePair A B).hom) ⟶
      boundedBySubcomplex (X := TopCat.of B) ℝ (binarySourceCover B) :=
  boundedByPullbackChainInclusion ℝ (binarySourcePair A B) (binarySourceCover B)

private def binaryTargetUnderCoverInclusion
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    boundedBySubcomplex ℝ
        (pullbackFamilyOfSets (binaryTargetCover A B) (binaryTargetPair A).hom) ⟶
      boundedBySubcomplex (X := TopCat.of X) ℝ (binaryTargetCover A B) :=
  boundedByPullbackChainInclusion ℝ (binaryTargetPair A) (binaryTargetCover A B)

private def binaryUnderCoverLeftMap
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    boundedBySubcomplex ℝ
        (pullbackFamilyOfSets (binarySourceCover B) (binarySourcePair A B).hom) ⟶
      boundedBySubcomplex ℝ
        (pullbackFamilyOfSets (binaryTargetCover A B) (binaryTargetPair A).hom) :=
  boundedBySubcomplexMap ℝ (binaryPairMap A B).left
    (pullbackFamilyOfSets (binarySourceCover B) (binarySourcePair A B).hom)
    (pullbackFamilyOfSets (binaryTargetCover A B) (binaryTargetPair A).hom)
    (pullbackFamilyOfSets_refines ℝ
      (binarySourcePair A B).hom (binaryTargetPair A).hom
      (binaryPairMap A B).left (binaryPairMap A B).right
      (binaryPairMap A B).w
      (binarySourceCover B) (binaryTargetCover A B) (binaryCoverRefinement A B))

private def binaryUnderCoverRightMap
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    boundedBySubcomplex (X := TopCat.of B) ℝ (binarySourceCover B) ⟶
      boundedBySubcomplex (X := TopCat.of X) ℝ (binaryTargetCover A B) :=
  boundedBySubcomplexMap ℝ (binaryPairMap A B).right
    (binarySourceCover B) (binaryTargetCover A B) (binaryCoverRefinement A B)

private lemma binaryUnderCoverSquare_isPushout_degree
    {X : Type} [TopologicalSpace X] (A B : Set X) (q : ℕ) :
    IsPushout
      ((binarySourceUnderCoverInclusion A B).f q)
      ((binaryUnderCoverLeftMap A B).f q)
      ((binaryUnderCoverRightMap A B).f q)
      ((binaryTargetUnderCoverInclusion A B).f q) := by
  let innerToX : TopCat.of (A ∩ B : Set X) ⟶ TopCat.of X :=
    setSubtypeVal (A ∩ B)
  let sourcePullback : Set (Set (A ∩ B : Set X)) :=
    pullbackFamilyOfSets (binarySourceCover B)
      (setInclusion (Set.inter_subset_right : A ∩ B ⊆ B))
  let targetPullback : Set (Set A) :=
    pullbackFamilyOfSets (binaryTargetCover A B) (setSubtypeVal A)
  let U := ((singularChainComplex ℝ).obj (TopCat.of X)).X q
  let ix := ModuleCat.ofHom <|
    (((singularChainComplex ℝ).map innerToX).f q).hom.domRestrict
      (boundedBySubmodule ℝ sourcePullback q)
  let ia := ModuleCat.ofHom <|
    (((singularChainComplex ℝ).map (setSubtypeVal B)).f q).hom.domRestrict
      (boundedBySubmodule ℝ (binarySourceCover B) q)
  let ib := ModuleCat.ofHom <|
    (((singularChainComplex ℝ).map (setSubtypeVal A)).f q).hom.domRestrict
      (boundedBySubmodule ℝ targetPullback q)
  let iy :=
    (boundedBySubcomplexInclusion (X := TopCat.of X) ℝ (binaryTargetCover A B)).f q
  have source_univ : Set.univ ∈ sourcePullback := by
    refine ⟨Set.univ, ?_, ?_⟩
    · simp [binarySourceCover]
    · simp
  have source_cover_univ : Set.univ ∈ binarySourceCover B := by
    simp [binarySourceCover]
  have target_univ : Set.univ ∈ targetPullback := by
    refine ⟨A, ?_, ?_⟩
    · simp [binaryTargetCover]
    · apply Set.eq_univ_of_forall
      intro x
      change A at x
      change (x : X) ∈ A
      exact x.property
  refine moduleCat_isPushout_of_ranges ix ia ib iy ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y hxy
    apply Subtype.ext
    exact singularChainComplex_map_injective ℝ innerToX
      Subtype.val_injective q hxy
  · intro x y hxy
    apply Subtype.ext
    exact singularChainComplex_map_injective ℝ (setSubtypeVal B)
      Subtype.val_injective q hxy
  · intro x y hxy
    apply Subtype.ext
    exact singularChainComplex_map_injective ℝ (setSubtypeVal A)
      Subtype.val_injective q hxy
  · intro x y hxy
    exact Subtype.ext hxy
  · ext x
    have hcomp :
        (singularChainComplex ℝ).map (binarySourcePair A B).hom ≫
            (singularChainComplex ℝ).map (setSubtypeVal B) =
          (singularChainComplex ℝ).map innerToX := by
      rw [← (singularChainComplex ℝ).map_comp]
      congr 1
    have hx := congrArg
      (fun F ↦ (F.f q).hom
        (x.1 : ((singularChainComplex ℝ).obj
          (TopCat.of (A ∩ B : Set X))).X q)) hcomp
    exact hx
  · ext x
    have hcomp :
        (singularChainComplex ℝ).map (binaryPairMap A B).left ≫
            (singularChainComplex ℝ).map (setSubtypeVal A) =
          (singularChainComplex ℝ).map innerToX := by
      rw [← (singularChainComplex ℝ).map_comp]
      congr 1
    have hx := congrArg
      (fun F ↦ (F.f q).hom
        (x.1 : ((singularChainComplex ℝ).obj
          (TopCat.of (A ∩ B : Set X))).X q)) hcomp
    exact hx
  · ext x
    rfl
  · ext x
    rfl
  · have hix :
        LinearMap.range ix.hom = subsetSubmodule ℝ X (A ∩ B) q := by
      change LinearMap.range
        ((((singularChainComplex ℝ).map (setSubtypeVal (A ∩ B))).f q).hom.domRestrict
          (boundedBySubmodule ℝ sourcePullback q)) = _
      exact range_singularChainComplex_map_subtypeVal ℝ (A ∩ B)
        sourcePullback source_univ q
    have hia :
        LinearMap.range ia.hom = subsetSubmodule ℝ X B q := by
      change LinearMap.range
        ((((singularChainComplex ℝ).map (setSubtypeVal B)).f q).hom.domRestrict
          (boundedBySubmodule ℝ (binarySourceCover B) q)) = _
      exact range_singularChainComplex_map_subtypeVal ℝ B
        (binarySourceCover B) source_cover_univ q
    have hib :
        LinearMap.range ib.hom = subsetSubmodule ℝ X A q := by
      change LinearMap.range
        ((((singularChainComplex ℝ).map (setSubtypeVal A)).f q).hom.domRestrict
          (boundedBySubmodule ℝ targetPullback q)) = _
      exact range_singularChainComplex_map_subtypeVal ℝ A targetPullback target_univ q
    calc
      LinearMap.range ix.hom = subsetSubmodule ℝ X (A ∩ B) q := hix
      _ = subsetSubmodule ℝ X B q ⊓ subsetSubmodule ℝ X A q := by
        rw [subsetSubmodule_inter ℝ A B q, inf_comm]
      _ = LinearMap.range ia.hom ⊓ LinearMap.range ib.hom :=
        congrArg₂ (· ⊓ ·) hia.symm hib.symm
  · have hia :
        LinearMap.range ia.hom = subsetSubmodule ℝ X B q := by
      change LinearMap.range
        ((((singularChainComplex ℝ).map (setSubtypeVal B)).f q).hom.domRestrict
          (boundedBySubmodule ℝ (binarySourceCover B) q)) = _
      exact range_singularChainComplex_map_subtypeVal ℝ B
        (binarySourceCover B) source_cover_univ q
    have hib :
        LinearMap.range ib.hom = subsetSubmodule ℝ X A q := by
      change LinearMap.range
        ((((singularChainComplex ℝ).map (setSubtypeVal A)).f q).hom.domRestrict
          (boundedBySubmodule ℝ targetPullback q)) = _
      exact range_singularChainComplex_map_subtypeVal ℝ A targetPullback target_univ q
    have hiy :
        LinearMap.range iy.hom = boundedBySubmodule ℝ (binaryTargetCover A B) q := by
      simpa [iy] using
        range_boundedBySubcomplexInclusion (X := TopCat.of X)
          ℝ (binaryTargetCover A B) q
    let coverB : Set (Set X) := {B}
    let coverA : Set (Set X) := {A}
    have hcover : binaryTargetCover A B = coverB ∪ coverA := by
      ext s
      simp [binaryTargetCover, coverA, coverB]
    calc
      LinearMap.range iy.hom = boundedBySubmodule ℝ (binaryTargetCover A B) q := hiy
      _ = boundedBySubmodule ℝ coverB q ⊔ boundedBySubmodule ℝ coverA q := by
        rw [hcover]
        exact (boundedBySubmodule_sup (X := TopCat.of X) ℝ coverB coverA q).symm
      _ = subsetSubmodule ℝ X B q ⊔ subsetSubmodule ℝ X A q := by
        rfl
      _ = LinearMap.range ia.hom ⊔ LinearMap.range ib.hom :=
        congrArg₂ (· ⊔ ·) hia.symm hib.symm

private lemma binaryUnderCoverSquare_isPushout
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    IsPushout
      (binarySourceUnderCoverInclusion A B)
      (binaryUnderCoverLeftMap A B)
      (binaryUnderCoverRightMap A B)
      (binaryTargetUnderCoverInclusion A B) :=
  homologicalComplex_isPushout_of_components _ _ _ _
    (binaryUnderCoverSquare_isPushout_degree A B)

/-- The map between the two cover-relative chain complexes in binary-cover excision. -/
def binaryUnderMap {X : Type} [TopologicalSpace X] (A B : Set X) :=
  singularChainComplexOfPairUnderCoverMap ℝ (binaryPairMap A B)
    (binarySourceCover B) (binaryTargetCover A B) (binaryCoverRefinement A B)

/-- The source comparison from cover-relative to ordinary relative chains. -/
def binarySourceComparison {X : Type} [TopologicalSpace X] (A B : Set X) :=
  singularChainComplexOfPairUnderCoverComparison ℝ
    (binarySourcePair A B) (binarySourceCover B)

/-- The target comparison from cover-relative to ordinary relative chains. -/
def binaryTargetComparison {X : Type} [TopologicalSpace X] (A B : Set X) :=
  singularChainComplexOfPairUnderCoverComparison ℝ
    (binaryTargetPair A) (binaryTargetCover A B)

lemma binarySourceComparison_quasiIso
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    QuasiIso (binarySourceComparison A B) := by
  apply singularChainComplexOfPairUnderCoverComparison_quasiIso_of_openCover
  · exact Set.inclusion_injective Set.inter_subset_right
  · intro s hs
    change s ∈ ({Set.univ} : Set (Set B)) at hs
    have hs' : s = Set.univ := Set.mem_singleton_iff.mp hs
    subst s
    exact isOpen_univ
  · change ⋃₀ ({Set.univ} : Set (Set B)) = Set.univ
    rw [Set.sUnion_singleton]

lemma binaryTargetComparison_quasiIso
    {X : Type} [TopologicalSpace X] {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = Set.univ) :
    QuasiIso (binaryTargetComparison A B) := by
  apply singularChainComplexOfPairUnderCoverComparison_quasiIso_of_openCover
  · exact Subtype.val_injective
  · exact binaryTargetCover_isOpen hA hB
  · exact binaryTargetCover_covers hAB

lemma binaryUnderMap_comparison_naturality
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    binaryUnderMap A B ≫ binaryTargetComparison A B =
      binarySourceComparison A B ≫
        (singularChainComplexOfPair ℝ).map (binaryPairMap A B) := by
  exact singularChainComplexOfPairUnderCoverComparison_naturality
    ℝ (binaryPairMap A B) (binarySourceCover B) (binaryTargetCover A B)
      (binaryCoverRefinement A B)

lemma binaryUnderMap_isIso
    {X : Type} [TopologicalSpace X] (A B : Set X) :
    IsIso (binaryUnderMap A B) := by
  dsimp [binaryUnderMap, singularChainComplexOfPairUnderCoverMap]
  exact isIso_cokernel_map_of_isPushout (binaryUnderCoverSquare_isPushout A B)

/-- For an open binary cover `X = A ∪ B`, inclusion of pairs
`(B, A ∩ B) ⟶ (X, A)` is a quasi-isomorphism on concrete real singular chains. -/
lemma binaryPairMap_quasiIso
    {X : Type} [TopologicalSpace X] {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = Set.univ) :
    QuasiIso ((singularChainComplexOfPair ℝ).map (binaryPairMap A B)) := by
  letI : IsIso (binaryUnderMap A B) := binaryUnderMap_isIso A B
  letI : QuasiIso (binarySourceComparison A B) :=
    binarySourceComparison_quasiIso A B
  letI : QuasiIso (binaryTargetComparison A B) :=
    binaryTargetComparison_quasiIso hA hB hAB
  haveI : QuasiIso
      (binarySourceComparison A B ≫
        (singularChainComplexOfPair ℝ).map (binaryPairMap A B)) := by
    rw [← binaryUnderMap_comparison_naturality A B]
    infer_instance
  exact quasiIso_of_comp_left (binarySourceComparison A B)
    ((singularChainComplexOfPair ℝ).map (binaryPairMap A B))

/-! ## Closed-subset excision and the project relative complex -/

/-- The standard pair map `(X \ Z, A \ Z) ⟶ (X, A)`. -/
abbrev closedSubsetPairMap {X : Type} [TopologicalSpace X]
    (A Z : Set X) := binaryPairMap A Zᶜ

/-- Closed-subset excision for concrete real singular chains. Here `A` is open and contains the
closed subset `Z`; hence `{A, X \ Z}` is an open cover. -/
lemma closedSubsetPairMap_quasiIso {X : Type} [TopologicalSpace X]
    {A Z : Set X} (hA : IsOpen A) (hZ : IsClosed Z) (hZA : Z ⊆ A) :
    QuasiIso ((singularChainComplexOfPair ℝ).map (closedSubsetPairMap A Z)) := by
  apply binaryPairMap_quasiIso hA hZ.isOpen_compl
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ Z
  · exact Or.inl (hZA hx)
  · exact Or.inr hx

/-- The source pair `(B, A ∩ B)` as a `TopPair`. -/
noncomputable def binarySourceTopPair {X : Type} [TopologicalSpace X]
    (A B : Set X) : TopPair :=
  TopPair.of (binarySourcePair A B).hom
    (Topology.IsEmbedding.inclusion Set.inter_subset_right)

/-- The target pair `(X, A)` as a `TopPair`. -/
noncomputable def binaryTargetTopPair {X : Type} [TopologicalSpace X]
    (A : Set X) : TopPair :=
  TopPair.of (binaryTargetPair A).hom Topology.IsEmbedding.subtypeVal

/-- The binary-cover inclusion as a map of `TopPair`s. -/
noncomputable def binaryTopPairMap {X : Type} [TopologicalSpace X]
    (A B : Set X) : binarySourceTopPair A B ⟶ binaryTargetTopPair A :=
  TopPair.ofHom (binaryPairMap A B).right (binaryPairMap A B).left
    (binaryPairMap A B).w

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Open binary-cover excision for the relative singular homology objects used by the Morse
development. -/
noncomputable def binaryRelativeHomologyIso
    {X : Type} [TopologicalSpace X] {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = Set.univ) (n : ℕ) :
    RelativeSingularHomology (binarySourceTopPair A B) n ≅
      RelativeSingularHomology (binaryTargetTopPair A) n := by
  letI : QuasiIso ((singularChainComplexOfPair ℝ).map (binaryPairMap A B)) :=
    binaryPairMap_quasiIso hA hB hAB
  exact ((HomologicalComplex.homologyFunctor (ModuleCat ℝ)
      (ComplexShape.down ℕ) n).mapIso
        (relativeSingularChainComplexIso (binarySourceTopPair A B))) ≪≫
    asIso (HomologicalComplex.homologyMap
      ((singularChainComplexOfPair ℝ).map (binaryPairMap A B)) n) ≪≫
    ((HomologicalComplex.homologyFunctor (ModuleCat ℝ)
      (ComplexShape.down ℕ) n).mapIso
        (relativeSingularChainComplexIso (binaryTargetTopPair A))).symm

/-- Closed-subset excision for the relative singular homology objects used by the Morse
development. -/
noncomputable def closedSubsetRelativeHomologyIso
    {X : Type} [TopologicalSpace X] {A Z : Set X}
    (hA : IsOpen A) (hZ : IsClosed Z) (hZA : Z ⊆ A) (n : ℕ) :
    RelativeSingularHomology (binarySourceTopPair A Zᶜ) n ≅
      RelativeSingularHomology (binaryTargetTopPair A) n :=
  binaryRelativeHomologyIso hA hZ.isOpen_compl (by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ Z
    · exact Or.inl (hZA hx)
    · exact Or.inr hx) n

end

end Submission.SingularExcision
