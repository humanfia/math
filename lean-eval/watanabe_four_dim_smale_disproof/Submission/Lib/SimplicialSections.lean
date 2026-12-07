-- Adapted from: here:o034
import Mathlib

/-! # Simplicial families of sections and their normalized vertical chains -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial

namespace Submission.Lib.SimplicialSections

noncomputable section

abbrev vertex {n : ℕ} (i : Fin (n+1)) : Δ[0] ⟶ (Δ[n] : SSet.{0}) :=
  SSet.stdSimplex.map (SimplexCategory.const _ _ i)

theorem endpoint_anodyne (i : Fin 2) : anodyneExtensions (vertex i) := by
  let j : Δ[0] ⟶ (horn 1 i : SSet) :=
    Subcomplex.lift (vertex i) (by
      rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
      apply (mem_horn_iff_notMem_range _ _).2
      obtain ⟨k, hk⟩ := exists_ne i
      exact ⟨k, hk, fun ⟨_, h⟩ ↦ hk h.symm⟩)
  have hj : IsIso j := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro ⟨⟨m⟩⟩
    rw [isIso_iff_bijective]
    constructor
    · intro x y _
      apply SSet.stdSimplex.ext
      intro k
      exact Fin.ext (by omega) 
    · intro s
      refine ⟨SSet.stdSimplex.const 0 0 _, Subtype.ext (SSet.stdSimplex.ext _ _ fun k ↦ ?_)⟩
      obtain ⟨l, hli, hl⟩ := (mem_horn_iff_notMem_range s.val i).1 s.property
      have h : s.val k ≠ l := fun h ↦ hl ⟨k, h⟩
      change i = s.val k
      omega
  exact anodyneExtensions.comp_mem j (horn 1 i).ι (.of_isIso _) (.horn_ι i)

/-- Collapse the upper face of the prism to the last vertex of the next simplex. -/
def prismQuot (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n+1] : SSet.{0}) where
  app | ⟨⟨m⟩⟩ => ↾fun (s,t) ↦ SSet.stdSimplex.objMk {
      toFun := fun j ↦ if t j = 0 then (s j).castSucc else Fin.last _
      monotone' := by
        intro a b h
        have ht := (SSet.stdSimplex.asOrderHom t).monotone h
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact Fin.castSucc_le_castSucc_iff.2 ((SSet.stdSimplex.asOrderHom s).monotone h)
        · exact Fin.le_last _
        · exact False.elim (h₁ (le_antisymm (ht.trans_eq h₂) (Fin.zero_le _)))
        · rfl }
  naturality _ _ _ := rfl

def prismBase (n : ℕ) : ⦋n+1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun j ↦ ⟨min j.val n, by change min _ n < n+1; omega⟩,
    fun _ _ h ↦ min_le_min_right n h⟩

def prismHeight (n : ℕ) : ⦋n+1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun j ↦ if j = Fin.last _ then 1 else 0, by
    intro a b h
    dsimp only
    split_ifs with ha hb hb
    · rfl
    · exact False.elim (hb (le_antisymm (Fin.le_last _) (ha ▸ h)))
    all_goals exact Fin.zero_le _⟩

def prismSection (n : ℕ) : (Δ[n+1] : SSet.{0}) ⟶ Δ[n] ⊗ Δ[1] :=
  lift (SSet.stdSimplex.map (prismBase n)) (SSet.stdSimplex.map (prismHeight n))

theorem prismSection_quot (n : ℕ) : prismSection n ≫ prismQuot n = 𝟙 _ := by
  ext ⟨⟨m⟩⟩ s j : 5
  change (if (if s j = Fin.last _ then (1 : Fin 2) else 0) = 0 then
    (⟨min (s j).val n, _⟩ : Fin (n+1)).castSucc else Fin.last _) = s j
  by_cases h : s j = Fin.last _
  · simp [h]
  · simp only [h, ite_false, ite_true]
    apply Fin.ext
    have := (Fin.lt_last_iff_ne_last (a := s j)).2 h
    exact min_eq_left (by simpa using! Nat.le_of_lt_succ this)

theorem vertex_anodyne {n : ℕ} (i : Fin (n+1)) : anodyneExtensions (vertex i) := by
  induction n with
  | zero =>
    have h : vertex i = 𝟙 _ := SSet.stdSimplex.ext₀
    rw [h]
    exact .of_isIso _
  | succ n ih =>
    let a := (prismBase n).toOrderHom i
    let t := (prismHeight n).toOrderHom i
    let v : Δ[0] ⟶ Δ[n] ⊗ Δ[1] := vertex a ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm t))
    have hv : anodyneExtensions v := by
      apply anodyneExtensions.comp_mem _ _ (ih a)
      let e : Δ[n] ≅ Δ[n] ⊗ Δ[0] :=
        { hom := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
          inv := fst _ _
          inv_hom_id := by ext; rfl }
      have he : IsIso e.hom := e.isIso_hom
      exact anodyneExtensions.comp_mem e.hom _ (anodyneExtensions.of_isIso e.hom)
        ((endpoint_anodyne t).whiskerLeft Δ[n])
    have h : vertex i ≫ prismSection n = v := by rfl
    intro E B p hp
    have hl := hv p hp
    constructor
    intro f g sq
    have sq' : CommSq f v p (prismQuot n ≫ g) := by
      constructor
      rw [sq.w, ← h, Category.assoc, ← Category.assoc (prismSection n), prismSection_quot,
        Category.id_comp]
    exact ⟨⟨{ l := prismSection n ≫ sq'.lift
              fac_left := by rw [← Category.assoc, h, sq'.fac_left]
              fac_right := by rw [Category.assoc, sq'.fac_right, ← Category.assoc,
                prismSection_quot, Category.id_comp] }⟩⟩

variable {A A' A'' B E K L : SSet.{0}} (p : E ⟶ B)

/-- Families of sections above a fixed map, parametrized by a standard simplex. -/
def sections (s : A ⟶ B) : SSet.{0} where
  obj d := { f : A ⊗ SSet.stdSimplex.obj d.unop ⟶ E // f ≫ p = fst _ _ ≫ s }
  map {d e} θ := ↾fun f ↦ ⟨A ◁ SSet.stdSimplex.map θ.unop ≫ f.val, by
    rw [Category.assoc, f.property]
    rfl⟩
  map_id _ := by ext f : 3; apply Subtype.ext; simp
  map_comp _ _ := by ext f : 3; apply Subtype.ext; simp

abbrev SectionFamily (s : A ⟶ B) (K : SSet.{0}) :=
  { f : A ⊗ K ⟶ E // f ≫ p = fst _ _ ≫ s }

def restrictSections {s : A ⟶ B} {s' : A' ⟶ B}
    (i : A' ⟶ A) (h : i ≫ s = s') : sections p s ⟶ sections p s' where
  app d := ↾fun f ↦ ⟨i ▷ _ ≫ f.val, by
    rw [Category.assoc, f.property, ← h]
    rfl⟩
  naturality _ _ _ := rfl

def sectionCurry (s : A ⟶ B) (f : SectionFamily p s K) : K ⟶ sections p s where
  app d := ↾fun k ↦ ⟨A ◁ SSet.yonedaEquiv.symm k ≫ f.val, by
    rw [Category.assoc, f.property]; rfl⟩
  naturality d e θ := by
    ext k : 3
    apply Subtype.ext
    change (A ◁ SSet.yonedaEquiv.symm (K.map θ k)) ≫ f.val = _
    have h : SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm k =
        SSet.yonedaEquiv.symm (K.map θ k) := by
      exact SSet.yonedaEquiv_symm_naturality_left _ _
    rw [← h, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rfl

def sectionUncurry (s : A ⟶ B) (g : K ⟶ sections p s) : SectionFamily p s K := by
  let f : A ⊗ K ⟶ E := {
    app d := ↾fun (a,k) ↦ ((g.app d k).val.app d (a, SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)))
    naturality d e θ := by
      ext z : 3
      obtain ⟨a,k⟩ := z
      have h := congrArg Subtype.val (g.naturality_apply θ k)
      change (g.app e (K.map θ k)).val.app e (_, _) = E.map θ _
      rw [h]
      have w := NatTrans.naturality_apply (g.app d k).val θ
        (show (A ⊗ SSet.stdSimplex.obj d.unop).obj d from (a, SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      convert w using 1
      change (g.app d k).val.app e (_, SSet.stdSimplex.objEquiv.symm (𝟙 _ ≫ θ.unop)) =
        (g.app d k).val.app e (_, SSet.stdSimplex.objEquiv.symm (θ.unop ≫ 𝟙 _))
      simp
      rfl }
  exact ⟨f, by
    ext d z : 4
    obtain ⟨a,k⟩ := z
    exact congr($( (g.app d k).property ).app d (a, SSet.stdSimplex.objEquiv.symm (𝟙 _)))⟩

theorem uncurry_curry (s : A ⟶ B) (f : SectionFamily p s K) :
    sectionUncurry p s (sectionCurry p s f) = f := by
  apply Subtype.ext
  ext d z : 4
  obtain ⟨a,k⟩ := z
  change f.val.app d (a,K.map (𝟙 d) k) = _
  rw [Functor.map_id_apply]
  rfl

theorem curry_uncurry (s : A ⟶ B) (g : K ⟶ sections p s) :
    sectionCurry p s (sectionUncurry p s g) = g := by
  ext d k : 4
  apply Subtype.ext
  ext e z : 4
  obtain ⟨a,t⟩ := z
  let θ := (SSet.stdSimplex.objEquiv t).op
  change (g.app e (K.map θ k)).val.app e (a,_) = _
  rw [show (g.app e (K.map θ k)).val = _ from congrArg Subtype.val (g.naturality_apply θ k)]
  change (g.app d k).val.app e (a, SSet.stdSimplex.objEquiv.symm (𝟙 _ ≫ SSet.stdSimplex.objEquiv t)) = _
  rw [Category.id_comp, Equiv.symm_apply_apply]
  rfl

theorem uncurry_precomp (s : A ⟶ B) (u : L ⟶ K) (g : K ⟶ sections p s) :
    (sectionUncurry p s (u ≫ g)).val = A ◁ u ≫ (sectionUncurry p s g).val := rfl

theorem uncurry_restrict {s : A ⟶ B} {s' : A' ⟶ B}
    (i : A' ⟶ A) (hi : i ≫ s = s') (g : K ⟶ sections p s) :
    (sectionUncurry p s' (g ≫ restrictSections p i hi)).val =
      i ▷ K ≫ (sectionUncurry p s g).val := rfl

/-- Restriction along an anodyne map lifts against every monomorphism of parameters. -/
theorem restrictSections_rlp (hp : modelCategoryQuillen.J.rlp p)
    {s : A ⟶ B} {s' : A' ⟶ B} (i : A' ⟶ A) (hi : i ≫ s = s') (ha : anodyneExtensions i) :
    (MorphismProperty.monomorphisms _).rlp (restrictSections p i hi) := by
  intro K L j hj
  have : Mono j := hj
  constructor
  intro t b sq
  let t' := sectionUncurry p s t
  let b' := sectionUncurry p s' b
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor _) i j
  have w : i ▷ K ≫ t'.val = A' ◁ j ≫ b'.val :=
    congrArg (fun f ↦ (sectionUncurry p s' f).val) sq.w
  let g := po.isPushout.desc t'.val b'.val w
  have := (anodyneExtensions_pushoutObjObjι' po ha) p hp
  have sq' : CommSq g po.ι p (fst _ _ ≫ s) := by
    constructor
    apply po.hom_ext
    · rw [← Category.assoc, po.isPushout.inl_desc, t'.property, ← Category.assoc, po.inl_ι]
      rfl
    · rw [← Category.assoc, po.isPushout.inr_desc, b'.property, ← Category.assoc, po.inr_ι, ← hi]
      rfl
  let l := sectionCurry p s (⟨sq'.lift, sq'.fac_right⟩ : SectionFamily p s L)
  have inj (s : A' ⟶ B) : Function.Injective (sectionUncurry (K := L) p s) :=
    Function.LeftInverse.injective (curry_uncurry p s)
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply Function.LeftInverse.injective (curry_uncurry p s)
    apply Subtype.ext
    rw [uncurry_precomp, show sectionUncurry p s l = _ from uncurry_curry p s _]
    change _ ≫ sq'.lift = t'.val
    rw [← show po.inl ≫ po.ι = A ◁ j from po.inl_ι, Category.assoc, sq'.fac_left]
    exact po.isPushout.inl_desc ..
  · apply inj s'
    apply Subtype.ext
    rw [uncurry_restrict, show sectionUncurry p s l = _ from uncurry_curry p s _]
    change _ ≫ sq'.lift = b'.val
    rw [← show po.inr ≫ po.ι = i ▷ L from po.inr_ι, Category.assoc, sq'.fac_left]
    exact po.isPushout.inr_desc ..

end
end Submission.Lib.SimplicialSections

namespace Submission.Lib.SimplicialSections

noncomputable section

variable {E B : SSet.{0}} (p : E ⟶ B)

/-- Restrict sections along a simplicial operator in the base. -/
def sectionDiagram : B.Elements ⥤ SSet.{0} where
  obj x := sections p (SSet.yonedaEquiv.symm x.val)
  map {x y} f := restrictSections p (SSet.stdSimplex.map f.hom.unop) (by
    exact (SSet.yonedaEquiv_symm_naturality_left f.hom.unop x.val).trans (congrArg SSet.yonedaEquiv.symm f.map_val))
  map_id x := by
    ext d s : 4
    apply Subtype.ext
    change SSet.stdSimplex.map (𝟙 _) ▷ _ ≫ s.val = _
    simp
  map_comp {x y z} f g := by
    ext d s : 4
    apply Subtype.ext
    change SSet.stdSimplex.map (g.hom.unop ≫ f.hom.unop) ▷ _ ≫ s.val = _
    simp [MonoidalCategory.comp_whiskerRight, restrictSections]; rfl

/-- A horizontal base simplex together with a vertically parametrized lift. -/
@[ext]
structure FamilySimplex (d v : SimplexCategoryᵒᵖ) where
  base : B.obj d
  family : SSet.stdSimplex.obj d.unop ⊗ SSet.stdSimplex.obj v.unop ⟶ E
  comm : family ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm base

def verticalColumn (d : SimplexCategoryᵒᵖ) : SSet.{0} where
  obj v := FamilySimplex p d v
  map {v w} θ := ↾fun s ↦ {
    base := s.base
    family := _ ◁ SSet.stdSimplex.map θ.unop ≫ s.family
    comm := by rw [Category.assoc, s.comm]; rfl }
  map_id _ := by ext s : 3; apply FamilySimplex.ext <;> simp
  map_comp _ _ := by ext s : 3; apply FamilySimplex.ext <;> simp

def restrictColumn {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) : verticalColumn p d ⟶ verticalColumn p e where
  app v := ↾fun s ↦ {
    base := B.map θ s.base
    family := SSet.stdSimplex.map θ.unop ▷ _ ≫ s.family
    comm := by rw [Category.assoc, s.comm]
               exact (fst _ _) ≫= SSet.yonedaEquiv_symm_naturality_left θ.unop s.base }
  naturality _ _ _ := rfl

/-- The first index is a simplex of the base and the second is the family parameter. -/
def sectionBicomplexSet : SimplicialObject SSet.{0} where
  obj := verticalColumn p
  map := restrictColumn p
  map_id _ := by ext v s : 4; apply FamilySimplex.ext <;> simp [restrictColumn] <;> rfl
  map_comp _ _ := by
    ext v s : 4
    apply FamilySimplex.ext <;> simp [restrictColumn, MonoidalCategory.comp_whiskerRight] <;> rfl

abbrev ModZ := ModuleCat.{0} ℤ

abbrev freeChains (X : SSet.{0}) (M : ModZ) : SimplicialObject ModZ := X ⋙ sigmaConst.obj M

/-- Normalize the family parameter. Each chain group retains its horizontal simplicial structure. -/
def verticalComplex : ChainComplex (SimplicialObject ModZ) ℕ :=
  (AlgebraicTopology.normalizedMooreComplex _).obj
    ((sectionBicomplexSet p).flip ⋙ (SimplicialObject.whiskering _ _).obj
      (sigmaConst.obj (ModuleCat.of ℤ ℤ)))

/-- Homology in the base-simplex direction. -/
abbrev horizontalHomology (X : SimplicialObject ModZ) (i : ℕ) : ModZ :=
  ((AlgebraicTopology.alternatingFaceMapComplex _).obj X).homology i

end
end Submission.Lib.SimplicialSections
