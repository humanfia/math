-- Adapted from: here:o015
import Submission.Lib.SimplicialConnectedCover

/-! # Lifting a horn map through a fibration surjective on vertices -/

open CategoryTheory Opposite SSet HomotopicalAlgebra
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace Submission.Lib.KanPostnikovSection

universe u

noncomputable section

/-- Include a simplicial set in its cylinder at one of the two endpoints. -/
def cylinderEnd (Z : SSet.{u}) (i : Fin 2) : Z ⟶ Z ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))

private theorem intervalHorn_constant {i : Fin 2} {m : ℕ}
    (s : (horn.{u} 1 i).obj (op ⦋m⦌)) (j : Fin (m+1)) : s.val j = i := by
  obtain ⟨l, hli, hl⟩ := (mem_horn_iff_notMem_range s.val i).mp s.property
  have hsj : s.val j ≠ l := fun h ↦ hl ⟨j, h⟩
  omega

private theorem intervalHorn_whisker (Z : SSet.{u}) (i : Fin 2) :
    Z ◁ (horn 1 i).ι = fst _ _ ≫ cylinderEnd Z i := by
  apply NatTrans.ext
  funext ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨s, t⟩
  change (s, t.val) = (s, _)
  apply Prod.ext
  · rfl
  apply SSet.stdSimplex.ext
  exact intervalHorn_constant t

/-- A lift given on an endpoint extends over a homotopy. -/
theorem liftCylinder {Z E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (b : Z ⊗ Δ[1] ⟶ B) (i : Fin 2) (g : Z ⟶ E) (hg : g ≫ p = cylinderEnd Z i ≫ b) :
    ∃ t : Z ⊗ Δ[1] ⟶ E, t ≫ p = b := by
  have : HasLiftingProperty (Z ◁ (horn 1 i).ι) p :=
    ((anodyneExtensions.horn_ι i).whiskerLeft Z) p (by rwa [← HomotopicalAlgebra.fibration_iff])
  have sq : CommSq (fst _ _ ≫ g) (Z ◁ (horn 1 i).ι) p b :=
    ⟨by rw [intervalHorn_whisker, Category.assoc, Category.assoc, hg]⟩
  exact ⟨sq.lift, sq.fac_right⟩

variable {n : ℕ} (i : Fin (n+2))

private def moveVertex (f g : Fin (n+2) →o Fin (n+2)) (hfg : f ≤ g) {m : ℕ}
    (s : (Δ[n+1] : SSet.{u}) _⦋m⦌) (t : (Δ[1] : SSet.{u}) _⦋m⦌) :
    (Δ[n+1] : SSet.{u}) _⦋m⦌ :=
  stdSimplex.objMk {
    toFun j := if t j = 0 then f (s j) else g (s j)
    monotone' := by
      intro a b hab
      have hs := (stdSimplex.asOrderHom s).monotone hab
      have ht := (stdSimplex.asOrderHom t).monotone hab
      dsimp only
      split_ifs with h₁ h₂ h₂
      · exact f.monotone hs
      · exact (f.monotone hs).trans (hfg _)
      · exact False.elim (h₁ (le_antisymm (ht.trans_eq h₂) (Fin.zero_le _)))
      · exact g.monotone hs }

private def hornDeform (f g : Fin (n+2) →o Fin (n+2)) (hfg : f ≤ g)
    (hf : ∀ a, f a = a ∨ f a = i) (hg : ∀ a, g a = a ∨ g a = i) :
    (horn.{u} (n+1) i).toSSet ⊗ Δ[1] ⟶ (horn (n+1) i).toSSet where
  app | ⟨⟨m⟩⟩ => ↾fun ⟨s, t⟩ ↦ ⟨moveVertex f g hfg s.val t, by
    obtain ⟨l, hli, hl⟩ := (mem_horn_iff_notMem_range s.val i).mp s.property
    apply (mem_horn_iff_notMem_range _ _).mpr
    refine ⟨l, hli, ?_⟩
    rintro ⟨a, ha⟩
    change (if t a = 0 then f (s.val a) else g (s.val a)) = l at ha
    have : f (s.val a) = s.val a ∨ f (s.val a) = i := hf _
    have : g (s.val a) = s.val a ∨ g (s.val a) = i := hg _
    split_ifs at ha <;> grind⟩
  naturality _ _ _ := rfl

private def raiseToApex : Fin (n+2) →o Fin (n+2) where
  toFun a := max a i
  monotone' _ _ hab := max_le_max_right i hab

private lemma raiseToApex_eq (a : Fin (n+2)) : raiseToApex i a = a ∨ raiseToApex i a = i :=
  (le_total i a).imp max_eq_left max_eq_right

private def fromIdentity :=
  hornDeform.{u} i (OrderHom.id) (raiseToApex i) (fun _ ↦ le_max_left ..)
    (fun _ ↦ Or.inl rfl) (raiseToApex_eq i)

private def fromApex :=
  hornDeform.{u} i (OrderHom.const _ i) (raiseToApex i) (fun _ ↦ le_max_right ..)
    (fun _ ↦ Or.inr rfl) (raiseToApex_eq i)

/-- The common vertex of all the maximal faces of a horn. -/
def hornApex : (horn.{u} (n+1) i).toSSet _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, (mem_horn_iff_notMem_range _ _).mpr (by
    obtain ⟨l, hl⟩ := exists_ne i
    exact ⟨l, hl, fun ⟨_, h⟩ ↦ hl h.symm⟩)⟩

private theorem fromIdentity_zero : cylinderEnd _ 0 ≫ fromIdentity.{u} i = 𝟙 _ := by
  ext ⟨⟨m⟩⟩ : 3
  funext s
  exact Subtype.ext (SSet.stdSimplex.ext _ _ fun _ ↦ rfl)

private theorem fromApex_zero : cylinderEnd _ 0 ≫ fromApex.{u} i = SSet.const (hornApex i) := by
  ext ⟨⟨m⟩⟩ : 3
  funext s
  exact Subtype.ext (SSet.stdSimplex.ext _ _ fun _ ↦ rfl)

private theorem fromIdentity_one : cylinderEnd _ 1 ≫ fromIdentity.{u} i =
    cylinderEnd _ 1 ≫ fromApex i := by
  ext ⟨⟨m⟩⟩ : 3
  funext s
  exact Subtype.ext (SSet.stdSimplex.ext _ _ fun _ ↦ rfl)

/-- A map from a horn lifts along a Kan fibration when its apex lifts. The
order homomorphism taking the maximum with the apex gives homotopies from both
the identity and the constant map to the same endomorphism of the horn. -/
theorem liftHornMap {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (a : (horn (n+1) i).toSSet ⟶ B) (v : E _⦋0⦌) (hv : p.app _ v = a.app _ (hornApex i)) :
    ∃ g : (horn (n+1) i).toSSet ⟶ E, g ≫ p = a := by
  have h₀ : SSet.const v ≫ p = cylinderEnd _ 0 ≫ (fromApex i ≫ a) := by
    rw [← Category.assoc, fromApex_zero, const_comp, const_comp, hv]
  obtain ⟨l, hl⟩ := liftCylinder p _ 0 _ h₀
  have h₁ : (cylinderEnd _ 1 ≫ l) ≫ p = cylinderEnd _ 1 ≫ (fromIdentity i ≫ a) := by
    rw [Category.assoc, hl, ← Category.assoc, ← Category.assoc, fromIdentity_one]
  obtain ⟨r, hr⟩ := liftCylinder p _ 1 _ h₁
  exact ⟨cylinderEnd _ 0 ≫ r, by rw [Category.assoc, hr, ← Category.assoc, fromIdentity_zero,
    Category.id_comp]⟩

/-- The base of a Kan fibration surjective on vertices is Kan if the total space is Kan. -/
theorem kanComplex_of_fibration_surjective_vertices {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    [KanComplex E] (h : Function.Surjective (p.app (op ⦋0⦌))) : KanComplex B := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨v, hv⟩ := h (hf.desc.app _ (hornApex i))
  obtain ⟨a, ha⟩ := liftHornMap i p hf.desc v hv
  obtain ⟨b, hb⟩ := KanComplex.hornFilling a
  refine ⟨b ≫ p, fun j hj ↦ ?_⟩
  rw [← horn.ι_ι i j hj, Category.assoc, ← Category.assoc (horn _ _).ι b p,
    ← hb, ha, hf.ι_desc]

end
end Submission.Lib.KanPostnikovSection


/-! # The simplicial quotient by agreement on the low-dimensional faces -/

open CategoryTheory Opposite SSet HomotopicalAlgebra
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen
open Submission.Lib.SimplicialConnectedCover

namespace Submission.Lib.KanPostnikovSection

universe u

variable (K : SSet.{u}) (k : ℕ)

/-- Two simplices are equivalent when every restriction in degree at most `k` agrees. -/
def skeletonSetoid (d : SimplexCategoryᵒᵖ) : Setoid (K.obj d) where
  r a b := ∀ m, m ≤ k → ∀ θ : d ⟶ op ⦋m⦌, K.map θ a = K.map θ b
  iseqv := ⟨fun _ _ _ _ ↦ rfl, fun h _ hm θ ↦ (h _ hm θ).symm,
    fun h₁ h₂ _ hm θ ↦ (h₁ _ hm θ).trans (h₂ _ hm θ)⟩

/-- The image of `K` in its `k`-coskeleton, presented by its simplexwise quotients. -/
def skeletonQuot : SSet.{u} where
  obj d := Quotient (skeletonSetoid K k d)
  map {d e} θ := ↾(Quotient.map (K.map θ) fun {a b} h m hm φ ↦ by
    simpa only [Functor.map_comp_apply] using h m hm (θ ≫ φ))
  map_id d := by
    ext a
    induction a using Quotient.inductionOn with
    | _ s => exact congrArg (Quotient.mk _) (K.map_id_apply d s)
  map_comp f g := by
    ext a
    induction a using Quotient.inductionOn with
    | _ s => exact congrArg (Quotient.mk _) (K.map_comp_apply f g s)

/-- The quotient projection. -/
def skeletonProj : K ⟶ skeletonQuot K k where
  app _ := ↾(Quotient.mk _)
  naturality _ _ _ := rfl

theorem skeletonProj_surjective (d : SimplexCategoryᵒᵖ) :
    Function.Surjective ((skeletonProj K k).app d) := Quotient.mk_surjective

theorem skeletonProj_eq_iff {d : SimplexCategoryᵒᵖ} (a b : K.obj d) :
    (skeletonProj K k).app d a = (skeletonProj K k).app d b ↔
      ∀ m, m ≤ k → ∀ θ : d ⟶ op ⦋m⦌, K.map θ a = K.map θ b := Quotient.eq

theorem skeletonProj_injective {m : ℕ} (hm : m ≤ k) :
    Function.Injective ((skeletonProj K k).app (op ⦋m⦌)) := fun {a b} h ↦ by
  simpa using (skeletonProj_eq_iff K k _ _).mp h m hm (𝟙 _)

theorem mem_cover_iff_skeletonProj_eq (v : K _⦋0⦌) {d : SimplexCategoryᵒᵖ} (a : K.obj d) :
    a ∈ (connectedCover v k).obj d ↔ (skeletonProj K k).app _ a =
      atVertex ((skeletonProj K k).app _ v) d := by
  change _ ↔ (skeletonProj K k).app d a = (skeletonProj K k).app d (atVertex v d)
  rw [skeletonProj_eq_iff]
  constructor <;> intro h m hm θ
  · exact (h m hm θ).trans (map_atVertex v θ).symm
  · exact (h m hm θ).trans (map_atVertex v θ)

/-- The fiber over a constant vertex is precisely the subcomplex with constant `k`-skeleton. -/
theorem skeletonProj_fiber (v : K _⦋0⦌) :
    (Subcomplex.ofSimplex ((skeletonProj K k).app _ v)).preimage (skeletonProj K k) =
      connectedCover v k := by
  ext d a
  change (skeletonProj K k).app _ a ∈ (Subcomplex.ofSimplex _).obj _ ↔ _
  rw [Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, h⟩ m hm θ
    change (skeletonProj K k).app _ (K.map f.op v) = (skeletonProj K k).app _ a at h
    have he := (skeletonProj_eq_iff K k _ _).mp h.symm m hm θ
    rw [← Functor.map_comp_apply] at he
    exact he.trans (congrArg (fun γ ↦ K.map γ v) (Quiver.Hom.unop_inj (Subsingleton.elim ..)))
  · intro h
    refine ⟨d.unop.const ⦋0⦌ 0, (skeletonProj_eq_iff K k _ _).mpr ?_⟩
    intro m hm θ
    exact (map_atVertex v θ).trans (h m hm θ).symm

theorem skeletonQuot_isConnected [K.IsConnected] : (skeletonQuot K k).IsConnected := by
  let p := skeletonProj K k
  have surj : Function.Surjective (mapπ₀ p) := by
    intro y
    obtain ⟨v, rfl⟩ := π₀.mk_surjective y
    obtain ⟨w, rfl⟩ := skeletonProj_surjective K k _ v
    exact ⟨π₀.mk w, rfl⟩
  exact (isConnected_iff _).mpr ⟨surj.subsingleton, ⟨p.app _ (Classical.arbitrary _)⟩⟩

theorem skeletonQuot_ext {d : SimplexCategoryᵒᵖ} {a b : (skeletonQuot K k).obj d}
    (h : ∀ m, m ≤ k → ∀ θ : d ⟶ op ⦋m⦌,
      (skeletonQuot K k).map θ a = (skeletonQuot K k).map θ b) : a = b := by
  obtain ⟨a, rfl⟩ := skeletonProj_surjective K k _ a
  obtain ⟨b, rfl⟩ := skeletonProj_surjective K k _ b
  exact (skeletonProj_eq_iff K k _ _).mpr fun m hm θ ↦ skeletonProj_injective K k hm (h m hm θ)

private theorem skeletonQuot_map_ext {n : ℕ} {f g : Δ[n] ⟶ skeletonQuot K k}
    (h : ∀ m, m ≤ k → ∀ s : (Δ[n] : SSet) _⦋m⦌, f.app _ s = g.app _ s) : f = g := by
  apply yonedaEquiv.injective
  apply skeletonQuot_ext
  intro m hm θ
  have hf := f.naturality_apply θ (stdSimplex.objEquiv.symm (𝟙 _))
  have hg := g.naturality_apply θ (stdSimplex.objEquiv.symm (𝟙 _))
  exact hf.symm.trans ((h m hm _).trans hg)

/-- In degrees above `k` the boundary determines a simplex of the quotient. -/
theorem skeletonQuot_pointed_subsingleton {n : ℕ} (hn : k < n) (w : (skeletonQuot K k) _⦋0⦌) :
    Subsingleton ((skeletonQuot K k).PtSimplex n w) := by
  refine ⟨fun a b ↦ RelativeMorphism.ext (skeletonQuot_map_ext K k ?_)⟩
  intro m hm s
  have hs : s ∈ (SSet.boundary n).obj _ := by
    rw [boundary_obj_eq_univ m n (lt_of_le_of_lt hm hn)]
    trivial
  exact (a.map_eq_of_mem s hs).trans (b.map_eq_of_mem s hs).symm

private theorem skeletonProj_std_surjective {n : ℕ} (b : Δ[n] ⟶ skeletonQuot K k) :
    ∃ g : Δ[n] ⟶ K, g ≫ skeletonProj K k = b := by
  obtain ⟨s, hs⟩ := skeletonProj_surjective K k _ (yonedaEquiv b)
  exact ⟨yonedaEquiv.symm s, yonedaEquiv.injective (by simpa only [yonedaEquiv_comp,
    Equiv.apply_symm_apply] using hs)⟩

private theorem skeletonProj_std_injective {n : ℕ} (hn : n ≤ k) {f g : Δ[n] ⟶ K}
    (h : f ≫ skeletonProj K k = g ≫ skeletonProj K k) : f = g := by
  apply yonedaEquiv.injective
  apply skeletonProj_injective K k hn
  exact congrArg yonedaEquiv h

theorem skeletonQuot_classes_subsingleton {n : ℕ} (hn : k < n) (w : (skeletonQuot K k) _⦋0⦌) :
    Subsingleton (pointedClasses w n) := by
  have := skeletonQuot_pointed_subsingleton K k hn w
  exact inferInstanceAs (Subsingleton (Quot _))

/-- The canonical projection from a Kan complex has the horn lifting property.
In small degrees the faces are uniquely determined by the base simplex. In
larger degrees every low-dimensional restriction is already in the horn. -/
theorem skeletonProj_fibration [KanComplex K] : Fibration (skeletonProj K k) := by
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {t b} sq ↦ ?_⟩
  by_cases hn : n ≤ k
  · obtain ⟨g, hg⟩ := skeletonProj_std_surjective K k b
    refine ⟨⟨{ l := g, fac_right := hg, fac_left := ?_ }⟩⟩
    apply horn.hom_ext'
    intro j hj
    apply skeletonProj_std_injective K k hn
    simp only [Category.assoc, hg, sq.w]
  · obtain ⟨g, hg⟩ := KanComplex.hornFilling t
    refine ⟨⟨{ l := g, fac_left := hg.symm, fac_right := ?_ }⟩⟩
    apply skeletonQuot_map_ext
    intro m hm s
    have hs : s ∈ (horn (n+1) i).obj _ := by
      rw [horn_obj_eq_univ i m (by omega)]
      trivial
    have hh : (horn (n+1) i).ι ≫ (g ≫ skeletonProj K k) = (horn (n+1) i).ι ≫ b := by
      rw [← Category.assoc, ← hg, sq.w]
    exact congr($(hh).app _ ⟨s, hs⟩)

theorem skeletonQuot_kanComplex [KanComplex K] : KanComplex (skeletonQuot K k) := by
  have := skeletonProj_fibration K k
  exact kanComplex_of_fibration_surjective_vertices _ (skeletonProj_surjective K k _)

/-- All maps from a simplicial set of dimension at most `k` can be cancelled
against the projection, since every simplex is a degeneracy of a nondegenerate one. -/
private theorem skeletonProj_cancel {Z : SSet.{u}} (d : ℕ) (hd : d ≤ k) [Z.HasDimensionLE d]
    {f g : Z ⟶ K} (h : f ≫ skeletonProj K k = g ≫ skeletonProj K k) : f = g := by
  ext ⟨⟨m⟩⟩ : 3
  funext s
  obtain ⟨q, θ, _, a, rfl⟩ := Z.exists_nonDegenerate s
  have hq := (Z.dim_le_of_nonDegenerate a d).trans hd
  have he : f.app _ a.val = g.app _ a.val := skeletonProj_injective K k hq (congr($(h).app _ a.val))
  exact (f.naturality_apply θ.op a.val).trans ((congrArg (K.map θ.op) he).trans
    (g.naturality_apply θ.op a.val).symm)

/-- Postcomposition of a pointed simplex with the truncation projection. -/
private def projectPointed (v : K _⦋0⦌) {n : ℕ} (a : K.PtSimplex n v) :
    (skeletonQuot K k).PtSimplex n ((skeletonProj K k).app _ v) :=
  a.comp (RelativeMorphism.ofSimplex₀ (skeletonProj K k) v _ rfl) (by simp)

private theorem projectPointed_bijective (v : K _⦋0⦌) {n : ℕ} (hn : n ≤ k) :
    Function.Bijective (projectPointed K k v (n := n)) := by
  constructor
  · intro a b h
    exact RelativeMorphism.ext (skeletonProj_std_injective K k hn (congrArg RelativeMorphism.map h))
  · intro a
    obtain ⟨g, hg⟩ := skeletonProj_std_surjective K k a.map
    have : (SSet.boundary n : SSet.{u}).HasDimensionLE n :=
      (SSet.boundary n).toSSet.hasDimensionLT_of_le n (n+1)
    refine ⟨⟨g, skeletonProj_cancel K k n hn ?_⟩, RelativeMorphism.ext hg⟩
    rw [Category.assoc, hg, a.comm]
    simp

/-- A lift of the underlying homotopy has the prescribed endpoints and is
constant on the side. The side of the cylinder has dimension at most `n`. -/
private theorem liftProjectedHomotopy [KanComplex K] (v : K _⦋0⦌) {n : ℕ} (hn : n ≤ k)
    {a b : K.PtSimplex n v}
    (H : (projectPointed K k v a).Homotopy (projectPointed K k v b)) : Nonempty (a.Homotopy b) := by
  have := skeletonProj_fibration K k
  obtain ⟨t, ht⟩ := liftCylinder (skeletonProj K k) H.h 0 a.map H.h₀.symm
  have : ((SSet.boundary n : SSet.{u}) ⊗ Δ[1]).HasDimensionLE n :=
    hasDimensionLT_prod _ _ n 2 (n+1)
  refine ⟨{
    h := t
    h₀ := skeletonProj_std_injective K k hn ?_
    h₁ := skeletonProj_std_injective K k hn ?_
    rel := skeletonProj_cancel K k n hn ?_ }⟩
  · rw [Category.assoc, ht, H.h₀]
    rfl
  · rw [Category.assoc, ht, H.h₁]
    rfl
  · rw [Category.assoc, ht, H.rel]
    simp

/-- The truncation projection preserves the pointed homotopy classes in all
degrees at most `k`, for any Kan complex. -/
noncomputable def skeletonQuot_pointedClassesEquiv [KanComplex K] (v : K _⦋0⦌) {n : ℕ} (hn : n ≤ k) :
    pointedClasses v n ≃ pointedClasses ((skeletonProj K k).app _ v) n :=
  Quot.congr (Equiv.ofBijective _ (projectPointed_bijective K k v hn)) fun a b ↦ ⟨
    fun ⟨H⟩ ↦ ⟨H.postcomp (RelativeMorphism.ofSimplex₀ (skeletonProj K k) v _ rfl) (by simp)⟩,
    fun ⟨H⟩ ↦ liftProjectedHomotopy K k v hn H⟩

end Submission.Lib.KanPostnikovSection
