import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtaleEquality
import Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.GenericBlocks
import Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.GenericCover
namespace Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
namespace ClopenRelation
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace IsLocalRing
open Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open GenericCover
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
variable {X Y W : Scheme.{u}}
/-- Every nonempty open of a smooth cover contains a point above the
prescribed geometric generic point. -/
theorem point_in_open [IsIntegral Y] (v : W ⟶ Y) [UniversallyOpen v] [LocallyOfFiniteType v]
    {E : Type u} [Field E] [IsAlgClosed E] (i : Y.functionField ⟶ CommRingCat.of E)
    (U : W.Opens) [Nonempty U] :
    ∃ a : Spec (.of E) ⟶ W, a ≫ v = point i ∧ a (closedPoint E) ∈ U := by
  let f := U.ι ≫ v
  let j := point i
  have hr : IsOpen (Set.range f) := f.isOpenMap.isOpen_range
  let V : Y.Opens := ⟨Set.range f,hr⟩
  have : Nonempty V := ⟨⟨_, Set.mem_range_self (f := f) (Classical.choice ‹Nonempty U›)⟩⟩
  have h : j (closedPoint E) ∈ Set.range f := by
    change point i (closedPoint E) ∈ V
    rw [point_support i]
    exact mem_generic V
  let p := pullback.snd f j
  have hp : closedPoint E ∈ Set.range p := by rwa [Scheme.Pullback.range_snd]
  obtain ⟨x,hx⟩ := hp
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨z,_,hz⟩ := nonempty_inter_closedPoints (show (Set.univ : Set ↥(pullback f j)).Nonempty from
    ⟨x,trivial⟩) isClosed_univ.isLocallyClosed
  let b := pointOfClosedPoint p z hz ≫ pullback.fst f j
  have hb : b ≫ f = j := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp p z hz, Category.id_comp]
  exact ⟨b ≫ U.ι, (Category.assoc ..).trans hb, (b (closedPoint E)).property⟩
/-- A clopen locus in an open family of finite type is determined by its
geometric generic fiber. -/
theorem clopen_ext [IsIntegral Y] (v : W ⟶ Y) [UniversallyOpen v] [LocallyOfFiniteType v]
    {E : Type u} [Field E] [IsAlgClosed E] (i : Y.functionField ⟶ CommRingCat.of E)
    {S T : Set W} (hS : IsClopen S) (hT : IsClopen T)
    (h : ∀ a : Spec (.of E) ⟶ W, a ≫ v = point i → (a (closedPoint E) ∈ S ↔ a (closedPoint E) ∈ T)) :
    S = T := by
  have sub (A B : Set W) (ha : IsOpen A) (hb : IsClosed B)
      (hc : ∀ a : Spec (.of E) ⟶ W, a ≫ v = point i → a (closedPoint E) ∈ A → a (closedPoint E) ∈ B) :
      A ⊆ B := by
    intro x hx
    by_contra hxb
    let U : W.Opens := ⟨A \ B, ha.inter hb.isOpen_compl⟩
    have : Nonempty U := ⟨⟨x,hx,hxb⟩⟩
    obtain ⟨a,he,ha,hb⟩ := point_in_open v i U
    exact hb (hc a he ha)
  exact Set.Subset.antisymm (sub S T hS.isOpen hT.isClosed fun a e ↦ (h a e).1)
    (sub T S hT.isOpen hS.isClosed fun a e ↦ (h a e).2)
/-- The points of an integral finite cover over the geometric generic point
are the embeddings of its function field. -/
theorem generic_lift [IsIntegral X] [IsIntegral Y] (q : X ⟶ Y) [IsDominant q] [LocallyQuasiFinite q]
    {E : Type u} [Field E] (i : Y.functionField ⟶ CommRingCat.of E)
    (a : Spec (.of E) ⟶ X) (ha : a ≫ q = point i) :
    ∃ t : X.functionField ⟶ CommRingCat.of E, pullFunction q ≫ t = i ∧ point t = a := by
  let x := a (closedPoint E)
  have hq : q x = genericPoint Y := (congrArg (fun z : Spec (.of E) ⟶ Y ↦ z (closedPoint E)) ha).trans
    (point_support i _)
  have hx : genericPoint X = x := (q.isDiscrete_preimage_singleton (genericPoint Y)).eq_of_specializes
    (genericPoint_specializes x) (map_generic q) hq
  let t := eqToHom (congrArg X.presheaf.stalk hx) ≫ Scheme.stalkClosedPointTo a
  have ht : point t = a := by
    unfold point t
    rw [Spec.map_comp, Category.assoc]
    have c {z w : X} (e : z = w) : Spec.map (eqToHom (congrArg X.presheaf.stalk e)) ≫
        X.fromSpecStalk z = X.fromSpecStalk w := by subst w; simp
    rw [c hx, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  refine ⟨t, ?_, ht⟩
  apply Spec.map_injective
  apply (cancel_mono (Y.fromSpecStalk (genericPoint Y))).mp
  rw [Spec.map_comp, Category.assoc]
  change Spec.map t ≫ point (E := X.functionField) (pullFunction q) = point i
  rw [point_pull q, ← Category.assoc]
  have h : Spec.map t ≫ point (X := X) (E := X.functionField) (𝟙 _) = a := by
    change Spec.map t ≫ Spec.map (𝟙 X.functionField) ≫ X.fromSpecStalk _ = a
    rw [Spec.map_id, Category.id_comp]
    exact ht
  rw [h,ha]
/-- Membership in a locus of related pairs includes equality of the images in the base. -/
def Holds {q : X ⟶ Y} (U : Set ↥(pullback q q)) {E : Type u} [Field E]
    (a b : Spec (.of E) ⟶ X) : Prop :=
  ∃ h : a ≫ q = b ≫ q, pullback.lift a b h (closedPoint E) ∈ U
theorem holds_pullback {q : X ⟶ Y} (U : Set ↥(pullback q q)) {E : Type u} [Field E]
    (a : Spec (.of E) ⟶ pullback q q) :
    Holds U (a ≫ pullback.fst q q) (a ≫ pullback.snd q q) ↔ a (closedPoint E) ∈ U := by
  have w : (a ≫ pullback.fst q q) ≫ q = (a ≫ pullback.snd q q) ≫ q := by simp [pullback.condition]
  have eq : pullback.lift _ _ w = a := pullback.hom_ext (by simp) (by simp)
  exact ⟨fun ⟨_,hx⟩ ↦ eq ▸ hx, fun hx ↦ ⟨w,eq.symm ▸ hx⟩⟩
theorem holds_precomp {q : X ⟶ Y} {U : Set ↥(pullback q q)} {E E' : Type u}
    [Field E] [Field E'] (d : Spec (.of E') ⟶ Spec (.of E)) {a b : Spec (.of E) ⟶ X}
    (h : Holds U a b) : Holds U (d ≫ a) (d ≫ b) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨by simp only [Category.assoc, w], ?_⟩
  have eq : pullback.lift (d ≫ a) (d ≫ b) (by simp only [Category.assoc,w]) = d ≫ pullback.lift a b w :=
    pullback.hom_ext (by simp) (by simp)
  rw [eq]
  change pullback.lift a b w (d (closedPoint E')) ∈ U
  rwa [Subsingleton.elim (d (closedPoint E')) (closedPoint E)]
private theorem precompose_point [IsIntegral X] {E E' : Type u} [Field E] [Field E']
    (i : X.functionField ⟶ CommRingCat.of E) (t : CommRingCat.of E ⟶ CommRingCat.of E') :
    Spec.map t ≫ point i = point (i ≫ t) := by simp only [point, Spec.map_comp, Category.assoc]
private theorem range_single {Z : Scheme.{u}} {E : Type u} [Field E] (a : Spec (.of E) ⟶ Z)
    (U : Set Z) : Set.range a ⊆ U ↔ a (closedPoint E) ∈ U := by
  refine ⟨fun h ↦ h (Set.mem_range_self (closedPoint E)), ?_⟩
  rintro h _ ⟨x,rfl⟩
  obtain rfl : x = closedPoint E := Subsingleton.elim (α := Spec (.of E)) _ _
  exact h
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtaleEquality
/-- A clopen fiberwise equivalence relation on a finite étale cover of a
smooth integral variety is the equality relation of an intermediate cover. -/
theorem quotient_on_schemes [IsIntegral X] [IsIntegral Y] {k : Type u} [Field k]
    (q : X ⟶ Y) [IsFinite q] [Etale q] [IsDominant q] (g : Y ⟶ Spec (.of k)) [Smooth g]
    [CharZero Y.functionField] (U : Set ↥(pullback q q)) (hc : IsClopen U)
    (hr : ∀ (E : Type u) [Field E], Equivalence (Holds (E := E) U)) :
    ∃ (Z : Scheme.{u}) (u : X ⟶ Z) (v : Z ⟶ Y), u ≫ v = q ∧ IsFinite u ∧ Etale u ∧ Surjective u ∧
      IsFinite v ∧ Etale v ∧ ∀ (T : Scheme.{u}) (a b : T ⟶ X),
        a ≫ u = b ≫ u ↔ ∃ e : a ≫ q = b ≫ q, Set.range (pullback.lift a b e) ⊆ U := by
  let K := Y.functionField
  let F := X.functionField
  let Ω := AlgebraicClosure K
  let := (pullFunction q).hom.toAlgebra
  have : FiniteDimensional K F := finite_pullFunction q
  let j (f : F →ₐ[K] Ω) := point (X := X) (CommRingCat.ofHom f.toRingHom)
  let r (f f' : F →ₐ[K] Ω) := Holds U (j f) (j f')
  have er : Equivalence r := ⟨fun f ↦ (hr Ω).refl _, fun h ↦ (hr Ω).symm h, fun h h' ↦ (hr Ω).trans h h'⟩
  have stable (σ : Gal(Ω/K)) (a b : F →ₐ[K] Ω) (h : r a b) :
      r (σ.toAlgHom.comp a) (σ.toAlgHom.comp b) := by
    have h' := holds_precomp (Spec.map (CommRingCat.ofHom σ.toRingHom)) h
    change Holds U (_ ≫ point _) (_ ≫ point _) at h'
    rw [precompose_point, precompose_point] at h'
    exact h'
  obtain ⟨L,hL⟩ := GenericBlocks.exists_field_closure Ω r er stable
  let i := CommRingCat.ofHom (algebraMap K L)
  let t := CommRingCat.ofHom L.val.toRingHom
  have ht : i ≫ t = pullFunction q := rfl
  let v := (point (X := Y) (E := L) i).fromNormalization
  let c := (point (X := Y) (E := L) i).toNormalization
  obtain ⟨u,hu,hfu,heu,hsu,hcu⟩ := factor q g i t ht
  obtain ⟨hfv,hev⟩ := finite_etale_normalization q g i t ht
  have hm : Mono c := mono_generic_normalization (X := Y) (E := L) i
    (show (algebraMap K L).Finite from inferInstanceAs (FiniteDimensional K L))
  have image (f : F →ₐ[K] Ω) : j f ≫ u = Spec.map (t ≫ CommRingCat.ofHom f.toRingHom) ≫ c := by
    have e := congrArg (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ·) hcu
    simpa only [← Category.assoc, precompose_point, Category.id_comp, Spec.map_comp, j, c] using e
  have compare (a b : F →ₐ[K] Ω) : Holds U (j a) (j b) ↔ j a ≫ u = j b ≫ u := by
    rw [image,image,cancel_mono]
    refine (hL a b).trans ⟨fun h ↦ congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ h x.val x.property)), ?_⟩
    intro h x hx
    exact congrArg (fun v : CommRingCat.of L ⟶ CommRingCat.of Ω ↦ v (⟨x,hx⟩ : L)) (Spec.map_injective h)
  let p₁ := pullback.fst q q
  let p₂ := pullback.snd q q
  have hu' : u ≫ v = q := hu
  have w : (p₁ ≫ u) ≫ v = (p₂ ≫ u) ≫ v := by
    rw [Category.assoc, Category.assoc, hu']
    exact pullback.condition (f := q) (g := q)
  let T := locus v (p₁ ≫ u) (p₂ ≫ u) w
  have hT {E : Type u} [Field E] (z : Spec (.of E) ⟶ pullback q q) :
      z (closedPoint E) ∈ T ↔ (z ≫ p₁) ≫ u = (z ≫ p₂) ≫ u := by
    refine (range_single z (T : Set _)).symm.trans ?_
    rw [Category.assoc, Category.assoc]
    exact range_iff v (p₁ ≫ u) (p₂ ≫ u) w z
  let κ := CommRingCat.ofHom (algebraMap K Ω)
  have eq : U = T := by
    apply clopen_ext (p₁ ≫ q) κ hc ⟨isClosed v _ _ w,T.isOpen⟩
    intro z hz
    have hz₁ : (z ≫ p₁) ≫ q = point κ := (Category.assoc ..).trans hz
    have hz₂ : (z ≫ p₂) ≫ q = point κ := by rw [Category.assoc, ← pullback.condition]; exact hz
    obtain ⟨a,ha,ea⟩ := generic_lift q κ (z ≫ p₁) hz₁
    obtain ⟨b,hb,eb⟩ := generic_lift q κ (z ≫ p₂) hz₂
    let a' : F →ₐ[K] Ω := { a.hom with commutes' := fun x ↦ congrArg (fun v : K ⟶ _ ↦ v x) ha }
    let b' : F →ₐ[K] Ω := { b.hom with commutes' := fun x ↦ congrArg (fun v : K ⟶ _ ↦ v x) hb }
    change j a' = z ≫ p₁ at ea
    change j b' = z ≫ p₂ at eb
    refine (holds_pullback U z).symm.trans (Iff.trans ?_ (hT z).symm)
    change Holds U (z ≫ p₁) (z ≫ p₂) ↔ _
    rw [← ea, ← eb]
    exact compare a' b'
  refine ⟨_,u,v,hu,hfu,heu,hsu,hfv,hev,fun D a b ↦ ?_⟩
  constructor
  · intro e
    have w' : a ≫ q = b ≫ q := by rw [← hu, ← Category.assoc, e, Category.assoc]
    refine ⟨w', ?_⟩
    rw [eq]
    apply (range_iff v _ _ w (pullback.lift a b w')).mpr
    simpa only [← Category.assoc,p₁,p₂,pullback.lift_fst,pullback.lift_snd] using e
  · rintro ⟨w',h⟩
    rw [eq] at h
    have e := (range_iff v _ _ w (pullback.lift a b w')).mp h
    simpa only [← Category.assoc,p₁,p₂,pullback.lift_fst,pullback.lift_snd] using e
end
end ClopenRelation
end Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
