import Submission.Lib.EtaleGroupPower.SquareZero
/-! Étale multiplication and group schemes killed by an invertible integer over a field.
Adapted from: here:o036
-/
namespace Submission.Lib.EtaleGroupPower
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
universe u
variable {k : Type u} [Field k]
private noncomputable def algebraTestPreimage {B C : Type u} [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] (g : algebraTest k C ⟶ algebraTest k B) : B →ₐ[k] C :=
  let φ := Spec.preimage g.left
  { φ.hom with
    commutes' := by
      have h : CommRingCat.ofHom (algebraMap k B) ≫ φ = CommRingCat.ofHom (algebraMap k C) := by
        apply Spec.map_injective
        rw [Spec.map_comp, show Spec.map φ = g.left from Spec.map_preimage _]; exact g.w
      exact fun r ↦ congrArg (fun t : CommRingCat.of k ⟶ CommRingCat.of C ↦ t r) h }
private theorem algebraTestMap_preimage {B C : Type u} [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] (g : algebraTest k C ⟶ algebraTest k B) :
    algebraTestMap (algebraTestPreimage g) = g :=
  Over.OverMorphism.ext (Spec.map_preimage g.left)
private theorem algebraTestMap_injective {B C : Type u} [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] : Function.Injective (algebraTestMap (k := k) (B := B) (C := C)) := by
  intro a b h
  have h' := Spec.map_injective (congrArg Over.Hom.left h)
  exact AlgHom.ext fun r ↦ congrArg (fun t : CommRingCat.of B ⟶ CommRingCat.of C ↦ t r) h'
private theorem algebraTestMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    algebraTestMap (g.comp f) = algebraTestMap g ≫ algebraTestMap f :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom))
/-- An affine square-zero lifting problem has a unique solution whenever it
already has a lift of its source point over the ground field. -/
private def HasUniqueCorrection {X Y : Over (Spec (.of k))} (f : X ⟶ Y) : Prop :=
  ∀ (C : Type u) [CommRing C] [Algebra k C] (I : Ideal C), I ^ 2 = ⊥ →
    ∀ (x : algebraTest k C ⟶ X) (y : algebraTest k C ⟶ Y),
    algebraTestMap (Ideal.Quotient.mkₐ k I) ≫ y = algebraTestMap (Ideal.Quotient.mkₐ k I) ≫ x ≫ f →
    ∃! z, (algebraTestMap (Ideal.Quotient.mkₐ k I) ≫ z = algebraTestMap (Ideal.Quotient.mkₐ k I) ≫ x ∧ z ≫ f = y)
private theorem correction_of_power (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]
    (n : ℕ) (hn : (n : k) ≠ 0) : HasUniqueCorrection ((𝟙 G : G ⟶ G) ^ n) := by
  intro C _ _ I hI x y hy
  let red := algebraTestMap (Ideal.Quotient.mkₐ k I)
  have hr : red ≫ y = (red ≫ x)^n := by simpa [red, comp_pow] using hy
  have ht : red ≫ (y / x^n) = 1 := by simp [GrpObj.comp_div, comp_pow, hr]
  let K := {a : algebraTest k C ⟶ G // red ≫ a = 1}
  let P (a : K) : K := ⟨a.val^n, by rw [comp_pow, a.property, one_pow]⟩
  have hP : Function.Bijective P := bijective_squareZero_pow I hI G n hn
  obtain ⟨z, hz⟩ := hP.2 ⟨_, ht⟩
  have hz' : z.val^n = y / x^n := congrArg Subtype.val hz
  refine ⟨z.val * x, ⟨?_, ?_⟩, ?_⟩
  · change red ≫ _ = _
    rw [comp_mul, z.property, _root_.one_mul]
  · simp [comp_pow, mul_pow, hz']
  · rintro t ⟨ht₁, ht₂⟩
    have htk : red ≫ (t / x) = 1 := by change red ≫ t = red ≫ x at ht₁; rw [GrpObj.comp_div, ht₁, div_self']
    have htn : t^n = y := by simpa [comp_pow] using ht₂
    have ha : P ⟨t / x, htk⟩ = P z := Subtype.ext (by change (t/x)^n = z.val^n; rw [div_pow, htn, hz'])
    have he : t / x = z.val := congrArg Subtype.val (hP.1 ha)
    exact (div_eq_iff_eq_mul.mp he)
private theorem formallyEtale_chart_of_unique_correction {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.FormallySmooth k B]
    {X Y : Over (Spec (.of k))} (f : X ⟶ Y) (h : HasUniqueCorrection f)
    (i : algebraTest k B ⟶ X) (j : algebraTest k A ⟶ Y) [IsOpenImmersion i.left] [Mono j]
    (w : i ≫ f = algebraTestMap (IsScalarTower.toAlgHom k A B) ≫ j) : Algebra.FormallyEtale A B := by
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro C _ _ I hI
  let : Algebra k C := ((algebraMap A C).comp (algebraMap k A)).toAlgebra
  let : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' rfl
  let m := IsScalarTower.toAlgHom k A C
  let p := IsScalarTower.toAlgHom k A B
  let q := Ideal.Quotient.mkₐ k I
  let red := algebraTestMap q
  let y := algebraTestMap m ≫ j
  rw [Function.bijective_iff_existsUnique]
  intro t
  let t' := t.restrictScalars k
  obtain ⟨a, ha : q.comp a = t'⟩ := Algebra.FormallySmooth.comp_surjective k B I hI t'
  let x := algebraTestMap a ≫ i
  have ht : t'.comp p = q.comp m := AlgHom.ext fun r ↦ t.commutes r
  have hx : red ≫ x = algebraTestMap t' ≫ i := by rw [← ha, algebraTestMap_comp, Category.assoc]
  have hw : red ≫ y = red ≫ x ≫ f := by
    rw [← Category.assoc red x f, hx, Category.assoc, w, ← Category.assoc (algebraTestMap t'),
      ← algebraTestMap_comp, ht, algebraTestMap_comp, Category.assoc]
  obtain ⟨z, ⟨hzr, hzf⟩, huniq⟩ := h C I hI x y hw
  have hs : Surjective red.left := nilpotent_test_surjective I hI
  have hr : Set.range z.left ⊆ Set.range i.left := by
    rintro _ ⟨d, rfl⟩
    obtain ⟨b, rfl⟩ := red.left.surjective d
    exact ⟨(algebraTestMap t').left b,
      (congrArg (fun u : algebraTest k (C ⧸ I) ⟶ X ↦ u.left b) (hzr.trans hx)).symm⟩
  let zz := IsOpenImmersion.lift i.left z.left hr
  have hzz : zz ≫ i.left = z.left := IsOpenImmersion.lift_fac ..
  let l : algebraTest k C ⟶ algebraTest k B := Over.homMk zz (by rw [← i.w, ← Category.assoc, hzz, z.w])
  have hwz : l ≫ i = z := Over.OverMorphism.ext hzz
  let b := algebraTestPreimage l
  have hb : algebraTestMap b = l := algebraTestMap_preimage l
  have hbp : b.comp p = m := by
    apply algebraTestMap_injective
    rw [algebraTestMap_comp, hb]
    apply (cancel_mono j).mp
    rw [Category.assoc, ← w, ← Category.assoc, hwz]
    exact hzf
  let b' : B →ₐ[A] C := ⟨b.toRingHom, fun r ↦ DFunLike.congr_fun hbp r⟩
  have him : Mono i := Over.mono_of_mono_left _
  have hbr : q.comp b = t' := by
    apply algebraTestMap_injective
    rw [algebraTestMap_comp, hb]
    apply (cancel_mono i).mp
    rw [Category.assoc, hwz]
    exact hzr.trans hx
  refine ⟨b', AlgHom.ext fun r ↦ DFunLike.congr_fun hbr r, ?_⟩
  intro c hc
  let c' := c.restrictScalars k
  have hcp : c'.comp p = m := AlgHom.ext fun r ↦ c.commutes r
  have hcr : q.comp c' = t' := AlgHom.ext fun r ↦ DFunLike.congr_fun hc r
  have hcuni : algebraTestMap c' ≫ i = z := by
    apply huniq
    constructor
    · change algebraTestMap q ≫ algebraTestMap c' ≫ i = red ≫ x
      rw [← Category.assoc, ← algebraTestMap_comp, hcr, hx]
    · rw [Category.assoc, w, ← Category.assoc, ← algebraTestMap_comp, hcp]
  have hcb : c' = b := algebraTestMap_injective ((cancel_mono i).mp (hcuni.trans (by rw [hb, hwz])))
  apply AlgHom.ext
  intro r
  exact DFunLike.congr_fun hcb r
private theorem etale_of_unique_correction {X Y : Over (Spec (.of k))} [Smooth X.hom]
    (f : X ⟶ Y) [LocallyOfFinitePresentation f.left] (h : HasUniqueCorrection f) : Etale f.left := by
  constructor
  intro U hU V hV e
  let A := Γ(Y.left,U)
  let B := Γ(X.left,V)
  let a := Spec.preimage (hU.fromSpec ≫ Y.hom)
  let p := f.left.appLE U V e
  let b := a ≫ p
  let : Algebra k A := a.hom.toAlgebra
  let : Algebra A B := p.hom.toAlgebra
  let : Algebra k B := b.hom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' rfl
  have hp : Spec.map p ≫ hU.fromSpec = hV.fromSpec ≫ f.left := hU.SpecMap_appLE_fromSpec f.left hV e
  have ha : Spec.map a = hU.fromSpec ≫ Y.hom := Spec.map_preimage _
  have hb : Spec.map b = hV.fromSpec ≫ X.hom := by
    rw [Spec.map_comp, ha, ← Category.assoc, hp, Category.assoc, f.w]
  have : Algebra.Smooth k B := by
    change b.hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    rw [hb]; infer_instance
  let i : algebraTest k B ⟶ X := Over.homMk hV.fromSpec hb.symm
  let j : algebraTest k A ⟶ Y := Over.homMk hU.fromSpec ha.symm
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have : Mono j := Over.mono_of_mono_left _
  have hw : i ≫ f = algebraTestMap (IsScalarTower.toAlgHom k A B) ≫ j := Over.OverMorphism.ext hp.symm
  change Algebra.Etale A B
  exact ⟨formallyEtale_chart_of_unique_correction f h i j hw, f.left.finitePresentation_appLE hU hV e⟩
/-- Multiplication by an integer invertible in the ground field is étale on
a smooth commutative group scheme. -/
theorem etale_power_of_invertible (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]
    [Smooth G.hom] (n : ℕ) (hn : (n : k) ≠ 0) : Etale ((𝟙 G : G ⟶ G) ^ n).left := by
  let f := (𝟙 G : G ⟶ G) ^ n
  have : LocallyOfFiniteType (f.left ≫ G.hom) := f.w.symm ▸ (inferInstance : LocallyOfFiniteType G.hom)
  have := locallyOfFiniteType_of_comp f.left G.hom
  have := LocallyOfFiniteType.isLocallyNoetherian G.hom
  exact etale_of_unique_correction f (correction_of_power G n hn)
/-- A group scheme annihilated by an integer invertible in the ground field is
formally unramified. No smoothness or finiteness of the group is needed. -/
theorem formallyUnramified_of_killed_by_invertible (G : Over (Spec (.of k))) [GrpObj G]
    (n : ℕ) (hn : (n : k) ≠ 0) (hG : (𝟙 G : G ⟶ G)^n = 1) : FormallyUnramified G.hom := by
  have chart {B : CommRingCat.{u}} (s : Spec B ⟶ G.left) (hs : Mono s) : FormallyUnramified (s ≫ G.hom) := by
    let a := Spec.preimage (s ≫ G.hom)
    let : Algebra k B := a.hom.toAlgebra
    let j : algebraTest k B ⟶ G := Over.homMk s (Spec.map_preimage _).symm
    have : Mono j.left := ‹Mono s›
    have : Mono j := Over.mono_of_mono_left _
    rw [← show Spec.map a = s ≫ G.hom from Spec.map_preimage _, HasRingHomProperty.Spec_iff (P := @FormallyUnramified)]
    change Algebra.FormallyUnramified k B
    apply Algebra.FormallyUnramified.iff_comp_injective.mpr
    intro C _ _ I hI f g hfg
    let red := algebraTestMap (Ideal.Quotient.mkₐ k I)
    let x := algebraTestMap f ≫ j
    let y := algebraTestMap g ≫ j
    have hr : red ≫ x = red ≫ y := by
      change algebraTestMap (Ideal.Quotient.mkₐ k I) ≫ algebraTestMap f ≫ j = algebraTestMap (Ideal.Quotient.mkₐ k I) ≫ algebraTestMap g ≫ j
      rw [← Category.assoc, ← Category.assoc, ← algebraTestMap_comp, ← algebraTestMap_comp, hfg]
    have hxy : red ≫ (x/y) = 1 := by rw [GrpObj.comp_div, hr, div_self']
    have hp : (x/y)^n = 1 := by
      simpa only [comp_pow, Category.comp_id, comp_one] using congrArg (fun t ↦ (x/y) ≫ t) hG
    have eq : x/y = 1 := by
      have hin := (bijective_squareZero_pow I hI G n hn).1
      have H := hin (a₁ := ⟨x/y, hxy⟩) (a₂ := ⟨1, comp_one _⟩) (Subtype.ext (hp.trans (one_pow n).symm))
      exact congrArg Subtype.val H
    exact algebraTestMap_injective ((cancel_mono j).mp (div_eq_one.mp eq))
  apply HasRingHomProperty.of_source_openCover (P := @FormallyUnramified) G.left.affineCover
  intro i
  have : Mono (G.left.affineCover.f i) := inferInstance
  exact HasRingHomProperty.appTop (P := @FormallyUnramified) _ (chart (G.left.affineCover.f i) this)
/-- A group scheme locally of finite presentation and killed by an invertible
integer is étale over its ground field. -/
theorem etale_of_killed_by_invertible (G : Over (Spec (.of k))) [GrpObj G]
    [LocallyOfFinitePresentation G.hom] (n : ℕ) (hn : (n : k) ≠ 0)
    (hG : (𝟙 G : G ⟶ G)^n = 1) : Etale G.hom := by
  have := formallyUnramified_of_killed_by_invertible G n hn hG
  exact Etale.of_formallyUnramified_of_flat G.hom
open scoped CategoryTheory.Obj
/-- Annihilation by an invertible integer gives an étale fiber after base
change from any base scheme. -/
theorem etale_field_fiber_of_killed {S : Scheme.{u}} (u : Spec (.of k) ⟶ S)
    (G : Over S) [GrpObj G] [LocallyOfFinitePresentation G.hom] (n : ℕ) (hn : (n : k) ≠ 0)
    (hG : (𝟙 G : G ⟶ G)^n = 1) : Etale ((Over.pullback u).obj G).hom := by
  let F := Over.pullback u
  have : LocallyOfFinitePresentation (F.obj G).hom := inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.hom u))
  refine etale_of_killed_by_invertible (F.obj G) n hn ?_
  calc
    (𝟙 (F.obj G) : _ ⟶ _) ^ n = F.map ((𝟙 G : G ⟶ G)^n) := by
      rw [show F.map ((𝟙 G : G ⟶ G)^n) = (F.map (𝟙 G))^n from map_pow F.homMonoidHom _ _, F.map_id]
    _ = 1 := hG ▸ F.map_one
/-- The multiplication morphism of a smooth commutative group is étale on
every field fiber where its exponent is invertible. -/
theorem etale_power_on_field_fiber {S : Scheme.{u}} (u : Spec (.of k) ⟶ S)
    (G : Over S) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] (n : ℕ) (hn : (n : k) ≠ 0) :
    Etale ((Over.pullback u).map ((𝟙 G : G ⟶ G)^n)).left := by
  let F := Over.pullback u
  have : Smooth (F.obj G).hom := inferInstanceAs (Smooth (pullback.snd G.hom u))
  change Etale (F.map ((𝟙 G : G ⟶ G)^n)).left
  rw [show F.map ((𝟙 G : G ⟶ G)^n) = (F.map (𝟙 G))^n from map_pow F.homMonoidHom _ _, F.map_id]
  exact etale_power_of_invertible _ n hn
end Submission.Lib.EtaleGroupPower
