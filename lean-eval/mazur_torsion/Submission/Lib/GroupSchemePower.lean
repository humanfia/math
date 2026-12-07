-- Adapted from: here:o061
import Mathlib
import Submission.Lib.AbelianHomExtension.GroupIrreducible
namespace Submission.Lib.GroupSchemePower
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
universe u
section LocalAlgebra
variable {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
/-- A local endomorphism acting by a unit scalar in degree one is injective.
On the degree-`r` piece of the associated graded ring it acts by the `r`th
power of that scalar. -/
theorem injective_of_cotangent_scalar (f : B →+* B) {c : B} (hc : IsUnit c)
    (h : ∀ x ∈ maximalIdeal B, f x - c * x ∈ maximalIdeal B ^ 2) :
    Function.Injective f := by
  let I := maximalIdeal B
  have hmem (y) (hy : y ∈ I) : f y ∈ I := by
    simpa using I.add_mem (Ideal.pow_le_self (by decide : 2 ≠ 0) (h y hy)) (I.mul_mem_left c hy)
  have graded (k : ℕ) : ∀ x ∈ I ^ (k+1), f x - c ^ (k+1) * x ∈ I ^ (k+2) := by
    induction k with
    | zero => simpa [I] using h
    | succ k ih =>
      intro x hx
      rw [pow_succ I (k+1)] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        have h₁ := Ideal.mul_mem_mul (ih a ha) (hmem b hb)
        have h₂ := Ideal.mul_mem_mul ((I ^ (k+1)).mul_mem_left (c ^ (k+1)) ha) (h b hb)
        rw [← pow_succ] at h₁
        change _ ∈ I ^ (k+1) * I ^ 2 at h₂
        rw [← pow_add] at h₂
        convert (I ^ (k+3)).add_mem h₁ h₂ using 1
        rw [map_mul, pow_succ c (k+1)]
        ring
      · intro a b ha hb
        simpa only [map_add, mul_add, sub_add_sub_comm] using (I ^ (k+3)).add_mem ha hb
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hxI : x ∈ I := by
    change ¬ IsUnit x
    exact fun hu ↦ (hu.map f).ne_zero hx
  have hall (k : ℕ) : x ∈ I ^ (k+1) := by
    induction k with
    | zero => simpa using hxI
    | succ k ih =>
      have hg := graded k x ih
      rw [hx, zero_sub, neg_mem_iff] at hg
      exact ((I ^ (k+2)).unit_mul_mem_iff_mem (hc.pow _)).mp hg
  have hx' : x ∈ ⨅ k : ℕ, I ^ k := by
    apply (Submodule.mem_iInf _).mpr
    rintro (_ | k)
    · simp
    · exact hall k
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing I (maximalIdeal.isMaximal B).ne_top,
    Ideal.mem_bot] at hx'
end LocalAlgebra
noncomputable section FirstOrder
variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]
/-- Pairs of local functions with the same value at the identity. -/
private abbrev Wedge (c : B →ₐ[k] k) := c.pullback c
private abbrev pairHom (c : B →ₐ[k] k) (a b : B →ₐ[k] B) (h : ∀ x, c (a x) = c (b x)) :
    B →ₐ[k] Wedge c :=
  (a.prod b).codRestrict _ h
private abbrev constHom (c : B →ₐ[k] k) : B →ₐ[k] B := (Algebra.ofId k B).comp c
private abbrev leftBranch (c : B →ₐ[k] k) : B →ₐ[k] Wedge c :=
  pairHom c (.id k B) (constHom c) (by intro x; exact (c.commutes _).symm)
private abbrev rightBranch (c : B →ₐ[k] k) : B →ₐ[k] Wedge c :=
  pairHom c (constHom c) (.id k B) (by intro x; exact c.commutes _)
private abbrev diagonal (c : B →ₐ[k] k) : B →ₐ[k] Wedge c :=
  pairHom c (.id k B) (.id k B) (fun _ ↦ rfl)
private abbrev FirstOrder (c : B →ₐ[k] k) := B ⧸ RingHom.ker c.toRingHom ^ 2
/-- On the two branches take infinitesimal displacements with weights `n`
and `1`. All products of two displacements vanish in the target. -/
private def foldBranches (c : B →ₐ[k] k) (n : ℕ) : Wedge c →ₐ[k] FirstOrder c where
  toFun x := Ideal.Quotient.mk _ ((n : B) * (x.1.1 - algebraMap k B (c x.1.1)) + x.1.2)
  map_zero' := by simp; rfl
  map_one' := by simp; rfl
  map_add' x y := by
    change Ideal.Quotient.mk _ (_ * (x.1.1 + y.1.1 - algebraMap k B (c (x.1.1 + y.1.1))) +
      (x.1.2 + y.1.2)) = _
    simp only [map_add, map_mul, map_sub]
    ring
  map_mul' x y := by
    let C := constHom c
    let q := Ideal.Quotient.mk (RingHom.ker c.toRingHom ^ 2)
    have hz (a b : B) (ha : c a = 0) (hb : c b = 0) : q a * q b = 0 := by
      rw [← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
        rw [sq]; exact Ideal.mul_mem_mul ha hb)
    have hx : c x.1.1 = c x.1.2 := x.2
    have hy : c y.1.1 = c y.1.2 := y.2
    have xx : c (x.1.1 - C x.1.1) = 0 := by simp [C, constHom]
    have yy : c (y.1.1 - C y.1.1) = 0 := by simp [C, constHom]
    have xy := hz (x.1.1 - C x.1.1) (y.1.2 - C y.1.1) xx (by simp [C, constHom, hy])
    have yx := hz (x.1.2 - C x.1.1) (y.1.1 - C y.1.1) (by simp [C, constHom, hx]) yy
    have hxy := hz _ _ xx yy
    change q ((n : B) * (x.1.1 * y.1.1 - C (x.1.1 * y.1.1)) + x.1.2 * y.1.2) =
      q ((n : B) * (x.1.1 - C x.1.1) + x.1.2) * q ((n : B) * (y.1.1 - C y.1.1) + y.1.2)
    simp only [map_add, map_mul, map_sub, map_natCast] at *
    linear_combination ((n : FirstOrder c) - n^2) * hxy - n * xy - n * yx
  commutes' a := by
    change Ideal.Quotient.mk _ ((n : B) * (algebraMap k B a - algebraMap k B (c (algebraMap k B a))) +
      algebraMap k B a) = _
    rw [c.commutes, Algebra.algebraMap_self_apply, sub_self, mul_zero, zero_add]
    rfl
private abbrev quotientJet (c : B →ₐ[k] k) : B →ₐ[k] FirstOrder c :=
  Ideal.Quotient.mkₐ k _
private abbrev scalarJet (c : B →ₐ[k] k) (n : ℕ) : B →ₐ[k] FirstOrder c :=
  (foldBranches c n).comp (leftBranch c)
private lemma fold_right (c : B →ₐ[k] k) (n : ℕ) :
    (foldBranches c n).comp (rightBranch c) = quotientJet c := by
  ext x
  change Ideal.Quotient.mk _ ((n : B) * (algebraMap k B (c x) -
    algebraMap k B (c (algebraMap k B (c x)))) + x) = Ideal.Quotient.mk _ x
  rw [c.commutes, Algebra.algebraMap_self_apply, sub_self, mul_zero, zero_add]
private lemma fold_diagonal (c : B →ₐ[k] k) (n : ℕ) :
    (foldBranches c n).comp (diagonal c) = scalarJet c (n+1) := by
  ext x
  change Ideal.Quotient.mk _ ((n : B) * (x - algebraMap k B (c x)) + x) =
    Ideal.Quotient.mk _ (((n+1 : ℕ) : B) * (x - algebraMap k B (c x)) + algebraMap k B (c x))
  congr 1
  push_cast
  ring
private lemma scalarJet_zero (c : B →ₐ[k] k) :
    scalarJet c 0 = (quotientJet c).comp (constHom c) := by
  ext x
  simp [scalarJet, foldBranches, leftBranch, pairHom, constHom, quotientJet]
  rfl
private abbrev specOver (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    Over (Spec (.of k)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))
private def specOverMap {A D : Type u} [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    (f : A →ₐ[k] D) : specOver k D ⟶ specOver k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext f.comp_algebraMap))
private lemma specOverMap_comp {A D E : Type u} [CommRing A] [CommRing D] [CommRing E]
    [Algebra k A] [Algebra k D] [Algebra k E] (f : A →ₐ[k] D) (g : D →ₐ[k] E) :
    specOverMap g ≫ specOverMap f = specOverMap (g.comp f) :=
  Over.OverMorphism.ext (Spec.map_comp _ _).symm
private lemma exists_stalk_value {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
    (f : Spec R ⟶ X) {x : X} (h : f (closedPoint R) = x) :
    ∃ v : X.presheaf.stalk x ⟶ R, Spec.map v ≫ X.fromSpecStalk x = f := by
  subst x
  exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk _⟩
/-- A map from the union of the two local branches is determined by its
restrictions to them. Both determine the same center, so this reduces to
the two projections of a fiber product of rings. -/
private lemma wedge_ext [IsLocalRing B] (c : B →ₐ[k] k) [IsLocalHom c.toRingHom]
    {G : Over (Spec (.of k))} (f g : specOver k (Wedge c) ⟶ G)
    (h₁ : specOverMap (c.pullbackFst c) ≫ f = specOverMap (c.pullbackFst c) ≫ g)
    (h₂ : specOverMap (c.pullbackSnd c) ≫ f = specOverMap (c.pullbackSnd c) ≫ g) :
    f = g := by
  let W := Wedge c
  have : IsLocalRing W := RingHom.isLocalRing_pullback c.toRingHom c.toRingHom
  let l := c.pullbackFst c
  let r := c.pullbackSnd c
  have : IsLocalHom l.toRingHom := RingHom.isLocalHom_pullbackFst c.toRingHom c.toRingHom
  let L := Spec.map (CommRingCat.ofHom l.toRingHom)
  let R := Spec.map (CommRingCat.ofHom r.toRingHom)
  have hl : L ≫ f.left = L ≫ g.left := congrArg CommaMorphism.left h₁
  have hr : R ≫ f.left = R ≫ g.left := congrArg CommaMorphism.left h₂
  let x := f.left (closedPoint W)
  have he : g.left (closedPoint W) = x := by
    have e := congrArg (fun h : Spec (.of B) ⟶ G.left ↦ h (closedPoint B)) hl
    change f.left (L (closedPoint B)) = g.left (L (closedPoint B)) at e
    rw [show L (closedPoint B) = closedPoint W from IsLocalRing.comap_closedPoint l.toRingHom] at e
    exact e.symm
  obtain ⟨v, hv⟩ := exists_stalk_value f.left (x := x) rfl
  obtain ⟨w, hw⟩ := exists_stalk_value g.left he
  have eqComp (p : CommRingCat.of W ⟶ CommRingCat.of B)
      (hp : Spec.map p ≫ f.left = Spec.map p ≫ g.left) : v ≫ p = w ≫ p := by
    apply Spec.map_injective
    apply (cancel_mono (G.left.fromSpecStalk x)).mp
    simpa only [Spec.map_comp, Category.assoc, hv, hw] using hp
  have e₁ := eqComp (CommRingCat.ofHom l.toRingHom) hl
  have e₂ := eqComp (CommRingCat.ofHom r.toRingHom) hr
  have ev : v = w := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    exact Subtype.ext (Prod.ext (congrArg (fun h => (h : _ ⟶ CommRingCat.of B) b) e₁)
      (congrArg (fun h => (h : _ ⟶ CommRingCat.of B) b) e₂))
  exact Over.OverMorphism.ext (hv.symm.trans (ev ▸ hw))
/-- In the first infinitesimal neighborhood of the identity, taking the
`n`th power scales the displacement by `n`. -/
private lemma pow_jet [IsLocalRing B] (c : B →ₐ[k] k) [IsLocalHom c.toRingHom]
    {G : Over (Spec (.of k))} [MonObj G] (p : specOver k B ⟶ G)
    (h : specOverMap (constHom c) ≫ p = 1) (n : ℕ) :
    (specOverMap (quotientJet c) ≫ p) ^ n = specOverMap (scalarJet c n) ≫ p := by
  let L := specOverMap (leftBranch c) ≫ p
  let R := specOverMap (rightBranch c) ≫ p
  let D := specOverMap (diagonal c) ≫ p
  have hgeom : L * R = D := by
    apply wedge_ext c
    · simp only [L, R, D, comp_mul, ← Category.assoc, specOverMap_comp]
      change (specOverMap (AlgHom.id k B) ≫ p) * (specOverMap (constHom c) ≫ p) =
        specOverMap (AlgHom.id k B) ≫ p
      rw [h, _root_.mul_one]
    · simp only [L, R, D, comp_mul, ← Category.assoc, specOverMap_comp]
      change (specOverMap (constHom c) ≫ p) * (specOverMap (AlgHom.id k B) ≫ p) =
        specOverMap (AlgHom.id k B) ≫ p
      rw [h, _root_.one_mul]
  induction n with
  | zero => rw [pow_zero, scalarJet_zero, ← specOverMap_comp, Category.assoc, h, comp_one]
  | succ n ih =>
    have e := congrArg (fun a ↦ specOverMap (foldBranches c n) ≫ a) hgeom
    simp only [L, R, D, comp_mul, ← Category.assoc, specOverMap_comp, fold_right,
      fold_diagonal] at e
    rw [pow_succ (specOverMap (quotientJet c) ≫ p), ih]
    exact e
set_option backward.isDefEq.respectTransparency false in
/-- Pullback by a power prime to the characteristic is injective on the
Noetherian stalk at the identity of a monoid scheme over a field. -/
theorem exists_injective_power_stalk (G : Over (Spec (.of k))) [MonObj G]
    [IsLocallyNoetherian G.left] (n : ℕ) (hn : (n : k) ≠ 0) :
    let x := η[G].left (closedPoint k)
    let B := G.left.presheaf.stalk x
    ∃ F : B ⟶ B, Function.Injective F.hom ∧
      Spec.map F ≫ G.left.fromSpecStalk x =
        G.left.fromSpecStalk x ≫ ((𝟙 G : G ⟶ G) ^ n).left := by
  let e := η[G]
  let x := e.left (closedPoint k)
  let B := G.left.presheaf.stalk x
  let i := G.left.fromSpecStalk x
  let s := Spec.preimage (i ≫ G.hom)
  let := s.hom.toAlgebra
  let p : specOver k B ⟶ G := Over.homMk i (Spec.map_preimage _).symm
  let ε := Scheme.stalkClosedPointTo e.left
  have hε : Spec.map ε ≫ i = e.left := Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
  have hs : s ≫ ε = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, Spec.map_preimage, ← Category.assoc, hε, e.w]
    rfl
  let c : B →ₐ[k] k :=
    { ε.hom with commutes' := fun a ↦ congrArg (fun f : CommRingCat.of k ⟶ _ ↦ f a) hs }
  have : IsLocalHom c.toRingHom := inferInstanceAs (IsLocalHom ε.hom)
  have hconst : specOverMap (constHom c) ≫ p = 1 := by
    ext1
    change Spec.map (ε ≫ s) ≫ i = Spec.map s ≫ e.left
    rw [Spec.map_comp, Category.assoc, hε]
  let P := (𝟙 G : G ⟶ G) ^ n
  have hP : e ≫ P = e := by simp [e, P, comp_pow, one_eq_one]
  have hfix : P.left x = x :=
    congrArg (fun f : 𝟙_ (Over (Spec (.of k))) ⟶ G ↦ f.left (closedPoint k)) hP
  have hcenter : (i ≫ P.left) (closedPoint B) = x := by
    change P.left (i (closedPoint B)) = x
    rw [show i (closedPoint B) = x from Scheme.fromSpecStalk_closedPoint, hfix]
  obtain ⟨F, hF⟩ := exists_stalk_value (i ≫ P.left) hcenter
  refine ⟨F, ?_, hF⟩
  have heq : F ≫ CommRingCat.ofHom (quotientJet c).toRingHom =
      CommRingCat.ofHom (scalarJet c n).toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono i).mp
    rw [Spec.map_comp F _, Category.assoc, hF]
    have he := pow_jet c p hconst n
    have hPcomp (T : Over (Spec (.of k))) (t : T ⟶ G) : t ≫ P = t ^ n := by simp [P, comp_pow]
    rw [← hPcomp] at he
    exact congrArg CommaMorphism.left he
  have hc : RingHom.ker c.toRingHom = maximalIdeal B :=
    ker_eq_maximalIdeal _ (fun a ↦ ⟨algebraMap k B a, c.commutes a⟩)
  apply injective_of_cotangent_scalar F.hom (c := (n : B))
  · simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hn).map s.hom
  · intro b hb
    have hcb : c b = 0 := hc.ge hb
    rw [← hc]
    apply Ideal.Quotient.eq.mp
    have hv := congrArg (fun f : B ⟶ CommRingCat.of (FirstOrder c) ↦ f b) heq
    change Ideal.Quotient.mk _ (F.hom b) =
      Ideal.Quotient.mk _ ((n : B) * (b - algebraMap k B (c b)) + algebraMap k B (c b)) at hv
    simpa only [hcb, map_zero, sub_zero, add_zero] using hv
end FirstOrder
section Power
variable {k : Type u} [Field k]
/-- A power prime to the characteristic is surjective on a proper
irreducible monoid scheme. Its closed image contains the generic point,
which specializes to the identity. -/
theorem surjective_power_of_irreducible (G : Over (Spec (.of k))) [MonObj G]
    [IsProper G.hom] [IrreducibleSpace G.left] (n : ℕ) (hn : (n : k) ≠ 0) :
    Surjective ((𝟙 G : G ⟶ G) ^ n).left := by
  let P := ((𝟙 G : G ⟶ G) ^ n).left
  have : IsProper (P ≫ G.hom) := by rw [Over.w]; infer_instance
  have : IsProper P := .of_comp _ G.hom
  have hZ : IsClosed (Set.range P) := P.isClosedMap.isClosed_range
  have := LocallyOfFiniteType.isLocallyNoetherian G.hom
  let x := η[G].left (closedPoint k)
  let i := G.left.fromSpecStalk x
  obtain ⟨F, hF, hcomp⟩ := exists_injective_power_stalk G n hn
  have hd : DenseRange (Spec.map F) := by
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical F.hom).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hF]
    exact bot_le
  have hi : ∀ t, i t ∈ Set.range P := by
    apply isClosed_property hd (hZ.preimage i.continuous)
    intro t
    exact ⟨i t, (congrArg (fun g : Spec (G.left.presheaf.stalk x) ⟶ G.left ↦ g t) hcomp).symm⟩
  have hg : genericPoint G.left ∈ Set.range i := by
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes _
  obtain ⟨t, ht⟩ := hg
  exact ⟨fun y ↦ (genericPoint_specializes y).mem_closed hZ (ht ▸ hi t)⟩
/-- Multiplication by `n` is surjective on a proper connected group scheme
over an algebraically closed field in which `n` is nonzero. -/
theorem surjective_power_of_connected (G : Over (Spec (.of k))) [IsAlgClosed k]
    [GrpObj G] [IsProper G.hom] [ConnectedSpace G.left] (n : ℕ) (hn : (n : k) ≠ 0) :
    Surjective ((𝟙 G : G ⟶ G) ^ n).left := by
  have := Submission.Lib.AbelianHomExtension.irreducible_group_over_algClosed k G
  exact surjective_power_of_irreducible G n hn
end Power
end Submission.Lib.GroupSchemePower
