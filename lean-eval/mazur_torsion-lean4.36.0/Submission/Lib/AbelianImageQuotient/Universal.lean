-- Adapted from: here:o050
import Mathlib
import Submission.Lib.GeometricDivisorDescent
namespace Submission.Lib.AbelianImageQuotient
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TopologicalSpace Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.GeometricDivisorDescent Submission.Lib.AbelianRigidity
noncomputable section
private abbrev QScheme := Spec (.of ℚ)
/-- Connected-finite factorization for abelian variety homomorphisms, supplied
by the prime chart library's connected-finite factor theorem. -/
abbrev ConnectedFactorization : Prop :=
  ∀ (J B : AbelianScheme (Spec (.of ℚ))) (h : J.group ⟶ B.group), h.hom.hom ≠ 1 →
    ∃ (D : AbelianScheme (Spec (.of ℚ))) (q : J.group ⟶ D.group) (m : D.group ⟶ B.group)
      (d : ℕ), q ≫ m = h ∧ GeometricallyConnected q.hom.hom.left ∧ IsFinite m.hom.hom.left ∧
      SmoothOfRelativeDimension (d + 1) D.group.X.hom
/-- Descent of maps that respect a presentation by geometric divisors. -/
abbrev DivisorDescent : Prop :=
  ∀ (X : Over (Spec (.of ℚ))), Smooth X.hom → IsProper X.hom → GeometricallyIntegral X.hom →
    ∀ (c : Over.mk (𝟙 (Spec (.of ℚ))) ⟶ X) (A B : AbelianScheme (Spec (.of ℚ)))
      (a : X ⟶ A.group.X) (f : X ⟶ B.group.X), c ≫ a = MonObj.one → c ≫ f = MonObj.one →
      Function.Surjective (value A a) → relations A a ⊆ relations B f →
      ∃! h : A.group.X ⟶ B.group.X, IsMonHom h ∧ a ≫ h = f
private def kernelSupport {J B : AbelianScheme QScheme} (h : J.group ⟶ B.group) :
    Closeds J.group.X.left := by
  have := B.proper
  exact ⟨h.hom.hom.left ⁻¹' Set.range η[B.group.X].left,
    η[B.group.X].left.isClosedMap.isClosed_range.preimage h.hom.hom.left.continuous⟩
private theorem kernelSupport_le_comp {J A B : AbelianScheme QScheme}
    (q : J.group ⟶ A.group) (h : A.group ⟶ B.group) :
    kernelSupport q ≤ kernelSupport (q ≫ h) := by
  intro x hx
  obtain ⟨s, hs⟩ := hx
  refine ⟨s, ?_⟩
  change η[B.group.X].left s = h.hom.hom.left (q.hom.hom.left x)
  rw [← hs, ← Scheme.Hom.comp_apply]
  exact congrArg (fun z : Over.mk (𝟙 QScheme) ⟶ B.group.X ↦ z.left s)
    (IsMonHom.one_hom h.hom.hom).symm
/-- A geometric point belongs to the closed kernel precisely when it
is killed as a point. The identity section is a closed immersion. -/
private theorem mem_kernelSupport_iff {J B : AbelianScheme QScheme} (h : J.group ⟶ B.group)
    (x : Points J.group.X) :
    x.left (IsLocalRing.closedPoint (AlgebraicClosure ℚ)) ∈ kernelSupport h ↔
      x ≫ h.hom.hom = 1 := by
  have := B.proper
  let y := (x ≫ h.hom.hom).left
  let e := η[B.group.X].left
  let pt := IsLocalRing.closedPoint (AlgebraicClosure ℚ)
  change y pt ∈ Set.range e ↔ _
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := y) (g := e) pt s hs.symm
    let π := pullback.fst y e
    have : Subsingleton (Over.mk (geometricPoint ℚ)).left := inferInstanceAs (Subsingleton (Spec (.of (AlgebraicClosure ℚ))))
    have : IsReduced (Over.mk (geometricPoint ℚ)).left := inferInstanceAs (IsReduced (Spec (.of (AlgebraicClosure ℚ))))
    have : Surjective π := ⟨fun t ↦ ⟨w, Subsingleton.elim _ t⟩⟩
    have : IsIso π := isIso_of_isClosedImmersion_of_surjective π
    let g := inv π ≫ pullback.snd y e
    have hy : g ≫ e = y := by
      rw [Category.assoc, ← pullback.condition]
      exact IsIso.inv_hom_id_assoc π y
    have hg : g = geometricPoint ℚ := by
      calc
        g = g ≫ e ≫ B.group.X.hom := by rw [show e ≫ B.group.X.hom = 𝟙 _ from η[B.group.X].w, Category.comp_id]
        _ = geometricPoint ℚ := by rw [← Category.assoc, hy]; exact (x ≫ h.hom.hom).w
    apply Over.OverMorphism.ext
    exact hy.symm.trans (congrArg (· ≫ e) hg)
  · intro he
    exact ⟨geometricPoint ℚ pt, (congrArg (fun z : Points B.group.X ↦ z.left pt) he).symm⟩
/-- A homomorphism constant on the geometric kernel of a surjection
descends uniquely to its target. -/
private theorem factor_of_kernelSupport_le (descend : DivisorDescent) {J A B : AbelianScheme QScheme}
    (q : J.group ⟶ A.group) (h : J.group ⟶ B.group)
    (hs : Surjective q.hom.hom.left) (hk : kernelSupport q ≤ kernelSupport h) :
    ∃! v : A.group ⟶ B.group, q ≫ v = h := by
  have := J.smooth
  have := A.smooth
  have := J.proper
  have := B.proper
  have := geometricallyIntegral_abelianScheme J
  have : LocallyOfFiniteType (q.hom.hom.left ≫ A.group.X.hom) := q.hom.hom.w ▸ inferInstance
  have := locallyOfFiniteType_of_comp q.hom.hom.left A.group.X.hom
  have surj : Function.Surjective (value A q.hom.hom) := by
    intro z
    obtain ⟨x, hx⟩ := Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective
      q.hom.hom (geometricPoint ℚ) z
    refine ⟨pointDifference x 1, ?_⟩
    change x ≫ q.hom.hom = z at hx
    rw [value_pointDifference, hx, one_comp, div_one]
  have rel' : relations A q.hom.hom ⊆ relations B h.hom.hom := by
    intro D hD
    let x := value J (𝟙 J.group.X) D
    have hx : x ≫ q.hom.hom = 1 := by
      rw [value_comp, Category.id_comp]; exact hD
    have hy := (mem_kernelSupport_iff h x).mp (hk ((mem_kernelSupport_iff q x).mpr hx))
    change value B h.hom.hom D = 1
    simpa only [x, value_comp, Category.id_comp] using hy
  obtain ⟨v, ⟨hm, hv⟩, hu⟩ := descend
    J.group.X J.smooth J.proper inferInstance η[J.group.X] A B q.hom.hom h.hom.hom
    (IsMonHom.one_hom _) (IsMonHom.one_hom _) surj rel'
  refine ⟨Grp.homMk v, Grp.hom_ext _ _ hv, ?_⟩
  intro g hg
  exact Grp.hom_ext _ _ (hu g.hom.hom ⟨inferInstance, congrArg (fun k ↦ k.hom.hom) hg⟩)
private abbrev abelianProduct (A B : AbelianScheme QScheme) : AbelianScheme QScheme := by
  have := A.smooth
  have := A.proper
  have := A.connected
  have := A.commutative
  have := B.smooth
  have := B.proper
  have := B.connected
  have := B.commutative
  exact {
    group := ⟨A.group.X ⊗ B.group.X⟩
    smooth := by change Smooth (pullback.fst _ _ ≫ _); infer_instance
    proper := by change IsProper (pullback.fst _ _ ≫ _); infer_instance
    connected := by change GeometricallyConnected (pullback.fst _ _ ≫ _); apply GeometricallyConnected.comp
    commutative := inferInstanceAs (IsCommMonObj (A.group.X ⊗ B.group.X)) }
/-- If a finite homomorphism kills the image of an abelian variety, that
image already vanishes. The fiber of the finite map at the identity is affine. -/
private theorem zero_of_finite_comp {J A B : AbelianScheme QScheme}
    (a : J.group ⟶ A.group) (m : A.group ⟶ B.group) [IsFinite m.hom.hom.left]
    (ha : a.hom.hom ≫ m.hom.hom = 1) : a.hom.hom = 1 := by
  have := J.proper
  have := geometricallyIntegral_abelianScheme J
  have := GeometricallyIntegral.isIntegral_of_subsingleton J.group.X.hom
  let e := η[B.group.X].left
  let g := pullback.lift a.hom.hom.left J.group.X.hom (congrArg Over.Hom.left ha :
    a.hom.hom.left ≫ m.hom.hom.left = J.group.X.hom ≫ e)
  have : IsAffine (𝟙_ (Over QScheme)).left := inferInstanceAs (IsAffine QScheme)
  have : IsAffine (pullback m.hom.hom.left e) :=
    isAffine_of_isAffineHom (pullback.snd m.hom.hom.left e)
  have hg := affine_map_eq_of_section ℚ J.group.X.hom η[J.group.X].left η[J.group.X].w g
  have eq := congrArg (· ≫ pullback.fst m.hom.hom.left e) hg
  dsimp only at eq
  have gf : g ≫ pullback.fst m.hom.hom.left e = a.hom.hom.left := pullback.lift_fst ..
  rw [gf, Category.assoc, Category.assoc, gf] at eq
  apply Over.OverMorphism.ext
  change a.hom.hom.left = J.group.X.hom ≫ η[A.group.X].left
  exact eq.trans (congrArg (J.group.X.hom ≫ ·) (congrArg Over.Hom.left (IsMonHom.one_hom a.hom.hom)))
/-- A homomorphism kills the images of every endomorphism in the family. -/
def KillsEndomorphisms {J B : AbelianScheme (Spec (.of ℚ))} (S : Set (J.group ⟶ J.group))
    (h : J.group ⟶ B.group) : Prop := ∀ s ∈ S, s.hom.hom ≫ h.hom.hom = 1
private abbrev trivialAbelian : AbelianScheme QScheme where
  group := Grp.trivial (Over QScheme)
  smooth := inferInstanceAs (Smooth (𝟙 QScheme))
  proper := inferInstanceAs (IsProper (𝟙 QScheme))
  connected := by
    change GeometricallyConnected (𝟙 QScheme)
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
    apply (pullback.snd (𝟙 QScheme) y).homeomorph.connectedSpace_iff.mpr
    infer_instance
  commutative := inferInstanceAs (IsCommMonObj (𝟙_ (Over QScheme)))
private theorem surjective_factor_kills (factor : ConnectedFactorization) {J B : AbelianScheme QScheme}
    {S : Set (J.group ⟶ J.group)} (h : J.group ⟶ B.group) (hh : KillsEndomorphisms S h) :
    ∃ (D : AbelianScheme QScheme) (q : J.group ⟶ D.group) (m : D.group ⟶ B.group),
      q ≫ m = h ∧ Surjective q.hom.hom.left ∧ KillsEndomorphisms S q := by
  by_cases hz : h.hom.hom = 1
  · let q : J.group ⟶ trivialAbelian.group := default
    let m : trivialAbelian.group ⟶ B.group := default
    have := J.connected
    refine ⟨trivialAbelian, q, m, Grp.hom_ext _ _ hz.symm,
      (inferInstanceAs (Surjective J.group.X.hom)), ?_⟩
    intro s hs
    exact Subsingleton.elim _ (1 : J.group.X ⟶ 𝟙_ _)
  · obtain ⟨D, q, m, d, hm, hconn, hfinite, _⟩ :=
      factor J B h hz
    refine ⟨D, q, m, hm, inferInstance, fun s hs ↦ ?_⟩
    apply zero_of_finite_comp (s ≫ q) m
    change (s.hom.hom ≫ q.hom.hom) ≫ m.hom.hom = 1
    rw [Category.assoc]
    exact (congrArg (fun a : J.group ⟶ B.group ↦ s.hom.hom ≫ a.hom.hom) hm).trans (hh s hs)
/-- Quotient of an abelian variety by the sum of the images of any family
of rational endomorphisms. A finite product suffices to attain the minimal
kernel by Noetherianity. -/
theorem exists_quotient_killing_endomorphisms (factor : ConnectedFactorization)
    (descend : DivisorDescent) (J : AbelianScheme (Spec (.of ℚ)))
    (S : Set (J.group ⟶ J.group)) :
    ∃ (E : AbelianScheme (Spec (.of ℚ))) (q : J.group ⟶ E.group),
      Surjective q.hom.hom.left ∧ KillsEndomorphisms S q ∧
        ∀ (B : AbelianScheme (Spec (.of ℚ))) (h : J.group ⟶ B.group), KillsEndomorphisms S h →
          ∃! v : E.group ⟶ B.group, q ≫ v = h := by
  classical
  have := J.proper
  have := LocallyOfFiniteType.isLocallyNoetherian J.group.X.hom
  have := QuasiCompact.compactSpace_of_compactSpace J.group.X.hom
  have : IsNoetherian J.group.X.left := ⟨⟩
  let F : Set (Closeds J.group.X.left) := {K | ∃ (B : AbelianScheme QScheme) (h : J.group ⟶ B.group),
    Surjective h.hom.hom.left ∧ KillsEndomorphisms S h ∧ kernelSupport h = K}
  have hF : F.Nonempty := by
    let u : J.group ⟶ trivialAbelian.group := default
    have := J.connected
    refine ⟨_, trivialAbelian, u, inferInstanceAs (Surjective J.group.X.hom), ?_, rfl⟩
    intro s _
    exact Subsingleton.elim _ (1 : J.group.X ⟶ 𝟙_ _)
  obtain ⟨K, ⟨E, q, hs, hk, rfl⟩, hmin⟩ := wellFounded_lt.has_min F hF
  refine ⟨E, q, hs, hk, fun B h hh ↦ factor_of_kernelSupport_le descend q h hs ?_⟩
  let P := abelianProduct E B
  let a : J.group ⟶ P.group := Grp.homMk (lift q.hom.hom h.hom.hom)
  let l : P.group ⟶ E.group := Grp.homMk (fst E.group.X B.group.X)
  let r : P.group ⟶ B.group := Grp.homMk (snd E.group.X B.group.X)
  have hal : a ≫ l = q := Grp.hom_ext _ _ (lift_fst ..)
  have har : a ≫ r = h := Grp.hom_ext _ _ (lift_snd ..)
  have ha : KillsEndomorphisms S a := by
    intro s hS
    change s.hom.hom ≫ lift q.hom.hom h.hom.hom = (1 : J.group.X ⟶ E.group.X ⊗ B.group.X)
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, hk s hS, one_comp]
    · rw [Category.assoc, lift_snd, hh s hS, one_comp]
  obtain ⟨D, g, m, hg, hs', hk'⟩ := surjective_factor_kills factor a ha
  have below {V : AbelianScheme QScheme} (v : P.group ⟶ V.group) :
      kernelSupport g ≤ kernelSupport (a ≫ v) := by
    rw [← hg, Category.assoc]
    exact kernelSupport_le_comp _ _
  have hle : kernelSupport g ≤ kernelSupport q := hal ▸ below l
  have hn := hmin (kernelSupport g) ⟨D, g, hs', hk', rfl⟩
  exact (eq_of_le_of_not_lt hle hn).ge.trans (har ▸ below r)
end
end Submission.Lib.AbelianImageQuotient
