import Submission.Lib.TwoChartConnectedness
namespace Submission.Lib.FiniteProjectiveLineFiber
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.TwoChartConnectedness
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R A B D K : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing D] [CommRing K]
variable [Algebra R A] [Algebra R B] [Algebra R D] {X : Scheme.{u}}
private abbrev pointSet (s : X ⟶ Spec (.of R)) (π : R) :=
  {x : X | π ∈ (s x).asIdeal}
private def closedChart (s : X ⟶ Spec (.of R)) (π : R) (u : Spec (.of A) ⟶ X)
    (hu : u ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    PrimeSpectrum (A ⧸ Ideal.span {algebraMap R A π}) → pointSet s π :=
  fun a ↦ ⟨u (PrimeSpectrum.comap (reduceBy (algebraMap R A π)) a), by
    change π ∈ ((u ≫ s) _).asIdeal
    rw [hu]
    change reduceBy (algebraMap R A π) (algebraMap R A π) ∈ a.asIdeal
    rw [show reduceBy (algebraMap R A π) (algebraMap R A π) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    exact a.asIdeal.zero_mem⟩
private theorem closedChart_covers (s : X ⟶ Spec (.of R)) (π : R) (u : Spec (.of A) ⟶ X)
    (hu : u ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (x : pointSet s π) (hx : x.1 ∈ Set.range u) : x ∈ Set.range (closedChart s π u hu) := by
  obtain ⟨a, ha⟩ := hx
  have hπ := x.prop
  change π ∈ (s x.1).asIdeal at hπ
  rw [← ha, ← Scheme.Hom.comp_apply, hu] at hπ
  have hr : (a : PrimeSpectrum A) ∈ Set.range (PrimeSpectrum.comap (reduceBy (algebraMap R A π))) := by
    change a ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {algebraMap R A π})))
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      PrimeSpectrum.zeroLocus_span, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    exact hπ
  obtain ⟨a', ha'⟩ := hr
  exact ⟨a', Subtype.ext ((congrArg u ha').trans ha)⟩
/-- Preconnectedness of the fiber of a scheme with a two-affine cover. The
rings on both charts must have only constants as common sections, and the
cokernel on the overlap must be Noetherian over the base. -/
theorem preconnected_closed_fiber_of_affine_charts
    (s : X ⟶ Spec (.of R)) (u : Spec (.of A) ⟶ X) (v : Spec (.of B) ⟶ X)
    (hu : u ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hv : v ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hcover : ∀ x : X, x ∈ Set.range u ∨ x ∈ Set.range v)
    (f : A →ₐ[R] D) (g : B →ₐ[R] D)
    (hfg : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ u =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ v)
    [IsNoetherian R (D ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range))]
    (hconst : ∀ a b, f a = g b → ∃ r : R, algebraMap R A r = a ∧ algebraMap R B r = b)
    (π : R) [(Ideal.span {π}).IsMaximal] (q : R →+* K) (hq : Function.Surjective q)
    (hker : RingHom.ker q = Ideal.span {π}) :
    PreconnectedSpace ↥(pullback s (Spec.map (CommRingCat.ofHom q))) := by
  have hc : PreconnectedSpace (pointSet s π) := by
    apply preconnected_of_two_charts f g hconst π (closedChart s π u hu) (closedChart s π v hv)
    · exact (u.continuous.comp (PrimeSpectrum.continuous_comap _)).subtype_mk _
    · exact (v.continuous.comp (PrimeSpectrum.continuous_comap _)).subtype_mk _
    · intro x
      exact (hcover x.1).imp (closedChart_covers s π u hu x) (closedChart_covers s π v hv x)
    · funext z
      apply Subtype.ext
      exact congrArg (fun h : Spec (.of D) ⟶ X ↦ h (PrimeSpectrum.comap (reduceBy (algebraMap R D π)) z)) hfg
  let j := Spec.map (CommRingCat.ofHom q)
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ hq
  have hr : Set.range (pullback.fst s j) = pointSet s π := by
    rw [Scheme.Pullback.range_fst]
    change s ⁻¹' Set.range (PrimeSpectrum.comap q) = _
    rw [range_comap_of_surjective _ _ hq, hker, PrimeSpectrum.zeroLocus_span]
    ext x
    exact Set.singleton_subset_iff
  have : PreconnectedSpace ↥(Set.range (pullback.fst s j)) := hr ▸ hc
  let e := (IsPreimmersion.isEmbedding (pullback.fst s j)).toHomeomorph.symm
  exact e.surjective.denseRange.preconnectedSpace e.continuous
/-- The base algebra of sections of an open of a scheme over an affine ring. -/
abbrev openScalars (s : X ⟶ Spec (.of R)) (U : X.Opens) : Algebra R Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ s.appTop ≫ X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom.toAlgebra
/-- Restriction as a morphism of algebras over the affine base. -/
def restrictOver (s : X ⟶ Spec (.of R)) {U V : X.Opens} (h : V ≤ U) :
    let := openScalars s U
    let := openScalars s V
    Γ(X, U) →ₐ[R] Γ(X, V) :=
  let := openScalars s U
  let := openScalars s V
  { (X.presheaf.map (homOfLE h).op).hom with
    commutes' := fun r ↦ by
      change ((Scheme.ΓSpecIso (.of R)).inv ≫ s.appTop ≫ X.presheaf.map (homOfLE le_top).op ≫
        X.presheaf.map (homOfLE h).op) r = _
      rw [← Functor.map_comp]
      rfl }
theorem fromSpec_over_base (s : X ⟶ Spec (.of R)) {U : X.Opens} (hU : IsAffineOpen U) :
    let := openScalars s U
    hU.fromSpec ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) := by
  change hU.fromSpec ≫ s = Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫
    s.appTop ≫ X.presheaf.map (homOfLE le_top).op)
  rw [Spec.map_comp, Spec.map_comp, ← hU.fromSpec_toSpecΓ, Category.assoc, Category.assoc,
    ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
private theorem glue_two_sections {U V : X.Opens} (hcov : U ⊔ V = ⊤) (a : Γ(X,U)) (b : Γ(X,V))
    (h : X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a =
      X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b) :
    ∃ z : Γ(X,⊤), X.presheaf.map (homOfLE le_top).op z = a ∧
      X.presheaf.map (homOfLE le_top).op z = b := by
  let W : Bool → X.Opens | false => U | true => V
  let c : (i : Bool) → Γ(X, W i) | false => a | true => b
  have hW : ⊤ ≤ iSup W := by simpa only [iSup_bool_eq, W, sup_comm V U, hcov] using
    (le_refl (⊤ : X.Opens))
  have hc : TopCat.Presheaf.IsCompatible X.presheaf W c := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact h
    · change X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op b =
        X.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op a
      generalize_proofs h₁ h₂
      revert h₁ h₂
      rw [inf_comm V U]
      exact fun _ _ ↦ h.symm
    · rfl
  obtain ⟨z, hz, -⟩ := X.sheaf.existsUnique_gluing' W ⊤ (fun _ ↦ homOfLE le_top) hW c hc
  exact ⟨z, hz false, hz true⟩
/-- The sole finiteness condition on the two-open cover for idempotent lifting. -/
def noetherianOverlap (s : X ⟶ Spec (.of R)) (U V : X.Opens) : Prop :=
  let := openScalars s U
  let := openScalars s V
  let := openScalars s (U ⊓ V)
  IsNoetherian R (Γ(X, U ⊓ V) ⧸ ((restrictOver s (inf_le_left : U ⊓ V ≤ U)).toLinearMap.range ⊔
    (restrictOver s (inf_le_right : U ⊓ V ≤ V)).toLinearMap.range))
/-- A two-affine-cover criterion for preconnectedness of the principal closed
fiber of a scheme whose global functions come from its base. -/
theorem preconnected_closed_fiber_of_affine_opens (s : X ⟶ Spec (.of R)) [IsIso s.appTop]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen (U ⊓ V))
    (hcov : U ⊔ V = ⊤) (hN : noetherianOverlap s U V)
    (π : R) [(Ideal.span {π}).IsMaximal] (q : R →+* K) (hq : Function.Surjective q)
    (hker : RingHom.ker q = Ideal.span {π}) :
    PreconnectedSpace ↥(pullback s (Spec.map (CommRingCat.ofHom q))) := by
  let := openScalars s U
  let := openScalars s V
  let := openScalars s (U ⊓ V)
  let f := restrictOver s (inf_le_left : U ⊓ V ≤ U)
  let g := restrictOver s (inf_le_right : U ⊓ V ≤ V)
  have : IsNoetherian R (Γ(X, U ⊓ V) ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range)) := hN
  apply preconnected_closed_fiber_of_affine_charts s hU.fromSpec hV.fromSpec
    (fromSpec_over_base s hU) (fromSpec_over_base s hV) _ f g _ _ π q hq hker
  · intro x
    rw [hU.range_fromSpec, hV.range_fromSpec]
    exact (hcov.ge (Set.mem_univ x) : x ∈ U ⊔ V)
  · exact (hU.map_fromSpec hW _).trans (hV.map_fromSpec hW _).symm
  · intro a b hab
    obtain ⟨z, hza, hzb⟩ := glue_two_sections hcov a b hab
    obtain ⟨r, hr⟩ := ((ConcreteCategory.isIso_iff_bijective
      ((Scheme.ΓSpecIso (.of R)).inv ≫ s.appTop)).mp inferInstance).surjective z
    exact ⟨r, (congrArg (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op) hr).trans hza,
      (congrArg (X.presheaf.map (homOfLE le_top : V ⟶ ⊤).op) hr).trans hzb⟩
end
end Submission.Lib.FiniteProjectiveLineFiber
