import Submission.Obl.Mazur__prime_level_jacobian_neron_model.PointExpansion
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.AffineChart
import Submission.Obl.Mazur__prime_level_chart_compactification.SmoothCurve
import Submission.Obl.Mazur__prime_level_chart_compactification.DVRFibers
import Submission.Lib.PrimeChartGenericFiber
import Submission.Lib.AbelianHomExtension
import Submission.Lib.ValuativeHomExtension
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits IsLocalRing MonoidalCategory TopologicalSpace
open Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
open Submission.Obl.Mazur__prime_level_chart_compactification
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- A section over a local ring factors through an affine chart around its center. -/
theorem affine_chart_of_section {R : Type u} [CommRing R] [IsLocalRing R]
    (X : Over (Spec (.of R))) (s : 𝟙_ (Over (Spec (.of R))) ⟶ X)
    (U : X.left.Opens) (hU : s.left (closedPoint R) ∈ U) :
    ∃ (A : CommRingCat.{u}) (_ : Algebra R A) (j : chartOver R A ⟶ X)
      (_ : IsOpenImmersion j.left) (b : A →ₐ[R] R),
      Spec.map (CommRingCat.ofHom b.toRingHom) ≫ j.left = s.left ∧ Set.range j.left ⊆ U := by
  obtain ⟨A, k, hk, hx, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset hU
  obtain ⟨α, hα⟩ := Spec.map_surjective (k ≫ X.hom)
  let : Algebra R A := α.hom.toAlgebra
  let j : chartOver R A ⟶ X := Over.homMk k hα.symm
  let d := IsOpenImmersion.lift k s.left (local_range_subset s.left k.opensRange hx)
  have hd : d ≫ k = s.left := IsOpenImmersion.lift_fac ..
  obtain ⟨β, hβ⟩ := Spec.map_surjective d
  have hp : Spec.map β ≫ Spec.map α = 𝟙 _ := by
    rw [hβ, hα, ← Category.assoc, hd]; exact s.w
  have heq : α ≫ β = 𝟙 _ := by apply Spec.map_injective; simpa using hp
  let b : A →ₐ[R] R := ⟨β.hom, fun z ↦ congrArg (fun t : CommRingCat.of R ⟶ _ => t z) heq⟩
  exact ⟨A, inferInstance, j, hk, b, hβ ▸ hd, hsub⟩
theorem domain_stalk_of_smooth_section {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] (X : Over (Spec (.of R))) [Smooth X.hom]
    (s : 𝟙_ (Over (Spec (.of R))) ⟶ X) : IsDomain (X.left.presheaf.stalk (s.left (closedPoint R))) := by
  obtain ⟨A, _, j, hj, b, h, -⟩ := affine_chart_of_section X s ⊤ trivial
  have : Algebra.Smooth R A := (RingHom.smooth_algebraMap).mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (show Smooth (chartOver R A).hom from j.w ▸ inferInstanceAs (Smooth (j.left ≫ X.hom))))
  let a := Spec.map (CommRingCat.ofHom b.toRingHom)
  let z := a (closedPoint R)
  have hz : j.left z = s.left (closedPoint R) := congrArg (fun t : Spec (.of R) ⟶ X.left => t _) h
  rw [← hz]
  have : IsDomain ((chartOver R A).left.presheaf.stalk z) := domain_stalk_section b
  exact Function.Injective.isDomain (j.left.stalkMap z).hom (ConcreteCategory.bijective_of_isIso _).injective
/-- A marked smooth integral variety is geometrically integral. -/
theorem geometricallyIntegral_of_smooth_section {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [IsIntegral X.left] [Smooth X.hom] [QuasiSeparated X.hom] (s : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    GeometricallyIntegral X.hom := by
  obtain ⟨A, _, j, hj, b, h, -⟩ := affine_chart_of_section X s ⊤ trivial
  let a := Spec.map (CommRingCat.ofHom b.toRingHom)
  have : Nonempty (chartOver k A).left := ⟨a (closedPoint k)⟩
  have : Nonempty (Spec A) := ⟨a (closedPoint k)⟩
  have : IsDomain A := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion j.left)
  have : Algebra.Smooth k A := (RingHom.smooth_algebraMap).mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (show Smooth (chartOver k A).hom from j.w ▸ inferInstanceAs (Smooth (j.left ≫ X.hom))))
  have : GeometricallyIntegral (chartOver k A).hom := geometricallyIntegral_of_smooth_point b
  have : IsDominant j.left := ⟨j.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : QuasiCompact (j.left ≫ X.hom) := j.w ▸ inferInstanceAs (QuasiCompact (Spec.map _))
  have := QuasiCompact.of_comp j.left X.hom
  have := IsSchemeTheoreticallyDominant.of_isDominant j.left
  exact Lib.PrimeChartGenericFiber.geometricallyIntegral_of_dense j
/-- A point with a domain as its stalk has an integral open neighborhood in a
reduced Noetherian scheme. Remove the components missing this point. -/
theorem integral_open_of_domain_stalk (X : Scheme.{u}) [IsReduced X] [NoetherianSpace X]
    (x : X) [IsDomain (X.presheaf.stalk x)] : ∃ U : X.Opens, x ∈ U ∧ IsIntegral U := by
  let Z := irreducibleComponent x
  have hz : Z ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  let bad := irreducibleComponents X \ {Z}
  have hcl : IsClosed (⋃₀ bad) := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_sUnion
    fun T hT ↦ isClosed_of_mem_irreducibleComponents _ hT.1
  let U : X.Opens := ⟨(⋃₀ bad)ᶜ, hcl.isOpen_compl⟩
  have hx : x ∈ U := by
    rintro ⟨T, ⟨hT, hne⟩, hx⟩
    exact hne ((component_eq_closure_generalizations hT hx).trans
      (component_eq_closure_generalizations hz mem_irreducibleComponent).symm)
  have hsub : (U : Set X) ⊆ Z := by
    intro y hy
    by_contra hn
    exact hy ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y,
      fun (e : irreducibleComponent y = Z) ↦ hn (e ▸ mem_irreducibleComponent)⟩, mem_irreducibleComponent⟩
  have eq : closure (U : Set X) = Z := by
    apply (isClosed_of_mem_irreducibleComponents Z hz).closure_subset_iff.mpr hsub |>.antisymm
    simpa only [Set.inter_eq_right.mpr hsub] using
      subset_closure_inter_of_isPreirreducible_of_isOpen hz.1.2 U.isOpen ⟨x, mem_irreducibleComponent, hx⟩
  have : IrreducibleSpace U := Subtype.irreducibleSpace (isIrreducible_iff_closure.mp (eq ▸ hz.1))
  exact ⟨U, hx, isIntegral_of_irreducibleSpace_of_isReduced U⟩
/-- Base change of a section, viewed again as a section. -/
def sectionOnFiber {S T : Scheme.{u}} (i : T ⟶ S) {X : Over S} (s : 𝟙_ (Over S) ⟶ X) :
    𝟙_ (Over T) ⟶ (Over.pullback i).obj X :=
  Over.homMk (pullback.lift (i ≫ s.left) (𝟙 _) (by simp [s.w])) (pullback.lift_snd ..)
private theorem integral_of_range_in_open {Y Z : Scheme.{u}} (U : Y.Opens) [IsIntegral U]
    (j : Z ⟶ Y) [IsOpenImmersion j] [Nonempty Z] (h : Set.range j ⊆ U) : IsIntegral Z := by
  let t := IsOpenImmersion.lift U.ι j (by simpa only [Scheme.Opens.range_ι] using h)
  have ht : t ≫ U.ι = j := IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion (t ≫ U.ι) := ht ▸ inferInstanceAs (IsOpenImmersion j)
  have := IsOpenImmersion.of_comp t U.ι
  exact isIntegral_of_isOpenImmersion t
/-- Around a section of a quasi-compact smooth scheme over a DVR, remove the
other components in the total space and in the closed fiber. The resulting
smooth affine chart has geometrically integral fibers. -/
private theorem integral_trait_chart_qc (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (X : Over (Spec (.of R))) [Smooth X.hom]
    [QuasiCompact X.hom] (s : 𝟙_ (Over (Spec (.of R))) ⟶ X) :
    ∃ (U : Over (Spec (.of R))) (j : U ⟶ X), IsOpenImmersion j.left ∧ Smooth U.hom ∧
      QuasiCompact U.hom ∧ GeometricallyIntegral U.hom ∧ s.left (closedPoint R) ∈ Set.range j.left := by
  let k := ResidueField R
  let c := Spec.map (CommRingCat.ofHom (residue R))
  let F := Over.pullback c
  let Xk := F.obj X
  let v := pullback.fst X.hom c
  let sk := sectionOnFiber c s
  have hclosed : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _ (residue_surjective (R := R))
  have : Smooth Xk.hom := inferInstanceAs (Smooth (pullback.snd X.hom c))
  have : QuasiCompact Xk.hom := inferInstanceAs (QuasiCompact (pullback.snd X.hom c))
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have := QuasiCompact.compactSpace_of_compactSpace Xk.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian Xk.hom
  have : IsNoetherian X.left := {}
  have : IsNoetherian Xk.left := {}
  have := Lib.AbelianHomExtension.reduced_smooth_over_domain R X.hom
  have := Lib.AbelianHomExtension.reduced_smooth_over_domain k Xk.hom
  have := domain_stalk_of_smooth_section X s
  have := domain_stalk_of_smooth_section Xk sk
  obtain ⟨U, hxU, hUi⟩ := integral_open_of_domain_stalk X.left (s.left (closedPoint R))
  obtain ⟨V, hxV, hVi⟩ := integral_open_of_domain_stalk Xk.left (sk.left (closedPoint k))
  have hv : sk.left ≫ v = c ≫ s.left := pullback.lift_fst ..
  have hc : v (sk.left (closedPoint k)) = s.left (closedPoint R) := by
    exact (congrArg (fun t : Spec (.of k) ⟶ X.left => t (closedPoint k)) hv).trans
      (congrArg s.left (PrimeSpectrum.comap_residue R (closedPoint k)))
  let bad := v '' (V : Set Xk.left)ᶜ
  have hbad : IsClosed bad := v.isClosedEmbedding.isClosedMap _ V.isOpen.isClosed_compl
  let W : X.left.Opens := U ⊓ ⟨badᶜ, hbad.isOpen_compl⟩
  have hx : s.left (closedPoint R) ∈ W := by
    refine ⟨hxU, ?_⟩
    rintro ⟨y, hy, he⟩
    exact hy ((v.isClosedEmbedding.injective (he.trans hc.symm)) ▸ hxV)
  obtain ⟨A, _, j, hj, b, hb, hr⟩ := affine_chart_of_section X s W hx
  let D := chartOver R A
  let d : 𝟙_ (Over (Spec (.of R))) ⟶ D := Over.homMk (Spec.map (CommRingCat.ofHom b.toRingHom)) (by
    rw [← j.w, ← Category.assoc, hb]; exact s.w)
  have hsmooth : Smooth D.hom := j.w ▸ inferInstanceAs (Smooth (j.left ≫ X.hom))
  have : Nonempty D.left := ⟨d.left (closedPoint R)⟩
  have hD : IsIntegral D.left := integral_of_range_in_open U j.left (fun x hx ↦ (hr hx).1)
  refine ⟨D, j, hj, hsmooth, inferInstanceAs (QuasiCompact (Spec.map _)), ?_,
    d.left (closedPoint R), congrArg (fun f : Spec (.of R) ⟶ X.left => f (closedPoint R)) hb⟩
  apply geometricallyIntegral_of_dvr_fibers K
  · let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let Y := (Over.pullback i).obj D
    let t := sectionOnFiber i d
    have : Nonempty Y.left := ⟨t.left (closedPoint K)⟩
    have : IsOpenImmersion i := Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
    have : IsIntegral Y.left := isIntegral_of_isOpenImmersion (pullback.fst D.hom i)
    have : Smooth Y.hom := inferInstanceAs (Smooth (pullback.snd D.hom i))
    have : QuasiSeparated D.hom := inferInstanceAs (QuasiSeparated (Spec.map _))
    have : QuasiSeparated Y.hom := inferInstanceAs (QuasiSeparated (pullback.snd D.hom i))
    exact geometricallyIntegral_of_smooth_section Y t
  · let Y := F.obj D
    let t := sectionOnFiber c d
    have : Nonempty Y.left := ⟨t.left (closedPoint k)⟩
    let l := (F.map j).left
    have sq := Lib.GroupHomExtension.base_change_square c j
    have : IsOpenImmersion l := MorphismProperty.of_isPullback sq.flip hj
    have : IsIntegral Y.left := by
      apply integral_of_range_in_open V l
      rintro _ ⟨y,rfl⟩
      by_contra hn
      exact (hr (Set.mem_range_self (f := j.left) ((pullback.fst D.hom c) y))).2
        ⟨l y, hn, congrArg (fun f : Y.left ⟶ X.left => f y) sq.w⟩
    have : Smooth Y.hom := inferInstanceAs (Smooth (pullback.snd D.hom c))
    have : QuasiSeparated D.hom := inferInstanceAs (QuasiSeparated (Spec.map _))
    have : QuasiSeparated Y.hom := inferInstanceAs (QuasiSeparated (pullback.snd D.hom c))
    exact geometricallyIntegral_of_smooth_section Y t
/-- Every section on an arbitrary smooth trait scheme has an open affine
neighborhood with geometrically integral fibers. -/
theorem integral_trait_chart (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (X : Over (Spec (.of R))) [Smooth X.hom]
    (s : 𝟙_ (Over (Spec (.of R))) ⟶ X) :
    ∃ (U : Over (Spec (.of R))) (j : U ⟶ X), IsOpenImmersion j.left ∧ Smooth U.hom ∧
      QuasiCompact U.hom ∧ GeometricallyIntegral U.hom ∧ s.left (closedPoint R) ∈ Set.range j.left := by
  obtain ⟨A, _, j, hj, b, hb, -⟩ := affine_chart_of_section X s ⊤ trivial
  let D := chartOver R A
  let d : 𝟙_ (Over (Spec (.of R))) ⟶ D := Over.homMk (Spec.map (CommRingCat.ofHom b.toRingHom)) (by
    rw [← j.w, ← Category.assoc, hb]; exact s.w)
  have : Smooth D.hom := j.w ▸ inferInstanceAs (Smooth (j.left ≫ X.hom))
  have : QuasiCompact D.hom := inferInstanceAs (QuasiCompact (Spec.map _))
  obtain ⟨U, l, hl, hu, hq, hi, y, hy⟩ := integral_trait_chart_qc R K D d
  exact ⟨U, l ≫ j, inferInstanceAs (IsOpenImmersion (l.left ≫ j.left)), hu, hq, hi, y,
    (congrArg j.left hy).trans (congrArg (fun t : Spec (.of R) ⟶ X.left => t (closedPoint R)) hb)⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
