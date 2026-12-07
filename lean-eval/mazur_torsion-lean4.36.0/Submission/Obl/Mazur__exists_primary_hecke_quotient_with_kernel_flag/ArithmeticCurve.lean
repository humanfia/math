import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.IntegralModularDisk
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedProjectiveLine
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.DivisionCoordinates
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Lib.FiniteProjectiveLineFiber Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open MarkedProjectiveLine
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Algebra.toModule Ring.toIntAlgebra
local instance : IsZariskiLocalAtSource (@Smooth.{0}) :=
  HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0})
theorem over_int {A : Type} [CommRing A] (f g : Spec (.of A) ⟶ Spec (.of ℤ)) : f = g := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective f
  obtain ⟨b,rfl⟩ := Spec.map_surjective g
  exact congrArg Spec.map (CommRingCat.hom_ext (Subsingleton.elim a.hom b.hom))
variable (p : ℕ) [Fact p.Prime]
abbrev model : Over (Spec (.of ℤ)) := Over.mk (structureHom p)
abbrev chartOrder (i : Fin 2) :=
  MarkedModularOrders.order (if i = 0 then (sourceParameter p)⁻¹ else sourceParameter p)
def inclusion (i : Fin 2) : affine ℤ (chartOrder p i) ⟶ model p :=
  Over.homMk ((chartIso p i).inv ≫ (projection p ⁻¹ᵁ coordOpen ℤ i).ι) (over_int _ _)
theorem open_inclusion (i : Fin 2) : IsOpenImmersion (inclusion p i).left :=
  inferInstanceAs (IsOpenImmersion ((chartIso p i).inv ≫ (projection p ⁻¹ᵁ coordOpen ℤ i).ι))
theorem cover (x : (model p).left) : ∃ i, x ∈ Set.range (inclusion p i).left := by
  have hi (i : Fin 2) (h : x ∈ projection p ⁻¹ᵁ coordOpen ℤ i) : x ∈ Set.range (inclusion p i).left := by
    let y : (projection p ⁻¹ᵁ coordOpen ℤ i).toScheme := ⟨x,h⟩
    exact ⟨(chartIso p i).hom y,congrArg (fun f : _ ⟶ curve p ↦ f y)
      ((chartIso p i).hom_inv_id_assoc (projection p ⁻¹ᵁ coordOpen ℤ i).ι)⟩
  rcases Submission.Obl.Mazur__prime_level_chart_compactification.mem_coordinate_open ℤ (projection p x) with h | h
  · exact ⟨0,hi 0 h⟩
  · exact ⟨1,hi 1 h⟩
def disk : Spec (.of IntegralModularDisk.ZSeries) ⟶ (model p).left :=
  Spec.map (CommRingCat.ofHom (IntegralModularDisk.disk p)) ≫ (inclusion p 1).left
def cusp : Over.mk (𝟙 (Spec (.of ℤ))) ⟶ model p :=
  Over.homMk (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := ℤ))) ≫ disk p) (over_int _ _)
omit [Fact p.Prime] in
theorem integral : IsIntegral (model p).left :=
  inferInstanceAs (IsIntegral (markedLinePoint (sourceParameter p)).normalization)
private theorem global_of_section {X : Scheme} {R : Type} [CommRing R] [Nontrivial R]
    (f : X ⟶ Spec (.of R)) [IsIntegral X] [UniversallyClosed f]
    (s : Spec (.of R) ⟶ X) (hs : s ≫ f = 𝟙 _) : IsIso f.appTop := by
  let a := f.appTop.hom
  let b := s.appTop.hom
  let := a.toAlgebra
  have : Algebra.IsIntegral Γ(Spec (.of R),⊤) Γ(X,⊤) :=
    algebraMap_isIntegral_iff.mp (isIntegral_appTop_of_universallyClosed f)
  have h : b.comp a = RingHom.id _ := by
    change (f.appTop ≫ s.appTop).hom = _
    rw [← Scheme.Hom.comp_appTop,hs]
    rfl
  have hba : Function.LeftInverse b a := DFunLike.congr_fun h
  have hb : Function.Injective b := by
    apply (RingHom.injective_iff_ker_eq_bot b).mpr
    apply (RingHom.ker b).eq_bot_of_under_eq_bot (R := Γ(Spec (.of R),⊤))
    change (RingHom.ker b).comap a = ⊥
    rw [RingHom.comap_ker,h]
    exact (RingHom.injective_iff_ker_eq_bot (RingHom.id _)).mp Function.injective_id
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hba.injective,fun z ↦ ⟨b z,hb (hba (b z))⟩⟩
theorem global_functions : IsIso (structureHom p).appTop := by
  have := integral p
  have := proper_structure p
  exact global_of_section (structureHom p) (cusp p).left (cusp p).w
abbrev baseChange (S : Type) [CommRing S] := Over.pullback (scalarMap ℤ S)
abbrev fiber (S : Type) [CommRing S] := (baseChange S).obj (model p)
/-- Each closed fiber is connected, including the fibers at the discarded primes. -/
theorem connected (r : ℕ) [Fact r.Prime] : ConnectedSpace (fiber p (ZMod r)).left := by
  have := finite_projection p
  have := global_functions p
  let q := Int.castRingHom (ZMod r)
  have hs : Function.Surjective q := ZMod.intCast_surjective
  have hk : RingHom.ker q = Ideal.span {(r : ℤ)} := ZMod.ker_intCastRingHom r
  have : (Ideal.span {(r : ℤ)}).IsMaximal := hk ▸ RingHom.ker_isMaximal_of_surjective q hs
  have : PreconnectedSpace (fiber p (ZMod r)).left :=
    preconnected_fiber_finite_projective_line (projection p) (r : ℤ) q hs hk
  let i := scalarMap ℤ (ZMod r)
  let s : Spec (.of (ZMod r)) ⟶ (fiber p (ZMod r)).left :=
    pullback.lift (i ≫ (cusp p).left) (𝟙 _) (by
      rw [Category.assoc,(cusp p).w]
      exact (Category.comp_id i).trans (Category.id_comp i).symm)
  exact ⟨⟨s (IsLocalRing.closedPoint (ZMod r))⟩⟩
private theorem chart_cover (S : Type) [CommRing S] (x : (fiber p S).left) :
    ∃ i, x ∈ Set.range ((baseChange S).map (inclusion p i)).left := by
  let g := pullback.fst (model p).hom (scalarMap ℤ S)
  obtain ⟨i,y,hy⟩ := cover p (g x)
  let h := Submission.Lib.GroupHomExtension.base_change_square (scalarMap ℤ S) (inclusion p i)
  obtain ⟨w,hw,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := (inclusion p i).left) x y hy.symm
  exact ⟨i,h.isoPullback.inv w,(congrArg (fun f : _ ⟶ (fiber p S).left ↦ f w) h.isoPullback_inv_fst).trans hw⟩
/-- A single nonzero integer excludes all primes of nonsmooth reduction of the marked model. -/
theorem smooth_away : ∃ d : ℤ, d ≠ 0 ∧ ∀ (S : Type) [CommRing S], IsUnit (d : S) →
    Smooth (fiber p S).hom := by
  obtain ⟨d,hd,hs⟩ := MarkedModularOrders.smooth_orders (p := p)
  refine ⟨d,hd,?_⟩
  intro S _ hu
  let j (i : Fin 2) := ((baseChange S).map (inclusion p i)).left
  have hj (i : Fin 2) : IsOpenImmersion (j i) :=
    MorphismProperty.overPullbackMap (P := @IsOpenImmersion) (scalarMap ℤ S) _ (open_inclusion p i)
  let U (i : Fin 2) := (j i).opensRange
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) U
  · exact top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr (chart_cover p S x)
  · intro i
    have ha : Algebra.Smooth S (S ⊗[ℤ] chartOrder p i) := by
      fin_cases i
      · exact (hs S hu).2
      · exact (hs S hu).1
    let e := affineFiberIso ℤ S (chartOrder p i)
    have h : Smooth (affine S (S ⊗[ℤ] chartOrder p i)).hom :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr ha)
    have hv : Smooth ((baseChange S).obj (affine ℤ (chartOrder p i))).hom := by
      rw [← e.hom.w]
      infer_instance
    have hw : Smooth (j i ≫ (fiber p S).hom) :=
      ((baseChange S).map (inclusion p i)).w.symm ▸ hv
    change Smooth ((j i).opensRange.ι ≫ _)
    rw [← (j i).isoOpensRange_inv_comp,Category.assoc]
    exact IsZariskiLocalAtSource.comp (P := @Smooth) hw _
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
