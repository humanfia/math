import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartPoles
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.RegularTrait
import Submission.Lib.AbelDegreeSpecialization.GenericDegree
import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Lib.SmoothCurveExtension.CurveStalk
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace CommonOpen
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open Submission.Lib.AbelDegreeSpecialization
open Submission.Lib.SmoothCurveExtension
open ChartPoles RegularTrait
universe u
noncomputable section
local instance dominant_open {X Y : Scheme.{u}} [IrreducibleSpace Y] [Nonempty X]
    (i : X ⟶ Y) [IsOpenImmersion i] : IsDominant i :=
  ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
theorem iso_field_of_open {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (i : X ⟶ Y) [IsOpenImmersion i] : IsIso (genericPullback i) := by
  let e := Y.presheaf.stalkCongr (Inseparable.of_eq (map_generic i).symm)
  exact inferInstanceAs (IsIso (e.hom ≫ i.stalkMap (genericPoint X)))
abbrev PoleAt {X : Scheme.{u}} [IsIntegral X] (F : X.functionField) (x : X) :=
  ∃ a : X.presheaf.stalk x, ¬ IsUnit a ∧ algebraMap (X.presheaf.stalk x) X.functionField a * F = 1
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
theorem regular_pull (m : X ⟶ Y) [IsDominant m] (F : Y.functionField) (x : X)
    (h : RegularAt F (m x)) : RegularAt (genericPullback m F) x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_, (RingHom.congr_fun (genericPullback_stalk m x) a).symm⟩
theorem regular_pull_iff (m : X ⟶ Y) [IsOpenImmersion m] (F : Y.functionField) (x : X) :
    RegularAt (genericPullback m F) x ↔ RegularAt F (m x) := by
  refine ⟨?_, regular_pull m F x⟩
  rintro ⟨a,ha⟩
  obtain ⟨b,rfl⟩ := (asIso (m.stalkMap x)).commRingCatIsoToRingEquiv.surjective a
  exact ⟨b,(genericPullback m).hom.injective ((RingHom.congr_fun (genericPullback_stalk m x) b).trans ha)⟩
theorem pole_pull (m : X ⟶ Y) [IsDominant m] (F : Y.functionField) (x : X)
    (h : PoleAt F (m x)) : PoleAt (genericPullback m F) x := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨m.stalkMap x a, (isUnit_map_iff (m.stalkMap x).hom a).not.mpr ha, ?_⟩
  calc _ = genericPullback m (algebraMap _ Y.functionField a * F) := by
             rw [map_mul]
             exact congrArg (· * _) (RingHom.congr_fun (genericPullback_stalk m x) a).symm
       _ = 1 := by rw [he,map_one]
theorem pole_pull_iff (m : X ⟶ Y) [IsOpenImmersion m] (F : Y.functionField) (x : X) :
    PoleAt (genericPullback m F) x ↔ PoleAt F (m x) := by
  refine ⟨?_,pole_pull m F x⟩
  rintro ⟨a,ha,he⟩
  obtain ⟨b,rfl⟩ := (asIso (m.stalkMap x)).commRingCatIsoToRingEquiv.surjective a
  refine ⟨b, fun h ↦ ha (h.map _), (genericPullback m).hom.injective ?_⟩
  rw [map_one,map_mul]
  exact (congrArg (· * _) (RingHom.congr_fun (genericPullback_stalk m x) b)).trans he
variable {S D T : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [IsSeparated f]
    (j : D ⟶ X) [IsOpenImmersion j] (i : D ⟶ Y) [IsOpenImmersion i]
    (h : j ≫ f = i ≫ g)
    (u : T ⟶ X) [IsOpenImmersion u] (b : T ⟶ Y)
    (hb : b ≫ g = u ≫ f)
    (hD : pullback.snd j u ≫ b = pullback.fst j u ≫ i)
include h hb hD
omit [IsIntegral X] [IsIntegral Y] [IsOpenImmersion u] in
/-- If a map to the second model extends the common open, a point that maps
back into that open has the same center on the first model. -/
theorem centers [IsIntegral T] [Nonempty (pullback j u : Scheme.{u})]
    (x : T) (d : D) (he : b x = i d) : u x = j d := by
  let E := pullback b i
  let l := pullback.lift (pullback.snd j u) (pullback.fst j u) hD
  have : IsOpenImmersion l := by
    have : IsOpenImmersion (l ≫ pullback.fst b i) := by rw [pullback.lift_fst]; infer_instance
    exact IsOpenImmersion.of_comp l (pullback.fst b i)
  obtain ⟨z,hx,hd⟩ := Scheme.Pullback.exists_preimage_pullback x d he
  have : Nonempty E := ⟨z⟩
  have : IsIntegral E := isIntegral_of_isOpenImmersion (pullback.fst b i)
  have e : pullback.fst b i ≫ u = pullback.snd b i ≫ j := by
    refine ext_of_isDominant_of_isSeparated f ?_ l ?_
    · rw [Category.assoc,Category.assoc,h,← hb,pullback.condition_assoc]
    · simpa [l,← Category.assoc] using (pullback.condition (f := j) (g := u)).symm
  exact (congrArg u hx.symm).trans ((congr($(e) z)).trans (congrArg j hd))
omit h hb hD [IsIntegral X] [IsIntegral Y] [IsSeparated f] [IsOpenImmersion i] [IsOpenImmersion u] in
/-- Extend the shared open over the generic fiber, whose local rings are valuation rings. -/
theorem extend_generic {K : Type u} [Field K] [PerfectField K] [S.IsSeparated]
    [IsProper g] [IsIntegral T] (s : T ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 s]
    (hbase : j ≫ f = i ≫ g) [Nonempty (pullback j u : Scheme.{u})] :
    ∃ b : T ⟶ Y, b ≫ g = u ≫ f ∧ pullback.snd j u ≫ b = pullback.fst j u ≫ i := by
  have := SmoothOfRelativeDimension.smooth 1 s
  have := LocallyOfFiniteType.isLocallyNoetherian s
  let v := pullback.snd j u
  let w := pullback.fst j u
  have hsq : w ≫ j = v ≫ u := pullback.condition
  let a := v.isoOpensRange.inv ≫ w ≫ i
  have ha : a ≫ g = v.opensRange.ι ≫ (u ≫ f) := by
    simp only [a,Category.assoc,← hbase]
    rw [← Category.assoc w,hsq,Category.assoc, v.isoOpensRange_inv_comp_assoc]
  obtain ⟨b,⟨hb,he⟩,_⟩ := extend_from_open (u ≫ f) g v.opensRange v.denseRange
    (fun z _ ↦ valuationRing_stalk_of_smooth_curve s z) a ha
  refine ⟨b,hb,?_⟩
  calc v ≫ b = v.isoOpensRange.hom ≫ v.opensRange.ι ≫ b := (v.isoOpensRange_hom_ι_assoc b).symm
       _ = w ≫ i := by rw [he]; exact v.isoOpensRange.hom_inv_id_assoc _
end
noncomputable section
attribute [local instance] dominant_open
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [PerfectField K] [Algebra R K] [IsFractionRing R K]
variable {X Y D : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral D]
omit [PerfectField K] in
private theorem closed_not_generic :
    closedPoint R ∉ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  rintro ⟨z,hz⟩
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hp : π ∈ (closedPoint R).asIdeal := by
    change π ∈ maximalIdeal R
    rw [hπ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self π
  rw [← hz] at hp
  change algebraMap R K π ∈ z.asIdeal at hp
  rw [Subsingleton.elim z (closedPoint K)] at hp
  change algebraMap R K π ∈ maximalIdeal K at hp
  rw [maximalIdeal_eq_bot,Ideal.mem_bot] at hp
  exact hπ.ne_zero ((map_eq_zero_iff _ (IsFractionRing.injective R K)).mp hp)
include K in
/-- Transport a function with poles along the marked section from a proper
compactification of its neighborhood to the given smooth pointed curve. -/
theorem transport (f : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f] [IsSeparated f] (g : Y ⟶ Spec (.of R)) [IsProper g]
    (j : D ⟶ X) [IsOpenImmersion j] (i : D ⟶ Y) [IsOpenImmersion i]
    (hw : j ≫ f = i ≫ g) (c : Spec (.of R) ⟶ D) (hc : c ≫ j ≫ f = 𝟙 _)
    (F : Y.functionField) (hF : HasPoles (Set.range (c ≫ i)) F) :
    ∃ G : X.functionField, genericPullback j G = genericPullback i F ∧ HasPoles (Set.range (c ≫ j)) G := by
  let I := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let T := pullback f I
  let u := pullback.fst f I
  let s := pullback.snd f I
  have := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
  have : IsIntegral T := pullback_of_geometrically
    (GeometricallyIntegral.geometrically_isIntegral (f := f)) _ _
  let v := pullback.snd j u
  let w := pullback.fst j u
  obtain ⟨z₀,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (genericPoint D) (genericPoint T)
    ((map_generic j).trans (map_generic u).symm)
  have : Nonempty (pullback j u : Scheme.{u}) := ⟨z₀⟩
  have : IsIntegral (pullback j u : Scheme.{u}) := isIntegral_of_isOpenImmersion v
  obtain ⟨b,hb,hD⟩ := extend_generic f g j i u s hw
  have : IsDominant (v ≫ b) := hD ▸ inferInstanceAs (IsDominant (w ≫ i))
  have : IsDominant b := IsDominant.of_comp v b
  have := iso_field_of_open j
  let G := inv (genericPullback j) (genericPullback i F)
  have hjG : genericPullback j G = genericPullback i F :=
    congr($(IsIso.inv_hom_id (genericPullback j)) (genericPullback i F))
  have hG : genericPullback u G = genericPullback b F := by
    apply (genericPullback v).hom.injective
    have ev (a : X.functionField) : genericPullback v (genericPullback u a) =
        genericPullback w (genericPullback j a) := by
      change (genericPullback u ≫ genericPullback v) a = (genericPullback j ≫ genericPullback w) a
      rw [← genericPullback_comp,← genericPullback_comp]
      simp only [show v ≫ u = w ≫ j from pullback.condition.symm]
    have eb : genericPullback v (genericPullback b F) = genericPullback w (genericPullback i F) := by
      change (genericPullback b ≫ genericPullback v) F = (genericPullback i ≫ genericPullback w) F
      rw [← genericPullback_comp,← genericPullback_comp]
      simp only [show v ≫ b = w ≫ i from hD]
    rw [ev,hjG,eb]
  have hclosed : IsClosedImmersion (c ≫ j) := by
    have : IsClosedImmersion ((c ≫ j) ≫ f) := (Category.assoc ..).trans hc ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
    exact IsClosedImmersion.of_comp _ f
  let Z := Set.range (c ≫ j)
  let O : X.Opens := ⟨Zᶜ,(c ≫ j).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hm (d : D) : j d ∈ Z ↔ i d ∈ Set.range (c ≫ i) := by
    constructor
    · rintro ⟨s,hs⟩
      exact ⟨s,congrArg i (j.isOpenEmbedding.injective hs)⟩
    · rintro ⟨s,hs⟩
      exact ⟨s,congrArg j (i.isOpenEmbedding.injective hs)⟩
  refine ⟨G,hjG,⟨?_,?_⟩⟩
  · apply regular_of_generic_and_open (K := K) f O j.opensRange G
    · rintro _ hx ⟨z,rfl⟩
      apply (regular_pull_iff u G z).mp
      rw [hG]
      apply regular_pull b F z (hF.regular _ ?_)
      rintro ⟨y,hy⟩
      exact hx ⟨y,(centers f g j i hw u b hb hD z (c y) hy.symm).symm⟩
    · refine ⟨j (c (closedPoint R)),⟨_,rfl⟩,?_⟩
      rintro ⟨z,hz⟩
      apply closed_not_generic (K := K) (R := R)
      refine ⟨s z,?_⟩
      exact (congr($(pullback.condition (f := f) (g := I)) z)).symm.trans
        ((congrArg f hz).trans (congr($(hc) (closedPoint R))))
    · rintro _ ho ⟨d,rfl⟩
      apply (regular_pull_iff j G d).mp
      rw [hjG]
      exact regular_pull i F d (hF.regular _ ((hm d).not.mp ho))
  · rintro _ ⟨y,rfl⟩
    apply (pole_pull_iff j G (c y)).mp
    rw [hjG]
    exact pole_pull i F (c y) (hF.pole _ ⟨y,rfl⟩)
end
end CommonOpen
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
