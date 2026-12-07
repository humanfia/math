import Mathlib
import Submission.Lib.HeckeChartTrace.Descent
namespace Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
open AlgebraicGeometry CategoryTheory Limits IsLocalRing MonObj
open Submission.Lib.HeckeChartTrace
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {S : Scheme.{u}} {X A D T : Over S}
/-- Lifts of a point through a correspondence. -/
abbrev Lifts (q : X ⟶ A) (a : T ⟶ A) := {b : T ⟶ X // b ≫ q = a}
private def precompLift (q : X ⟶ A) (a : T ⟶ A) {V : Over S} (v : V ⟶ T) :
    Lifts q a → Lifts q (v ≫ a) :=
  fun b ↦ ⟨v ≫ b.1, by rw [Category.assoc, b.2]⟩
private def fiberEquiv (q : X ⟶ A) (a : T ⟶ A) :
    Lifts q a ≃ {b : T.left ⟶ pullback q.left a.left // b ≫ pullback.snd _ _ = 𝟙 _} where
  toFun b := ⟨pullback.lift b.val.left (𝟙 _) (by simpa using congrArg Over.Hom.left b.2), by simp⟩
  invFun b := ⟨Over.homMk (b.val ≫ pullback.fst _ _) (by
    rw [← q.w, Category.assoc, pullback.condition_assoc, ← Category.assoc, b.2, Category.id_comp, a.w]),
    Over.OverMorphism.ext (by
      change (b.val ≫ pullback.fst _ _) ≫ q.left = _
      rw [Category.assoc, pullback.condition, ← Category.assoc, b.2, Category.id_comp])⟩
  left_inv b := Subtype.ext (Over.OverMorphism.ext (pullback.lift_fst ..))
  right_inv b := Subtype.ext (pullback.hom_ext (by simp) (by simpa using b.2.symm))
private theorem finite_fiber_of_open {X A T : Scheme.{u}} (q : X ⟶ A) (a : T ⟶ A)
    (U : A.Opens) (ha : Set.range a ⊆ U) [IsFinite (q ∣_ U)] : IsFinite (pullback.snd q a) := by
  let u := IsOpenImmersion.lift U.ι a (U.range_ι.symm ▸ ha)
  have hu : u ≫ U.ι = a := IsOpenImmersion.lift_fac ..
  let sq := (isPullback_morphismRestrict q U).flip
  have h := IsPullback.of_right' (IsPullback.of_hasPullback q (u ≫ U.ι)) sq
  have : IsFinite (pullback.snd q (u ≫ U.ι)) := MorphismProperty.of_isPullback (P := @IsFinite) h inferInstance
  rwa [hu] at this
private theorem discrete_finite_scheme {F : Type u} [Field F] {W : Scheme.{u}}
    (p : W ⟶ Spec (.of F)) [IsFinite p] : DiscreteTopology W ∧ Finite W := by
  have h : p ⁻¹' {closedPoint F} = Set.univ := Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim ..
  exact ⟨isDiscrete_univ_iff.mp (h ▸ p.isDiscrete_preimage_singleton _),
    Set.finite_univ_iff.mp (h ▸ p.finite_preimage_singleton _)⟩
private theorem factor_finite_point {F E : Type u} [Field F] [IsAlgClosed F] [Field E]
    {W : Scheme.{u}} (p : W ⟶ Spec (.of F)) [IsFinite p] (b : Spec (.of E) ⟶ W) :
    ∃ v : Spec (.of F) ⟶ W, v ≫ p = 𝟙 _ ∧ (b ≫ p) ≫ v = b := by
  have : DiscreteTopology W := (discrete_finite_scheme p).1
  obtain ⟨⟨x, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField E W).symm.surjective b
  let e := residueFieldIsoBase p x (isClosed_singleton (x := x))
  refine ⟨pointOfClosedPoint p x (isClosed_singleton (x := x)), by simp, ?_⟩
  change ((Spec.map φ ≫ W.fromSpecResidueField x) ≫ p) ≫ Spec.map e.hom ≫ W.fromSpecResidueField x = _
  rw [Category.assoc (Spec.map φ) _ p, ← SpecMap_residueFieldIsoBase_inv p x (isClosed_singleton (x := x))]
  change (Spec.map φ ≫ Spec.map e.inv) ≫ Spec.map e.hom ≫ _ = Spec.map φ ≫ _
  rw [Category.assoc, ← Category.assoc (Spec.map e.inv), ← Spec.map_comp, e.hom_inv_id,
    Spec.map_id, Category.id_comp]
private theorem field_epi {F E : Type u} [Field F] [Field E] (v : Spec (.of E) ⟶ Spec (.of F)) :
    Epi v := by
  let φ := Spec.preimage v
  let : Algebra F E := φ.hom.toAlgebra
  have h := (flat_and_surjective_SpecMap_iff φ).mpr
    (show (algebraMap F E).FaithfullyFlat from RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  rw [Spec.map_preimage] at h
  have := h.1
  have := h.2
  exact Flat.epi_of_flat_of_surjective v
/-- Once the ground field of a finite fiber is algebraically closed,
extension of scalars induces a bijection on its points. -/
private theorem precompLift_bijective (q : X ⟶ A) {F E : Type u} [Field F] [IsAlgClosed F] [Field E]
    {s : Spec (.of F) ⟶ S} {s' : Spec (.of E) ⟶ S} (a : Over.mk s ⟶ A)
    [IsFinite (pullback.snd q.left a.left)] (v : Over.mk s' ⟶ Over.mk s) :
    Function.Bijective (precompLift q a v) := by
  have : Epi v.left := field_epi v.left
  have := Over.epi_of_epi_left v
  refine ⟨fun b c h ↦ Subtype.ext ((cancel_epi v).mp (congrArg Subtype.val h)), ?_⟩
  intro b
  let l := pullback.lift b.val.left v.left (congrArg Over.Hom.left b.2)
  obtain ⟨w, hw, ew⟩ := factor_finite_point (pullback.snd q.left a.left) l
  rw [show l ≫ pullback.snd _ _ = v.left from pullback.lift_snd ..] at ew
  refine ⟨(fiberEquiv q a).symm ⟨w,hw⟩, Subtype.ext (Over.OverMorphism.ext ?_)⟩
  change v.left ≫ w ≫ pullback.fst _ _ = b.val.left
  rw [← Category.assoc, ew, pullback.lift_fst]
/-- A group-valued trace of a nonempty finite fiber in characteristic zero.
After any algebraically closed field extension it is the sum of all lifts. -/
theorem trace_finite_fiber (q : X ⟶ A) (w : X ⟶ D) [MonObj D] [IsCommMonObj D]
    {F : Type u} [Field F] [CharZero F] {s : Spec (.of F) ⟶ S} (a : Over.mk s ⟶ A)
    (U : A.left.Opens) (hU : a.left (closedPoint F) ∈ U)
    (hq : a.left (closedPoint F) ∈ Set.range q.left) [IsFinite (q.left ∣_ U)] :
    ∃ (n : ℕ) (_ : 0 < n) (r : Over.mk s ⟶ D),
      ∀ (E : Type u) [Field E] [IsAlgClosed E] (s' : Spec (.of E) ⟶ S)
        (v : Over.mk s' ⟶ Over.mk s), ∃ e : Fin n ≃ Lifts q (v ≫ a),
          v ≫ r = ∏ j, (e j).val ≫ w := by
  classical
  let Ω := AlgebraicClosure F
  let u := extensionMap s Ω
  let a₀ := u ≫ a
  let π := pullback.snd q.left a₀.left
  have pt (y : Spec (.of Ω)) : a₀.left y = a.left (closedPoint F) :=
    congrArg a.left (Subsingleton.elim (α := Spec (.of F)) _ _)
  have : IsFinite π := finite_fiber_of_open q.left a₀.left U (by rintro _ ⟨y,rfl⟩; rw [pt]; exact hU)
  let W := pullback q.left a₀.left
  obtain ⟨y, hy⟩ := hq
  obtain ⟨z,-,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := q.left) (g := a₀.left)
    y (closedPoint Ω) (hy.trans (pt _).symm)
  have : Finite W := (discrete_finite_scheme π).2
  have : DiscreteTopology W := (discrete_finite_scheme π).1
  let I := Lifts q a₀
  let eqv := (fiberEquiv q a₀).trans (pointEquivClosedPoint π)
  have : Finite I := Finite.of_equiv _ eqv.symm
  have : Fintype I := Fintype.ofFinite _
  have : Nonempty I := ⟨eqv.symm ⟨z, isClosed_singleton⟩⟩
  obtain ⟨r, hr,-⟩ := existsUnique_trace s D (fun i : I ↦ i.val ≫ w) (by
    intro σ
    let c := conjugation s σ
    have hc : c ≫ u = u := Over.OverMorphism.ext (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext σ.commutes)))
    let f (i : I) : I := ⟨c ≫ i.val, by rw [Category.assoc, i.2]; exact (Category.assoc ..).symm.trans (congrArg (· ≫ a) hc)⟩
    have : Epi c.left := field_epi c.left
    have := Over.epi_of_epi_left c
    have inj : Function.Injective f := fun i j h ↦ Subtype.ext ((cancel_epi c).mp (congrArg Subtype.val h))
    exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj), fun i ↦ (Category.assoc ..).symm⟩)
  refine ⟨Fintype.card I, Fintype.card_pos, r, ?_⟩
  intro E _ _ s' v
  let ρ := Spec.preimage v.left
  let : Algebra F E := ρ.hom.toAlgebra
  let ψ : Ω →ₐ[F] E := IsAlgClosed.lift
  let t₀ := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have et : t₀ ≫ u.left = v.left := by
    change Spec.map _ ≫ Spec.map _ = v.left
    rw [← Spec.map_comp, ← Spec.map_preimage v.left]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ψ.commutes))
  let t : Over.mk s' ⟶ geometricDomain s Ω := Over.homMk t₀ (by
    change t₀ ≫ u.left ≫ s = s'; rw [← Category.assoc, et]; exact v.w)
  have ht : t ≫ u = v := Over.OverMorphism.ext et
  have hta : t ≫ a₀ = v ≫ a := (Category.assoc ..).symm.trans (congrArg (· ≫ a) ht)
  let e : I ≃ Lifts q (v ≫ a) := (Equiv.ofBijective _ (precompLift_bijective q a₀ t)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [hta])
  let h := (Fintype.equivFin I).symm
  refine ⟨h.trans e, ?_⟩
  let pre : (geometricDomain s Ω ⟶ D) →* (Over.mk s' ⟶ D) := ((yonedaMonObj D).map t.op).hom
  calc
    _ = t ≫ u ≫ r := (congrArg (· ≫ r) ht.symm).trans (Category.assoc ..)
    _ = _ := ?_
  rw [show u ≫ r = _ from hr]
  change pre (∏ i : I, i.val ≫ w) = _
  rw [map_prod]
  exact ((Equiv.prod_comp h (fun i : I ↦ pre (i.val ≫ w))).symm).trans
    (Finset.prod_congr rfl fun j _ ↦ (Category.assoc t (h j).val w).symm)
end
end Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
