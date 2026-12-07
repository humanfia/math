import Mathlib.AlgebraicGeometry.Normalization
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Stein
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.FiniteStein
import Submission.Lib.ValuativeHomExtension
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.FlatClosure
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory Limits
universe u
/-- A section through which the original map factors identifies a relative
normalization with its base. -/
theorem isIso_fromNormalization_of_section {V X : Scheme.{u}} (p : V ⟶ X)
    [QuasiCompact p] [QuasiSeparated p] (s : X ⟶ p.normalization)
    (hs : p ≫ s = p.toNormalization) (ht : s ≫ p.fromNormalization = 𝟙 _) :
    IsIso p.fromNormalization := by
  refine ⟨s, ?_, ht⟩
  apply Scheme.Hom.normalization.hom_ext p _ _ p.fromNormalization
  · rw [← Category.assoc, p.toNormalization_fromNormalization, hs, Category.comp_id]
  · simp [ht]
  · simp
/-- Changing the source by an isomorphism preserves relative normality. -/
theorem isIso_fromNormalization_of_iso_source {U V X : Scheme.{u}} (e : U ≅ V)
    (p : V ⟶ X) [QuasiCompact p] [QuasiSeparated p] (q : U ⟶ X)
    [QuasiCompact q] [QuasiSeparated q] (h : e.hom ≫ p = q) [IsIso q.fromNormalization] :
    IsIso p.fromNormalization := by
  let g := e.hom ≫ p.toNormalization
  have hg : q = g ≫ p.fromNormalization := by simp [g, h]
  let d := q.normalizationDesc g p.fromNormalization hg
  let s := inv q.fromNormalization ≫ d
  apply isIso_fromNormalization_of_section p s
  · apply (cancel_epi e.hom).mp
    rw [← Category.assoc, h]
    change q ≫ inv q.fromNormalization ≫ d = g
    nth_rw 1 [← q.toNormalization_fromNormalization]
    rw [Category.assoc, IsIso.hom_inv_id_assoc]
    exact q.toNormalization_normalizationDesc ..
  · simp [s, d, q.normalizationDesc_comp]
/-- A valuation ring is its own normalization in its fraction field. -/
theorem isIso_generic_fromNormalization (R K : Type u) [CommRing R] [IsDomain R]
    [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap R K))).fromNormalization := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let v := i.fromNormalization
  have hv : UniversallyClosed v := inferInstanceAs (UniversallyClosed i.fromNormalization)
  rw [UniversallyClosed.eq_valuativeCriterion] at hv
  let sq : ValuativeCommSq v := {
    R := R
    K := K
    i₁ := i.toNormalization
    i₂ := 𝟙 _
    commSq := ⟨by change i.toNormalization ≫ i.fromNormalization = i ≫ 𝟙 _; simp⟩ }
  have hl := hv.1 sq
  let s := sq.commSq.lift
  have h₁ : i ≫ s = i.toNormalization := sq.commSq.fac_left
  have h₂ : s ≫ v = 𝟙 _ := sq.commSq.fac_right
  exact isIso_fromNormalization_of_section i s h₁ h₂
/-- A section of an integral morphism given over the generic fiber of a smooth
test scheme extends over the entire test scheme. -/
theorem extend_section_integral_of_smooth {S T W Z : Scheme.{u}}
    (i : T ⟶ S) [QuasiCompact i] [QuasiSeparated i] [IsIso i.fromNormalization]
    (w : W ⟶ S) [Smooth w] (v : Z ⟶ W) [IsIntegralHom v]
    (g : pullback w i ⟶ Z) (hg : g ≫ v = pullback.fst w i) :
    ∃ s : W ⟶ Z, pullback.fst w i ≫ s = g ∧ s ≫ v = 𝟙 _ := by
  let p := pullback.snd i w
  let t := (pullbackSymmetry i w).hom ≫ g
  have ht : t ≫ v = p := by simp [t, hg, p]
  have hp : IsIso p.fromNormalization := by
    change IsIso (pullback.snd i w).fromNormalization
    rw [← i.normalizationPullback_snd w]
    infer_instance
  let d := p.normalizationDesc t v ht.symm
  have hd : p.toNormalization ≫ d = t := p.toNormalization_normalizationDesc ..
  have hd' : d ≫ v = p.fromNormalization := p.normalizationDesc_comp ..
  let s := inv p.fromNormalization ≫ d
  have hs : p ≫ s = t := by
    change p ≫ inv p.fromNormalization ≫ d = _
    nth_rw 1 [← p.toNormalization_fromNormalization]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, hd]
  refine ⟨s, ?_, ?_⟩
  · simpa [p, t, ← Category.assoc] using congrArg ((pullbackSymmetry i w).inv ≫ ·) hs
  · simp [s, hd']
/-- Normalizing in an integral cover of an open subscheme recovers that cover
on the open. The comparison is a pullback square before choosing any model. -/
theorem isPullback_toNormalization_of_integral {X U B : Scheme.{u}} (m : X ⟶ U)
    [IsIntegralHom m] (b : U ⟶ B) [IsOpenImmersion b] [QuasiCompact b] :
    IsPullback (m ≫ b).toNormalization m (m ≫ b).fromNormalization b := by
  let f := m ≫ b
  let H : IsPullback (𝟙 X) m f b := .of_horiz_isIso_mono ⟨by simp [f]⟩
  let a := H.isoPullback.hom
  have hfst : a ≫ pullback.fst f b = 𝟙 X := H.isoPullback_hom_fst
  have hsnd : a ≫ pullback.snd f b = m := H.isoPullback_hom_snd
  have : IsIntegralHom (pullback.snd f b) := by
    have : IsIso a := inferInstanceAs (IsIso H.isoPullback.hom)
    rw [show pullback.snd f b = inv a ≫ m by rw [← hsnd, IsIso.inv_hom_id_assoc]]
    infer_instance
  let l := a ≫ (pullback.snd f b).toNormalization ≫ f.normalizationPullback b
  have h₁ : l ≫ pullback.fst f.fromNormalization b = f.toNormalization := by
    simp only [l, Category.assoc, Scheme.Hom.toNormalization_normalizationPullback_fst]
    rw [← Category.assoc, hfst, Category.id_comp]
  have h₂ : l ≫ pullback.snd f.fromNormalization b = m := by
    simp only [l, Category.assoc, Scheme.Hom.normalizationPullback_snd,
      Scheme.Hom.toNormalization_fromNormalization, hsnd]
  have hi : IsIso l := by dsimp [l, a]; infer_instance
  exact IsPullback.of_iso (.of_hasPullback f.fromNormalization b)
    (asIso l).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [h₁, f]) (by simp [h₂]) (by simp [f]) (by simp)
/-- Relative normalization gives a flat integral model of an integral cover of
the generic fiber of a scheme over a DVR. -/
theorem exists_integral_cover_model {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Over (Spec (.of R))) (D : Over (Spec (.of K)))
    (m : D ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj B)
    [IsIntegralHom m.left] :
    ∃ (A : Over (Spec (.of R))) (v : A ⟶ B)
      (e : D ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A),
      IsIntegralHom v.left ∧ Flat A.hom ∧
      IsIso (pullback.fst A.hom (Spec.map (CommRingCat.ofHom (algebraMap R K)))).fromNormalization ∧
      (IsFinite (m.left ≫ pullback.fst B.hom (Spec.map (CommRingCat.ofHom (algebraMap R K)))).fromNormalization →
        IsFinite v.left) ∧
      e.hom ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map v = m := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have : IsOpenImmersion i := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  let b := pullback.fst B.hom i
  have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (pullback.fst B.hom i))
  have : QuasiCompact b := inferInstanceAs (QuasiCompact (pullback.fst B.hom i))
  let f := m.left ≫ b
  let A : Over (Spec (.of R)) := Over.mk (f.fromNormalization ≫ B.hom)
  let v : A ⟶ B := Over.homMk f.fromNormalization
  have hb := isPullback_toNormalization_of_integral m.left b
  have H : IsPullback f.toNormalization D.hom A.hom i := by
    change IsPullback (m.left ≫ b).toNormalization D.hom ((m.left ≫ b).fromNormalization ≫ B.hom) i
    have ht := hb.paste_vert (IsPullback.of_hasPullback B.hom i)
    simpa only [show m.left ≫ pullback.snd B.hom i = D.hom from m.w] using ht
  let e : D ≅ (Over.pullback i).obj A := Over.isoMk H.isoPullback H.isoPullback_hom_snd
  have : IsSchemeTheoreticallyDominant f.toNormalization := ⟨f.ker_toNormalization⟩
  have := Submission.Obl.Mazur__abelian_hom_connected_finite_factor.isIso_fromNormalization_toNormalization f
  have hn := isIso_fromNormalization_of_iso_source H.isoPullback (pullback.fst A.hom i)
    f.toNormalization H.isoPullback_hom_fst
  refine ⟨A, v, e, inferInstanceAs (IsIntegralHom f.fromNormalization),
    flat_of_dense_generic_scheme A.hom f.toNormalization D.hom H.w, hn, id, ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (H.isoPullback.hom ≫ pullback.lift _ _ _) ≫ b = m.left ≫ b
    change (H.isoPullback.hom ≫ pullback.lift _ _ _) ≫ pullback.fst B.hom i = f
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, H.isoPullback_hom_fst]
    exact f.toNormalization_fromNormalization
  · change (H.isoPullback.hom ≫ pullback.lift _ _ _) ≫ pullback.snd B.hom i = _
    rw [Category.assoc, pullback.lift_snd, H.isoPullback_hom_snd]
    exact m.w.symm
/-- A finite return map to a model of finite type over a characteristic-zero
DVR has a relatively normal model finite over the target and flat over the DVR. -/
theorem exists_finite_cover_model {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R] [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Over (Spec (.of R))) (D : Over (Spec (.of K)))
    [LocallyOfFiniteType B.hom] [AlgebraicGeometry.IsIntegral D.left] [Flat D.hom]
    (m : D ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj B)
    [IsFinite m.left] :
    ∃ (A : Over (Spec (.of R))) (v : A ⟶ B)
      (e : D ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A),
      IsFinite v.left ∧ Flat A.hom ∧
      IsIso (pullback.fst A.hom (Spec.map (CommRingCat.ofHom (algebraMap R K)))).fromNormalization ∧
      e.hom ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map v = m := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have : IsOpenImmersion i := Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  let b := pullback.fst B.hom i
  have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (pullback.fst B.hom i))
  have : QuasiCompact b := inferInstanceAs (QuasiCompact (pullback.fst B.hom i))
  let f := m.left ≫ b
  have h : f ≫ B.hom = D.hom ≫ i := by
    change (m.left ≫ pullback.fst B.hom i) ≫ B.hom = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ i) m.w
  have : Flat (f ≫ B.hom) := h ▸ inferInstanceAs (Flat (D.hom ≫ i))
  have hfin := finite_fromNormalization_over_dvr R f B.hom
  obtain ⟨A, v, e, _, hf, hn, hF, he⟩ := exists_integral_cover_model B D m
  exact ⟨A, v, e, hF hfin, hf, hn, he⟩
/-- Extend a generic lift when the test is integrally closed in its generic fiber. -/
theorem extend_generic_lift_of_normal {R K : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {W A B : Over (Spec (.of R))}
    [IsIso (pullback.fst W.hom (Spec.map (CommRingCat.ofHom (algebraMap R K)))).fromNormalization] (v : A ⟶ B) [IsIntegralHom v.left] (b : W ⟶ B)
    (g : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj W ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A)
    (hg : g ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map v =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map b) :
    ∃ s : W ⟶ A, (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map s = g ∧
      s ≫ v = b := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have : QuasiSeparated i := inferInstanceAs (QuasiSeparated (Spec.map _))
  let a := g.left ≫ pullback.fst A.hom i
  have ha : a ≫ v.left = pullback.fst W.hom i ≫ b.left := by
    simpa only [Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, a, i] using
      congrArg (fun k ↦ Over.Hom.left k ≫ pullback.fst B.hom i) hg
  let p := pullback.fst W.hom i
  let t := pullback.lift a p ha
  let k := p.normalizationDesc t (pullback.snd v.left b.left) (pullback.lift_snd ..).symm
  let s := inv p.fromNormalization ≫ k ≫ pullback.fst v.left b.left
  have hk : p.toNormalization ≫ k = t := p.toNormalization_normalizationDesc ..
  have hs : p ≫ s = a := by
    change p ≫ inv p.fromNormalization ≫ k ≫ _ = _
    nth_rw 1 [← p.toNormalization_fromNormalization]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, hk, pullback.lift_fst]
  have hs' : s ≫ v.left = b.left := by
    simp only [s, Category.assoc, pullback.condition]
    rw [← Category.assoc k, show k ≫ pullback.snd v.left b.left = _ from p.normalizationDesc_comp ..,
      IsIso.inv_hom_id_assoc]
  let s' : W ⟶ A := Over.homMk s (by rw [← v.w, ← Category.assoc, hs', b.w])
  refine ⟨s', ?_, Over.OverMorphism.ext hs'⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change pullback.lift _ _ _ ≫ pullback.fst A.hom i = a
    rw [pullback.lift_fst]
    exact hs
  · exact (pullback.lift_snd ..).trans g.w.symm
/-- Lift a map to an integral cover when a lift is given on the generic
fiber and the domain is smooth. -/
theorem extend_generic_lift {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {W A B : Over (Spec (.of R))}
    [Smooth W.hom] (v : A ⟶ B) [IsIntegralHom v.left] (b : W ⟶ B)
    (g : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj W ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A)
    (hg : g ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map v =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map b) :
    ∃ s : W ⟶ A, (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map s = g ∧
      s ≫ v = b := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have : IsIso i.fromNormalization := isIso_generic_fromNormalization R K
  let p := pullback.fst W.hom i
  have H : IsIso p.fromNormalization := by
    obtain ⟨s, hs, ht⟩ := extend_section_integral_of_smooth i W.hom p.fromNormalization
      p.toNormalization p.toNormalization_fromNormalization
    exact isIso_fromNormalization_of_section p s hs ht
  exact extend_generic_lift_of_normal v b g hg
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
