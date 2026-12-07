import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.Section
import Submission.Lib.AbelianRigidity
import Submission.Lib.SmoothCurveExtension.CurveExtension
namespace Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
open CategoryTheory.Limits hiding diag
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open IsLocalRing TensorProduct
open Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
open Submission.Lib.PointedAlbanese
universe u
variable {K : Type u} [Field K]
noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
private theorem diagonal_on_chart {A : Type u} [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.Smooth K A] (n : ℕ) [Algebra (MvPolynomial (Fin n) K) A]
    [Algebra.Etale (MvPolynomial (Fin n) K) A] {X B : Over (Spec (.of K))}
    [IsIntegral X.left] [IsIntegral (X ⊗ X).left] [B.left.IsSeparated] [LocallyOfFiniteType B.hom]
    (j : Over.mk (specAlg (A := K) (B := A)) ⟶ X) [IsOpenImmersion j.left]
    (p : (X ⊗ X).left.PartialMap B.left) [p.IsOver (X ⊗ X).hom B.hom]
    {D : CommRingCat.{u}} (w : Spec D ⟶ B.left) [IsOpenImmersion w]
    (good : ∀ x : X.left, ValuationRing (X.left.presheaf.stalk x) →
      ∃ h : (diag X).left x ∈ p.domain, p.hom ⟨_, h⟩ ∈ Set.range w) (x : PrimeSpectrum A) :
    (diag X).left (j.left x) ∈ p.toRationalMap.domain := by
  let C := A ⊗[K] A
  let s : C →ₐ[A] A := ⟨(Algebra.TensorProduct.lmul' K (S := A)).toRingHom, fun a => by
    change Algebra.TensorProduct.lmul' K (a ⊗ₜ[K] 1) = a
    simp⟩
  let k := (pullbackSpecIso K A A).inv ≫ (j ⊗ₘ j).left
  have : IsOpenImmersion (j ⊗ₘ j).left := by rw [Over.tensorHom_left]; infer_instance
  have : IsOpenImmersion k := by dsimp [k]; infer_instance
  have heq : Spec.map (CommRingCat.ofHom s.toRingHom) ≫ k = j.left ≫ (diag X).left := by
    rw [show k = _ ≫ _ from rfl, ← Category.assoc, ← diagonal_SpecMap K A]
    exact congrArg Over.Hom.left (diag_naturality j)
  have h (y : PrimeSpectrum A) : k (PrimeSpectrum.comap s y) = (diag X).left (j.left y) :=
    congrArg (fun m : Spec (.of A) ⟶ (X ⊗ X).left => m y) heq
  have : Nonempty (Spec (.of C)) := ⟨PrimeSpectrum.comap s x⟩
  have : IsDomain C := (affine_isIntegral_iff (.of C)).mp (isIntegral_of_isOpenImmersion k)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A C
  rw [← h]
  apply domain_along_section (MvPolynomial (Fin n) K) s (X ⊗ X).hom B.hom p k w
  intro y hy
  let e := (asIso (j.left.stalkMap y) ≪≫ Spec.stalkIso (.of A) y).commRingCatIsoToRingEquiv
  have hv : ValuationRing (X.left.presheaf.stalk (j.left y)) := ValuationRing.iff_dvd_total.mpr
    ⟨fun a b => by simpa using (ValuationRing.dvd_total (e a) (e b)).imp (map_dvd e.symm) (map_dvd e.symm)⟩
  change ∃ h : k (PrimeSpectrum.comap s y) ∈ p.domain, p.hom ⟨_, h⟩ ∈ Set.range w
  rw [h y]
  exact good _ hv
private theorem diagonal_over_field {X B : Over (Spec (.of K))} [Smooth X.hom]
    [IsIntegral X.left] [IsIntegral (X ⊗ X).left] [B.left.IsSeparated] [LocallyOfFiniteType B.hom]
    (p : (X ⊗ X).left.PartialMap B.left) [p.IsOver (X ⊗ X).hom B.hom]
    {D : CommRingCat.{u}} (w : Spec D ⟶ B.left) [IsOpenImmersion w]
    (good : ∀ x : X.left, ValuationRing (X.left.presheaf.stalk x) →
      ∃ h : (diag X).left x ∈ p.domain, p.hom ⟨_, h⟩ ∈ Set.range w) (x : X.left) :
    (diag X).left x ∈ p.toRationalMap.domain := by
  obtain ⟨A, v, hv, ⟨a,rfl⟩,-⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := X.left) (x := x) (U := ⊤) trivial
  let φ := Spec.preimage (v ≫ X.hom)
  let : Algebra K A := φ.hom.toAlgebra
  have hw : specAlg (A := K) (B := A) = v ≫ X.hom := Spec.map_preimage _
  have hs : Smooth (specAlg (A := K) (B := A)) := by rw [hw]; infer_instance
  have : Algebra.Smooth K A := RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  obtain ⟨t, ht, n, alg, tower, et⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := a.asIdeal)
  let A' := Localization.Away t
  let l := specAlg (A := A) (B := A')
  obtain ⟨y, hy⟩ : a ∈ Set.range l := by
    change a ∈ Set.range (PrimeSpectrum.comap (algebraMap A A'))
    rwa [PrimeSpectrum.localization_away_comap_range A' t]
  let j : Over.mk (specAlg (A := K) (B := A')) ⟶ X := Over.homMk (l ≫ v)
    (by rw [Category.assoc, ← hw, specAlg_comp]; rfl)
  have : IsOpenImmersion l := IsOpenImmersion.of_isLocalization (S := A') t
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (l ≫ v))
  have : Nonempty (Spec (.of A')) := ⟨y⟩
  have : IsDomain A' := (affine_isIntegral_iff (.of A')).mp (isIntegral_of_isOpenImmersion j.left)
  have : Algebra.Smooth K A' := Algebra.Smooth.comp K A A'
  rw [← hy]
  exact diagonal_on_chart n j p w good y
/-- Compatible morphisms on a smooth cover and a dense open glue on a smooth variety. -/
private theorem extend_via_cover {X B W U : Over (Spec (.of K))} [Smooth X.hom]
    [IsSeparated B.hom] (j : U ⟶ X) [IsOpenImmersion j.left] [IsDominant j.left]
    (r : U ⟶ B) (a : W ⟶ X) [Smooth a.left] [Surjective a.left] [QuasiCompact a.left]
    (c : W ⟶ B) (hc : ∀ {T : Over (Spec (.of K))} (v : T ⟶ W) (u : T ⟶ U),
      v ≫ a = u ≫ j → v ≫ c = u ≫ r) : ∃ g : X ⟶ B, j ≫ g = r := by
  let L := Over.mk (pullback.fst a.left a.left ≫ W.hom)
  let l : L ⟶ W := Over.homMk (pullback.fst a.left a.left)
  let m : L ⟶ W := Over.homMk (pullback.snd a.left a.left) (by
    change _ = _ ≫ W.hom; rw [← a.w, pullback.condition_assoc])
  have elm : l ≫ a = m ≫ a := Over.OverMorphism.ext pullback.condition
  let e := l ≫ a
  let P := Over.mk (pullback.fst e.left j.left ≫ L.hom)
  let b : P ⟶ L := Over.homMk (pullback.fst e.left j.left)
  let u : P ⟶ U := Over.homMk (pullback.snd e.left j.left) (by
    change _ = _ ≫ L.hom; rw [← j.w, ← pullback.condition_assoc, e.w])
  have eq : b ≫ e = u ≫ j := Over.OverMorphism.ext pullback.condition
  have : Smooth e.left := inferInstanceAs (Smooth (pullback.fst a.left a.left ≫ a.left))
  have : IsDominant b.left := by
    constructor
    change Dense (Set.range (pullback.fst e.left j.left))
    rw [Scheme.Pullback.range_fst]
    exact j.left.denseRange.preimage e.left.isOpenMap
  have : Smooth L.hom := by rw [← e.w]; infer_instance
  have : IsReduced L.left := Submission.Lib.AbelianHomExtension.reduced_smooth_over_domain K L.hom
  have he : l ≫ c = m ≫ c := by
    apply Submission.Lib.SmoothCurveExtension.restrict_injective b
    change b ≫ l ≫ c = b ≫ m ≫ c
    rw [← Category.assoc, hc (b ≫ l) u ((Category.assoc ..).trans eq),
      ← Category.assoc, hc (b ≫ m) u (by rw [Category.assoc, ← elm]; exact eq)]
  obtain ⟨g, hg⟩ := IsRegularEpi.exists_of_isKernelPair a.left (.of_hasPullback _) c.left
    (congrArg Over.Hom.left he)
  let g' : X ⟶ B := Over.homMk g (by rw [← cancel_epi a.left, ← Category.assoc, hg, c.w, a.w])
  have hgc : a ≫ g' = c := Over.OverMorphism.ext hg
  let P' := Over.mk (pullback.fst a.left j.left ≫ W.hom)
  let v : P' ⟶ W := Over.homMk (pullback.fst a.left j.left)
  let t : P' ⟶ U := Over.homMk (pullback.snd a.left j.left) (by
    change _ = _ ≫ W.hom; rw [← j.w, ← pullback.condition_assoc, a.w])
  have ht : v ≫ a = t ≫ j := Over.OverMorphism.ext pullback.condition
  have : Epi t.left := Flat.epi_of_flat_of_surjective (pullback.snd a.left j.left)
  have := Over.epi_of_epi_left t
  refine ⟨g', (cancel_epi t).mp ?_⟩
  rw [← Category.assoc, ← ht, Category.assoc, hgc, hc v t ht]
/-- Weil extension over a field. A rational map on a smooth proper geometrically
integral scheme with values in a proper group extends to the entire source. -/
theorem extend_to_proper_group (X B : Over (Spec (.of K))) [Smooth X.hom] [IsProper X.hom]
    [GeometricallyIntegral X.hom] [GrpObj B] [IsProper B.hom]
    (m : X.left.PartialMap B.left) [m.IsOver X.hom B.hom] :
    ∃ f : X ⟶ B, m.domain.ι ≫ f.left = m.hom := by
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral (X ⊗ X).left := inferInstanceAs (IsIntegral (pullback X.hom X.hom))
  have : B.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from B.hom]; infer_instance
  let G := m.toRationalMap.domain
  let U := overOpen X G
  let j := openIncl X G
  let r : U ⟶ B := regMap m
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion G.ι)
  have : IsDominant j.left := Opens.isDominant_ι m.toRationalMap.dense_domain
  let jj := j ⊗ₘ j
  have : IsOpenImmersion jj.left := by dsimp only [jj]; rw [Over.tensorHom_left]; infer_instance
  obtain ⟨y, hy⟩ := m.toRationalMap.dense_domain.nonempty
  let y₀ : U.left := ⟨y,hy⟩
  have : Nonempty (U ⊗ U).left := ⟨(diag U).left y₀⟩
  have : IsDominant jj.left := ⟨jj.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  let p := openPart jj (difference r)
  have : p.IsOver (X ⊗ X).hom B.hom := openPart_isOver jj (difference r)
  let D := p.toRationalMap.domain
  let d := regMap p
  obtain ⟨k, hk, hd⟩ := factor_regMap jj (difference r)
  have hdiag (x : X.left) : (diag X).left x ∈ D := by
    obtain ⟨R, w, hw, hw₀, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (X := B.left) (x := η[B].left (closedPoint K)) (U := ⊤) trivial
    have hwAll : Set.range η[B].left ⊆ Set.range w :=
      local_range_subset (L := K) η[B].left w.opensRange hw₀
    have hp : p.toRationalMap.toPartialMap.toRationalMap = p.toRationalMap := by simp
    change (diag X).left x ∈ p.toRationalMap.domain
    rw [← hp]
    apply diagonal_over_field p.toRationalMap.toPartialMap w _ x
    intro z hz
    let u : U.left := ⟨z, Submission.Lib.SmoothCurveExtension.mem_domain_of_valuationRing X.hom B.hom m z⟩
    let v := (diag U).left u
    have e : (openIncl (X ⊗ X) D).left (k.left v) = (diag X).left z :=
      congrArg (fun t : U ⟶ X ⊗ X => t.left u)
        ((Category.assoc ..).trans ((congrArg (diag U ≫ ·) hk).trans (diag_naturality j)))
    have val : d.left (k.left v) = (1 : U ⟶ B).left u :=
      congrArg (fun t : U ⟶ B => t.left u)
        ((Category.assoc ..).trans ((congrArg (diag U ≫ ·) hd).trans (difference_diag r)))
    rw [← e]
    exact ⟨(k.left v).2, val ▸ hwAll ⟨U.hom u, rfl⟩⟩
  let O := D ⊓ (snd X X).left ⁻¹ᵁ G
  let W := overOpen (X ⊗ X) O
  let w := openIncl (X ⊗ X) O
  let v : W ⟶ overOpen (X ⊗ X) D := Over.homMk ((X ⊗ X).left.homOfLE (inf_le_left : O ≤ D))
    (by change _ ≫ D.ι ≫ _ = _; simp [W, overOpen])
  have hv : v ≫ openIncl (X ⊗ X) D = w := Over.OverMorphism.ext (Scheme.homOfLE_ι _ (inf_le_left : O ≤ D))
  let b₀ := IsOpenImmersion.lift G.ι (w ≫ snd X X).left (by
    rw [G.range_ι]; rintro _ ⟨z,rfl⟩; exact z.2.2)
  have eb : b₀ ≫ G.ι = (w ≫ snd X X).left := IsOpenImmersion.lift_fac ..
  let b : W ⟶ U := Over.homMk b₀ (by
    change b₀ ≫ G.ι ≫ X.hom = _; rw [← Category.assoc, eb, Over.w])
  have hb : b ≫ j = w ≫ snd X X := Over.OverMorphism.ext eb
  let a := w ≫ fst X X
  have : Surjective a.left := difference_cover_surjective G (fun _ => ⟨y, hy, Subsingleton.elim ..⟩) D hdiag
  have : Smooth a.left := inferInstanceAs (Smooth (O.ι ≫ pullback.fst X.hom X.hom))
  have : IsProper (X ⊗ X).hom := by rw [Over.tensorObj_hom]; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian (X ⊗ X).hom
  have := QuasiCompact.compactSpace_of_compactSpace (X ⊗ X).hom
  have : IsNoetherian (X ⊗ X).left := ⟨⟩
  have : QuasiCompact a.left := inferInstanceAs (QuasiCompact (O.ι ≫ pullback.fst X.hom X.hom))
  let c := (v ≫ d) * (b ≫ r)
  obtain ⟨f, hf⟩ : ∃ f : X ⟶ B, j ≫ f = r := by
    apply extend_via_cover j r a c
    intro T t u e
    have h : lift u (t ≫ b) ≫ jj = t ≫ w := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa [jj, a] using e.symm
      · simp [jj, hb]
    have : Mono (openIncl (X ⊗ X) D).left := inferInstanceAs (Mono D.ι)
    have := Over.mono_of_mono_left (openIncl (X ⊗ X) D)
    have hvk : lift u (t ≫ b) ≫ k = t ≫ v :=
      (cancel_mono (openIncl (X ⊗ X) D)).mp (by rw [Category.assoc, hk, Category.assoc, hv]; exact h)
    change t ≫ ((v ≫ d) * (b ≫ r)) = u ≫ r
    rw [comp_mul, ← Category.assoc t v, ← hvk, Category.assoc, hd, difference, GrpObj.comp_div,
      lift_fst_assoc, lift_snd_assoc, Category.assoc, div_mul_cancel]
  refine ⟨f, ?_⟩
  calc
    m.domain.ι ≫ f.left = X.left.homOfLE m.le_domain_toRationalMap ≫ j.left ≫ f.left := by
      rw [← Category.assoc]; congr 1; exact (Scheme.homOfLE_ι ..).symm
    _ = m.hom := by rw [← Over.comp_left, hf]; exact m.toPartialMap_toRationalMap_restrict
end
end Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
