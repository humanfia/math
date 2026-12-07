import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.CurveModel
import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.Multiplicity
import Submission.Lib.RationalCurveConstancy
namespace Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.HeckeChartTrace
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- Extend a rational evaluation to an integral algebra by taking a prime
above its kernel. The residue extension embeds in the algebraically closed field. -/
theorem extend_evaluation {R U k : Type u} [CommRing R] [CommRing U] [Field k] [IsAlgClosed k]
    [Algebra R U] [Algebra.IsIntegral R U] [FaithfulSMul R U]
    (φ : R →+* k) (hs : Function.Surjective φ) :
    ∃ w : U →+* k, w.comp (algebraMap R U) = φ := by
  let p := RingHom.ker φ
  have : p.IsMaximal := RingHom.ker_isMaximal_of_surjective φ hs
  obtain ⟨P, hm, ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := U) p
  let := Ideal.Quotient.field p
  let := Ideal.Quotient.field P
  let e := RingHom.quotientKerEquivOfSurjective hs
  let : Algebra (R ⧸ p) k := e.toRingHom.toAlgebra
  let h : (U ⧸ P) →ₐ[R ⧸ p] k := IsAlgClosed.lift
  refine ⟨h.toRingHom.comp (Ideal.Quotient.mk P), RingHom.ext fun r => ?_⟩
  exact h.commutes (Ideal.Quotient.mk p r)
/-- Base change of an affine point with a specified lift of its coordinates. -/
def affineLift {S : Scheme.{u}} {R A k : Type u} [CommRing R] [CommRing A] [CommRing k]
    [Algebra R A] {d : Spec (.of k) ⟶ S} {s : Spec (.of R) ⟶ S} (v : Over.mk d ⟶ Over.mk s)
    (φ : R →+* k) (hv : v.left = specMap φ)
    (δ : A →+* k) (hδ : δ.comp (algebraMap R A) = φ) :
    Over.mk d ⟶ Over.mk (specMap (algebraMap R A) ≫ s) :=
  Over.homMk (specMap δ) (by dsimp only [Over.mk_hom]; rw [specMap_comp_assoc, hδ, ← hv]; exact v.w)
/-- A finite cover of a Dedekind scheme has a trace in a proper commutative
group. Over an algebraically closed residue field of characteristic zero its
value is a sum over the sheets, with their local ramification multiplicities. -/
theorem trace_of_finite_cover {S : Scheme.{u}} [S.IsSeparated]
    (R A : Type u) [CommRing R] [IsDedekindDomain R] [CharZero R]
    [CommRing A] [IsDedekindDomain A] [Algebra R A] [Module.IsTorsionFree R A] [Module.Finite R A]
    (s : Spec (.of R) ⟶ S) (G : Over S) [GrpObj G] [IsCommMonObj G] [IsProper G.hom]
    (f : Over.mk (specMap (algebraMap R A) ≫ s) ⟶ G) :
    ∃ (Q : Over.mk s ⟶ G) (I : Type u) (_ : Fintype I),
      ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (d : Spec (.of k) ⟶ S)
        (φ : R →+* k) (_hs : Function.Surjective φ) (_hp : RingHom.ker φ ≠ ⊥)
        (v : Over.mk d ⟶ Over.mk s) (hv : v.left = specMap φ),
      ∃ (σ : I → A →+* k) (hσ : ∀ i, (σ i).comp (algebraMap R A) = φ),
        (∀ z : A →+* k, z.comp (algebraMap R A) = φ →
          Nat.card {i // σ i = z} = (RingHom.ker z).ramificationIdx R) ∧
        v ≫ Q = ∏ i, affineLift v φ hv (σ i) (hσ i) ≫ f := by
  classical
  let E := FractionRing R
  let F := FractionRing A
  let L := AlgebraicClosure E
  let : Algebra E F := FractionRing.liftAlgebra R F
  have : IsScalarTower R E F := FractionRing.isScalarTower_liftAlgebra R F
  have : FiniteDimensional E F := by
    have : IsIntegralClosure A R F := IsIntegralClosure.of_isIntegrallyClosed A R F
    have : Algebra.IsAlgebraic R F := (IsFractionRing.isAlgebraic_iff' R A F).mp inferInstance
    have : Algebra.IsAlgebraic E F := ⟨fun x => (IsFractionRing.isAlgebraic_iff R E F).mp (Algebra.IsAlgebraic.isAlgebraic x)⟩
    have := IsIntegralClosure.isLocalization R E F A
    exact Module.Finite.of_isLocalization R A (nonZeroDivisors R)
  let U := integralClosure R L
  let I := F →ₐ[E] L
  let b : I → A →ₐ[R] L := fun i => (i.restrictScalars R).comp (IsScalarTower.toAlgHom R A F)
  let emb (i : I) : A →ₐ[R] U :=
    (b i).codRestrict U fun x => (Algebra.IsIntegral.isIntegral (R := R) x).map (b i)
  let V := Over.mk (specMap (algebraMap R U) ≫ s)
  let c := specMap (algebraMap R E) ≫ s
  let j : geometricDomain c L ⟶ V := Over.homMk (specMap (algebraMap U L)) (by
    change specMap _ ≫ specMap _ ≫ s = specMap _ ≫ specMap _ ≫ s
    rw [specMap_comp_assoc, specMap_comp_assoc]
    rfl)
  let h (i : I) : V ⟶ Over.mk (specMap (algebraMap R A) ≫ s) :=
    Over.homMk (specMap (emb i).toRingHom) (by
      dsimp only [V, Over.mk_hom]
      rw [specMap_comp_assoc]; exact congrArg (fun g => specMap g ≫ s) (RingHom.ext (emb i).commutes))
  let perm (τ : L ≃ₐ[E] L) : Equiv.Perm I :=
    { toFun := fun i => τ.toAlgHom.comp i
      invFun := fun i => τ.symm.toAlgHom.comp i
      left_inv := fun i => AlgHom.ext fun x => τ.symm_apply_apply (i x)
      right_inv := fun i => AlgHom.ext fun x => τ.apply_symm_apply (i x) }
  obtain ⟨q, hq, -⟩ := existsUnique_trace c G (fun i => j ≫ h i ≫ f) (fun τ => ⟨perm τ, fun i => by
    simp only [← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    change (specMap τ.toRingHom ≫ specMap _) ≫ specMap _ = specMap _ ≫ specMap _
    simp only [specMap_comp]
    rfl⟩)
  obtain ⟨Q, hQ⟩ := Submission.Lib.RationalCurveConstancy.extend_dedekind_point R E s G q.left q.w
  let pr : V ⟶ Over.mk s := Over.homMk (specMap (algebraMap R U))
  have pre {V W : Over S} (l : W ⟶ V) (a : I → (V ⟶ G)) :
      l ≫ ∏ i, a i = ∏ i, l ≫ a i :=
    by
      let m : (V ⟶ G) →* (W ⟶ G) := ((yonedaMonObj G).map l.op).hom
      exact map_prod m a _
  have : IsDominant j.left := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
    (algebraMap U L)).mpr (le_trans ((RingHom.injective_iff_ker_eq_bot _).mp
      (Subtype.val_injective (p := (· ∈ U)))).le bot_le)⟩
  have : IsReduced V.left := inferInstanceAs (IsReduced (Spec (.of (↥U))))
  have H : pr ≫ Q = ∏ i, h i ≫ f := by
    apply Submission.Lib.SmoothCurveExtension.restrict_injective j
    change j ≫ pr ≫ Q = j ≫ ∏ i, h i ≫ f
    rw [pre, ← hq]
    apply Over.OverMorphism.ext
    change specMap (algebraMap U L) ≫ specMap (algebraMap R U) ≫ Q.left =
      specMap (algebraMap E L) ≫ q.left
    rw [← hQ, specMap_comp_assoc, specMap_comp_assoc]
    rfl
  refine ⟨Q, I, inferInstance, ?_⟩
  intro k _ _ _ d φ hs hp v hv
  have : FaithfulSMul R (↥U) := (faithfulSMul_iff_algebraMap_injective ..).mpr <|
    Function.Injective.of_comp (f := algebraMap (↥U) L) <|
      (algebraMap E L).injective.comp (IsFractionRing.injective R E)
  obtain ⟨w, hw⟩ := extend_evaluation (U := U) φ hs
  let σ (i : I) := w.comp (emb i).toRingHom
  have hσ (i : I) : (σ i).comp (algebraMap R A) = φ := by
    ext x
    exact (congrArg w ((emb i).commutes x)).trans (RingHom.congr_fun hw x)
  refine ⟨σ, hσ, fun z hz => fiber_card_of_trace φ hs hp σ hσ (fun x => ?_) z hz, ?_⟩
  · have et : algebraMap R U (Algebra.intTrace R A x) = ∑ i, emb i x := by
      apply (show Function.Injective (algebraMap U L) from Subtype.val_injective)
      refine Eq.trans ?_ (map_sum (algebraMap (↥U) L).toAddMonoidHom (fun i : I => emb i x) Finset.univ).symm
      change algebraMap E L (algebraMap R E (Algebra.intTrace R A x)) = ∑ i : I, i (algebraMap A F x)
      rw [Algebra.algebraMap_intTrace_fractionRing, trace_eq_sum_embeddings]
    rw [← hw, RingHom.comp_apply, et]
    exact map_sum w.toAddMonoidHom (fun i : I => emb i x) Finset.univ
  · let a := affineLift v φ hv w hw
    have ev : a ≫ pr = v := Over.OverMorphism.ext (by
      change specMap w ≫ specMap _ = v.left
      rw [specMap_comp, hw, hv])
    calc
      v ≫ Q = (a ≫ pr) ≫ Q := congrArg (· ≫ Q) ev.symm
      _ = ∏ i, a ≫ h i ≫ f := by rw [Category.assoc, H, pre]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        rw [← Category.assoc]
        congr 1
        exact Over.OverMorphism.ext (specMap_comp _ _)
end
end Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
