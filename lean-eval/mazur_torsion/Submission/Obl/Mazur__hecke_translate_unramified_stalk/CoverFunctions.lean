import Submission.Obl.Mazur__hecke_translate_unramified_stalk.ModularOverlap
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.RootBound
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
namespace OverlapPowers
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__prime_level_chart_compactification
open Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five (sectionMap)
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R]
  [IsIntegrallyClosed R] {X : Scheme.{u}}
private theorem roots_on_chart [IsIntegral X] (m : X ⟶ Proj (grading R)) [IsFinite m]
    [IsSchemeTheoreticallyDominant m] (i : Fin 2) :
    ∃ l, RootBound Γ(X, m ⁻¹ᵁ coordOpen R i) l := by
  let U := coordOpen R i
  let P := Γ(Proj (grading R), U)
  let A := Γ(X, m ⁻¹ᵁ U)
  have e : Nonempty (P ≃+* Polynomial R) := by
    fin_cases i
    · exact ⟨coordSectionsEquiv R (finiteLineEquiv R)⟩
    · exact ⟨coordSectionsEquiv R (affineEquiv R)⟩
  let E := e.some
  let θ := (m.app U).hom.comp E.symm.toRingHom
  let := θ.toAlgebra
  have hn : Nontrivial P := E.symm.injective.nontrivial
  have hi := m.app_injective U
  have : Nontrivial A := hi.nontrivial
  let hU := (coordAffine R i).preimage m
  have : Nonempty (m ⁻¹ᵁ U) := ⟨hU.isoSpec.inv (Classical.arbitrary (PrimeSpectrum A))⟩
  have : IsDomain A := inferInstanceAs (IsDomain Γ(X, m ⁻¹ᵁ U))
  have hf : θ.Finite := (IsFinite.finite_app m U (coordAffine R i)).comp (RingHom.Finite.of_surjective _ E.symm.surjective)
  have : Module.Finite (Polynomial R) A := hf
  exact rootBound_of_finite (Polynomial R) A (hi.comp E.symm.injective)
omit [IsDomain R] [CharZero R] [IsNoetherianRing R] [IsIntegrallyClosed R] in
private theorem powers_of_pair {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
    [Algebra R A] [Algebra R B] [Algebra R D]
    (f : A →ₐ[R] D) (g : B →ₐ[R] D) (aug : A →ₐ[R] R)
    [IsNoetherian R (D ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range))]
    (hconst : ∀ a b, f a = g b → ∃ r : R, algebraMap R A r = a ∧ algebraMap R B r = b)
    {l m : ℕ} (hl : RootBound A l) (hm : RootBound B m)
    (a : A) (b : B) (hab : (5:D) ∣ f a - g b) :
    BoundedFifths (a - algebraMap R A (aug a)) := by
  let F := f.comp (AlgHom.fst R A B)
  let G := g.comp (AlgHom.snd R A B)
  let δ := f.toLinearMap.coprod (-g.toLinearMap)
  have hδ : δ.range = f.toLinearMap.range ⊔ g.toLinearMap.range := by simp [δ, LinearMap.range_coprod]
  have : IsNoetherian R (D ⧸ δ.range) := hδ ▸ inferInstance
  obtain ⟨c,hc⟩ := Submission.Lib.TwoChartSections.lift_kernel δ (5:R)
  let z : A × B := (a - algebraMap R A (aug a), b - algebraMap R B (aug a))
  have hfg : (5:D) ∣ F z - G z := by
    change (5:D) ∣ f (_-_) - g (_-_)
    simpa only [map_sub,f.commutes,g.commutes,sub_sub_sub_cancel_right] using hab
  have hb := boundedFifths_of_overlap F.toRingHom G.toRingHom z _ c
    (rootBound_prod hl hm) hfg (by
      intro n k hk h
      obtain ⟨t,ht⟩ := h
      have hh : δ (z^k) = (5:R)^(n+c) • t := by simpa [δ, F, G, sub_eq_add_neg, Algebra.smul_def, map_ofNat] using ht
      obtain ⟨y,w,hy,hw⟩ := hc n _ _ hh
      have hy' : f y.1 = g y.2 := sub_eq_zero.mp (by simpa [δ, sub_eq_add_neg] using hy)
      obtain ⟨r,hr,hr'⟩ := hconst _ _ hy'
      have hy0 : aug z.1 = 0 := by simp [z]
      have he := congrArg (fun v : A × B => aug v.1) hw
      change aug (z.1^k) = aug (y.1 + (5:R)^n • w.1) at he
      rw [← hr, map_add, aug.commutes, map_pow, hy0, zero_pow hk, map_smul] at he
      have hr0 : r = (5:R)^n * (-aug w.1) := by simpa only [Algebra.algebraMap_self_apply, smul_eq_mul, mul_neg] using eq_neg_of_add_eq_zero_left he.symm
      refine ⟨(algebraMap R (A × B) (-aug w.1)) + w, ?_⟩
      rw [hw, show y = algebraMap R (A × B) r from Prod.ext hr.symm hr'.symm, hr0,
        map_mul, map_pow, map_ofNat, mul_add, Algebra.smul_def, map_pow, map_ofNat])
  obtain ⟨d,hd⟩ := hb
  refine ⟨d, fun n => ?_⟩
  obtain ⟨w,hw⟩ := hd n
  exact ⟨w.1, congrArg Prod.fst hw⟩
/-- A closed-fiber function on the whole finite curve cover admits a lift on
the marked affine whose difference from its value at the mark has bounded
powers after division by five. -/
theorem lift_on_marked_affine [IsIntegral X] (m : X ⟶ Proj (grading R)) [IsFinite m]
    [IsSchemeTheoreticallyDominant m] [IsIso (m ≫ structureMap R).appTop]
    (aug : letI := openScalars (m ≫ structureMap R) (m ⁻¹ᵁ coordOpen R 1)
           Γ(X, m ⁻¹ᵁ coordOpen R 1) →ₐ[R] R)
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsClosedImmersion j]
    (hker : ∀ (W : X.Opens), IsAffineOpen W →
      RingHom.ker (j.app W).hom = Ideal.span {(5 : Γ(X,W))})
    (b : Γ(Y,⊤)) :
    let U := m ⁻¹ᵁ coordOpen R 1
    ∃ a : Γ(X,U), j.app U a = Y.presheaf.map (homOfLE le_top).op b ∧
      BoundedFifths (a - sectionMap (m ≫ structureMap R) U (aug a)) := by
  let U := m ⁻¹ᵁ coordOpen R 1
  let V := m ⁻¹ᵁ coordOpen R 0
  let w := m ≫ structureMap R
  let (L : X.Opens) := openScalars w L
  have hU := (coordAffine R 1).preimage m
  have hV := (coordAffine R 0).preimage m
  have hW : IsAffineOpen (U ⊓ V) := by
    have e : U ⊓ V = X.basicOpen (m.app _ (coordSection R 1 0)) := by
      rw [← Scheme.preimage_basicOpen, ← basicOpen_ratioSection (coordMem R 1) (coordMem R 0)]
      exact (m.preimage_inf ..).symm
    exact e ▸ hU.basicOpen _
  obtain ⟨a,ha⟩ := j.app_surjective U hU (Y.presheaf.map (homOfLE le_top).op b)
  obtain ⟨v,hv⟩ := j.app_surjective V hV (Y.presheaf.map (homOfLE le_top).op b)
  let f := restrictOver w (inf_le_left : U ⊓ V ≤ U)
  let g := restrictOver w (inf_le_right : U ⊓ V ≤ V)
  have res {L : X.Opens} (h : U ⊓ V ≤ L) (x : Γ(X,L))
      (hx : j.app L x = Y.presheaf.map (homOfLE le_top).op b) :
      j.app (U ⊓ V) (restrictOver w h x) = Y.presheaf.map (homOfLE le_top).op b := by
    change ((X.presheaf.map (homOfLE h).op ≫ j.app (U ⊓ V)) x) = _
    rw [j.naturality, CommRingCat.comp_apply,hx, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hab : (5:Γ(X,U ⊓ V)) ∣ f a - g v := by
    rw [← Ideal.mem_span_singleton, ← hker _ hW, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (res inf_le_left a ha).trans (res inf_le_right v hv).symm
  have hcov : U ⊔ V = ⊤ := top_unique (fun x _ => (mem_coordinate_open R (m x)).symm)
  have : IsNoetherian R (Γ(X,U ⊓ V) ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range)) := finite_cover_overlap m
  obtain ⟨l,hl⟩ := roots_on_chart m 1
  obtain ⟨n,hn⟩ := roots_on_chart m 0
  exact ⟨a,ha,powers_of_pair f g aug (compatible_sections_constant w hcov) hl hn a v hab⟩
/-- Pulling a special global function back to any marked finite fiber gives
a coordinate that is integral after subtracting its marked value and dividing
by five in the sense of bounded powers. -/
theorem bounded_lift_at_fiber [IsIntegral X] (m : X ⟶ Proj (grading R)) [IsFinite m]
    [IsSchemeTheoreticallyDominant m] [IsIso (m ≫ structureMap R).appTop]
    {B T : Type u} [CommRing B] [CommRing T] [Algebra R B] (ε : B →ₐ[R] R)
    (u : Spec (.of B) ⟶ X)
    (hu : u ≫ m ≫ structureMap R = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (hrange : ⊤ ≤ u ⁻¹ᵁ (m ⁻¹ᵁ coordOpen R 1))
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsClosedImmersion j]
    (hker : ∀ (W : X.Opens), IsAffineOpen W →
      RingHom.ker (j.app W).hom = Ideal.span {(5 : Γ(X,W))})
    (q : B →+* T) (v : Spec (.of T) ⟶ Y)
    (hsq : v ≫ j = Spec.map (CommRingCat.ofHom q) ≫ u)
    (b : Γ(Y,⊤)) :
    ∃ x : B, q x = (Scheme.ΓSpecIso (.of T)).hom (v.appTop b) ∧
      BoundedFifths (x - algebraMap R B (ε x)) := by
  let U := m ⁻¹ᵁ coordOpen R 1
  let w := m ≫ structureMap R
  let := openScalars w U
  let θ := u.appLE U ⊤ hrange ≫ (Scheme.ΓSpecIso (.of B)).hom
  let ev : Γ(X,U) →ₐ[R] B := { θ.hom with
    commutes' := fun r => by
      have he : sectionMap w U ≫ θ = CommRingCat.ofHom (algebraMap R B) := by
        simp only [θ,sectionMap,Category.assoc,Scheme.Hom.appLE_comp_appLE_assoc]
        rw [show u ≫ w = _ from hu]
        simp [Scheme.Hom.appLE]
      exact congrArg (fun f : CommRingCat.of R ⟶ _ => f r) he }
  obtain ⟨a, ha, hbound⟩ := lift_on_marked_affine m (ε.comp ev) j hker b
  refine ⟨ev a, ?_, ?_⟩
  · let z := Spec.map (CommRingCat.ofHom q)
    have hv : ⊤ ≤ v ⁻¹ᵁ (j ⁻¹ᵁ U) := by
      change ⊤ ≤ (v ≫ j) ⁻¹ᵁ U
      rw [hsq, Scheme.Hom.comp_preimage]
      exact (z.preimage_top.symm.trans_le (z.preimage_mono hrange))
    have h₁ : u.appLE U ⊤ hrange ≫ z.appTop = j.app U ≫ v.appLE (j ⁻¹ᵁ U) ⊤ hv := by
      rw [show z.appTop = z.appLE ⊤ ⊤ (by simp) by simp [Scheme.Hom.appLE]]
      rw [Scheme.Hom.appLE_comp_appLE, j.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      congr 1
      exact hsq.symm
    have hq : (Scheme.ΓSpecIso (.of B)).hom ≫ CommRingCat.ofHom q =
        z.appTop ≫ (Scheme.ΓSpecIso (.of T)).hom := by simp [z]
    change (u.appLE U ⊤ hrange ≫ (Scheme.ΓSpecIso (.of B)).hom ≫ CommRingCat.ofHom q) a = _
    rw [hq, ← Category.assoc, h₁, Category.assoc, CommRingCat.comp_apply, ha]
    change (v.appLE (j ⁻¹ᵁ U) ⊤ hv ≫ _) ((Y.presheaf.map (homOfLE le_top).op) b) = _
    rw [← CommRingCat.comp_apply, v.map_appLE_assoc]
    simp [Scheme.Hom.appLE]
  · obtain ⟨n, hn⟩ := hbound
    refine ⟨n, fun d => ?_⟩
    have hh := map_dvd ev (hn d)
    change ev ((5 : Γ(X,U))^d) ∣ ev (5^n * (a - algebraMap R Γ(X,U) ((ε.comp ev) a))^d) at hh
    simpa only [map_pow, map_ofNat, map_mul, map_sub, ev.commutes, AlgHom.comp_apply] using hh
end
end OverlapPowers
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
