-- Adapted from: here:o061
import Submission.Lib.TorusChartGluing
import Submission.Lib.PolyhedralRegions

/-! Pasting homeomorphisms of closed regions to a prescribed ambient homeomorphism. -/

open Set
namespace Submission.Lib.PolyhedralCollar

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Replacing a homeomorphism on a closed region requires just agreement on its frontier. -/
theorem paste_region {S : Set X} (hs : IsClosed S) (H : X ≃ₜ Y) (u : S ≃ₜ H '' S)
    (hu : ∀ x : S, x.val ∈ frontier S → (u x).val = H x) :
    ∃ J : X ≃ₜ Y, (∀ x : S, J x = (u x).val) ∧ EqOn J H (interior S)ᶜ := by
  let k := u.trans (H.image S).symm
  have hk (x : S) (hx : x.val ∈ frontier S) : k x = x := by
    apply Subtype.ext
    change H.symm (u x).val = x.val
    rw [hu x hx, H.symm_apply_apply]
  obtain ⟨g, hgin, hgout⟩ := Submission.Lib.TorusChartGluing.extend_fixed_region hs k hk
  have hfix : EqOn g id (interior S)ᶜ := by
    intro x hx
    by_cases h : x ∈ S
    · exact (hgin ⟨x,h⟩).trans (congrArg Subtype.val (hk ⟨x,h⟩ ⟨subset_closure h, hx⟩))
    · exact hgout h
  refine ⟨g.trans H, fun x => ?_, fun x hx => congrArg H (hfix hx)⟩
  change H (g x) = (u x).val
  rw [hgin]
  exact H.apply_symm_apply _

/-- Glue the homeomorphism of the truncated core to the collar map along their common level.
Compactness promotes the resulting continuous bijection to a homeomorphism. -/
theorem paste_core_collar [T2Space X] [T2Space Y] {E K : Set X} {E' K' : Set Y}
    (hE : IsCompact E) (hK : IsClosed K) (hin : K ⊆ E) (hin' : K' ⊆ E')
    (core : K ≃ₜ K') (F : X → Y) (hc : ContinuousOn F (E \ interior K))
    (hb : BijOn F (E \ K) (E' \ K'))
    (hseam : ∀ x : K, x.val ∈ frontier K → (core x).val = F x) :
    ∃ u : E ≃ₜ E', ∀ x : E, x.val ∉ interior K → (u x).val = F x := by
  classical
  let f (x : X) : Y := if h : x ∈ K then (core ⟨x,h⟩).val else F x
  have hinside (x : K) : f x = (core x).val := dite_eq_left x.2
  have houtside : EqOn f F (E \ interior K) := by
    intro x hx
    by_cases h : x ∈ K
    · exact (hinside ⟨x,h⟩).trans (hseam ⟨x,h⟩ ⟨subset_closure h, hx.2⟩)
    · exact dite_eq_right h
  have h₁ : BijOn f K K' := by
    refine ⟨fun x hx => hinside ⟨x,hx⟩ ▸ (core ⟨x,hx⟩).2, ?_, ?_⟩
    · intro x hx y hy he
      apply congrArg Subtype.val (a₁ := (⟨x,hx⟩ : K)) (a₂ := ⟨y,hy⟩)
      exact core.injective (Subtype.ext ((hinside ⟨x,hx⟩).symm.trans (he.trans (hinside ⟨y,hy⟩))))
    · intro y hy
      let x := core.symm ⟨y,hy⟩
      exact ⟨x, x.2, (hinside x).trans (congrArg Subtype.val (core.apply_symm_apply _))⟩
  have h₂ := hb.congr (fun x hx => (dite_eq_right hx.2 : f x = F x).symm)
  have hbi : BijOn f E E' := by
    rw [← union_sdiff_cancel hin, ← union_sdiff_cancel hin']
    apply h₁.union h₂
    exact (injOn_union disjoint_sdiff_right).mpr
      ⟨h₁.injOn, h₂.injOn, fun x hx y hy he => (h₂.mapsTo hy).2 (show f y ∈ K' from he ▸ h₁.mapsTo hx)⟩
  have hcore : ContinuousOn f K := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp core.continuous).congr fun x => (hinside x).symm)
  have hcov : K ∪ (E \ interior K) = E := by
    refine (union_subset hin sdiff_subset).antisymm fun x hx => ?_
    exact (Classical.em (x ∈ K)).imp_right fun hn => ⟨hx, fun h => hn (interior_subset h)⟩
  have hcont : ContinuousOn f E := hcov ▸
    hcore.union_of_isClosed (hc.congr houtside) hK (hE.isClosed.sdiff isOpen_interior)
  let := isCompact_iff_compactSpace.mp hE
  let e := Equiv.ofBijective _ hbi.bijective
  let u : E ≃ₜ E' := Continuous.homeoOfEquivCompactToT2 (f := e) (hcont.mapsToRestrict hbi.mapsTo)
  exact ⟨u, fun x hx => houtside ⟨x.2,hx⟩⟩

open LeanEval.KnotTheory Submission.Lib.PolyhedralRegions Submission.Lib.PolyhedralPairs

/-- A one-sided collar map extends by conjugating the given homeomorphism between pushed-in
cores. The compactly indexed covers then follow from its local affine formulas at the boundary. -/
theorem collar_of_pushes {E K K' : Set R3} (hE : IsCompact E) (hr : closure (interior E) = E)
    (hcuts : HasCutPlanes (frontier E)) (H : R3 ≃ₜ R3) (hK : IsClosed K)
    (hin : K ⊆ interior E) (hin' : K' ⊆ H '' E)
    (p : E ≃ₜ K) (q : (H '' E) ≃ₜ K') (F : R3 → R3)
    (hc : ContinuousOn F (E \ interior K)) (hb : BijOn F (E \ K) ((H '' E) \ K'))
    (hseam : ∀ x : K, x.val ∈ frontier K → (q ((H.image E) (p.symm x))).val = F x)
    (htrace : EqOn F H (frontier E))
    (hPL : ∀ x ∈ frontier E, ∃ (V : Set R3) (L : Finset (R3 →ᵃ[ℝ] R3)),
      IsOpen V ∧ x ∈ V ∧ ∀ y ∈ (E \ interior K) ∩ V, ∃ f ∈ L, F y = f y) :
    ∃ J : R3 ≃ₜ R3, EqOn J H (interior E)ᶜ ∧ ∀ A : Set R3, IsCompact A → A ⊆ interior E →
      ∃ C : Set R3, C ⊆ E \ A ∧ closure (E \ C) ⊆ interior E ∧ AffineCoverOn J C := by
  let core := p.symm.trans ((H.image E).trans q)
  obtain ⟨u, hu⟩ := paste_core_collar hE hK (hin.trans interior_subset) hin' core F hc hb hseam
  have hoff {x : R3} (hx : x ∈ frontier E) : x ∉ K := fun hk => hx.2 (hin hk)
  obtain ⟨J, hJ, hJout⟩ := paste_region hE.isClosed H u (fun x hx =>
    (hu x (fun hi => hoff hx (interior_subset hi))).trans (htrace hx))
  refine ⟨J, hJout, collarCover_of_boundary_formulas hE hr hcuts J.continuous.continuousOn ?_⟩
  intro x hx
  obtain ⟨V,L,hV,hxV,hL⟩ := hPL x hx
  refine ⟨V \ K, L, hV.sdiff hK, ⟨hxV, hoff hx⟩, ?_⟩
  rintro y ⟨hyE,hyV,hyK⟩
  have hy : y ∉ interior K := fun hi => hyK (interior_subset hi)
  obtain ⟨f,hf,he⟩ := hL y ⟨⟨hyE,hy⟩,hyV⟩
  exact ⟨f,hf,(hJ ⟨y,hyE⟩).trans ((hu ⟨y,hyE⟩ hy).trans he)⟩

end Submission.Lib.PolyhedralCollar
