-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Cylinder.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CompactShell
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Collar
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Level

/-! Reduction to a closed two-sided torus in the standard cylinder. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Topology LeanEval.KnotTheory Submission.Lib.PolyhedralTorus Submission.Lib.TorusRegions
  Submission.Lib.SquareTubeGeometry Submission.Lib.TorusChartGluing

abbrev Cylinder := unitInterval × Torus

def face (t : unitInterval) : Set Cylinder := range (Prod.mk t)

private theorem height_eq_iff {t : unitInterval} {x : Cylinder} : x ∈ face t ↔ x.1 = t :=
  ⟨fun ⟨_,h⟩ => (congrArg Prod.fst h).symm, fun h => ⟨x.2, Prod.ext h.symm rfl⟩⟩

/-- Level-torus classification stated solely in the standard cylinder. The
open sets in the hypotheses witness that the torus separates its two ends. -/
def LevelTorusTheorem : Prop :=
  ∀ (b : OpenPartialHomeomorph (Torus × ℝ) Cylinder) (S U V : Set Cylinder),
    (∀ a, (a, 0) ∈ b.source) → range (fun a => b (a, 0)) = S →
    IsOpen U → IsOpen V → Disjoint U V → Sᶜ = U ∪ V →
    face 0 ⊆ U → face 1 ⊆ V →
    (∀ x : S, Function.Injective (FundamentalGroup.map (ContinuousMap.subtypeVal S) x)) →
    ∃ (g : Cylinder ≃ₜ Cylinder) (c : unitInterval), 0 < c ∧ c < 1 ∧
      g '' face 0 = face 0 ∧ g '' face 1 = face 1 ∧ g '' face c = S

private theorem map_comp_pi {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (v : C(B, C)) (u : C(A, B)) (z : A) (l : FundamentalGroup A z) :
    FundamentalGroup.map v (u z) (FundamentalGroup.map u z l) =
      FundamentalGroup.map (v.comp u) z l :=
  congrArg FundamentalGroup.fromPath Path.Homotopic.Quotient.map_comp.symm

open CategoryTheory in
private theorem pullback_piOne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S W : Set X} (h : PiOneInjective S W) (k : Y ≃ₜ W) :
    let F : Y → X := Subtype.val ∘ k
    ∀ x : F ⁻¹' S, Function.Injective
      (FundamentalGroup.map (ContinuousMap.subtypeVal (F ⁻¹' S)) x) := by
  obtain ⟨hSW, hi⟩ := h
  intro F x a b hab
  have he : IsEmbedding F := IsEmbedding.subtypeVal.comp k.isEmbedding
  have hr : S ⊆ range F := fun y hy =>
    ⟨k.symm ⟨y, hSW hy⟩, congrArg Subtype.val (k.apply_symm_apply ⟨y,hSW hy⟩)⟩
  let e := he.homeomorphOfSubsetRange hr
  let Kmap : C(Y, W) := ⟨k, k.continuous⟩
  let Emap : C(F ⁻¹' S, S) := ⟨e, e.continuous⟩
  let invMap : C(S, F ⁻¹' S) := ⟨e.symm, e.symm.continuous⟩
  let i := ContinuousMap.subtypeVal (F ⁻¹' S)
  let j := ContinuousMap.inclusion hSW
  have eqmap (l : FundamentalGroup (F ⁻¹' S) x) :
      FundamentalGroup.map j (e x) (FundamentalGroup.map Emap x l) =
        FundamentalGroup.map Kmap (i x) (FundamentalGroup.map i x l) :=
    (map_comp_pi j Emap x l).trans (map_comp_pi Kmap i x l).symm
  have heq := hi (e x) ((eqmap a).trans
    ((congrArg (FundamentalGroup.map Kmap (i x)) hab).trans (eqmap b).symm))
  have hinv : invMap.comp Emap = ContinuousMap.id _ := ContinuousMap.ext e.symm_apply_apply
  let _ : (FundamentalGroupoid.map Emap).Faithful := Functor.Faithful.of_comp_iso
    (eqToIso ((FundamentalGroupoid.map_comp invMap Emap).symm.trans
      ((congrArg FundamentalGroupoid.map hinv).trans FundamentalGroupoid.map_id)))
  exact End.ext ((FundamentalGroupoid.map Emap).map_injective (congrArg End.asHom heq))

/-- Lift an ambient bicollar chart through coordinates on a subspace whose
interior contains its middle torus. -/
private theorem pullback_bicollar {W S : Set R3} (k : Cylinder ≃ₜ W)
    (hS : S ⊆ interior W) (b : OpenPartialHomeomorph (Torus × ℝ) R3)
    (hdom : ∀ a, (a, 0) ∈ b.source) (hmid : range (fun a => b (a, 0)) = S) :
    ∃ b' : OpenPartialHomeomorph (Torus × ℝ) Cylinder,
      (∀ a, (a, 0) ∈ b'.source) ∧
      range (fun a => b' (a, 0)) = (fun x => (k x).val) ⁻¹' S := by
  let U : TopologicalSpace.Opens R3 := ⟨interior W, isOpen_interior⟩
  have hb (a : Torus) : b (a,0) ∈ U := hS (hmid ▸ mem_range_self a)
  let a₀ : Square := ⟨(1,0), by simp [Prod.norm_def]⟩
  let : Nonempty U := ⟨⟨_,hb (a₀,a₀)⟩⟩
  let i : U → W := Set.inclusion interior_subset
  have hi : IsOpenEmbedding i := .inclusion interior_subset (isOpen_interior.preimage continuous_subtype_val)
  let v := U.openPartialHomeomorphSubtypeCoe inferInstance
  let b' := ((b.trans v.symm).trans (hi.toOpenPartialHomeomorph i)).trans
    k.symm.toOpenPartialHomeomorph
  have hs (a : Torus) : b (a,0) ∈ v.target := by
    rw [show v.target = U from U.openPartialHomeomorphSubtypeCoe_target _]
    exact hb a
  have hb' (a : Torus) : (a,0) ∈ b'.source := ⟨⟨⟨hdom a, hs a⟩, trivial⟩, trivial⟩
  have hval (a : Torus) : (k (b' (a,0))).val = b (a,0) := by
    change (k (k.symm (i (v.symm (b (a,0)))))).val = _
    rw [k.apply_symm_apply]
    exact v.right_inv (hs a)
  refine ⟨b', hb', Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨a, rfl⟩
    change (k (b' (a,0))).val ∈ S
    rw [hval]
    exact hmid ▸ mem_range_self a
  · intro hx
    obtain ⟨a, ha⟩ := hmid ▸ hx
    exact ⟨a, k.injective (Subtype.ext ((hval a).trans ha))⟩

/-- All hypotheses of the product-region problem apart from level-torus
classification are discharged in the model, including separation and the
order of the two prescribed boundary faces. -/
theorem boundaryProduct_of_cylinder_theorem (classify : LevelTorusTheorem) (p : Chart tube)
    (hc : core ⊆ interior p.carrier) (hπ : PiOneInjective (frontier p.carrier) (tube \ core)) :
    HasBoundaryProduct p.carrier tube := by
  obtain ⟨r, hr, hr₁, hrP, hfront, hinj, hprod⟩ := exists_compact_shell p hc hπ
  obtain ⟨q, hq₀, hq₁⟩ := hprod
  let v := levelHomeomorph hr (hr₁.trans (by norm_num))
  let k : Cylinder ≃ₜ shell r := ((Homeomorph.refl unitInterval).prodCongr v).trans q
  let F : Cylinder → R3 := fun x => (k x).val
  have he : IsEmbedding F := IsEmbedding.subtypeVal.comp k.isEmbedding
  have hrange : range F = shell r := k.surjective.range_comp Subtype.val |>.trans Subtype.range_val
  have end_image (t : unitInterval) :
      F '' face t = range (fun a => (q (t, a)).val) := by
    rw [face, ← range_comp]
    exact v.surjective.range_comp (fun a => (q (t, a)).val)
  have h₀ : F '' face 0 = frontier (sublevel r) := (end_image 0).trans hq₀
  have h₁ : F '' face 1 = frontier tube := (end_image 1).trans hq₁
  let S := F ⁻¹' frontier p.carrier
  let U := F ⁻¹' interior p.carrier
  let V := F ⁻¹' (p.carrier)ᶜ
  have hclosed := (chart_carrier_compact p).isClosed
  obtain ⟨b,hb,hm⟩ := chart_bicollar p
  obtain ⟨d,hd,hS⟩ := pullback_bicollar k hfront b hb hm
  have hsplit : Sᶜ = U ∪ V := by
    change F ⁻¹' (frontier p.carrier)ᶜ = _
    rw [compl_frontier_eq_union_interior, hclosed.isOpen_compl.interior_eq]
    rfl
  have hu : face 0 ⊆ U := fun _ hx => hrP ((sublevel_compact
    (hr₁.trans (by norm_num))).isClosed.frontier_subset (h₀ ▸ mem_image_of_mem F hx))
  have hv : face 1 ⊆ V := fun _ hx hp =>
    (show _ ∈ frontier tube from h₁ ▸ mem_image_of_mem F hx).2 (p.inside hp)
  obtain ⟨g,c,hc₀,hc₁,hg₀,hg₁,hg⟩ := classify d S U V hd hS
    (isOpen_interior.preimage he.continuous) (hclosed.isOpen_compl.preimage he.continuous)
    (disjoint_left.mpr fun _ hu hv => hv (interior_subset hu)) hsplit hu hv (pullback_piOne hinj k)
  let E := F ∘ g
  have eface (t : unitInterval) : range (fun a => E (t,a)) = F '' (g '' face t) := by
    rw [image_image, face, ← range_comp]
    rfl
  have hstart : ∀ a, E (0,a) ∈ interior p.carrier := fun a =>
    hu (hg₀ ▸ mem_image_of_mem g (mem_range_self a))
  have hmid : F '' S = frontier p.carrier := image_preimage_eq_of_subset
    (hrange.symm ▸ hfront.trans interior_subset)
  exact boundaryProduct_of_level hrP p.inside E (he.comp g.isEmbedding)
    ((g.surjective.range_comp F).trans hrange) hstart
    (by rw [eface, hg₁, h₁]) hc₀ hc₁ (by rw [eface, hg, hmid])

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
