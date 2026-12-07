import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.PreparedMeridian

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Filter LeanEval.KnotTheory

/-- A continuous locally injective map is injective on an open neighborhood
of any compact subset on which it separates points. -/
theorem open_injective_neighborhood {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {q : Y → Z} (cq : Continuous q) (loc : IsLocallyInjective q) {K : Set Y}
    (compact : IsCompact K) (simple : InjOn q K) : ∃ O : Set Y, IsOpen O ∧ K ⊆ O ∧ InjOn q O := by
  let A : Set (Y × Y) := {p | q p.1 = q p.2 → p.1 = p.2}
  have op : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro p good
    by_cases eq : q p.1 = q p.2
    · obtain ⟨O,oo,hp,inj⟩ := loc p.1
      have hp' : p.2 ∈ O := good eq ▸ hp
      filter_upwards [(oo.prod oo).mem_nhds (show p ∈ O ×ˢ O from ⟨hp,hp'⟩)] with w hw
      exact fun he => inj hw.1 hw.2 he
    · filter_upwards [(isOpen_ne_fun (cq.comp continuous_fst) (cq.comp continuous_snd)).mem_nhds eq] with w hw
      exact fun he => (hw he).elim
  obtain ⟨O,V,oo,ov,ko,kv,g⟩ := generalized_tube_lemma compact compact op (fun p hp => simple hp.1 hp.2)
  exact ⟨O ∩ V,oo.inter ov,subset_inter ko kv,fun a ha b hb => g (show (a,b) ∈ O ×ˢ V from ⟨ha.1,hb.2⟩)⟩

/-- A whole sheet neighborhood can be reserved over a closed wall. Any two
points of the resulting open disk neighborhood which project to the same
wall point then agree, even for replacement disks touching other wall faces. -/
theorem open_sheet_along_wall {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {g : X → Y} (cg : Continuous g) {q : Y → Z}
    (cq : Continuous q) (loc : IsLocallyInjective q) {B : Set Z} (cb : IsClosed B)
    (compact : IsCompact ((q ∘ g) ⁻¹' B)) (simple : InjOn (q ∘ g) ((q ∘ g) ⁻¹' B)) :
    ∃ V : Set Y, IsOpen V ∧ range g ⊆ V ∧
      ∀ y ∈ V, ∀ z ∈ V, q y ∈ B → q y = q z → y = z := by
  let K := g '' ((q ∘ g) ⁻¹' B)
  have ki : InjOn q K := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    exact congrArg g (simple hx hy eq)
  obtain ⟨O,op,ko,inj⟩ := open_injective_neighborhood cq loc (compact.image cg) ki
  refine ⟨O ∪ q ⁻¹' Bᶜ,op.union (cb.isOpen_compl.preimage cq),?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    by_cases hit : q (g x) ∈ B
    · exact Or.inl (ko (mem_image_of_mem _ hit))
    · exact Or.inr hit
  · intro y hy z hz hit eq
    exact inj (hy.resolve_right (fun off => off hit)) (hz.resolve_right (fun off => off (eq ▸ hit))) eq

/-- Protect the full physical wall at every finite stage of the meridian tower. -/
theorem PreparedMeridian.wall_clearance {D B U : Set R3} {h : R3 ≃ₜ R3} (A : PreparedMeridian D B U h)
    (hd : IsCompact D) (L : LiftedDisk (A.flatDisk.restrict D)) :
    ∃ V : Set L.ambient, IsOpen V ∧ range L.disk ⊆ V ∧
      ∀ y ∈ V, ∀ z ∈ V, L.projection y ∈ frontier A.side → L.projection y = L.projection z → y = z := by
  let := isCompact_iff_compactSpace.mp hd
  apply open_sheet_along_wall L.disk.continuous L.projection.continuous L.localProjection.isLocallyInjective isClosed_frontier
  · exact (isClosed_frontier.preimage (L.projection.continuous.comp L.disk.continuous)).isCompact
  · intro x hx z _ eq
    have hit : A.flatDisk x.val ∈ frontier A.side := (L.projects x) ▸ hx
    have rim := (A.onWall x.val x.property).mp hit
    apply Subtype.ext
    exact A.single _ (A.rimInCollar ⟨x.property,rim⟩) _ z.property ((L.projects x).symm.trans (eq.trans (L.projects z)))

/-- Protect the entire physical meridian rim simultaneously at any level
of the actual disk tower, for any subsequent replacement inside this set. -/
theorem PreparedMeridian.safe_open {D B U : Set R3} {h : R3 ≃ₜ R3} (A : PreparedMeridian D B U h)
    (hd : IsCompact D) (L : LiftedDisk (A.flatDisk.restrict D)) :
    ∃ V : Set L.ambient, IsOpen V ∧ range L.disk ⊆ V ∧
      ∀ y ∈ V, ∀ x : D, x.val ∈ frontier B → L.projection y = h x.val → y = L.disk x := by
  obtain ⟨V,op,inc,safe⟩ := A.wall_clearance hd L
  refine ⟨V,op,inc,fun y hy x hx eq => ?_⟩
  have read := (L.projects x).trans (A.fixed (A.rimInCollar ⟨x.property,hx⟩))
  have hit := (A.onWall x.val x.property).mpr hx
  exact safe y hy (L.disk x) (inc (mem_range_self x)) ((eq.trans read.symm).symm ▸ ((L.projects x).symm ▸ hit))
    (eq.trans read.symm)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
