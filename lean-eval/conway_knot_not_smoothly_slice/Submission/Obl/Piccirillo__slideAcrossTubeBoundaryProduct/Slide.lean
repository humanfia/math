import Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct.GlueBands
import Submission.Lib.SquareTubeGeometry

/-! Slide two closed regions across the product between their boundaries. -/

noncomputable section

namespace Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct

open Submission.Lib.SquareTubeGeometry
open LeanEval.KnotTheory Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralPairs
  Submission.Lib.TorusRegions Submission.Lib.ChartMotion Set Metric Topology Filter

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Extend a boundary-fixed homeomorphism of a closed set by the identity. -/
theorem extend_closed {K : Set X} (hK : IsClosed K) (u : K ≃ₜ K)
    (hu : ∀ x : K, x.val ∈ frontier K → u x = x) :
    ∃ g : X ≃ₜ X, EqOn g id Kᶜ ∧ ∀ x : K, g x = (u x).val := by
  classical
  let f (v : K ≃ₜ K) (x : X) := if h : x ∈ K then (v ⟨x,h⟩).val else x
  have onK (v : K ≃ₜ K) (x : K) : f v x = (v x).val := dite_eq_left x.property
  have off (v : K ≃ₜ K) : EqOn (f v) id Kᶜ := fun _ h => dite_eq_right h
  have cont (v : K ≃ₜ K) (hv : ∀ x : K, x.val ∈ frontier K → v x = x) : Continuous (f v) := by
    have h₁ : ContinuousOn (f v) K := continuousOn_iff_continuous_domRestrict.mpr
      ((continuous_subtype_val.comp v.continuous).congr fun x => (onK v x).symm)
    have h₂ : ContinuousOn (f v) (closure Kᶜ) := continuous_id.continuousOn.congr (by
      intro x hx
      by_cases h : x ∈ K
      · exact (onK v ⟨x,h⟩).trans (congrArg Subtype.val (hv ⟨x,h⟩
          ((frontier_eq_closure_inter_closure (s := K)).symm ▸ ⟨subset_closure h,hx⟩)))
      · exact off v h)
    have hall : K ∪ closure Kᶜ = univ :=
      eq_univ_of_forall fun x => (em (x ∈ K)).imp_right (fun h => subset_closure h)
    exact continuousOn_univ.mp (hall ▸ h₁.union_of_isClosed h₂ hK isClosed_closure)
  have inv (v : K ≃ₜ K) : Function.LeftInverse (f v.symm) (f v) := by
    intro x
    by_cases hx : x ∈ K
    · rw [onK v ⟨x,hx⟩, onK, v.symm_apply_apply]
    · rw [show f v x = x from off v hx, show f v.symm x = x from off v.symm hx]
  exact ⟨⟨⟨f u,f u.symm,inv u,inv u.symm⟩, cont u hu,
    cont u.symm (fun x hx => u.symm_apply_eq.mpr (hu x hx).symm)⟩, off u,onK u⟩

/-- Reparametrize three consecutive closed products, moving the outer
intermediate region onto the inner one while fixing the ends. -/
theorem slide_products [T2Space X] {A B C E : Set X}
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C) (hE : IsClosed E)
    (hAB : A ⊆ interior B) (hBC : B ⊆ interior C) (hCE : C ⊆ interior E)
    (hab : HasBoundaryProduct A B) (hbc : HasBoundaryProduct B C) (hce : HasBoundaryProduct C E) :
    ∃ g : X ≃ₜ X, EqOn g id Eᶜ ∧ g '' C = B := by
  let : CompactSpace (frontier A) := isCompact_iff_compactSpace.mp
    (hA.of_isClosed_subset isClosed_frontier hA.isClosed.frontier_subset)
  let : CompactSpace (frontier B) := isCompact_iff_compactSpace.mp
    (hB.of_isClosed_subset isClosed_frontier hB.isClosed.frontier_subset)
  let : CompactSpace (frontier C) := isCompact_iff_compactSpace.mp
    (hC.of_isClosed_subset isClosed_frontier hC.isClosed.frontier_subset)
  obtain ⟨u⟩ := Band.ofProduct hab (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨v⟩ := Band.ofProduct hbc (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨z⟩ := Band.ofProduct hce (by norm_num : (1 : ℝ) < 2)
  have hBC' := hBC.trans interior_subset
  have hAC := hAB.trans (interior_subset.trans hBC)
  obtain ⟨s, -, hs⟩ := u.paste v (by norm_num) (by norm_num) hAB hBC' hB.isClosed
  obtain ⟨w, hws, hwC⟩ := s.paste z (by norm_num) (by norm_num) hAC (hCE.trans interior_subset) hC.isClosed
  let J := strip (frontier A) 0 2
  let K := E \ interior A
  let : CompactSpace J := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  let j : J ≃ₜ K := Continuous.homeoOfEquivCompactToT2 (f := w.bij.equiv w.f)
    ((w.cont.comp continuous_subtype_val).subtype_mk _)
  have hwB (q : J) : w.f q ∈ B ↔ q.val.1 ≤ 1/2 := by
    by_cases h : q.val.1 ≤ 1
    · rw [hws _ h]
      exact hs _ ⟨⟨q.2.1.1,h⟩,trivial⟩
    · exact iff_of_false (fun hh => h ((hwC _ q.2).mp (hBC' hh)))
        (fun hh => h (hh.trans (by norm_num)))
  obtain ⟨p,h₀,h₁,hp⟩ := exists_radius_change (s := 1/2) (R := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := hp _ le_rfl
  let t := p.toHomeomorph.prodCongr (Homeomorph.refl (frontier A))
  have hJ (q : ℝ × frontier A) : q ∈ J ↔ t q ∈ J := by
    change (q.1 ∈ Icc (0 : ℝ) 2 ∧ _) ↔ (p q.1 ∈ Icc (0 : ℝ) 2 ∧ _)
    simp only [mem_Icc, mem_univ, and_true]
    nth_rw 2 [← h₀, ← h₂]
    simp
  let changeTime : J ≃ₜ J := t.subtype hJ
  let k : K ≃ₜ K := (j.symm.trans changeTime).trans j
  have slide (q : J) : k (j q) = j (changeTime q) := by simp [k]
  have fixed (q : J) (h : p q.val.1 = q.val.1) : k (j q) = j q := by
    rw [slide]
    exact congrArg j (Subtype.ext (Prod.ext h rfl))
  have hfront (x : K) (hx : x.val ∈ frontier K) : k x = x := by
    have h := frontier_inter_subset E (interior A)ᶜ hx
    rcases h with h | h
    · obtain ⟨a, ha⟩ := w.hi ▸ h.1
      let q : J := ⟨(2,a), ⟨⟨by norm_num,le_rfl⟩,trivial⟩⟩
      have he : j q = x := Subtype.ext ha
      rw [← he]
      exact fixed q h₂
    · have hf := h.2
      rw [frontier_compl] at hf
      obtain ⟨a,ha⟩ := w.lo ▸ frontier_interior_subset hf
      let q : J := ⟨(0,a), ⟨⟨le_rfl,by norm_num⟩,trivial⟩⟩
      have he : j q = x := Subtype.ext ha
      rw [← he]
      exact fixed q h₀
  obtain ⟨g,hfix,hin⟩ := extend_closed (K := K) (hE.inter isOpen_interior.isClosed_compl) k hfront
  refine ⟨g, hfix.mono (compl_subset_compl.mpr sdiff_subset), ?_⟩
  suffices hmem : ∀ x, x ∈ C ↔ g x ∈ B by
    ext x
    rw [g.image_eq_preimage_symm]
    change g.symm x ∈ C ↔ x ∈ B
    simpa only [g.apply_symm_apply] using hmem (g.symm x)
  intro x
  by_cases hx : x ∈ K
  · obtain ⟨q,hq⟩ := j.surjective ⟨x,hx⟩
    have he : (j q).val = x := congrArg Subtype.val hq
    rw [← he, hin (j q), slide]
    change w.f q ∈ C ↔ w.f (changeTime q) ∈ B
    rw [hwC _ q.2, hwB]
    change q.val.1 ≤ 1 ↔ p q.val.1 ≤ 1/2
    rw [← h₁, p.le_iff_le]
  · rw [show g x = x from hfix hx]
    refine ⟨fun hc => ?_, fun hb => hBC' hb⟩
    have ha : x ∈ interior A := by_contra fun hn => hx ⟨interior_subset (hCE hc),hn⟩
    exact interior_subset (hAB (interior_subset ha))

/-- Carry a product between compact boundaries through an ambient open chart. -/
theorem map_product [T2Space X] [T2Space Y] (e : OpenPartialHomeomorph X Y) {A B : Set X}
    (hA : IsCompact A) (hB : IsCompact B) (hAB : A ⊆ B) (hdef : B ⊆ e.source)
    (h : HasBoundaryProduct A B) : HasBoundaryProduct (e '' A) (e '' B) := by
  have isIm {Z : Set X} (hZ : Z ⊆ e.source) : e.IsImage Z (e '' Z) := by
    intro x hx
    exact ⟨fun ⟨y,hy,he⟩ => e.injOn (hZ hy) hx he ▸ hy, mem_image_of_mem e⟩
  have fs {Z : Set X} (hZ : IsCompact Z) (hz : Z ⊆ e.source) :
      e '' frontier Z = frontier (e '' Z) := by
    have he := (isIm hz).frontier.image_eq
    have hsub : e '' Z ⊆ e.target := image_subset_iff.mpr fun _ hx => e.map_source (hz hx)
    have hc := hZ.image_of_continuousOn (e.continuousOn.mono hz)
    rwa [inter_eq_right.mpr (hZ.isClosed.frontier_subset.trans hz),
      inter_eq_right.mpr (hc.isClosed.frontier_subset.trans hsub)] at he
  let shell := B \ interior A
  have hsrc : shell ⊆ e.source := sdiff_subset.trans hdef
  have hfront := hA.isClosed.frontier_subset.trans (hAB.trans hdef)
  have hreg : e '' shell = e '' B \ interior (e '' A) := by
    apply subset_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨mem_image_of_mem _ hz.1, fun ha => hz.2 (((isIm (hAB.trans hdef)).interior (hsrc hz)).mp ha)⟩
    · rintro _ ⟨⟨z,hz,rfl⟩,hnot⟩
      exact ⟨z, ⟨hz, fun ha => hnot (((isIm (hAB.trans hdef)).interior (hdef hz)).mpr ha)⟩, rfl⟩
  let i := e.homeomorphOfImageSubsetSource hfront (fs hA (hAB.trans hdef))
  let j := e.homeomorphOfImageSubsetSource hsrc hreg
  obtain ⟨H,h₀,h₁⟩ := h
  let L := ((Homeomorph.refl unitInterval).prodCongr i.symm).trans (H.trans j)
  have ends (t : unitInterval) (Z : Set X)
      (ht : range (fun x => (H (t,x)).val) = Z) :
      range (fun x => (L (t,x)).val) = e '' Z := by
    change range (fun x => e (H (t,i.symm x)).val) = _
    apply (i.symm.surjective.range_comp (fun x => e (H (t,x)).val)).trans
    exact (Set.range_comp e (fun x => (H (t,x)).val)).trans (congrArg (e '' ·) ht)
  exact ⟨L,(ends 0 _ h₀).trans (fs hA (hAB.trans hdef)),(ends 1 _ h₁).trans (fs hB hdef)⟩

/-- Realize the slide in any prescribed open neighborhood of the outer carrier. -/
theorem slide_across_product_supported (D : Set R3) (n : Chart D) (p : Chart tube)
    (h : HasBoundaryProduct p.carrier tube) (U : Set R3) (ho : IsOpen U) (hu : n.carrier ⊆ U) :
    ∃ b : R3 ≃ₜ R3, EqOn b id Uᶜ ∧ b '' n.carrier = n.coord '' p.carrier := by
  obtain ⟨R,hR,hR₂,hroom⟩ := exists_thicker_sublevel (r := 1) (by norm_num)
    (n.coord.isOpen_inter_preimage ho) (fun x hx => ⟨n.definedOn hx, hu ⟨x,hx,rfl⟩⟩)
  have hdef : sublevel R ⊆ n.coord.source := fun _ hx => (hroom hx).1
  have hin : n.coord '' sublevel R ⊆ U := image_subset_iff.mpr fun _ hx => (hroom hx).2
  let A := chartLevel p (1/2)
  have ht : IsCompact tube := sublevel_compact (r := 1) (by norm_num)
  have hd : sublevel (1/2) ⊆ tube := sublevel_mono (by norm_num : (1/2 : ℝ) ≤ 1)
  have hA : IsCompact A := (sublevel_compact (r := 1/2) (by norm_num)).image_of_continuousOn
    (p.coord.continuousOn.mono (hd.trans p.definedOn))
  have hB : IsCompact p.carrier := ht.image_of_continuousOn (p.coord.continuousOn.mono p.definedOn)
  have hAB : A ⊆ interior p.carrier := by
    have h₁ : interior tube = {x | depth x < 1} := interior_sublevel zero_lt_one (by norm_num)
    apply (image_mono (t := interior tube) ?_).trans (interior_maximal (image_mono interior_subset)
      (p.coord.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans p.definedOn)))
    rw [h₁]
    exact fun _ hx => lt_of_le_of_lt hx (by norm_num : (1/2 : ℝ) < 1)
  have hab : HasBoundaryProduct A p.carrier := map_product p.coord
    (sublevel_compact (by norm_num)) ht hd p.definedOn
    (concentric_product (by norm_num) (by norm_num) (by norm_num))
  have hCE : tube ⊆ interior (sublevel R) := by
    rw [interior_sublevel (zero_lt_one.trans hR) hR₂]
    exact fun _ hx => lt_of_le_of_lt hx hR
  have hE := sublevel_compact hR₂
  obtain ⟨a,ha,hac⟩ := slide_products hA hB ht hE.isClosed hAB p.inside hCE hab h
    (concentric_product zero_lt_one hR hR₂)
  obtain ⟨b,hb,hfix⟩ := transport_compact_support n.coord a (sublevel R) hE hdef ha
  have hmap : b '' n.carrier = n.coord '' p.carrier := by
    rw [Chart.carrier, image_image, ← hac, image_image]
    exact image_congr fun x hx => hb x (n.definedOn hx)
  exact ⟨b, hfix.mono (compl_subset_compl.mpr hin), hmap⟩

theorem slide_across_product (D : Set R3) (n : Chart D) (p : Chart tube)
    (h : HasBoundaryProduct p.carrier tube) :
    ∃ g : D ≃ₜ D, FixesBoundary g ∧ Carries g n.carrier (n.coord '' p.carrier) := by
  obtain ⟨b,hfix,hmap⟩ := slide_across_product_supported D n p h _ isOpen_interior n.inside
  obtain ⟨g,hg,hgb⟩ := restrict_interior_support b hfix
  refine ⟨g, hg, fun x => ?_⟩
  rw [hgb, ← hmap, b.injective.mem_set_image]

end Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct
