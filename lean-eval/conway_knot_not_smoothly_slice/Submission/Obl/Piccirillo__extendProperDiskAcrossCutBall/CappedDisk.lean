-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/CappedDisk.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/CappedDisk.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.CutBallCells
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.CutGeometry
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.CellSeparation

open Set Metric Topology Function LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- Fill the prescribed disk in a convex body from the bare fact that each
of its two capped surfaces bounds a three-cell somewhere in ambient space. -/
theorem install_from_capped_cells {K D P S T : Set R3} (cmp : IsCompact K) (cv : Convex ℝ K)
    (L : R3 →ᵃ[ℝ] ℝ) (hop : IsOpenMap L) {c : R3} (hc : c ∈ interior K) (zero : L c = 0)
    (cut : D = K ∩ L ⁻¹' {0}) (h : R3 ≃ₜ R3) (f : D ≃ₜ P)
    (rim : ∀ x : D, x.val ∈ frontier K → (f x).val = h x.val)
    (proper : ∀ x : D, x.val ∉ frontier K → (f x).val ∈ h '' interior K)
    (scell : Nonempty (closedBall (0:R3) 1 ≃ₜ S)) (tcell : Nonempty (closedBall (0:R3) 1 ≃ₜ T))
    (sfront : frontier S = h '' (frontier K ∩ L ⁻¹' Ici 0) ∪ P)
    (tfront : frontier T = h '' (frontier K ∩ L ⁻¹' Iic 0) ∪ P) :
    ∃ e : K ≃ₜ h '' K, (∀ x : K, x.val ∈ frontier K → (e x).val = h x.val) ∧
      ∀ (x : K) (hx : x.val ∈ D), (e x).val = (f ⟨x.val,hx⟩).val := by
  classical
  let A := K ∩ L ⁻¹' Ici 0
  let B := K ∩ L ⁻¹' Iic 0
  have opneg : IsOpenMap (-L) := (Homeomorph.neg ℝ).isOpenMap.comp hop
  have hn : (-L) ⁻¹' Ici 0 = L ⁻¹' Iic 0 := by ext x; simp
  have hz : (-L) ⁻¹' {0} = L ⁻¹' {0} := by ext x; simp
  obtain ⟨ca,va,ia,fa⟩ := convex_cut_side cmp cv L hop hc zero
  obtain ⟨cb,vb,ib,fb⟩ := convex_cut_side cmp cv (-L) opneg hc (by simpa using zero)
  rw [hn] at cb vb ib fb
  rw [hz] at fb
  change frontier A = _ at fa
  change frontier B = _ at fb
  rw [← cut] at fa fb
  have sourceUnion : A ∪ B = K := by
    exact (union_subset inter_subset_left inter_subset_left).antisymm fun x hx =>
      (le_total 0 (L x)).imp (fun hz => ⟨hx,hz⟩) (fun hz => ⟨hx,hz⟩)
  have skeleton : frontier A ∪ frontier B = frontier K ∪ D := by
    rw [fa,fb]
    ext x
    constructor
    · rintro ((⟨hx,_⟩ | hx) | (⟨hx,_⟩ | hx)) <;> first | exact Or.inl hx | exact Or.inr hx
    · rintro (hx | hd)
      · exact (le_total 0 (L x)).imp (fun hz => Or.inl ⟨hx,hz⟩) (fun hz => Or.inl ⟨hx,hz⟩)
      · exact Or.inl (Or.inr hd)
  have overlap : A ∩ B ⊆ frontier A ∩ frontier B := by
    intro x hx
    have xd : x ∈ D := cut ▸ ⟨hx.1.1,le_antisymm hx.2.2 hx.1.2⟩
    exact ⟨fa ▸ Or.inr xd,fb ▸ Or.inr xd⟩
  have closedD : IsClosed D := cut ▸ cmp.isClosed.inter (isClosed_singleton.preimage L.continuous_of_finiteDimensional)
  obtain ⟨F,cont,inj,Fh,Ff,Fdisk⟩ := boundary_and_disk_map closedD h f rim proper
  have img {Z H V : Set R3} (z : frontier Z = (frontier K ∩ H) ∪ D)
      (v : frontier V = h '' (frontier K ∩ H) ∪ P) : F '' frontier Z = frontier V := by
    rw [z,image_union,(Fh.mono inter_subset_left).image_eq,Fdisk,v]
  have imA := img fa sfront
  have imB := img fb tfront
  rw [← skeleton] at cont inj
  have bijA : BijOn F (frontier A) (frontier S) :=
    ⟨fun x hx => imA ▸ mem_image_of_mem F hx,inj.mono subset_union_left,imA.ge⟩
  have bijB : BijOn F (frontier B) (frontier T) :=
    ⟨fun x hx => imB ▸ mem_image_of_mem F hx,inj.mono subset_union_right,imB.ge⟩
  obtain ⟨cs,_,_⟩ := three_cell_facts scell.some
  obtain ⟨ct,rt,connT⟩ := three_cell_facts tcell.some
  have pin : P ⊆ h '' K := by
    intro y hy
    obtain ⟨x,eq⟩ := f.surjective ⟨y,hy⟩
    have val : (f x).val = y := congrArg Subtype.val eq
    by_cases hx : x.val ∈ frontier K
    · exact ⟨x.val,cmp.isClosed.frontier_subset hx,(rim x hx).symm.trans val⟩
    · exact val ▸ image_mono interior_subset (proper x hx)
  have sqcap := cmp.image h.continuous
  have extQ := convex_image_exterior cmp cv ⟨c,hc⟩ h
  have inQ {V H : Set R3} (cv' : IsCompact V) (hv : frontier V = h '' (frontier K ∩ H) ∪ P) :
      V ⊆ h '' K := by
    apply inside_of_frontier_subset sqcap cv' extQ
    rw [hv]
    exact union_subset (image_mono (inter_subset_left.trans cmp.isClosed.frontier_subset)) pin
  have sq := inQ cs sfront
  have tq := inQ ct tfront
  have sepS : frontier S ⊆ frontier (h '' K) ∪ P := by
    rw [sfront,← h.image_frontier]
    exact union_subset_union_left _ (image_mono inter_subset_left)
  obtain ⟨z,bz,neg⟩ := negative_frontier_point cmp L hop hc zero
  have fz : F z = h z := Fh bz
  have zB : z ∈ frontier B := fb ▸ Or.inl ⟨bz,neg.le⟩
  have zA : z ∉ frontier A := by
    rw [fa,cut]
    exact fun hz => hz.elim (fun hy => neg.not_ge hy.2) (fun hy => neg.ne hy.2)
  have apart : (T \ S).Nonempty := by
    refine ⟨F z,ct.isClosed.frontier_subset (bijB.mapsTo zB),?_⟩
    intro hs
    have hq : F z ∈ frontier (h '' K) := fz.symm ▸ (h.image_frontier K ▸ mem_image_of_mem h bz)
    have hfs : F z ∈ frontier S := ⟨subset_closure hs,fun hi => hq.2 (interior_mono sq hi)⟩
    obtain ⟨y,hy,he⟩ := bijA.surjOn hfs
    exact zA (inj (Or.inl hy) (Or.inr zB) he ▸ hy)
  have out := cell_intersection_on_frontiers cs rt connT.isPreconnected tq sepS
    (show P ⊆ frontier T from tfront ▸ subset_union_right) apart
  obtain ⟨aa⟩ := convex_region_ball ca va ia
  obtain ⟨bb⟩ := convex_region_ball cb vb ib
  obtain ⟨e,emark⟩ := fill_cut_from_cells ca cb va vb ia ib overlap out
    ⟨aa.trans scell.some⟩ ⟨bb.trans tcell.some⟩ F cont inj bijA bijB
  let u := (Homeomorph.setCongr sourceUnion.symm).trans e
  have vals (x : K) (hx : x.val ∈ frontier K ∪ D) : (u x).val = F x.val :=
    emark ⟨x.val,sourceUnion.symm ▸ x.2⟩ (skeleton.symm ▸ hx)
  have outer (x : K) (hx : x.val ∈ frontier K) : (u x).val = h x.val :=
    (vals x (Or.inl hx)).trans (Fh hx)
  have fill := fills_prescribed_region cmp cv ⟨c,hc⟩ h u (union_subset sq tq) outer
  exact ⟨u.trans (Homeomorph.setCongr fill),outer,fun x hx => (vals x (Or.inr hx)).trans (Ff ⟨x.val,hx⟩)⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
