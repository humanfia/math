import Submission.Lib.ModTwoCech
import Submission.Lib.SmoothZeroSurface

/-! # Moving a cycle from a neighborhood onto a compact surface -/

namespace Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface

open Set Metric Function Filter Topology CategoryTheory
open scoped Manifold ContDiff
open Submission.Lib.ModTwoCech

noncomputable section

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]

/-- Coordinates on a closed patch of the surface extend coordinatewise to the ambient
space. Composing with the inverse chart gives a retraction near the center. -/
theorem exists_local_retraction {S : Set M} [CompactSpace S] [ChartedSpace (Fin 2 → ℝ) S]
    (x : S) : ∃ (W : Set M) (r : M → M), IsOpen W ∧ x.1 ∈ W ∧
      ContinuousOn r W ∧ MapsTo r W S ∧ EqOn r id (W ∩ S) := by
  let e := chartAt (Fin 2 → ℝ) x
  obtain ⟨k, hk, hkx, hke⟩ := exists_compact_subset e.open_source (mem_chart_source _ x)
  let j (p : k) : M := p.1.1
  have hj : IsClosedEmbedding j :=
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace S)).isClosed.isClosedEmbedding_subtypeVal.comp
      hk.isClosed.isClosedEmbedding_subtypeVal
  let f : C(k, Fin 2 → ℝ) :=
    ⟨fun p => e p.1, (continuousOn_iff_continuous_domRestrict.mp (e.continuousOn.mono hke))⟩
  obtain ⟨g, hg⟩ := f.exists_extension hj
  have heq (p : S) (hp : p ∈ k) : g p.1 = e p := DFunLike.congr_fun hg (⟨p, hp⟩ : k)
  obtain ⟨O, hO, hOk⟩ := isOpen_induced_iff.mp (isOpen_interior (s := k))
  have hxO : x.1 ∈ O := show x ∈ Subtype.val ⁻¹' O from hOk.symm ▸ hkx
  let W := O ∩ g ⁻¹' e.target
  have hopen : IsOpen W := hO.inter (e.open_target.preimage g.continuous)
  have hxk := interior_subset hkx
  refine ⟨W, fun p => (e.symm (g p) : M), hopen, ⟨hxO, ?_⟩,
    continuous_subtype_val.comp_continuousOn (e.symm.continuousOn.comp
      g.continuous.continuousOn inter_subset_right), fun _ _ => (e.symm _).2, ?_⟩
  · rw [mem_preimage, heq x hxk]
    exact e.map_source (hke hxk)
  · rintro p ⟨hW, hp⟩
    let y : S := ⟨p, hp⟩
    have hy : y ∈ k := interior_subset (hOk ▸ (show y ∈ Subtype.val ⁻¹' O from hW.1))
    exact congrArg Subtype.val ((congrArg e.symm (heq y hy)).trans (e.left_inv (hke hy)))

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H) [I.Boundaryless]

include I in
private theorem local_compression {S : Set M} [CompactSpace S] [ChartedSpace (Fin 2 → ℝ) S]
    (x : S) : ∃ (U : Set M) (p : C(M, M)), IsOpen U ∧ x.1 ∈ U ∧
      (ContinuousMap.id M).Homotopic p ∧ EqOn p id S ∧ MapsTo p U S := by
  classical
  obtain ⟨W, r, hW, hxW, hr, hrS, hfix⟩ := exists_local_retraction x
  let e := extChartAt I x.1
  have hx : x.1 ∈ e.source := mem_extChartAt_source _
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := I) x.1)
  let B := ball (e x.1) ρ
  let V := e.source ∩ e ⁻¹' B
  have hV : IsOpen V := isOpen_extChartAt_preimage' (I := I) x.1 isOpen_ball
  have hxV : x.1 ∈ V := ⟨hx, mem_ball_self hρ⟩
  let D := (W ∩ r ⁻¹' V) ∩ V
  have hD : IsOpen D := (hr.isOpen_inter_preimage hW hV).inter hV
  have hxD : x.1 ∈ D := ⟨⟨hxW, show r x.1 ∈ V from (hfix ⟨hxW, x.2⟩ : r x.1 = x.1) ▸ hxV⟩, hxV⟩
  obtain ⟨K, hK, hxK, hKD⟩ := exists_compact_subset hD hxD
  obtain ⟨b, hbK, _, hbD, hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hD hKD
  let a (q : unitInterval × M) : ℝ := (q.1 : ℝ) * b q.2
  let v (q : unitInterval × M) := (1 - a q) • e q.2 + a q • e (r q.2)
  let G (q : unitInterval × M) := if q.2 ∈ D then e.symm (v q) else q.2
  have he : ContinuousOn e e.source := continuousOn_extChartAt _
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hvc : ContinuousOn v (Prod.snd ⁻¹' D) := by
    have hsource : MapsTo (Prod.snd : unitInterval × M → M) (Prod.snd ⁻¹' D) e.source := fun _ h => h.2.1
    have hrc : ContinuousOn (fun q : unitInterval × M => r q.2) (Prod.snd ⁻¹' D) :=
      hr.comp continuous_snd.continuousOn (fun _ h => h.1.1)
    exact ((continuous_const.sub ha).continuousOn.smul (he.comp continuous_snd.continuousOn hsource)).add
      (ha.continuousOn.smul (he.comp hrc (fun _ h => h.1.2.1)))
  have hvt : MapsTo v (Prod.snd ⁻¹' D) e.target := by
    intro q hq
    have ha0 : 0 ≤ a q := mul_nonneg q.1.2.1 (hb q.2).1
    have ha1 : a q ≤ 1 := (mul_le_of_le_one_left (hb q.2).1 q.1.2.2).trans (hb q.2).2
    exact hball (convex_ball _ _ hq.2.2 hq.1.2.2 (sub_nonneg.mpr ha1) ha0 (sub_add_cancel _ _))
  have hoff (q : unitInterval × M) (hq : q.2 ∉ tsupport b) : G q = q.2 := by
    by_cases hd : q.2 ∈ D
    · simp [G, hd, v, a, image_eq_zero_of_notMem_tsupport hq, e.left_inv hd.2.1]
    · simp [G, hd]
  have hGc : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro q
    by_cases hd : q.2 ∈ D
    · have hc := (continuousOn_extChartAt_symm (I := I) x.1).comp hvc hvt
      apply (hc.congr (g := G) (fun y hy => ite_eq_left hy)).continuousAt
      exact (hD.preimage continuous_snd).mem_nhds hd
    · have hout : q.2 ∈ (tsupport b)ᶜ := fun h => hd (hbD h)
      apply (continuous_snd.continuousAt (x := q)).congr_of_eventuallyEq
      filter_upwards [((isClosed_tsupport b).isOpen_compl.preimage continuous_snd).eventually_mem hout]
        with y hy using hoff y hy
  let p : C(M, M) := ⟨fun y => G (1,y), hGc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨interior K, p, isOpen_interior, hxK, ⟨⟨⟨G, hGc⟩, ?_, fun _ => rfl⟩⟩, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ D
    · simp [G, v, a, hy, e.left_inv hy.2.1]
    · simp [G, hy]
  · intro y hy
    by_cases hd : y ∈ D
    · have hrId : r y = y := hfix ⟨hd.1.1, hy⟩
      change G (1,y) = y
      simp only [G, hd, ite_true, v, hrId, ← add_smul, sub_add_cancel, one_smul, e.left_inv hd.2.1]
    · exact ite_eq_right hd
  · intro y hy
    have hK' := interior_subset hy
    have hd := hKD hK'
    have hb1 : b y = 1 := hbK hK'
    have hp : p y = r y := by
      change G (1,y) = r y
      simp [G, hd, v, a, hb1, e.left_inv hd.1.2.1]
    exact hp ▸ hrS hd.1.1

include I in
/-- A single map homotopic to the identity takes a neighborhood of the whole compact
surface into the surface. Once a point reaches the surface all later maps fix it. -/
theorem exists_neighborhood_compression {S : Set M} [CompactSpace S] [ChartedSpace (Fin 2 → ℝ) S] :
    ∃ (U : Set M) (p : C(M, M)), IsOpen U ∧ S ⊆ U ∧
      (ContinuousMap.id M).Homotopic p ∧ EqOn p id S ∧ MapsTo p U S := by
  classical
  choose U p hU hxU hp hfix hmap using local_compression I (S := S)
  have hc : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hU (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩, hxU _⟩)
  have aux (t : Finset S) : ∃ q : C(M, M), (ContinuousMap.id M).Homotopic q ∧ EqOn q id S ∧
      ∀ x ∈ t, S ∩ U x ⊆ interior (q ⁻¹' S) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨_, .refl _, fun _ _ => rfl, by simp⟩
    | insert x t _ ih =>
      obtain ⟨q, hq, hqfix, hqmap⟩ := ih
      refine ⟨(p x).comp q, (hp x).comp hq, fun y hy => (congrArg (p x) (hqfix hy)).trans
        (hfix x hy), ?_⟩
      intro w hw y hy
      rcases Finset.mem_insert.mp hw with rfl | ht'
      · apply mem_interior_iff_mem_nhds.mpr
        have hqy : q y ∈ U w := (hqfix hy.1 : q y = y) ▸ hy.2
        filter_upwards [((hU w).preimage q.continuous).eventually_mem hqy] with v hv
        exact hmap w hv
      · apply interior_mono _ (hqmap w ht' hy)
        exact fun v hv => show p x (q v) ∈ S from (hfix x hv : p x (q v) = q v) ▸ hv
  obtain ⟨q, hq, hqfix, hqmap⟩ := aux t
  refine ⟨interior (q ⁻¹' S), q, isOpen_interior, ?_, hq, hqfix, fun _ h => (interior_subset (s := q ⁻¹' S)) h⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht hy)
  exact hqmap x hx ⟨hy, hxy⟩

include I in
/-- The images on second homology of a compact surface and of a sufficiently small
open neighborhood agree. -/
theorem exists_neighborhood_range {S : Set M} [CompactSpace S] [ChartedSpace (Fin 2 → ℝ) S] :
    ∃ U : Set M, IsOpen U ∧ S ⊆ U ∧ (inclusion U).range ≤ (inclusion S).range := by
  obtain ⟨U, p, hU, hSU, ⟨hp⟩, _, hmap⟩ := exists_neighborhood_compression I (S := S)
  let j (s : Set M) : TopCat.of s ⟶ TopCat.of M :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let r : TopCat.of U ⟶ TopCat.of S := TopCat.ofHom
    ⟨fun y => ⟨p y.1, hmap y.2⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h : TopCat.Homotopy (j U) (r ≫ j S) := hp.compContinuousMap (j U).hom
  have he : homologyFunctor.map (j U) = homologyFunctor.map (r ≫ j S) :=
    h.congr_homologyMap_singularChainComplexFunctor _ 2
  rw [homologyFunctor.map_comp] at he
  refine ⟨U, hU, hSU, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact ⟨homologyFunctor.map r u, congrArg (fun f : H2 U ⟶ H2 M => f u) he.symm⟩

end

end Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface
