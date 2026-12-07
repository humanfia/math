import Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface.FillingLabels
import Submission.Lib.ModTwoRectangleHomology

namespace Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface

open Set Filter Function Topology Metric Module
open Submission.Lib
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open Submission.Lib.ModTwoCompactSupports
open Submission.Lib.ModTwoRectangleHomology.BoxShell (relBoundary_box relClasses_nested_box)

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem generator_of_two_classes {K : Set X} (R : F → Chains X 3)
    (h : (∀ i, bd X 2 (R i) ∈ carried Kᶜ 2) ∧
      ∀ c : Chains X 3, bd X 2 c ∈ carried Kᶜ 2 → ∃! i, c - R i ∈ relBoundaries K 3) :
    LocalGenerator K (R 1 - R 0) := by
  have hd : bd X 2 (R 1 - R 0) ∈ carried Kᶜ 2 := by rw [map_sub]; exact (carried _ _).sub_mem (h.1 _) (h.1 _)
  refine ⟨hd, ?_, ?_⟩
  · intro he
    have h1 : R 1 - R 1 ∈ relBoundaries K 3 := by simp
    have hz : (1 : F) = 0 := (h.2 _ (h.1 1)).unique h1 he
    exact one_ne_zero hz
  · intro c hc
    have hd' : bd X 2 (c + R 0) ∈ carried Kᶜ 2 := by rw [map_add]; exact (carried _ _).add_mem hc (h.1 _)
    obtain ⟨i, hi, _⟩ := h.2 _ hd'
    have parity : ∀ k : F, k = 0 ∨ k = 1 := by decide
    rcases parity i with rfl | rfl
    · left; simpa using hi
    · right
      rwa [show c - (R 1 - R 0) = c + R 0 - R 1 by abel]

theorem localGenerator_congr {K : Set X} {f g : Chains X 3} (hg : LocalGenerator K g)
    (h : f - g ∈ relBoundaries K 3) : LocalGenerator K f := by
  obtain ⟨hd, hn, hc⟩ := hg
  have hdf := (carried Kᶜ 2).add_mem (ModTwoCompactSupports.bd_of_relBoundary h) hd
  rw [map_sub, sub_add_cancel] at hdf
  refine ⟨hdf, fun hf => hn (by simpa using (relBoundaries K 3).sub_mem hf h), fun c hz => ?_⟩
  exact (hc c hz).imp_right fun hp => by
    simpa only [sub_sub_sub_cancel_right] using (relBoundaries K 3).sub_mem hp h

private abbrev Plane3 := Fin 3 → ℝ

/-- Choose one generator for a closed box, then keep the very same chain at all its
points. The common representatives for each nested pair identify their nonzero classes. -/
private theorem box_generator {l u : Plane3} (hlu : l ≤ u) :
    ∃ g : Chains Plane3 3, LocalGenerator (Icc l u) g ∧ ∀ x ∈ Icc l u, LocalGenerator {x} g := by
  obtain ⟨R, hR⟩ := relClasses_nested_box (l := l) (h := u) le_rfl hlu le_rfl
  let g := R 1 - R 0
  have hgen : LocalGenerator (Icc l u) g := generator_of_two_classes _ (hR _ (by simp))
  refine ⟨g, hgen, fun x hx => ?_⟩
  obtain ⟨R', hR'⟩ := relClasses_nested_box hx.1 (le_refl x) hx.2
  have hd := generator_of_two_classes _ (hR' _ (mem_insert _ _))
  have hs := generator_of_two_classes _ (hR' (Icc x x) (by simp))
  rw [Icc_self] at hs
  have he := (hd.spans g hgen.cycle).resolve_left hgen.nonzero
  exact localGenerator_congr hs (relBoundaries_anti (singleton_subset_iff.mpr hx) _ he)

theorem localGenerator_openEmbedding_iff (f : C(X,Y)) (hf : IsOpenEmbedding f) {K : Set X}
    (hK : IsClosed (f '' K)) (g : Chains X 3) :
    LocalGenerator (f '' K) (inducedChain f 3 g) ↔ LocalGenerator K g := by
  have hd (v : Chains X 3) : bd Y 2 (inducedChain f 3 v) ∈ carried (f '' K)ᶜ 2 ↔ bd X 2 v ∈ carried Kᶜ 2 := by
    rw [← inducedChain_boundary, ModTwoCompactSupports.induced_carried_iff f hf.injective, preimage_compl,
      hf.injective.preimage_image]
  have hb (v : Chains X 3) := ModTwoCompactSupports.openEmbedding_excision_inj f hf hK v
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨(hd _).mp h₁, fun h => h₂ ((hb _).mpr h), fun c hc => ?_⟩
    rcases h₃ _ ((hd _).mpr hc) with he | he
    · exact Or.inl ((hb _).mp he)
    · rw [← map_sub] at he
      exact Or.inr ((hb _).mp he)
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨(hd _).mpr h₁, fun h => h₂ ((hb _).mp h), fun c hc => ?_⟩
    obtain ⟨v, hv, he⟩ := ModTwoCompactSupports.openEmbedding_excision_surj f hf hK c hc
    rcases h₃ v hv with hi | hi
    · left
      simpa only [sub_add_cancel] using (relBoundaries (f '' K) _).add_mem he ((hb _).mpr hi)
    · right
      have hw := (relBoundaries (f '' K) _).add_mem he ((hb _).mpr hi)
      rwa [map_sub, sub_add_sub_cancel] at hw

private theorem chart_local_generator [T2Space X] (e : OpenPartialHomeomorph X Plane3) {x : X}
    (hx : x ∈ e.source) : ∃ g : Chains X 3, ∀ᶠ y in 𝓝 x, LocalGenerator {y} g := by
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let l : Plane3 := fun i => e x i - r
  let h : Plane3 := fun i => e x i + r
  let C := Icc l h
  have hbox : closedBall (e x) r = C := by
    simp only [C, l, h, closedBall_pi (e x) hr.le, Real.closedBall_eq_Icc, pi_univ_Icc]
  have hCt : C ⊆ e.target := hbox ▸ hrt
  have hlh : l ≤ h := fun i => by change e x i - r ≤ e x i + r; linarith
  obtain ⟨g, hg, hgp⟩ := box_generator hlh
  let j := subtypeMap e.target
  let K := j ⁻¹' C
  have hj : IsOpenEmbedding j := e.open_target.isOpenEmbedding_subtypeVal
  have hjK : j '' K = C := by
    change (↑) '' ((↑) ⁻¹' C : Set e.target) = C
    rw [Subtype.image_preimage_val, inter_eq_right.mpr hCt]
  have hKc : IsClosed (j '' K) := hjK ▸ isClosed_Icc
  obtain ⟨v, _, hv⟩ := ModTwoCompactSupports.openEmbedding_excision_surj j hj hKc g (hjK ▸ hg.cycle)
  rw [hjK] at hv
  have hgen (p : e.target) (hp : p.1 ∈ C) : LocalGenerator {p} v := by
    apply (localGenerator_openEmbedding_iff j hj (K := {p}) (by rw [image_singleton]; exact isClosed_singleton) v).mp
    rw [image_singleton]
    apply localGenerator_congr (hgp p.1 hp)
    apply relBoundaries_anti (singleton_subset_iff.mpr hp) 3
    simpa only [neg_sub] using (relBoundaries C 3).neg_mem hv
  let f := ModTwoCompactSupports.inverseChartMap e
  refine ⟨inducedChain f 3 v, ?_⟩
  have hn : C ∈ 𝓝 (e x) := hbox ▸ closedBall_mem_nhds _ hr
  filter_upwards [e.open_source.eventually_mem hx, (e.continuousAt hx) hn] with y hys hyc
  let p : e.target := ⟨e y, e.map_source hys⟩
  have he : f '' {p} = {y} := by rw [image_singleton, show f p = y from e.left_inv hys]
  exact he ▸ (localGenerator_openEmbedding_iff f (ModTwoCompactSupports.inverseChartMap_openEmbedding e)
    (K := {p}) (he ▸ isClosed_singleton) v).mpr (hgen p hyc)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] [T2Space M]

include I in
theorem manifold_local_filling_generator (dim : finrank ℝ E = 3) (z : Cycles M) (x : M) :
    ∃ p g : Chains M 3, ∀ᶠ y in 𝓝 x,
      z.val - bd M 2 p ∈ carried ({y}ᶜ : Set M) 2 ∧ LocalGenerator {y} g := by
  let e := coordinateChart I dim x
  have hx : x ∈ e.source := mem_coordinateChart_source I dim x
  obtain ⟨g, hg⟩ := chart_local_generator e hx
  have hv : ModTwoCompactSupports.RelativeVanishes ({e x} : Set Plane3) 1 := by
    rw [← Icc_self (a := e x)]
    intro c hc
    exact relBoundary_box le_rfl 1 (by decide) hc
  have hi : e.symm '' {e x} = {x} := by rw [image_singleton, e.left_inv hx]
  have hv' := (ModTwoCompactSupports.relativeVanishes_in_chart_iff e isCompact_singleton
    (singleton_subset_iff.mpr (e.map_source hx)) 1).mpr hv
  rw [hi] at hv'
  obtain ⟨p, hp⟩ := mem_relBoundaries.mp (hv' z.val (by rw [show bd M 1 z.val = 0 from z.2]; exact zero_mem _))
  exact ⟨p, g, ((ModTwoCompactSupports.isOpen_point_avoidance _).eventually_mem hp).and hg⟩

include I in
theorem compact_four_cycles_bound [LocallyCompactSpace M] (dim : finrank ℝ E = 3)
    (K : Set M) (hK : IsCompact K) : ModTwoCompactSupports.RelativeVanishes K 3 := by
  have hbox (a b : Plane3) : ModTwoCompactSupports.VanishesAbove (Icc a b) 3 := by
    by_cases h : a ≤ b
    · intro n hn c hc
      exact relBoundary_box h n (by omega) hc
    · rw [Icc_eq_empty h]
      exact ModTwoCompactSupports.vanishesAbove_empty _
  exact manifold_vanishesAbove_of_rectangles I dim hbox K hK 3 le_rfl

end

end Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface
