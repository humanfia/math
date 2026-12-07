import Submission.Obl.Weinstein__evenRegularFiberOnSurfaceSquare.LocalDegreeModel

/-! # Mod-two fundamental cycles on closed manifolds -/

namespace Submission.Obl.Weinstein__evenRegularFiberOnSurfaceSquare.LocalDegree

open Set Filter Function Topology Metric Module
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains Submission.Lib.ModTwoCompactSupports
open scoped Manifold

noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- A top-dimensional mod-two relative cycle generating local homology at x. -/
def GeneratesAt (x : X) (c : Chains X (n+1)) : Prop :=
  bd X n c ∈ carried ({x} : Set X)ᶜ n ∧ c ∉ relBoundaries {x} (n+1) ∧
    ∀ z : Chains X (n+1), bd X n z ∈ carried ({x} : Set X)ᶜ n →
      z ∈ relBoundaries {x} (n+1) ∨ z-c ∈ relBoundaries {x} (n+1)

theorem GeneratesAt.congr {x : X} {a b : Chains X (n+1)} (ha : GeneratesAt x a)
    (h : a-b ∈ relBoundaries {x} (n+1)) : GeneratesAt x b := by
  have hb := (carried ({x} : Set X)ᶜ n).sub_mem ha.1 (bd_of_relBoundary h)
  rw [map_sub, sub_sub_cancel] at hb
  refine ⟨hb, fun he => ha.2.1 ((Submodule.sub_mem_iff_left _ he).mp h), fun z hz => ?_⟩
  exact (ha.2.2 z hz).imp_right fun h' => by
    simpa only [sub_add_sub_cancel] using (relBoundaries {x} _).add_mem h' h

theorem generatesAt_openEmbedding_iff [T1Space Y] (f : C(X,Y)) (hf : IsOpenEmbedding f) (x : X)
    (v : Chains X (n+1)) : GeneratesAt (f x) (inducedChain f _ v) ↔ GeneratesAt x v := by
  have closed : IsClosed (f '' {x}) := by simpa only [image_singleton] using (isClosed_singleton (x := f x))
  have he (w : Chains X (n+1)) : inducedChain f _ w ∈ relBoundaries {f x} (n+1) ↔ w ∈ relBoundaries {x} (n+1) := by
    simpa only [image_singleton] using openEmbedding_excision_inj f hf closed w
  have hd (w : Chains X (n+1)) : bd Y n (inducedChain f _ w) ∈ carried ({f x} : Set Y)ᶜ n ↔
      bd X n w ∈ carried ({x} : Set X)ᶜ n := by
    have hp : f ⁻¹' {f x} = {x} := Set.ext fun y => hf.injective.eq_iff
    rw [← inducedChain_boundary, induced_carried_iff f hf.injective, preimage_compl, hp]
  constructor
  · intro h
    refine ⟨(hd _).mp h.1, fun hc => h.2.1 ((he _).mpr hc), fun z hz => ?_⟩
    rcases h.2.2 (inducedChain f _ z) ((hd z).mpr hz) with h' | h'
    · exact Or.inl ((he _).mp h')
    · rw [← map_sub] at h'
      exact Or.inr ((he _).mp h')
  · intro h
    refine ⟨(hd _).mpr h.1, fun hc => h.2.1 ((he _).mp hc), fun z hz => ?_⟩
    rw [← image_singleton (f := f) (a := x)] at hz
    obtain ⟨w, hw, hzw⟩ := openEmbedding_excision_surj f hf closed z hz
    rw [image_singleton] at hzw
    rcases h.2.2 w hw with h' | h'
    · exact Or.inl ((Submodule.sub_mem_iff_left _ ((he w).mpr h')).mp hzw)
    · apply Or.inr
      have H := (he (w-v)).mpr h'
      rw [map_sub] at H
      simpa only [sub_add_sub_cancel] using (relBoundaries {f x} _).add_mem hzw H

private theorem fundamental_in_chart [T2Space X] (e : OpenPartialHomeomorph X (Fin (n+1) → ℝ))
    (x : X) (hx : x ∈ e.source) : ∃ b : Chains X (n+1), ∀ᶠ y in 𝓝 x, GeneratesAt y b := by
  let A := Fin (n+1) → ℝ
  obtain ⟨r, hr, ht⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  let l (j : Fin (n+1)) := e x j - r
  let h (j : Fin (n+1)) := e x j + r
  have hle : l ≤ h := fun j => by dsimp [l,h]; linarith
  have hbox : closedBall (e x) r = Icc l h := by
    simp only [closedBall_pi _ hr.le, Real.closedBall_eq_Icc, pi_univ_Icc]
    rfl
  let K := Icc l h
  have hKt : K ⊆ e.target := by simpa only [K, ← hbox] using ht
  obtain ⟨g, hg, hgen⟩ := fundamental_box hle
  let C : Set e.target := Subtype.val ⁻¹' K
  let i := subtypeMap e.target
  have hi : IsOpenEmbedding i := e.open_target.isOpenEmbedding_subtypeVal
  have hI : i '' C = K := (Subtype.image_preimage_val ..).trans (inter_eq_right.mpr hKt)
  have hC : IsClosed (i '' C) := hI ▸ isClosed_Icc
  obtain ⟨w, _, hw⟩ := openEmbedding_excision_surj i hi hC g (hI ▸ hg)
  rw [hI] at hw
  let j := inverseChartMap e
  refine ⟨inducedChain j _ w, ?_⟩
  have hn : e.source ∩ e ⁻¹' ball (e x) r ∈ 𝓝 x :=
    inter_mem (e.open_source.mem_nhds hx) ((e.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ hr))
  filter_upwards [hn] with y hy
  let p : e.target := ⟨e y, e.map_source hy.1⟩
  have hp : p.val ∈ K := by rw [show K = closedBall (e x) r from hbox.symm]; exact ball_subset_closedBall hy.2
  have hpt : {p.val} ⊆ K := singleton_subset_iff.mpr hp
  have G : GeneratesAt (i p) g :=
    ⟨carried_mono (compl_subset_compl.mpr hpt) _ hg, hgen p.val hp⟩
  have W := (generatesAt_openEmbedding_iff i hi p w).mp (G.congr (relBoundaries_anti hpt _ hw))
  have he : j p = y := e.left_inv hy.1
  exact he ▸ (generatesAt_openEmbedding_iff j (inverseChartMap_openEmbedding e) p w).mpr W

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [I.Boundaryless] [T2Space M]

include I in
theorem local_generators (dim : finrank ℝ E = n+1) (x : M) :
    ∃ b : Chains M (n+1), ∀ᶠ y in 𝓝 x, GeneratesAt y b :=
  fundamental_in_chart (coordinateChart I dim x) x (mem_coordinateChart_source I dim x)

include I in
theorem above_top_relative [LocallyCompactSpace M] (dim : finrank ℝ E = n+1) (L : Set M) (hL : IsCompact L) :
    RelativeVanishes L (n+1) :=
  manifold_vanishesAbove_of_rectangles I dim
    (fun a b _ hp _ hc => vanishes_above a b hp hc) L hL (n+1) le_rfl

include I in
/-- A single mod-two cycle has local degree one on the specified clopen part and zero
on its complement. -/
theorem fundamental_cycle [CompactSpace M] (dim : finrank ℝ E = n+1) {S : Set M} (hS : IsClopen S) :
    ∃ z : Chains M (n+1), bd M n z = 0 ∧ (∀ x ∈ S, GeneratesAt x z) ∧
      ∀ x ∉ S, z ∈ relBoundaries {x} (n+1) := by
  classical
  choose b hb using local_generators (M := M) I dim
  let t (x : M) : Chains M (n+1) := if x ∈ S then b x else 0
  have hG (x : M) : GeneratesAt x (b x) := mem_of_mem_nhds (hb x)
  have hloc (x : M) (_ : x ∈ (univ : Set M)) :
      ∃ b : Chains M (n+1), ∀ᶠ y in 𝓝[univ] x,
        0 - bd M n b ∈ carried ({y} : Set M)ᶜ n ∧ b - t y ∈ relBoundaries {y} (n+1) := by
    rw [nhdsWithin_univ]
    by_cases hx : x ∈ S
    · refine ⟨b x, ?_⟩
      filter_upwards [hb x, hS.isOpen.eventually_mem hx] with y hy hys
      refine ⟨by simpa only [zero_sub, Submodule.neg_mem_iff] using hy.1, ?_⟩
      rw [show t y = b y from ite_eq_left hys]
      exact ((hG y).2.2 _ hy.1).resolve_left hy.2.1
    · refine ⟨0, ?_⟩
      filter_upwards [hS.isClosed.isOpen_compl.eventually_mem hx] with y hy
      change y ∉ S at hy
      simp [t, hy]
  obtain ⟨z, hz, hzt⟩ := compact_filling_descent isCompact_univ (0 : Chains M n) t hloc
    (fun L hL _ => above_top_relative I dim L hL)
  have hz' : bd M n z = 0 := by
    have he : carried (∅ : Set M) n = ⊥ := Lib.ModTwoRectangleHomology.ReducedChains.carried_empty n
    rw [compl_univ, zero_sub, Submodule.neg_mem_iff, he, Submodule.mem_bot] at hz
    exact hz
  refine ⟨z, hz', fun x hx => ?_, fun x hx => ?_⟩
  · have h := hzt x (mem_univ x)
    rw [show t x = b x from ite_eq_left hx] at h
    exact (hG x).congr (by simpa only [neg_sub] using (relBoundaries {x} _).neg_mem h)
  · simpa only [t, ite_eq_right hx, sub_zero] using hzt x (mem_univ x)

end
end Submission.Obl.Weinstein__evenRegularFiberOnSurfaceSquare.LocalDegree
