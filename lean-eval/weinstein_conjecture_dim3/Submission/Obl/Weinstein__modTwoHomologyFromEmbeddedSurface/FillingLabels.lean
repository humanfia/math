import Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface.Germs
import Submission.Lib.ModTwoCompactSupports

/-! # Label the two germs of local fillings and realize the selected surface

From the shared o035 branch x0071, commit 3875373. -/

namespace Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface

open Set Filter Topology Function
open scoped Manifold ContDiff
open Submission.Lib.ModTwoCompactSupports Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains Submission.Lib.ModTwoCech

variable {M : Type*} [TopologicalSpace M]

/-- A relative three-cycle representing the nonzero element when there are two classes. -/
structure LocalGenerator (K : Set M) (g : Chains M 3) : Prop where
  cycle : bd M 2 g ∈ carried Kᶜ 2
  nonzero : g ∉ relBoundaries K 3
  spans : ∀ c : Chains M 3, bd M 2 c ∈ carried Kᶜ 2 →
    c ∈ relBoundaries K 3 ∨ c - g ∈ relBoundaries K 3

private abbrev Fills (c : Cycles M) (x : M) (b : Chains M 3) :=
  c.val - bd M 2 b ∈ carried ({x}ᶜ : Set M) 2

private theorem fills_difference {c : Cycles M} {x : M} {b d : Chains M 3}
    (hb : Fills c x b) (hd : Fills c x d) : bd M 2 (b - d) ∈ carried ({x}ᶜ : Set M) 2 := by
  rw [map_sub, show bd M 2 b - bd M 2 d = (c.val - bd M 2 d) - (c.val - bd M 2 b) by abel]
  exact (carried _ _).sub_mem hd hb

private noncomputable def fillingLabel (p : M → Chains M 3) (x : M) (a : Chains M 3) : ZMod 2 := by
  classical
  exact if a - p x ∈ relBoundaries {x} 3 then 0 else 1

private theorem same_filling_label (p : M → Chains M 3) {g : Chains M 3} {c : Cycles M}
    {x : M} (hp : Fills c x (p x)) (hg : LocalGenerator {x} g)
    {a b : Chains M 3} (ha : Fills c x a) (hb : Fills c x b) :
    fillingLabel p x a = fillingLabel p x b ↔ a - b ∈ relBoundaries {x} 3 := by
  classical
  have equiv : a - b ∈ relBoundaries {x} 3 →
      (a - p x ∈ relBoundaries {x} 3 ↔ b - p x ∈ relBoundaries {x} 3) := by
    intro hab
    constructor
    · intro h
      simpa only [sub_sub_sub_cancel_left] using (relBoundaries {x} 3).sub_mem h hab
    · intro h
      simpa only [sub_add_sub_cancel] using (relBoundaries {x} 3).add_mem hab h
  by_cases h₁ : a - p x ∈ relBoundaries {x} 3
  · by_cases h₂ : b - p x ∈ relBoundaries {x} 3
    · have h := (relBoundaries {x} 3).sub_mem h₁ h₂
      simp [fillingLabel, h₁, h₂, show a - b ∈ relBoundaries {x} 3 by simpa using h]
    · simp [fillingLabel, h₁, h₂, show a - b ∉ relBoundaries {x} 3 from fun h => h₂ ((equiv h).mp h₁)]
  · by_cases h₂ : b - p x ∈ relBoundaries {x} 3
    · simp [fillingLabel, h₁, h₂, show a - b ∉ relBoundaries {x} 3 from fun h => h₁ ((equiv h).mpr h₂)]
    · have h := (relBoundaries {x} 3).sub_mem
        ((hg.spans _ (fills_difference ha hp)).resolve_left h₁)
        ((hg.spans _ (fills_difference hb hp)).resolve_left h₂)
      simp [fillingLabel, h₁, h₂, show a - b ∈ relBoundaries {x} 3 by simpa using h]

private theorem parity_cases : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
private theorem opposite_parity : ∀ a b : ZMod 2, a ≠ b → a = 1 + b := by decide

variable [T2Space M] [CompactSpace M]

/-- Local filling bases and the compact degree-four bound produce the support-controlling
edge cocycle used in the geometric endgame. -/
theorem support_cocycle_of_chain_bases {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M] (c : Cycles M)
    (hlocal : ∀ x : M, ∃ p g : Chains M 3, ∀ᶠ y in 𝓝 x, Fills c y p ∧ LocalGenerator {y} g)
    (hvan : ∀ K : Set M, IsCompact K → RelativeVanishes K 3) :
    ∃ (V : Cover M) (a : Fin V.size → Fin V.size → ZMod 2),
      (∀ i j k, (V.patch i ∩ V.patch j ∩ V.patch k).Nonempty → a j k + a i j = a i k) ∧
      ControlsSupport (cycleClass M c) V.patch a := by
  classical
  choose p g h using hlocal
  have hpt (x : M) := mem_of_mem_nhds (h x)
  let label := fillingLabel p
  have heq (y : M) {v w : Chains M 3} (hv : Fills c y v) (hw : Fills c y w) :
      label y v = label y w ↔ v - w ∈ relBoundaries {y} 3 :=
    same_filling_label p (hpt y).1 (hpt y).2 hv hw
  apply exists_support_cocycle_of_local_fillings I (cycleClass M c) (Fills c) label
  · intro x v w hv hw he
    filter_upwards [(isOpen_point_relBoundary _).eventually_mem ((heq x hv hw).mp he),
      (isOpen_point_avoidance _).eventually_mem hv, (isOpen_point_avoidance _).eventually_mem hw]
      with y hy hvy hwy using (heq y hvy hwy).mpr hy
  · intro x
    let b (k : ZMod 2) := if k = 0 then p x else p x + g x
    refine ⟨b, ?_⟩
    filter_upwards [h x] with y hy
    have hpg : Fills c y (p x + g x) := by
      change c.val - bd M 2 (p x + g x) ∈ _
      rw [map_add, ← sub_sub]
      exact (carried _ _).sub_mem hy.1 hy.2.cycle
    have hne : label y (p x + g x) ≠ label y (p x) := by
      intro he
      exact hy.2.nonzero (by simpa using (heq y hpg hy.1).mp he)
    intro k
    rcases parity_cases k with rfl | rfl
    · simpa [b] using hy.1
    · simpa [b] using And.intro hpg (opposite_parity _ _ hne)
  · intro K hK s hs
    have hrep (y : M) (hy : y ∈ K) : ∃ d, Fills c y d ∧ label y d = s y := by
      obtain ⟨d, hd⟩ := hs y hy
      exact ⟨d, mem_of_mem_nhdsWithin hy hd⟩
    let d (y : M) := if hy : y ∈ K then (hrep y hy).choose else 0
    have hd {y : M} (hy : y ∈ K) : Fills c y (d y) ∧ label y (d y) = s y := by
      simpa [d, hy] using (hrep y hy).choose_spec
    have hlocal' (x : M) (hx : x ∈ K) : ∃ w : Chains M 3, ∀ᶠ y in 𝓝[K] x,
        Fills c y w ∧ w - d y ∈ relBoundaries {y} 3 := by
      obtain ⟨w, hw⟩ := hs x hx
      refine ⟨w, ?_⟩
      filter_upwards [hw, self_mem_nhdsWithin] with y hy hyK
      exact ⟨hy.1, (heq y hy.1 (hd hyK).1).mp (hy.2.trans (hd hyK).2.symm)⟩
    obtain ⟨v, hv, _⟩ := compact_filling_descent hK c.val d hlocal' (fun L hL _ => hvan L hL)
    exact range_of_relBoundary c (mem_relBoundaries.mpr ⟨v, hv⟩)

end Submission.Obl.Weinstein__modTwoHomologyFromEmbeddedSurface
