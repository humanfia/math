import Mathlib
import ChallengeDeps
import Submission.Seed.Quadrisecant.DirtySet
import Submission.Obl.qsec_clean_crossing.Rectangle

set_option linter.unusedVariables false

namespace Submission.Obl.qsec_clean_crossing

open Set LeanEval.KnotTheory.Quadrisecant Submission.Seed.Quadrisecant

/-- The two possible sides of a farthest hit separate the dirty set in a compact
rectangle. The complementary crossing is a path of clean chords. -/
theorem clean_crossing_unit (r : ℝ → Space) (hr : IsSmoothKnot r)
    (hq : ¬ HasQuadrisecant r) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < Real.pi / 2) :
    ∃ γ : unitInterval → ℝ × ℝ, Continuous γ ∧
      (γ 0).2 - (γ 0).1 = 2 * δ ∧ (γ 1).2 - (γ 1).1 = period - 2 * δ ∧
      ∀ s, γ s ∈ band δ ∧ γ s ∉ dirtySet r δ := by
  obtain ⟨t, ht⟩ := exists_farthest (Knot.continuous hr) hr.periodic
  let l := t - period
  let H := period - 4 * δ
  have hH : 0 < H := by dsimp [H, period]; linarith
  let R : Set (ℝ × ℝ) := Icc l (l + period) ×ˢ Icc 0 H
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.1 + 2 * δ + p.2)
  have hφ : Continuous φ := by dsimp [φ]; fun_prop
  let K : Set (ℝ × ℝ) := R ∩ φ ⁻¹' dirtySet r δ
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right ((isClosed_dirtySet hr hδ).preimage hφ)
  let f : ℝ × ℝ → ℝ := hit r δ ∘ φ
  have hf : ContinuousOn f K :=
    (continuousOn_hit hr hq hδ).comp hφ.continuousOn (fun _ hp => hp.2)
  have hne : ∀ p ∈ K, f p ≠ t := by
    intro p hp heq
    have hb := hp.2.1
    have hmem := hit_mem_openSegment hp.2
    have hab : r (φ p).1 ≠ r (φ p).2 :=
      Knot.apply_ne_of_lt hr (by linarith [hb.1]) (by linarith [hb.2])
    change hit r δ (φ p) = t at heq
    rw [heq] at hmem
    exact farthest_not_mem_openSegment ht hab hmem
  let D₀ : Set (ℝ × ℝ) := {p ∈ K | f p ≤ t}
  let D₁ : Set (ℝ × ℝ) := {p ∈ K | t ≤ f p}
  have hD₀ : IsCompact D₀ :=
    hK.of_isClosed_subset (hK.isClosed.isClosed_le hf continuousOn_const) (fun _ hp => hp.1)
  have hD₁ : IsCompact D₁ :=
    hK.of_isClosed_subset (hK.isClosed.isClosed_le continuousOn_const hf) (fun _ hp => hp.1)
  let L : Set (ℝ × ℝ) := {l} ×ˢ Icc 0 H
  let E : Set (ℝ × ℝ) := {l + period} ×ˢ Icc 0 H
  let A := D₀ ∪ L
  let B := D₁ ∪ E
  have hA : IsCompact A := hD₀.union (isCompact_singleton.prod isCompact_Icc)
  have hB : IsCompact B := hD₁.union (isCompact_singleton.prod isCompact_Icc)
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro p hpA hpB
    rcases hpA with hpD₀ | hpL <;> rcases hpB with hpD₁ | hpE
    · exact hne p hpD₀.1 (le_antisymm hpD₀.2 hpD₁.2)
    · have hm := (hit_mem_Icc hpD₀.1.2).1
      have hp1 : p.1 = l + period := hpE.1
      change p.1 + δ ≤ f p at hm
      have hfpt : f p ≤ t := hpD₀.2
      dsimp [l] at hp1
      linarith
    · have hm := (hit_mem_Icc hpD₁.1.2).2
      have hp1 : p.1 = l := hpL.1
      have hp2 : p.2 ≤ H := hpD₁.1.1.2.2
      have hfpt : t ≤ f p := hpD₁.2
      change f p ≤ p.1 + 2 * δ + p.2 - δ at hm
      dsimp [l] at hp1
      dsimp [H] at hp2
      linarith
    · have hp1 : p.1 = l := hpL.1
      have hp2 : p.1 = l + period := hpE.1
      linarith [period_pos]
  obtain ⟨γ, hγ, hγ0, hγ1, hγavoid⟩ :=
    rectangle_crossing l period H period_pos hH A B hA hB hAB
      (fun _ hp => Or.inr hp) (fun _ hp => Or.inr hp)
  refine ⟨φ ∘ γ, hφ.comp hγ, ?_, ?_, ?_⟩
  · change (γ 0).1 + 2 * δ + (γ 0).2 - (γ 0).1 = 2 * δ
    rw [hγ0]
    ring
  · change (γ 1).1 + 2 * δ + (γ 1).2 - (γ 1).1 = period - 2 * δ
    rw [hγ1]
    dsimp [H]
    ring
  · intro s
    obtain ⟨hR, hav⟩ := hγavoid s
    refine ⟨?_, ?_⟩
    · change 2 * δ ≤ (γ s).1 + 2 * δ + (γ s).2 - (γ s).1 ∧
        (γ s).1 + 2 * δ + (γ s).2 - (γ s).1 ≤ period - 2 * δ
      have hlo := hR.2.1
      have hhi := hR.2.2
      dsimp [H] at hhi
      constructor <;> linarith
    · intro hd
      have hγK : γ s ∈ K := ⟨hR, hd⟩
      apply hav
      rcases le_total (f (γ s)) t with hle | hle
      · exact Or.inl (Or.inl ⟨hγK, hle⟩)
      · exact Or.inr (Or.inl ⟨hγK, hle⟩)

end Submission.Obl.qsec_clean_crossing

theorem Submission.qsec_clean_crossing : ∀ (r : ℝ → LeanEval.KnotTheory.Quadrisecant.Space) (hr : LeanEval.KnotTheory.Quadrisecant.IsSmoothKnot r) (hq : ¬ LeanEval.KnotTheory.Quadrisecant.HasQuadrisecant r) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < Real.pi / 2), ∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧ b 0 - a 0 = 2 * δ ∧ b 1 - a 1 = 2 * Real.pi - 2 * δ ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1, 2 * δ ≤ b τ - a τ ∧ b τ - a τ ≤ 2 * Real.pi - 2 * δ ∧ ∀ m ∈ Set.Icc (a τ + δ) (b τ - δ), r m ∉ openSegment ℝ (r (a τ)) (r (b τ)) := by
  intro r hr hq δ hδ hδ'
  obtain ⟨γ, hγ, hγ0, hγ1, hγclean⟩ :=
    Submission.Obl.qsec_clean_crossing.clean_crossing_unit r hr hq δ hδ hδ'
  let c : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hc : Continuous c := continuous_projIcc
  refine ⟨fun t => (γ (c t)).1, fun t => (γ (c t)).2,
    (hγ.comp hc).fst, (hγ.comp hc).snd, ?_, ?_, ?_⟩
  · simpa [c] using hγ0
  · simpa [c, LeanEval.KnotTheory.Quadrisecant.period] using hγ1
  · intro τ hτ
    obtain ⟨hb, hclean⟩ := hγclean (c τ)
    refine ⟨hb.1, hb.2, ?_⟩
    intro m hm hmem
    exact hclean ⟨hb, m, hm, hmem⟩
