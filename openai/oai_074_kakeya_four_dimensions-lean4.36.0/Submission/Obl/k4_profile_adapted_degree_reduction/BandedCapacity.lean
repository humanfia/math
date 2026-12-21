import Submission.Obl.k4_profile_adapted_degree_reduction.SourcePreparation

/-!
# Banded full-prior capacity (x1100, for the original-packet return)

For original packets of ONE level `i` and ONE world `w` of an original path `Ψ`, the full
prior references `2^{-T i} ν(A_b)` are at most `κ²` times the original incidence mass of any
measurable set containing every `F_b` (`banded_capacity_le`).

* Per packet, the frozen ceiling `ν(A_b) ≤ κ N^{-f} |det Q_b|` and floor
  `N^{-f} |det Q_b| / (2^T κ) ≤ (ν × vol)(F_b)` give `2^{-T} ν(A_b) ≤ κ² (ν × vol)(F_b)`
  (`packet_reference_le_floor`).
* Same-level same-world packets have disjoint lines on a common block and almost disjoint
  blocks otherwise, so their `F_b` are almost disjoint (`aedisjoint_same_level`), and the
  masses add up inside the band.

This is the `hcapacity` input of `original_packet_of_compatible_capacity` once the touching
packets are shown to lie in a band whose original mass is bounded.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set

noncomputable section

section Banded

variable {Nk L κ₁ δ₀ σ κ : ℝ} {W m Mp Dp C : ℕ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {f : ℝ → ℝ}
    {s r : ℕ → ℝ} {T : ℕ → ℕ} {nw : ℕ → ℝ}
    {lev : Fin C → ℕ} {par : Fin C → Fin C} {γ : Fin C → Fin W}
    {j : Fin C → ℕ} {c u : Fin C → P2} {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

/-- The frozen packet ceiling and floor: the full prior reference of a packet is at most `κ²`
times the original mass of its incidence set. -/
theorem packet_reference_le_floor
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (b : Fin C) :
    ENNReal.ofReal (((2 : ℝ)^T (lev b))⁻¹) * ν (γ b) (A b) ≤
      ENNReal.ofReal (κ^2) * ((ν (γ b)).prod volume) (F b) := by
  obtain ⟨hκ1, _, _, _, _, _, _, hcharts⟩ := hpath
  obtain ⟨_, _, hch⟩ := hcharts b
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hex⟩ := hch
  obtain ⟨hfloor, hceil, _⟩ := hex
  have hκ : 0 < κ := zero_lt_one.trans_le hκ1
  set X : ℝ := Nk^(-f (r (lev b)))*|Matrix.det (Q b)| with hX
  have hT : (0 : ℝ) < (2 : ℝ)^T (lev b) := by positivity
  have hceil' : ν (γ b) (A b) ≤ ENNReal.ofReal (κ * X) := by
    rw [hX, ← mul_assoc]; exact hceil
  calc ENNReal.ofReal (((2 : ℝ)^T (lev b))⁻¹) * ν (γ b) (A b)
      ≤ ENNReal.ofReal (((2 : ℝ)^T (lev b))⁻¹) * ENNReal.ofReal (κ * X) :=
        mul_le_mul' le_rfl hceil'
    _ = ENNReal.ofReal (((2 : ℝ)^T (lev b))⁻¹ * (κ * X)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (κ^2 * (X / ((2 : ℝ)^T (lev b) * κ))) := by
        congr 1
        field_simp
    _ = ENNReal.ofReal (κ^2) * ENNReal.ofReal (X / ((2 : ℝ)^T (lev b) * κ)) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (κ^2) * ((ν (γ b)).prod volume) (F b) :=
        mul_le_mul' le_rfl hfloor

/-- Incidences of a packet lie in its world's support, its lines and its block. -/
theorem packet_incidence_support
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (b : Fin C) {p : Ev} (hp : p ∈ F b) :
    p ∈ E (γ b) ∧ p.1 ∈ A b ∧
      p.2 ∈ Icc ((j b : ℝ)/(2 : ℝ)^T (lev b)) (((j b : ℝ)+1)/(2 : ℝ)^T (lev b)) := by
  obtain ⟨_, _, _, _, _, _, _, hcharts⟩ := hpath
  obtain ⟨_, _, hch⟩ := hcharts b
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hF, _⟩ := hch
  obtain ⟨h1, h2, h3, _⟩ := hF p hp
  exact ⟨h1, h2, h3⟩

theorem packet_incidences_measurable
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (b : Fin C) : MeasurableSet (F b) := by
  obtain ⟨_, _, _, _, _, _, _, hcharts⟩ := hpath
  obtain ⟨_, _, hch⟩ := hcharts b
  obtain ⟨_, _, _, _, _, _, _, hFm, _⟩ := hch
  exact hFm

/-- Two distinct packets of one level and one world have almost disjoint incidences: disjoint
lines on a common block, and blocks meeting in at most one time otherwise. -/
theorem aedisjoint_same_level
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    (μ0 : Measure Ln) [SFinite μ0] {b b' : Fin C} (hne : b ≠ b') (hlev : lev b = lev b')
    (hw : γ b = γ b') :
    AEDisjoint (μ0.prod volume) (F b) (F b') := by
  by_cases hj : j b = j b'
  · apply Disjoint.aedisjoint
    have hA := hpath.2.2.2.2.2.2.1 b b' hne hlev hw hj
    rw [Set.disjoint_left]
    intro p hp hp'
    exact Set.disjoint_left.mp hA (packet_incidence_support hpath b hp).2.1
      (packet_incidence_support hpath b' hp').2.1
  · -- distinct blocks of one level meet in at most one time
    set t0 : ℝ := (max (j b) (j b') : ℕ) / (2 : ℝ)^T (lev b) with ht0
    have hsub : F b ∩ F b' ⊆ (univ : Set Ln) ×ˢ ({t0} : Set ℝ) := by
      intro p hp
      have h1 := (packet_incidence_support hpath b hp.1).2.2
      have h2 := (packet_incidence_support hpath b' hp.2).2.2
      rw [← hlev] at h2
      have hT : (0 : ℝ) < (2 : ℝ)^T (lev b) := by positivity
      refine ⟨mem_univ _, ?_⟩
      rw [mem_singleton_iff, ht0]
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hle : (j b : ℝ) + 1 ≤ (j b' : ℝ) := by exact_mod_cast hlt
        have ha : p.2 ≤ ((j b : ℝ)+1)/(2 : ℝ)^T (lev b) := h1.2
        have hb : (j b' : ℝ)/(2 : ℝ)^T (lev b) ≤ p.2 := h2.1
        have hc : ((j b : ℝ)+1)/(2 : ℝ)^T (lev b) ≤ (j b' : ℝ)/(2 : ℝ)^T (lev b) :=
          div_le_div_of_nonneg_right hle hT.le
        rw [max_eq_right hlt.le]
        linarith
      · have hle : (j b' : ℝ) + 1 ≤ (j b : ℝ) := by exact_mod_cast hgt
        have ha : p.2 ≤ ((j b' : ℝ)+1)/(2 : ℝ)^T (lev b) := h2.2
        have hb : (j b : ℝ)/(2 : ℝ)^T (lev b) ≤ p.2 := h1.1
        have hc : ((j b' : ℝ)+1)/(2 : ℝ)^T (lev b) ≤ (j b : ℝ)/(2 : ℝ)^T (lev b) :=
          div_le_div_of_nonneg_right hle hT.le
        rw [max_eq_left hgt.le]
        linarith
    apply measure_mono_null hsub
    rw [Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- **Banded capacity.** If every packet of a family of one level and one world has its
incidences in a measurable band, their full prior references add up to at most `κ²` times the
original mass of the band. -/
theorem banded_capacity_le
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C lev par γ j c u Q R A F lst)
    [∀ w, SFinite (ν w)]
    (P : Finset (Fin C)) {i : ℕ} {w : Fin W}
    (hlev : ∀ b ∈ P, lev b = i) (hworld : ∀ b ∈ P, γ b = w)
    {Band : Set Ev} (hBand : MeasurableSet Band) (hband : ∀ b ∈ P, F b ⊆ Band) :
    (∑ b ∈ P, ENNReal.ofReal (((2 : ℝ)^T i)⁻¹) * ν w (A b)) ≤
      ENNReal.ofReal (κ^2) * originalLaw ν E w Band := by
  have hper : ∀ b ∈ P, ENNReal.ofReal (((2 : ℝ)^T i)⁻¹) * ν w (A b) ≤
      ENNReal.ofReal (κ^2) * ((ν w).prod volume) (F b) := by
    intro b hb
    have h := packet_reference_le_floor hpath b
    rwa [hlev b hb, hworld b hb] at h
  have hunion : ((ν w).prod volume) (⋃ b ∈ P, F b) = ∑ b ∈ P, ((ν w).prod volume) (F b) := by
    apply measure_biUnion_finset₀
    · intro b hb b' hb' hne
      have h := aedisjoint_same_level hpath (ν w) hne
        ((hlev b hb).trans (hlev b' hb').symm) ((hworld b hb).trans (hworld b' hb').symm)
      exact h
    · intro b _
      exact (packet_incidences_measurable hpath b).nullMeasurableSet
  have hsub : (⋃ b ∈ P, F b) ⊆ Band ∩ E w := by
    intro p hp
    obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.mp hp
    refine ⟨hband b hb hpb, ?_⟩
    have h := (packet_incidence_support hpath b hpb).1
    rwa [hworld b hb] at h
  calc (∑ b ∈ P, ENNReal.ofReal (((2 : ℝ)^T i)⁻¹) * ν w (A b))
      ≤ ∑ b ∈ P, ENNReal.ofReal (κ^2) * ((ν w).prod volume) (F b) :=
        Finset.sum_le_sum hper
    _ = ENNReal.ofReal (κ^2) * ((ν w).prod volume) (⋃ b ∈ P, F b) := by
        rw [hunion, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (κ^2) * ((ν w).prod volume) (Band ∩ E w) :=
        mul_le_mul' le_rfl (measure_mono hsub)
    _ = ENNReal.ofReal (κ^2) * originalLaw ν E w Band := by
        rw [originalLaw, Measure.restrict_apply hBand]

end Banded

end

end Submission.Obl.k4_profile_adapted_degree_reduction
