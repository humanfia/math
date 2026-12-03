-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/CoefficientClasses.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.CapPartition

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators

/-- The literal mass/cap partition of one intermediate packet population.
The mass and cap alphabets are fixed numerical meshes; assigned caps and
their original populations are retained for whole/retained earlier tests. -/
structure GreedyCoefficientClasses {n : ℕ} (V X : Fin n → E2) (co : Fin n → ℂ)
    (pop : Finset (Fin n)) (ε ℓ γ H ξ : ℝ) (nm ng : ℕ) where
  massTag : Fin n → Fin nm
  capTag : Fin nm → Fin n → Fin ng
  assignment : Fin nm → Fin n → CapKey n
  mass : Fin nm → ℝ
  mass_pos : ∀ a, 0 < mass a
  mass_bounds : ∀ i ∈ pop,
    mass (massTag i) * Real.exp (-(ξ * ℓ)) < ‖co i‖ ^ 2 ∧ ‖co i‖ ^ 2 ≤ mass (massTag i)
  menu : ∀ a, ∀ i ∈ pop.filter (fun i => massTag i = a),
    assignment a i ∈ meshMenu V X (pop.filter (fun i => massTag i = a)) ε ξ H ∧
      i ∈ (assignment a i).1
  count : ∀ (a : Fin nm) (b : Fin ng),
    let source := pop.filter (fun i => massTag i = a)
    let cls := source.filter (fun i => capTag a i = b)
    ∀ F ∈ meshMenu V X source ε ξ H, (cls ∩ F.1).Nonempty →
      Real.log ((cls ∩ F.1).card : ℝ) / ℓ + keyWeight γ ξ F ≤ (b.val : ℝ) * ξ
  fiber : ∀ (a : Fin nm) (b : Fin ng),
    let source := pop.filter (fun i => massTag i = a)
    let cls := source.filter (fun i => capTag a i = b)
    ∀ i ∈ cls, source.filter (fun j => assignment a j = assignment a i) ⊆ cls ∧
      (b.val : ℝ) * ξ - ξ - keyWeight γ ξ (assignment a i) <
        Real.log ((source.filter (fun j => assignment a j = assignment a i)).card : ℝ) / ℓ

namespace GreedyCoefficientClasses

variable {n nm ng : ℕ} {V X : Fin n → E2} {co : Fin n → ℂ}
  {pop : Finset (Fin n)} {ε ℓ γ H ξ : ℝ}
  (C : GreedyCoefficientClasses V X co pop ε ℓ γ H ξ nm ng)

def tag (i : Fin n) : Fin nm × Fin ng := (C.massTag i, C.capTag (C.massTag i) i)

def source (j : Fin nm × Fin ng) : Finset (Fin n) :=
  pop.filter (fun i => C.massTag i = j.1)

def whole (j : Fin nm × Fin ng) : Finset (Fin n) :=
  (C.source j).filter (fun i => C.capTag j.1 i = j.2)

theorem whole_eq_filter (j : Fin nm × Fin ng) :
    C.whole j = pop.filter (fun i => C.tag i = j) := by
  classical
  rcases j with ⟨a, b⟩
  ext i
  change i ∈ (pop.filter (fun i => C.massTag i = a)).filter (fun i => C.capTag a i = b) ↔
    i ∈ pop.filter (fun i => (C.massTag i, C.capTag (C.massTag i) i) = (a, b))
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hi, ha⟩, hb⟩
    exact ⟨hi, ha, by simpa only [ha] using hb⟩
  · rintro ⟨hi, ha, hb⟩
    exact ⟨⟨hi, ha⟩, by simpa only [ha] using hb⟩

theorem whole_subset (j : Fin nm × Fin ng) : C.whole j ⊆ pop :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem whole_mass_bounds (j : Fin nm × Fin ng) (i : Fin n) (hi : i ∈ C.whole j) :
    C.mass j.1 * Real.exp (-(ξ * ℓ)) < ‖co i‖ ^ 2 ∧ ‖co i‖ ^ 2 ≤ C.mass j.1 := by
  have ha := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  simpa only [ha] using C.mass_bounds i (C.whole_subset j hi)

/-- The actual greedy mesh count controls every oriented cap. Every
later prepared or retained subset inherits this same bound. -/
theorem cap_count (hε : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hℓ : 0 < ℓ)
    (j : Fin nm × Fin ng) (U : E2 →ₗᵢ[ℝ] E2) (z w : E2)
    {b a : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ H) :
    ((capAtoms V X (C.whole j) U z w (ε ^ b) (ε ^ a)).card : ℝ) ≤
      Real.exp ((((j.2.val : ℝ) * ξ + 2 * ξ) - apWeight γ b a) * ℓ) :=
  card_capAtoms_class_le V X (C.source j) hε hε1 hξ hγ hγ1 hℓ
    (C.whole j) (Finset.filter_subset _ _) (C.count j.1 j.2) U z w hb hba ha

end GreedyCoefficientClasses

/-- Construct all coefficient and cap classes simultaneously. The
alphabet sizes depend only on fixed depth bounds and the mesh. -/
theorem exists_greedy_coefficient_classes {n : ℕ} (V X : Fin n → E2) (co : Fin n → ℂ)
    (pop : Finset (Fin n)) {ε ℓ γ H Hbar ξ Q E L U : ℝ}
    (hℓ : 0 < ℓ) (hH : 0 ≤ H) (hHbar : H ≤ Hbar) (hξ : 0 < ξ)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hE : 0 < E)
    (hm : ∀ i ∈ pop, 0 < ‖co i‖ ^ 2)
    (hlo : ∀ i ∈ pop, Real.log E - L * ℓ ≤ Real.log (‖co i‖ ^ 2))
    (hhi : ∀ i ∈ pop, Real.log (‖co i‖ ^ 2) ≤ Real.log E + U * ℓ)
    (hsize : Real.log (pop.card : ℝ) / ℓ ≤ Q) :
    Nonempty (GreedyCoefficientClasses V X co pop ε ℓ γ H ξ
      (⌈(L + U) / ξ⌉₊ + 1) (⌈(Q + 2 * Hbar) / ξ⌉₊ + 1)) := by
  classical
  obtain ⟨massTag, mass, hmass, hmbounds⟩ := exists_log_mass_bins pop
    (fun i => ‖co i‖ ^ 2) hE hℓ hξ hm hlo hhi
  let source := fun a => pop.filter (fun i => massTag i = a)
  have hQ : 0 ≤ Q := by
    have hlog : 0 ≤ Real.log (pop.card : ℝ) := by
      rcases pop.eq_empty_or_nonempty with hp | hp
      · simp [hp]
      · exact Real.log_nonneg (by exact_mod_cast hp.card_pos)
    exact (div_nonneg hlog hℓ.le).trans hsize
  have hsource (a) : Real.log ((source a).card : ℝ) / ℓ ≤ Q := by
    rcases (source a).eq_empty_or_nonempty with ha | ha
    · simpa only [ha, Finset.card_empty, Nat.cast_zero, Real.log_zero, zero_div] using hQ
    · exact (Submission.Lib.BR3PacketScore.log_card_div_le ha
        (Finset.filter_subset _ _) hℓ).trans hsize
  have hparts (a) := exists_bounded_greedy_partition V X (source a) (ε := ε)
    hℓ hH hHbar hξ hγ hγ1 (hsource a)
  choose assignment capTag hmenu hsame hclasses using hparts
  exact ⟨{
    massTag := massTag
    capTag := capTag
    assignment := assignment
    mass := mass
    mass_pos := hmass
    mass_bounds := hmbounds
    menu := hmenu
    count := fun a b => (hclasses a b).1
    fiber := fun a b => (hclasses a b).2 }⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
