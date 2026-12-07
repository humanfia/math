-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/CoarseLikelihood.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoarseMass
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.LikelihoodKeys

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoarseLikelihood

open Finset
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (IΩ incPairs unif fm fiberMass_uniform card_filter_incPairs lab_eq_iff
    incΩ_nonempty sum_unif unif_pos νbar)
open CoarseMixture

theorem event_mass (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ)
    (E : Plane × Plane → Prop) [DecidablePred E] :
    (∑ ω : IΩ P T, if E ω.1 then unif P m else 0) =
      (∑ x ∈ P, (((T x).filter (fun l => E (x, l))).card : ℝ)) /
        ((P.card : ℝ) * m) := by
  classical
  rw [Finset.sum_coe_sort (incPairs P T) (fun e => if E e then unif P m else 0), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, card_filter_incPairs]
  push_cast
  unfold unif
  ring

theorem joint_count (P : Finset Plane) (T : Plane → Finset Plane)
    (f : Plane → Plane) (a L : Plane) :
    ((incPairs P T).filter (fun e => (f e.1, f e.2) = (a, L))).card =
      ∑ x ∈ fibre P f a, ((T x).filter (fun l => f l = L)).card := by
  classical
  rw [card_filter_incPairs]
  unfold fibre
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxa : f x = a
  · simp [hxa]
  · simp [hxa]

theorem joint_mass (P : Finset Plane) (T : Plane → Finset Plane) (f : Plane → Plane)
    (m π : ℕ) (hpop : ∀ y ∈ P.image f, (fibre P f y).card = π) (ω : IΩ P T) :
    fm (fun _ : IΩ P T => unif P m) (fun v => (f v.1.1, f v.1.2)) ω =
      weight P T f m (f ω.1.1) (f ω.1.2) / (P.image f).card := by
  classical
  have hω := Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.mem_incPairs.mp ω.2
  have hY : f ω.1.1 ∈ P.image f := Finset.mem_image_of_mem f hω.1
  have hcard : P.card = (P.image f).card * π :=
    Submission.Lib.BR3TwoSided.Finite.image_card_mul P f π hpop
  unfold fm
  rw [fiberMass_uniform (fun e => (f e.1, f e.2))
    (fun v => (f v.1.1, f v.1.2)) (fun _ _ => Iff.rfl), joint_count]
  unfold weight unif
  rw [hpop _ hY, hcard, div_div]
  push_cast
  ring

theorem line_mass (P : Finset Plane) (T : Plane → Finset Plane) (f : Plane → Plane)
    (m π : ℕ) (hpop : ∀ y ∈ P.image f, (fibre P f y).card = π) (ω : IΩ P T) :
    fm (fun _ : IΩ P T => unif P m) (fun v => f v.1.2) ω =
      νbar (P.image f) (lines P T f) (weight P T f m) (f ω.1.2) := by
  classical
  unfold fm
  rw [fiberMass_uniform (fun e => f e.2) (fun v => f v.1.2) (fun _ _ => Iff.rfl),
    card_filter_incPairs, CoarseMass.mean_eq_original P T f m π hpop]
  push_cast
  unfold unif
  ring

/-- The robust bad mass of the genuine global coarse mixture is the bad
conditional point-atom mass in the original incidence law. -/
theorem coarse_tail (P : Finset Plane) (T : Plane → Finset Plane) (f : Plane → Plane)
    (m π : ℕ) (hP : P.Nonempty) (hm : 0 < m)
    (hpop : ∀ y ∈ P.image f, (fibre P f y).card = π)
    {θ β : ℝ} (hθ : 0 < θ)
    (hbad : (∑ y ∈ P.image f, ∑ L ∈ (lines P T f y).filter (fun L =>
        θ * weight P T f m y L < νbar (P.image f) (lines P T f) (weight P T f m) L),
        weight P T f m y L) ≤ β * (P.image f).card) :
    (∑ ω : IΩ P T, if
      fm (fun _ : IΩ P T => unif P m) (fun v => (f v.1.1, f v.1.2)) ω <
        (1 / (θ * (P.image f).card)) *
          fm (fun _ : IΩ P T => unif P m) (fun v => f v.1.2) ω
      then unif P m else 0) ≤ β := by
  classical
  have hY : 0 < ((P.image f).card : ℝ) := Nat.cast_pos.mpr (hP.image f).card_pos
  let E : Plane → Plane → Prop := fun y L =>
    θ * weight P T f m y L < νbar (P.image f) (lines P T f) (weight P T f m) L
  have hiff (ω : IΩ P T) :
      (fm (fun _ : IΩ P T => unif P m) (fun v => (f v.1.1, f v.1.2)) ω <
        (1 / (θ * (P.image f).card)) *
          fm (fun _ : IΩ P T => unif P m) (fun v => f v.1.2) ω) ↔
        E (f ω.1.1) (f ω.1.2) := by
    rw [joint_mass P T f m π hpop, line_mass P T f m π hpop, div_lt_iff₀ hY]
    have heq (v : ℝ) : 1 / (θ * ((P.image f).card : ℝ)) * v * (P.image f).card = v / θ := by
      field_simp
    rw [heq, lt_div_iff₀ hθ]
    dsimp [E]
    rw [mul_comm (weight P T f m (f ω.1.1) (f ω.1.2)) θ]
  simp_rw [hiff]
  rw [event_mass P T m (fun e => E (f e.1) (f e.2))]
  have hcard : P.card = (P.image f).card * π :=
    Submission.Lib.BR3TwoSided.Finite.image_card_mul P f π hpop
  have hevent := CoarseMass.event_mass_eq_original P T f m π hpop E
  have hsource :
      (∑ x ∈ P, (((T x).filter (fun l => E (f x) (f l))).card : ℝ)) / ((P.card : ℝ) * m) =
      (∑ y ∈ P.image f, ∑ L ∈ (lines P T f y).filter (E y), weight P T f m y L) /
        (P.image f).card := by
    rw [hevent, div_div, hcard]
    push_cast
    congr 1
    ring
  rw [hsource]
  exact (div_le_iff₀ hY).mpr hbad

/-- Coarse likelihood control yields an actual retained subgraph of the
original incidence sample, with uniformly bounded reverse occupied point
cells for every prescribed fine line key. -/
theorem prune_fine {K : Type*} [DecidableEq K]
    (P : Finset Plane) (T : Plane → Finset Plane) (f : Plane → Plane)
    (g : Plane → K) (F : K → Plane) (hfg : ∀ l, f l = F (g l))
    (m π : ℕ) (hP : P.Nonempty) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hpop : ∀ y ∈ P.image f, (fibre P f y).card = π)
    {θ β ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε)
    (hbad : (∑ y ∈ P.image f, ∑ L ∈ (lines P T f y).filter (fun L =>
        θ * weight P T f m y L < νbar (P.image f) (lines P T f) (weight P T f m) L),
        weight P T f m y L) ≤ β * (P.image f).card) :
    ∃ V : Finset (IΩ P T),
      1 - β - ε ≤ ∑ ω ∈ V, unif P m ∧
      ∀ b : K, ε * (((V.filter (fun ω => g ω.1.2 = b)).image
        (fun ω => f ω.1.1)).card : ℝ) ≤ θ * (P.image f).card := by
  classical
  have hY : 0 < ((P.image f).card : ℝ) := Nat.cast_pos.mpr (hP.image f).card_pos
  have hcoarse := coarse_tail P T f m π hP hm hpop hθ hbad
  obtain ⟨V, hVmass, hVfloor, hVsupport⟩ := LikelihoodKeys.prune
    (fun _ : IΩ P T => unif P m) (fun _ => (unif_pos hP hm).le)
    (sum_unif hP hm hcard) (fun ω => f ω.1.1) (fun ω => g ω.1.2)
    (fun ω => f ω.1.2) F (fun ω => hfg ω.1.2) hε (by positivity) hcoarse
  refine ⟨V, hVmass, ?_⟩
  intro b
  have hh := mul_le_mul_of_nonneg_left (hVsupport b) (mul_pos hθ hY).le
  have heq (v : ℝ) : (θ * ((P.image f).card : ℝ)) *
      (ε * (1 / (θ * (P.image f).card)) * v) = ε * v := by field_simp
  simpa only [heq, mul_one] using hh

/-- The coarse-tail premise is supplied by an ordinary unweighted incidence
bound on the global mixture. All rows and all retained masses in the output
still refer to the original source. -/
theorem prune_from_bound {K : Type*} [DecidableEq K]
    {h A η K₀ s d X θ δ ε : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hθ : 0 < θ) (hδ : 0 < δ) (hε : 0 < ε)
    (P : Finset Plane) (T : Plane → Finset Plane) (f : Plane → Plane)
    (g : Plane → K) (F : K → Plane) (hfg : ∀ l, f l = F (g l))
    (m π : ℕ) (hP : P.Nonempty) (hm : 0 < m)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hpop : ∀ y ∈ P.image f, (fibre P f y).card = π)
    (hW : Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WCfg
      h A K₀ s d (P.image f) (lines P T f) (weight P T f m))
    (hX : ∀ (Q : Finset Plane) (n : ℕ) (U : Plane → Finset Plane),
      Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Adm h η K₀ s d Q n U →
        X * n ≤ ((Q.biUnion U).card : ℝ))
    (hδη : 4 / δ * A ≤ h ^ (-η)) (hδX : 4 < δ * X * θ) (J : ℕ) :
    ∃ V : Finset (IΩ P T),
      1 - (J * δ + 36 / h ^ 2 * (1 / 2 : ℝ) ^ J) - ε ≤ ∑ ω ∈ V, unif P m ∧
      ∀ b : K, ε * (((V.filter (fun ω => g ω.1.2 = b)).image
        (fun ω => f ω.1.1)).card : ℝ) ≤ θ * (P.image f).card := by
  apply prune_fine P T f g F hfg m π hP hm hcard hpop hθ hε
  exact Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.bad_mass_le
    hh hh1 hθ hδ (fun _ => True) (fun _ _ _ _ => trivial)
    (fun Q n U hU _ => hX Q n U hU) hW trivial hδη hδX J

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoarseLikelihood
