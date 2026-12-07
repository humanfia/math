import Mathlib
import Submission.Obl.br3_regular_time_mesh_transfer.Defs
import Submission.Obl.br3_regular_time_mesh_transfer.TimePrefixes

/-!
# From the finite mesh condition to the regular-time clause

The retained event keeps the simultaneous mesh-good pairs on the rows that
retain at least `ρ ^ ζ` of their mass. It loses at most `ρ ^ ζ` of the good
mass, and its normalized restriction satisfies the regular-time clause of `Q`
verbatim: the support and atom bounds at the mesh depths survive the
restriction, and the mesh interpolates them to every real depth in `[0, 1]`.
-/

namespace Submission.Obl.br3_regular_time_mesh_transfer

open Finset Submission.Lib.BR3Transport

noncomputable section

variable {n m : ℕ}

/-- The regular-time clause of `Q`, verbatim (without its `η < 0` alternative). -/
def RegularClause (ρ η : ℝ) (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (c : Fin m → ℝ) :
    Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ i : Fin n,
    (((Finset.univ.filter (fun j => 0 < p i j)).image (fun j => ⌊c j / ρ ^ u⌋)).card : ℝ) ≤
      ρ ^ (-s * u - η) ∧
    ∀ j : Fin m, (∑ k, if (⌊c k / ρ ^ u⌋ : ℤ) = ⌊c j / ρ ^ u⌋ then p i k else 0) ≤
      ρ ^ (s * u - η) * μ i

lemma regularClause_of_regularTime {ρ η : ℝ} {p : Fin n → Fin m → ℝ} {μ : Fin n → ℝ}
    {c : Fin m → ℝ} (H : RegularTime ρ η p μ c) : RegularClause ρ η p μ c := H

/-- The depths `k / N`, `k ≤ N`, of the finite mesh. -/
def meshDepths (N : ℕ) : Finset ℝ :=
  univ.image (fun k : Fin (N + 1) => ((k : ℕ) : ℝ) / (N : ℝ))

/-- Every depth in `[0, 1]` lies between two mesh depths at distance at most `1 / N`. -/
lemma meshDepths_cover {N : ℕ} (hN : 0 < N) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ l ∈ meshDepths N, ∃ v ∈ meshDepths N, l ≤ u ∧ u ≤ v ∧ v - l ≤ 1 / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set x : ℝ := u * N with hx
  have hx0 : 0 ≤ x := mul_nonneg hu hNr.le
  have hxN : x ≤ N := by
    have := mul_le_mul_of_nonneg_right hu1 hNr.le
    simpa [hx] using this
  have hk₂ : ⌈x⌉₊ ≤ N := Nat.ceil_le.mpr hxN
  have hk₁ : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil x
  have hk₂₁ : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le_floor_add_one x
  refine ⟨(⌊x⌋₊ : ℝ) / N, ?_, (⌈x⌉₊ : ℝ) / N, ?_, ?_, ?_, ?_⟩
  · exact mem_image.mpr ⟨⟨⌊x⌋₊, by omega⟩, mem_univ _, rfl⟩
  · exact mem_image.mpr ⟨⟨⌈x⌉₊, by omega⟩, mem_univ _, rfl⟩
  · rw [div_le_iff₀ hNr]
    exact Nat.floor_le hx0
  · rw [le_div_iff₀ hNr]
    exact Nat.le_ceil x
  · rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hNr.le
    have : (⌈x⌉₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by exact_mod_cast hk₂₁
    linarith

/-- The core trimming step, for an arbitrary decidable good-pair predicate whose
pairs satisfy the two-sided sampled prefix bounds at every mesh depth. -/
theorem trim_of_sampled_good {N : ℕ} (hN : 0 < N) {ρ ε ζ χ η s : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hζ : 0 ≤ ζ) (hconst : 2 ≤ ρ ^ (-χ))
    (hbudget : ε + ζ + 1 / (N : ℝ) + χ ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (c : Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j)
    (G : Fin n → Fin m → Prop) [DecidableRel G]
    (hG : ∀ i j, G i j → ∀ u ∈ meshDepths N,
      ρ ^ (s * u + ε) * μ i ≤ prefixMass ρ u p c i j ∧
      prefixMass ρ u p c i j ≤ ρ ^ (s * u - ε) * μ i)
    (hmesh : 1 - ε ≤ ∑ i, ∑ j, if G i j then p i j else 0) :
    ∃ E : Fin n → Fin m → Prop,
      1 - ε - ρ ^ ζ ≤ eventMass p E ∧
      (0 < eventMass p E →
        RegularClause ρ η (eventRestr p E) (fun i => ∑ j, eventRestr p E i j) c) := by
  classical
  -- good mass of each row
  set v : Fin n → ℝ := fun i => ∑ j, if G i j then p i j else 0 with hv
  set E : Fin n → Fin m → Prop := fun i j => ρ ^ ζ * μ i ≤ v i ∧ G i j with hE
  set q : Fin n → Fin m → ℝ := fun i j => if E i j then p i j else 0 with hqdef
  have hμ : ∀ i, 0 ≤ μ i := fun i => by
    rw [hrow]; exact sum_nonneg (fun j _ => hp i j)
  have hq : ∀ i j, 0 ≤ q i j := fun i j => by
    simp only [hqdef]; split_ifs <;> simp [hp i j]
  have hpq : ∀ i j, q i j ≤ p i j := fun i j => by
    simp only [hqdef]; split_ifs <;> simp [hp i j]
  have hqrow : ∀ i, (∑ j, q i j) = if ρ ^ ζ * μ i ≤ v i then v i else 0 := by
    intro i
    by_cases hi : ρ ^ ζ * μ i ≤ v i
    · rw [if_pos hi, hv]
      apply sum_congr rfl
      intro j _
      simp only [hqdef, hE, hi, true_and]
    · rw [if_neg hi]
      apply sum_eq_zero
      intro j _
      simp only [hqdef, hE, hi, false_and, if_false]
  have hmassq : eventMass p E = ∑ i, ∑ j, q i j := by
    unfold eventMass
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [hqdef]
    split_ifs <;> rfl
  refine ⟨E, ?_, ?_⟩
  · -- the removed rows carry at most `ρ ^ ζ` of the good mass
    have hloss : ∀ i, v i ≤ (∑ j, q i j) + ρ ^ ζ * μ i := by
      intro i
      rw [hqrow]
      split_ifs with hi
      · exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hρ.le _) (hμ i))
      · simpa only [zero_add] using (le_of_not_ge hi)
    have hsumμ : ∑ i, μ i = 1 := by simp only [hrow, hprob]
    have hh := sum_le_sum (fun i (_ : i ∈ univ) => hloss i)
    rw [sum_add_distrib, ← mul_sum, hsumμ, mul_one] at hh
    rw [hmassq]
    have : (1 - ε) ≤ ∑ i, v i := hmesh
    linarith
  · intro hP
    rw [hmassq] at hP
    -- regularity of the unnormalized restriction
    have hret : ∀ i, (∃ j, 0 < q i j) → ρ ^ ζ * μ i ≤ ∑ j, q i j := by
      intro i ⟨j, hj⟩
      have hEij : E i j := by
        by_contra hh
        simp only [hqdef, hh, if_false, lt_self_iff_false] at hj
      rw [hqrow, if_pos hEij.1]
      exact hEij.1
    have hsampled : ∀ u ∈ meshDepths N, RegularTimeAt ρ s (ε + ζ) u q
        (fun i => ∑ j, q i j) c := by
      intro u hu
      apply regularTimeAt_of_sampled_bounds hρ hρ1.le hζ hp hq hpq hrow
        (fun _ => rfl) hret
      intro i j hij
      have hEij : E i j := by
        by_contra hh
        simp only [hqdef, hh, if_false, lt_self_iff_false] at hij
      exact hG i j hEij.2 u hu
    have hreg : RegularTime ρ (ε + ζ + 1 / (N : ℝ) + χ) q (fun i => ∑ j, q i j) c :=
      regularTime_of_mesh (meshDepths N) hρ hρ1.le hs hs1 hconst hq
        (fun i => sum_nonneg (fun j _ => hq i j)) hsampled
        (fun u hu hu1 => meshDepths_cover hN u hu hu1)
    have hreg' := (hreg.mono_eta hρ hρ1.le hbudget
      (fun i => sum_nonneg (fun j _ => hq i j))).scale (inv_pos.mpr hP)
    have hfun : eventRestr p E = fun i j => (∑ k, ∑ l, q k l)⁻¹ * q i j := by
      funext i j
      unfold eventRestr
      rw [hmassq, div_eq_inv_mul]
      congr 1
      simp only [hqdef]
      split_ifs <;> rfl
    have hrowfun : (fun i => ∑ j, eventRestr p E i j) =
        fun i => (∑ k, ∑ l, q k l)⁻¹ * ∑ j, q i j := by
      funext i
      rw [hfun, mul_sum]
    rw [hrowfun, hfun]
    exact regularClause_of_regularTime hreg'

/-- The trimming step for the frozen mesh condition of o070, at one fixed slope `s`:
the retained event loses at most `ε + ρ ^ ζ` of the mass, and its normalized
restriction satisfies the regular-time clause of `Q` with the tolerance `η`. -/
theorem mesh_trim {N : ℕ} (hN : 0 < N) {ρ ε ζ χ η s : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hζ : 0 ≤ ζ) (hconst : 2 ≤ ρ ^ (-χ))
    (hbudget : ε + ζ + 1 / (N : ℝ) + χ ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (c : Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j)
    (hmesh : 1 - ε ≤ ∑ i, ∑ j, if (∀ k : Fin (N + 1), ρ ^ (s * (((k : ℕ) : ℝ) / (N : ℝ)) + ε) * μ i ≤ (∑ l, if (⌊c l / ρ ^ (((k : ℕ) : ℝ) / (N : ℝ))⌋ : ℤ) = ⌊c j / ρ ^ (((k : ℕ) : ℝ) / (N : ℝ))⌋ then p i l else 0) ∧ (∑ l, if (⌊c l / ρ ^ (((k : ℕ) : ℝ) / (N : ℝ))⌋ : ℤ) = ⌊c j / ρ ^ (((k : ℕ) : ℝ) / (N : ℝ))⌋ then p i l else 0) ≤ ρ ^ (s * (((k : ℕ) : ℝ) / (N : ℝ)) - ε) * μ i) then p i j else 0) :
    ∃ E : Fin n → Fin m → Prop,
      1 - ε - ρ ^ ζ ≤ eventMass p E ∧
      (0 < eventMass p E →
        RegularClause ρ η (eventRestr p E) (fun i => ∑ j, eventRestr p E i j) c) := by
  refine trim_of_sampled_good hN hρ hρ1 hζ hconst hbudget hs hs1 p μ c hp hprob hrow _ ?_ hmesh
  intro i j hij u hu
  obtain ⟨k, _, rfl⟩ := mem_image.mp hu
  exact hij k

end

end Submission.Obl.br3_regular_time_mesh_transfer
