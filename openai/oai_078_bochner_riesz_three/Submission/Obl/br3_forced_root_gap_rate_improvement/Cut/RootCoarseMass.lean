/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/RootCoarseMass.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.RootCapMass
import Submission.Obl.br3_packet_preliminary_rate.Cells

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

/-- Coordinate proximity to a point of a cell enlarges its cell radius
by precisely that proximity in cell units. -/
theorem nearCell_of_coord_sub_le {h r₀ r₁ : ℝ} (hh : 0 < h)
    {k : ℤ × ℤ} {x y : E2} (hy : NearCell h r₀ k y)
    (hxy₀ : |x 0 - y 0| ≤ r₁ * h) (hxy₁ : |x 1 - y 1| ≤ r₁ * h) :
    NearCell h (r₁ + r₀) k x := by
  have key (j : Fin 2) (c : ℝ) (hc : |y j / h - c| ≤ r₀)
      (hxy : |x j - y j| ≤ r₁ * h) :
      |x j / h - c| ≤ r₁ + r₀ := by
    calc
      _ = |(x j - y j) / h + (y j / h - c)| := by congr 1; ring
      _ ≤ |(x j - y j) / h| + |y j / h - c| := abs_add_le _ _
      _ ≤ r₁ + r₀ := by
        apply add_le_add _ hc
        rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
        exact hxy
  exact ⟨key 0 _ hy.1 hxy₀, key 1 _ hy.2 hxy₁⟩

namespace PacketSystem

/-- Above a fixed output floor the physical root-cap tail is absorbed
in the CURRENT cell mass. This remains valid at duration zero, with a
precision-dependent enlargement `T`; no atom-count factor enters the tail. -/
theorem exists_root_coarse_mass_bound (B : ClassBounds) (hR : 0 ≤ B.R)
    (ha₀ : 0 < B.a₀)
    (hA : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ k,
      B.A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : PacketSystem, S.InClass B → 0 ≤ S.t →
      ∀ (T θ : ℝ), 1 ≤ T → 0 < θ → C / T ^ (2 * (N + 1)) ≤ θ / 2 →
      ∀ s : Finset (Fin S.m), (∀ O ∈ s, θ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) →
      ∀ O ∈ s,
        (∑ O' ∈ s.filter (fun O' => S.coarse O' = S.coarse O), S.mass O') ≤
          2 * C * ∑ i ∈ S.contrib (T + 2 * B.R + 2) (S.coarse O), ‖S.co i‖ ^ 2 := by
  classical
  obtain ⟨C₀, hC₀, hcap⟩ := exists_root_cap_mass_bound B hR ha₀ hA N
  let C := C₀ + 1
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro S hS ht T θ hT hθ htail s hfloor O hO
  let 𝒪 := s.filter (fun O' => S.coarse O' = S.coarse O)
  let r := T + 2 * B.R + 2
  have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hquery : ∀ O' ∈ 𝒪,
      InRect (LinearIsometry.id) (S.W O) S.ρt S.ρt (S.W O') ∧
        InRect (LinearIsometry.id) (S.rootPos O) S.ρt S.ρt
          (S.Y O' - (S.c O' - (1 / 2 : ℝ)) • S.W O') := by
    intro O' hO'
    have heq := (Finset.mem_filter.mp hO').2
    have hv := nearCell_cellIdx S.ρt (S.W O')
    have hx := nearCell_cellIdx S.ρt (S.rootPos O')
    have hiv : cellIdx S.ρt (S.W O') = cellIdx S.ρt (S.W O) :=
      congrArg (fun z => z.2.1) heq
    have hix : cellIdx S.ρt (S.rootPos O') = cellIdx S.ρt (S.rootPos O) :=
      congrArg (fun z => z.2.2) heq
    rw [hiv] at hv
    rw [hix] at hx
    have hv' (j : Fin 2) := NearCell.coord_sub_le hρ hv
      (nearCell_cellIdx S.ρt (S.W O)) j
    have hx' (j : Fin 2) := NearCell.coord_sub_le hρ hx
      (nearCell_cellIdx S.ρt (S.rootPos O)) j
    norm_num at hv' hx'
    have hroot : S.Y O' - (S.c O' - (1 / 2 : ℝ)) • S.W O' = S.rootPos O' := by
      unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rootPos
      module
    rw [hroot]
    exact ⟨⟨by simpa using hv'.1, by simpa using hv'.2⟩,
      ⟨by simpa using hx'.1, by simpa using hx'.2⟩⟩
  have hm := hcap S hS ht (S.box (S.c O)) 𝒪
    (by
      intro O' hO'
      exact congrArg Prod.fst (Finset.mem_filter.mp hO').2)
    T hT LinearIsometry.id (S.W O) (S.rootPos O)
    S.ρt S.ρt S.ρt S.ρt hquery
  let P := fun i =>
    InRect (LinearIsometry.id) (S.W O) (S.ρt + 2 * B.R * S.ρt)
        (S.ρt + 2 * B.R * S.ρt) (S.V i) ∧
      InRect (LinearIsometry.id) (S.rootPos O) (S.ρt + (T + 2 * B.R) * S.ρt)
        (S.ρt + (T + 2 * B.R) * S.ρt) (S.X i)
  have hnear (i : Fin S.n) (hi : P i) (hco : S.co i ≠ 0) :
      i ∈ S.contrib r (S.coarse O) := by
    have hv := nearCell_of_coord_sub_le hρ (nearCell_cellIdx S.ρt (S.W O))
      (r₁ := 1 + 2 * B.R) (x := S.V i)
      (by
        have hv := hi.1.1
        change |S.V i 0 - S.W O 0| ≤ S.ρt + 2 * B.R * S.ρt at hv
        simpa only [add_mul, one_mul] using hv)
      (by
        have hv := hi.1.2
        change |S.V i 1 - S.W O 1| ≤ S.ρt + 2 * B.R * S.ρt at hv
        simpa only [add_mul, one_mul] using hv)
    have hx := nearCell_of_coord_sub_le hρ (nearCell_cellIdx S.ρt (S.rootPos O))
      (r₁ := 1 + (T + 2 * B.R)) (x := S.X i)
      (by
        have hx := hi.2.1
        change |S.X i 0 - S.rootPos O 0| ≤ S.ρt + (T + 2 * B.R) * S.ρt at hx
        simpa only [add_mul, one_mul] using hx)
      (by
        have hx := hi.2.2
        change |S.X i 1 - S.rootPos O 1| ≤ S.ρt + (T + 2 * B.R) * S.ρt at hx
        simpa only [add_mul, one_mul] using hx)
    apply S.mem_contrib.mpr
    refine ⟨hco, ⟨hv.1.trans ?_, hv.2.trans ?_⟩, ⟨hx.1.trans ?_, hx.2.trans ?_⟩⟩ <;>
      dsimp [r] <;> linarith
  have henergy : (∑ i, if P i then ‖S.co i‖ ^ 2 else 0) ≤
      ∑ i ∈ S.contrib r (S.coarse O), ‖S.co i‖ ^ 2 := by
    have hsum : (∑ i, if i ∈ S.contrib r (S.coarse O) then ‖S.co i‖ ^ 2 else 0) =
        ∑ i ∈ S.contrib r (S.coarse O), ‖S.co i‖ ^ 2 := by
      rw [← Finset.sum_filter]
      simp
    rw [← hsum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hPi : P i
    · by_cases hco : S.co i = 0
      · simp [hco]
      · simp only [ite_eq_left hPi, ite_eq_left (hnear i hPi hco), le_refl]
    · simp only [ite_eq_right hPi]
      split_ifs <;> positivity
  have htotal0 : 0 ≤ ∑ i, ‖S.co i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hself : θ * (∑ i, ‖S.co i‖ ^ 2) ≤ ∑ O' ∈ 𝒪, S.mass O' :=
    (hfloor O hO).trans (Finset.single_le_sum (f := S.mass) (fun _ _ => sq_nonneg _)
      (Finset.mem_filter.mpr ⟨hO, rfl⟩))
  have htail' : C₀ / T ^ (2 * (N + 1)) ≤ θ / 2 := by
    apply le_trans _ htail
    exact div_le_div_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  have hcoef := mul_le_mul_of_nonneg_left henergy hC₀
  have hconst : C₀ * (∑ i ∈ S.contrib r (S.coarse O), ‖S.co i‖ ^ 2) ≤
      C * (∑ i ∈ S.contrib r (S.coarse O), ‖S.co i‖ ^ 2) := by
    apply mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have herror := mul_le_mul_of_nonneg_right htail' htotal0
  change (∑ O' ∈ 𝒪, S.mass O') ≤ 2 * C * ∑ i ∈ S.contrib r (S.coarse O), ‖S.co i‖ ^ 2
  change (∑ O' ∈ 𝒪, S.mass O') ≤ C₀ * (∑ i, if P i then ‖S.co i‖ ^ 2 else 0) + _ at hm
  nlinarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
