import Mathlib
import ChallengeDeps
import Submission.Obl.br3_scalar_regular_time_entropy.Energy
import Submission.Obl.br3_scalar_regular_time_point_expansion.Aggregation
import Submission.Obl.br3_scalar_regular_time_point_expansion.Intersections
import Submission.Obl.br3_weighted_graph_separation.Scales
set_option linter.unusedVariables false

/-!
# `Submission.br3_scalar_regular_time_entropy`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_scalar_regular_time_entropy`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_scalar_regular_time_entropy/`
belong to this obligation.
-/

theorem Submission.br3_scalar_regular_time_entropy : (∀ K α κ:ℝ,1 ≤ K→0 < α→0 < κ→∃ η ρ₀:ℝ,0 < η∧0 < ρ₀∧∀ ρ:ℝ,0 < ρ→ρ < min ρ₀ 1→∀ s:ℝ,0 ≤ s→s ≤ 1→∀ n m:ℕ,∀ (p:Fin n→Fin m→ℝ) (μ:Fin n→ℝ) (ν:Fin m→ℝ) (A V:Fin n→ℝ) (c x:Fin m→ℝ),(∀ i j,0 ≤ p i j)→(∑ i,∑ j,p i j) = 1→(∀ i,μ i = ∑ j,p i j)→(∀ j,ν j = ∑ i,p i j)→(∀ i,|A i| ≤ K∧|V i| ≤ 2)→(∀ j,c j ∈ Set.Icc (0:ℝ) 1∧|x j| ≤ K)→(∀ j k,c j ≠ c k→ρ ≤ |c j - c k|)→(∀ i j,0 < p i j→|A i + c j * V i - x j| ≤ K * ρ)→(∀ u:ℝ,0 ≤ u→u ≤ 1→∀ i:Fin n,(((Finset.univ.filter (fun j => 0 < p i j)).image (fun j => ⌊c j / ρ ^ u⌋)).card:ℝ) ≤ ρ ^ (-s * u - η)∧∀ j:Fin m,(∑ k,if (⌊c k / ρ ^ u⌋:ℤ) = ⌊c j / ρ ^ u⌋ then p i k else 0) ≤ ρ ^ (s * u - η) * μ i)→∀ P:Fin m→ℤ × ℤ,(∀ j,P j = (⌊c j / ρ⌋,⌊x j / ρ⌋))→(∀ d z:ℝ,0 ≤ d→d ≤ 1→∀ j:Fin m,(∑ i ∈ Finset.univ.filter (fun i => |V i - z| ≤ ρ ^ d),∑ k,if P k = P j then p i k else 0) ≤ ρ ^ (α * d - η) * ∑ k,if P k = P j then ν k else 0)→ρ ^ (-2 * s + κ) ≤ (((Finset.univ.filter (fun j => 0 < ν j)).image P).card:ℝ))→(∀ K α κ:ℝ,1 ≤ K→0 < α→0 < κ→∃ η ρ₀:ℝ,0 < η∧0 < ρ₀∧∀ ρ:ℝ,0 < ρ→ρ < min ρ₀ 1→∀ s:ℝ,0 ≤ s→s ≤ 1→∀ n m:ℕ,∀ (p:Fin n→Fin m→ℝ) (μ:Fin n→ℝ) (ν:Fin m→ℝ) (A V:Fin n→ℝ) (c x:Fin m→ℝ),(∀ i j,0 ≤ p i j)→(∑ i,∑ j,p i j) = 1→(∀ i,μ i = ∑ j,p i j)→(∀ j,ν j = ∑ i,p i j)→(∀ i,|A i| ≤ K∧|V i| ≤ 2)→(∀ j,c j ∈ Set.Icc (0:ℝ) 1∧|x j| ≤ K)→(∀ j k,c j ≠ c k→ρ ≤ |c j - c k|)→(∀ i j,0 < p i j→|A i + c j * V i - x j| ≤ K * ρ)→(∀ u:ℝ,0 ≤ u→u ≤ 1→∀ i:Fin n,(((Finset.univ.filter (fun j => 0 < p i j)).image (fun j => ⌊c j / ρ ^ u⌋)).card:ℝ) ≤ ρ ^ (-s * u - η)∧∀ j:Fin m,(∑ k,if (⌊c k / ρ ^ u⌋:ℤ) = ⌊c j / ρ ^ u⌋ then p i k else 0) ≤ ρ ^ (s * u - η) * μ i)→∀ P:Fin m→ℤ × ℤ,(∀ j,P j = (⌊c j / ρ⌋,⌊x j / ρ⌋))→(∀ d z:ℝ,0 ≤ d→d ≤ 1→∀ j:Fin m,(∑ i ∈ Finset.univ.filter (fun i => |V i - z| ≤ ρ ^ d),∑ k,if P k = P j then p i k else 0) ≤ ρ ^ (α * d - η) * ∑ k,if P k = P j then ν k else 0)→2 * s - κ ≤ (∑ z ∈ Finset.univ.image P,Real.negMulLog (∑ j,if P j = z then ν j else 0)) / Real.log (1 / ρ)) := by
  classical
  intro _support K α κ hK hα hκ
  let a : ℝ := min 1 (κ / 24)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hak : a ≤ κ / 24 := min_le_right _ _
  let η : ℝ := min (α * a / 2) (κ / 8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηa : η ≤ α * a / 2 := min_le_left _ _
  have hηk : η ≤ κ / 8 := min_le_right _ _
  have hnc : 0 < α * a - η := by nlinarith [mul_pos hα ha]
  have hbudget : 0 < κ - 6 * a - 2 * η := by linarith
  let B : ℝ := (2 * (K + 4) + 3) ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨r₁, hr₁, hsmall₁⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hnc
      (by norm_num : (0 : ℝ) < 2)
  obtain ⟨r₂, hr₂, hsmall₂⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power hbudget
      (show 0 < 2 * 102400 * B by positivity)
  refine ⟨η, min r₁ r₂, hη, lt_min hr₁ hr₂, ?_⟩
  intro ρ hρ hρsmall s hs hs1 n m p μ ν A V c x hp hprob hμ hν hAV hcx hsep
    hline hregular P hP hslopes
  have hρ1 : ρ < 1 := hρsmall.trans_le (min_le_right _ _)
  have hρr : ρ < min r₁ r₂ := hρsmall.trans_le (min_le_left _ _)
  have hnearhalf : ρ ^ (α * a - η) ≤ 1 / 2 := by
    have hh := hsmall₁ ρ hρ (hρr.trans_le (min_le_left _ _))
    linarith
  have hconstant : (2 * 102400 * B) * ρ ^ (κ - 6 * a - 2 * η) ≤ 1 :=
    hsmall₂ ρ hρ (hρr.trans_le (min_le_right _ _))
  let S : Finset (ℤ × ℤ) := Finset.univ.image P
  let q : Fin n → ℤ × ℤ → ℝ := fun i z =>
    Submission.Lib.BR3Transport.fiberMass (p i) P z
  let w : ℤ × ℤ → ℝ := Submission.Lib.BR3Transport.fiberMass ν P
  have hμ0 (i : Fin n) : 0 ≤ μ i := by
    rw [hμ]
    exact Finset.sum_nonneg fun j _ => hp i j
  have hν0 (j : Fin m) : 0 ≤ ν j := by
    rw [hν]
    exact Finset.sum_nonneg fun i _ => hp i j
  have hμsum : ∑ i, μ i = 1 := by simpa only [hμ] using hprob
  have hνsum : ∑ j, ν j = 1 := by
    simp_rw [hν]
    rw [Finset.sum_comm]
    exact hprob
  have hq0 (i : Fin n) (z : ℤ × ℤ) : 0 ≤ q i z :=
    Submission.Lib.BR3Transport.fiberMass_nonneg (p i) P (hp i) z
  have hw0 (z : ℤ × ℤ) : 0 ≤ w z :=
    Submission.Lib.BR3Transport.fiberMass_nonneg ν P hν0 z
  have hqm (z : ℤ × ℤ) : ∑ i, q i z = w z :=
    Submission.Obl.br3_scalar_regular_time_point_expansion.point_mass_marginal p ν P hν z
  have hwsum : ∑ z ∈ S, w z = 1 :=
    (Submission.Lib.BR3Transport.sum_fiberMass ν P).trans hνsum
  have hatom (i : Fin n) (z : ℤ × ℤ) : q i z ≤ ρ ^ (s - η) * μ i := by
    apply Submission.Obl.br3_scalar_regular_time_point_expansion.point_mass_le_time_atom
      p μ c x P hp hμ0 (Real.rpow_pos_of_pos hρ _).le hP
    intro k j
    simpa only [Real.rpow_one, mul_one] using (hregular 1 (by norm_num) (by norm_num) k).2 j
  have hnear (z : ℤ × ℤ) (hz : z ∈ S) (i : Fin n) :
      (∑ j ∈ Finset.univ.filter (fun j => |V j - V i| ≤ ρ ^ a), q j z) ≤
        ρ ^ (α * a - η) * ∑ j, q j z := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    rw [hqm]
    exact hslopes a (V i) ha.le ha1 j
  have hgrid : Submission.Obl.br3_scalar_regular_time_point_expansion.ScalarGridBound 102400 := by
    intro v hv D hD hdet E
    simpa only [pow_one] using
      Submission.Obl.br3_isotropic_grid_projections.d1_bound v hv D hD hdet E
  have hcommon (i j : Fin n) (hij : ¬|V j - V i| ≤ ρ ^ a) :
      ((S.filter (fun z => 0 < q i z ∧ 0 < q j z)).card : ℝ) ≤
        102400 / (ρ ^ a) ^ 6 * B := by
    apply Submission.Obl.br3_scalar_regular_time_point_expansion.two_slope_grid_count
      (by norm_num) hgrid (Real.rpow_pos_of_pos hρ a) (by linarith : 0 ≤ K + 4)
      ![V i, V j] ![A i / ρ, A j / ρ]
    · intro k
      fin_cases k
      · exact (hAV i).2
      · exact (hAV j).2
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using (not_le.mp hij).le
    · intro k z hz
      have hmass := (Finset.mem_filter.mp hz).2
      fin_cases k
      · obtain ⟨l, hl, hpl⟩ :=
          Submission.Obl.br3_scalar_regular_time_point_expansion.point_mass_witness p P hp i z hmass.1
        have hround := Submission.Obl.br3_scalar_regular_time_point_expansion.rounded_intercept_bound
          hρ (hAV i).2 (hline i l hpl)
        have hzP : z = (⌊c l / ρ⌋, ⌊x l / ρ⌋) := hl.symm.trans (hP l)
        simpa [hzP] using hround
      · obtain ⟨l, hl, hpl⟩ :=
          Submission.Obl.br3_scalar_regular_time_point_expansion.point_mass_witness p P hp j z hmass.2
        have hround := Submission.Obl.br3_scalar_regular_time_point_expansion.rounded_intercept_bound
          hρ (hAV j).2 (hline j l hpl)
        have hzP : z = (⌊c l / ρ⌋, ⌊x l / ρ⌋) := hl.symm.trans (hP l)
        simpa [hzP] using hround
  have he := Submission.Obl.br3_scalar_regular_time_entropy.transverse_energy_bound
    S q μ (fun i j => |V j - V i| ≤ ρ ^ a) (ρ ^ (s - η)) (ρ ^ (α * a - η))
    (102400 / (ρ ^ a) ^ 6 * B) hq0 hμ0 (Real.rpow_pos_of_pos hρ _).le
    (by positivity) hμsum hatom hnear hcommon
  simp_rw [hqm] at he
  have henergy : (∑ z ∈ S, (w z) ^ 2) ≤
      2 * (102400 / (ρ ^ a) ^ 6 * B) * (ρ ^ (s - η)) ^ 2 := by
    have hE : 0 ≤ ∑ z ∈ S, (w z) ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
    nlinarith
  have hpower : (ρ ^ (s - η)) ^ 2 / (ρ ^ a) ^ 6 =
      ρ ^ (κ - 6 * a - 2 * η) * ρ ^ (2 * s - κ) := by
    rw [← Real.rpow_mul_natCast hρ.le, ← Real.rpow_mul_natCast hρ.le,
      ← Real.rpow_sub hρ, ← Real.rpow_add hρ]
    congr 1
    ring
  have henergy' : (∑ z ∈ S, (w z) ^ 2) ≤ ρ ^ (2 * s - κ) := by
    apply henergy.trans
    calc
      _ = (2 * 102400 * B) * ((ρ ^ (s - η)) ^ 2 / (ρ ^ a) ^ 6) := by ring
      _ = ((2 * 102400 * B) * ρ ^ (κ - 6 * a - 2 * η)) * ρ ^ (2 * s - κ) := by
        rw [hpower]
        ring
      _ ≤ 1 * ρ ^ (2 * s - κ) :=
        mul_le_mul_of_nonneg_right hconstant (Real.rpow_pos_of_pos hρ _).le
      _ = _ := one_mul _
  have hentropy := Submission.Obl.br3_scalar_regular_time_entropy.entropy_lower_of_energy_bound
    S w (fun z _ => hw0 z) hwsum henergy'
  rw [Real.log_rpow hρ] at hentropy
  have hlog : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  apply (le_div_iff₀ hlog).mpr
  change (2 * s - κ) * Real.log (1 / ρ) ≤ ∑ z ∈ S, Real.negMulLog (w z)
  rw [one_div, Real.log_inv]
  nlinarith
