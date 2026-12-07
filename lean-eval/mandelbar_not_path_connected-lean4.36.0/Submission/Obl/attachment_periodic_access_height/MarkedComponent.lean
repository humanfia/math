import Submission.Port.RealIrreducible
import Submission.Seed.Mandelbar.CW

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The marked attracting component

A quantitative certificate puts a whole parameter disk in the exact period-five
attracting locus. The fifth return contracts the closed disk of radius `1/100`
by a factor at most `1/2`; its square has derivative of norm at most `1/4`.
-/

open Function Set Filter Topology Metric
open LeanEval.ComplexAnalysis
open Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

/-- The disk enclosures along the first five iterates, with a strict return margin. -/
theorem marked_orbit_disks {c w : ℂ} (hc : ‖c - cW‖ ≤ 1 / 10000)
    (hw : ‖w‖ ≤ 1 / 100) :
    ‖(Tantibar c)^[1] w - cW‖ ≤ 1 / 5000 ∧
    ‖(Tantibar c)^[1] w‖ ≤ 6 / 5 ∧
    ‖(Tantibar c)^[2] w‖ ≤ 2 / 3 ∧
    ‖(Tantibar c)^[3] w‖ ≤ 8 / 5 ∧
    ‖(Tantibar c)^[4] w‖ ≤ 6 / 5 ∧
    ‖(Tantibar c)^[5] w‖ ≤ 6219 / 1000000 := by
  have h0 : ‖w - 0‖ ≤ 1 / 100 := by simpa using hw
  have h1 : ‖(Tantibar c)^[1] w - cW‖ ≤ 1 / 5000 :=
    disk_step (B := 0) (e := 0) hc h0 (by simp)
      (norm_tantibar_cW_sub_le le_rfl (by norm_num [cW_re, cW_im])) (by norm_num)
  have ha1 : ‖cW‖ ≤ 297527 / 250000 :=
    norm_le_of_sq_le (by norm_num) (by norm_num [cW_re, cW_im])
  have h2 : ‖(Tantibar c)^[2] w - ⟨87909 / 500000, 9368 / 15625⟩‖ ≤
      289 / 500000 :=
    disk_step (B := 297527 / 250000) (e := 1 / 1000000) hc h1 ha1
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num [cW_re, cW_im]))
      (by norm_num)
  have ha2 : ‖(⟨87909 / 500000, 9368 / 15625⟩ : ℂ)‖ ≤ 781 / 1250 :=
    norm_le_of_sq_le (by norm_num) (by norm_num)
  have h3 : ‖(Tantibar c)^[3] w - ⟨-1505151 / 1000000, -4003 / 125000⟩‖ ≤
      103 / 125000 :=
    disk_step (B := 781 / 1250) (e := 1 / 1000000) hc h2 ha2
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  have ha3 : ‖(⟨-1505151 / 1000000, -4003 / 125000⟩ : ℂ)‖ ≤ 376373 / 250000 :=
    norm_le_of_sq_le (by norm_num) (by norm_num)
  have h4 : ‖(Tantibar c)^[4] w - ⟨543927 / 500000, 41199 / 500000⟩‖ ≤
      2583 / 1000000 :=
    disk_step (B := 376373 / 250000) (e := 1 / 1000000) hc h3 ha3
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  have ha4 : ‖(⟨543927 / 500000, 41199 / 500000⟩ : ℂ)‖ ≤ 1090971 / 1000000 :=
    norm_le_of_sq_le (by norm_num) (by norm_num)
  have h5 : ‖(Tantibar c)^[5] w - 0‖ ≤ 6219 / 1000000 :=
    disk_step (B := 1090971 / 1000000) (e := 119 / 250000) hc h4 ha4
      (norm_tantibar_cW_sub_le (by norm_num) (by norm_num)) (by norm_num)
  refine ⟨h1, ?_, ?_, ?_, ?_, by simpa using h5⟩
  · have := norm_le_insert' ((Tantibar c)^[1] w) cW
    linarith
  · have := norm_le_insert' ((Tantibar c)^[2] w) (⟨87909 / 500000, 9368 / 15625⟩ : ℂ)
    linarith
  · have := norm_le_insert' ((Tantibar c)^[3] w) (⟨-1505151 / 1000000, -4003 / 125000⟩ : ℂ)
    linarith
  · have := norm_le_insert' ((Tantibar c)^[4] w) (⟨543927 / 500000, 41199 / 500000⟩ : ℂ)
    linarith

private theorem marked_difference_step {c x y : ℂ} {r L : ℝ}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hxy : ‖x - y‖ ≤ L)
    (_hr : 0 ≤ r) : ‖Tantibar c x - Tantibar c y‖ ≤ L * (2 * r) := by
  rw [norm_tantibar_sub]
  exact mul_le_mul hxy ((norm_add_le _ _).trans (by linarith))
    (norm_nonneg _) (le_trans (norm_nonneg _) hxy)

/-- Uniform contraction of the fifth return on the certified dynamical disk. -/
theorem marked_five_lipschitz {c : ℂ} (hc : ‖c - cW‖ ≤ 1 / 10000) :
    LipschitzOnWith (1 / 2) ((Tantibar c)^[5]) (closedBall 0 (1 / 100)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [mem_closedBall, dist_zero_right] at hx hy
  obtain ⟨_, hx1, hx2, hx3, hx4, _⟩ := marked_orbit_disks hc hx
  obtain ⟨_, hy1, hy2, hy3, hy4, _⟩ := marked_orbit_disks hc hy
  have h1 := marked_difference_step (c := c) hx hy (le_refl ‖x - y‖) (by norm_num)
  have h2 := marked_difference_step (c := c) hx1 hy1 h1 (by norm_num)
  have h3 := marked_difference_step (c := c) hx2 hy2 h2 (by norm_num)
  have h4 := marked_difference_step (c := c) hx3 hy3 h3 (by norm_num)
  have h5 := marked_difference_step (c := c) hx4 hy4 h4 (by norm_num)
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(Tantibar c)^[5] x - (Tantibar c)^[5] y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖
  change ‖(Tantibar c)^[5] x - (Tantibar c)^[5] y‖ ≤ _ at h5
  nlinarith [norm_nonneg (x - y)]

/-- The fifth return preserves the certified closed disk. -/
theorem marked_five_mapsTo {c : ℂ} (hc : ‖c - cW‖ ≤ 1 / 10000) :
    MapsTo ((Tantibar c)^[5]) (closedBall 0 (1 / 100)) (closedBall 0 (1 / 100)) := by
  intro w hw
  simp only [mem_closedBall, dist_zero_right] at hw ⊢
  exact norm_iterate_five_le hc hw

/-- The tenth return is a contraction with constant at most `1/4`. -/
theorem marked_ten_lipschitz {c : ℂ} (hc : ‖c - cW‖ ≤ 1 / 10000) :
    LipschitzOnWith (1 / 4) ((Tantibar c)^[10]) (closedBall 0 (1 / 100)) := by
  have h := (marked_five_lipschitz hc).comp (marked_five_lipschitz hc)
    (marked_five_mapsTo hc)
  rw [show (10 : ℕ) = 5 + 5 from rfl, iterate_add]
  convert h using 1
  norm_num

/-- Banach's fixed point lies strictly inside the trapping disk. -/
theorem marked_five_fixed {c : ℂ} (hc : ‖c - cW‖ ≤ 1 / 10000) :
    ∃ p : ℂ, ‖p‖ ≤ 6219 / 1000000 ∧ (Tantibar c)^[5] p = p := by
  let D : Set ℂ := closedBall 0 (1 / 100)
  let f : D → D := (marked_five_mapsTo hc).restrict _ _ _
  have : Nonempty D := ⟨⟨0, mem_closedBall_self (by norm_num)⟩⟩
  have hf : ContractingWith (1 / 2) f :=
    ⟨by norm_num, (marked_five_lipschitz hc).mapsToRestrict (marked_five_mapsTo hc)⟩
  let p := hf.fixedPoint f
  have hp : (Tantibar c)^[5] (p : ℂ) = p :=
    congrArg Subtype.val hf.fixedPoint_isFixedPt
  have hpD : ‖(p : ℂ)‖ ≤ 1 / 100 := by
    simpa only [D, mem_closedBall, dist_zero_right] using p.property
  refine ⟨p, ?_, hp⟩
  have h := (marked_orbit_disks hc hpD).2.2.2.2.2
  rwa [hp] at h

/-- No fixed point of the first iterate lies in the trapping disk. -/
theorem marked_not_fixed {c p : ℂ} (hc : ‖c - cW‖ ≤ 1 / 10000)
    (hp : ‖p‖ ≤ 1 / 100) : Tantibar c p ≠ p := by
  intro hfix
  have h := (marked_orbit_disks hc hp).1
  change ‖Tantibar c p - cW‖ ≤ 1 / 5000 at h
  rw [hfix] at h
  have hre := (Complex.abs_re_le_norm (p - cW)).trans h
  have hp' := (Complex.abs_re_le_norm p).trans hp
  simp only [Complex.sub_re, cW_re, abs_le] at hre hp'
  linarith

/-- The entire parameter disk has an attracting orbit of exact period five. -/
theorem marked_attracting_five {c : ℂ} (hc : ‖c - cW‖ ≤ 1 / 10000) :
    ∃ p : ℂ, (Tantibar c)^[5] p = p ∧
      (∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] p ≠ p) ∧
      ‖deriv ((Tantibar c)^[10]) p‖ < 1 := by
  obtain ⟨p, hp, hfix⟩ := marked_five_fixed hc
  have hpin : ‖p‖ < 1 / 100 := hp.trans_lt (by norm_num)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hperiod : minimalPeriod (Tantibar c) p = 5 :=
    minimalPeriod_eq_prime hfix (marked_not_fixed hc hpin.le)
  refine ⟨p, hfix, ?_, ?_⟩
  · intro n hn hn5 hper
    have h := (show IsPeriodicPt (Tantibar c) n p from hper).minimalPeriod_le hn
    omega
  · have hpn : closedBall (0 : ℂ) (1 / 100) ∈ 𝓝 p :=
      mem_of_superset (isOpen_ball.mem_nhds (by simpa using hpin)) ball_subset_closedBall
    have h := norm_deriv_le_of_lipschitzOn hpn (marked_ten_lipschitz hc)
    exact h.trans_lt (by norm_num)

/-- The attracting locus appearing in the frozen statement. -/
def AttractingFive : Set ℂ := {c | ∃ p : ℂ, (Tantibar c)^[5] p = p ∧
  (∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] p ≠ p) ∧
  ‖deriv ((Tantibar c)^[10]) p‖ < 1}

/-- A certified neighborhood of the marked parameter is in the attracting locus. -/
theorem closedBall_marked_subset_attractingFive :
    closedBall cW (1 / 10000) ⊆ AttractingFive := by
  intro c hc
  exact marked_attracting_five (by simpa only [mem_closedBall, dist_eq_norm] using hc)

/-- The marked parameter really belongs to the locus used to define its component. -/
theorem marked_mem_attractingFive : cW ∈ AttractingFive :=
  closedBall_marked_subset_attractingFive (mem_closedBall_self (by norm_num))

/-- The certified parameter disk is contained in the marked component. -/
theorem closedBall_marked_subset_component :
    closedBall cW (1 / 10000) ⊆ connectedComponentIn AttractingFive cW := by
  apply isPreconnected_closedBall.subset_connectedComponentIn
    (mem_closedBall_self (by norm_num))
  exact closedBall_marked_subset_attractingFive

end Submission.Obl.attachment_periodic_access_height
