import Submission.Port.RealIrreducible
import Submission.Obl.periodic_access_height_normalization.Basic
import Submission.Obl.continued_equator_contains_critical_tail.Comparison
import Submission.Obl.continued_equator_contains_critical_tail.Absorption
import Submission.Obl.normalized_fatou_coordinates_five.Main
import Submission.Obl.marked_parabolic_fatou_reflection.Setup
import Submission.Obl.marked_parabolic_fatou_reflection.Dynamics

/-!
# The critical Ecalle height does not depend on the normalized attracting coordinate

The abstract Fatou theorem of `normalized_fatou_coordinates_five`, applied to the normalized
coordinate at infinity of `marked_parabolic_fatou_reflection`, gives a standard attracting
chart `(U₀, Φ₀)` which absorbs every forward orbit converging to `z` without landing on it.
Every normalized attracting coordinate `(Φ, U)` of the frozen statement then agrees with `Φ₀`
up to a real translation on `U ∩ U₀` (`compare_coordinates`), so the eventual imaginary part
of `Φ` along the critical orbit is the same number `t₀` for all of them.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.periodic_access_height_normalization

open Submission.Obl.normalized_fatou_coordinates_five
open Submission.Obl.marked_parabolic_fatou_reflection
open Submission.Obl.continued_equator_contains_critical_tail

/-- A constant sequence does not tend to infinity. -/
theorem not_tendsto_const_cocompact (x : ℂ) :
    ¬ Tendsto (fun _ : ℕ => x) atTop (cocompact ℂ) := by
  intro h
  obtain ⟨n, hn⟩ := (h.eventually (isCompact_singleton (x := x)).compl_mem_cocompact).exists
  exact hn rfl

/-- A standard normalized attracting chart, absorbing all nonlanding orbits converging to `z`. -/
theorem standard_attracting {c z : ℂ} (hz : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    ∃ (U₀ : Set ℂ) (Φ₀ : ℂ → ℂ), IsOpen U₀ ∧ DifferentiableOn ℂ Φ₀ U₀ ∧ InjOn Φ₀ U₀ ∧
      MapsTo ((Tantibar c)^[5]) U₀ U₀ ∧
      (∀ w ∈ U₀, Φ₀ ((Tantibar c)^[5] w) = conj (Φ₀ w) + 1 / 2) ∧
      ∀ w : ℂ, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z) →
        (∀ n : ℕ, (Tantibar c)^[10 * n] w ≠ z) →
        ∀ᶠ n : ℕ in atTop, (Tantibar c)^[10 * n] w ∈ U₀ := by
  obtain ⟨a, s, e, R1, C, ha, hF⟩ := exists_normalized_infinity hz hd1 hd2
  set T : ℂ → ℂ := (Tantibar c)^[5] with hTdef
  set G : ℂ → ℂ := fun u => coord a z s (T (uncoord a z s u)) with hGdef
  obtain ⟨P, φ, χ, R₀, hP⟩ := fatou_normalized hF
  obtain ⟨hPo, -, -, hPm, hPorb, hPseq, hφd, hφi, hφG, -, -, -⟩ := hP
  have hcz : coord a z s z = -s := by simp only [coord, kap_self, zero_sub]
  have hGs : G (-s) = -s := by
    have h0 : uncoord a z s (-s) = z := by simp [uncoord, kapInv]
    show coord a z s (T (uncoord a z s (-s))) = -s
    rw [h0, hz, hcz]
  have hsP : -s ∉ P := by
    intro h
    have hconst : ∀ n : ℕ, (fun v => G (G v))^[n] (-s) = -s := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', ih, hGs, hGs]
    have ht := hPorb _ h
    simp only [hconst] at ht
    exact not_tendsto_const_cocompact _ ht
  have hstep : ∀ w : ℂ, w ≠ z → coord a z s (T w) = G (coord a z s w) := by
    intro w hw
    simp only [hGdef, uncoord_coord ha hw]
  refine ⟨{w | w ≠ z ∧ coord a z s w ∈ P}, fun w => φ (coord a z s w), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- open
    have hc : ContinuousOn (coord a z s) {w | w ≠ z} := fun w hw =>
      (differentiableAt_coord (s := s) ha hw).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage isOpen_ne hPo
  · -- holomorphic
    intro w hw
    exact ((hφd.differentiableAt (hPo.mem_nhds hw.2)).comp w
      (differentiableAt_coord ha hw.1)).differentiableWithinAt
  · -- injective
    intro w1 hw1 w2 hw2 heq
    have h1 : coord a z s w1 = coord a z s w2 := hφi hw1.2 hw2.2 heq
    have h2 : kap a z w1 = kap a z w2 := by
      simpa only [coord, sub_left_inj] using h1
    exact kap_injOn ha hw1.1 hw2.1 h2
  · -- invariant
    intro w hw
    have hmem : coord a z s (T w) ∈ P := by rw [hstep w hw.1]; exact hPm hw.2
    refine ⟨fun h => ?_, hmem⟩
    rw [h, hcz] at hmem
    exact hsP hmem
  · -- functional equation
    intro w hw
    show φ (coord a z s (T w)) = conj (φ (coord a z s w)) + 1 / 2
    rw [hstep w hw.1]
    exact hφG _ hw.2
  · -- absorption
    intro w hwt hwn
    obtain ⟨hesc, hseq⟩ := coordinate_even_sequence (T := T) (G := G) (v := fun n =>
      (Tantibar c)^[10 * n] w) ha hz (fun u => rfl) hwt hwn (even_step c w)
    filter_upwards [hPseq _ (Eventually.of_forall hseq) hesc] with n hn
    exact ⟨hwn n, hn⟩

/-- `z` is not in the domain of a normalized attracting coordinate. -/
theorem not_mem_of_att {c z : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ} (hz : (Tantibar c)^[5] z = z)
    (heU : ∀ w ∈ U, Φ ((Tantibar c)^[5] w) = conj (Φ w) + 1 / 2) : z ∉ U := by
  intro h
  have he := congrArg Complex.re (heU z h)
  rw [hz] at he
  simp only [add_re, conj_re, div_ofNat_re, one_re] at he
  linarith

/-- The canonical critical height: one real number `t₀` is the eventual imaginary part of
every normalized attracting coordinate along the critical orbit. -/
theorem exists_critical_height {c z : ℂ} (hz : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∃ t₀ : ℝ, ∀ (Φ : ℂ → ℂ) (U : Set ℂ), Att c z Φ U →
      ∀ᶠ n : ℕ in atTop, (Φ ((Tantibar c)^[10 * n] c)).im = t₀ := by
  obtain ⟨U₀, Φ₀, hU₀, hΦ₀, hiΦ₀, hmU₀, heU₀, habs⟩ := standard_attracting hz hd1 hd2
  have hne : ∀ n : ℕ, (Tantibar c)^[10 * n] c ≠ z := fun n => iterate_c_ne hinj hz (10 * n)
  have hcrit := habs c (critical_even_tendsto ht) hne
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcrit
  have h2 : ∀ w ∈ U₀, Φ₀ ((Tantibar c)^[10] w) = Φ₀ w + 1 := by
    intro w hw
    rw [show (10 : ℕ) = 5 + 5 from rfl, iterate_add_apply, heU₀ _ (hmU₀ hw), heU₀ _ hw]
    simp only [map_add, map_div₀, map_one, map_ofNat, conj_conj]
    ring
  have hconst : ∀ k : ℕ, (Φ₀ ((Tantibar c)^[10 * (N + k)] c)).im =
      (Φ₀ ((Tantibar c)^[10 * N] c)).im := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hmem := hN (N + k) (Nat.le_add_right _ _)
      have heq : (Tantibar c)^[10 * (N + (k + 1))] c =
          (Tantibar c)^[10] ((Tantibar c)^[10 * (N + k)] c) := by
        rw [← iterate_add_apply]
        congr 1
        ring
      rw [heq, h2 _ hmem, add_im, one_im, add_zero, ih]
  refine ⟨(Φ₀ ((Tantibar c)^[10 * N] c)).im, fun Φ U hA => ?_⟩
  obtain ⟨hU, -, hmU, htU, hΦ, hiΦ, heU, hcover, hcU⟩ := hA
  have hzU := not_mem_of_att hz heU
  have ha : ∀ w ∈ U, ∃ n : ℕ, (((Tantibar c)^[5])^[2])^[n] w ∈ U₀ := by
    intro w hw
    have hwn : ∀ n : ℕ, (Tantibar c)^[10 * n] w ≠ z := by
      intro n hn
      apply hzU
      have hm := ((hmU.iterate 2).iterate n) hw
      rwa [return_iterate, hn] at hm
    obtain ⟨n, hn⟩ := (habs w (htU w hw) hwn).exists
    exact ⟨n, by rwa [return_iterate]⟩
  obtain ⟨b, hb, hcmp⟩ := compare_coordinates (differentiable_return c) hU hΦ hiΦ hmU heU hcover
    hU₀ hΦ₀ hiΦ₀ hmU₀ heU₀ ha
  filter_upwards [hcU, hcrit, eventually_ge_atTop N] with n hnU hnU₀ hnN
  have he := congrArg Complex.im (hcmp _ ⟨hnU, hnU₀⟩)
  rw [add_im, hb, add_zero] at he
  rw [← he]
  have hk := hconst (n - N)
  rwa [Nat.add_sub_cancel' hnN] at hk

end Submission.Obl.periodic_access_height_normalization
