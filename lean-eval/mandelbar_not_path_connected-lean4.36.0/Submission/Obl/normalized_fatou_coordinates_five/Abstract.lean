import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Inverse

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The abstract normalized Fatou coordinate theorem

For an antiholomorphic map `G` near `∞` with `G u = conj u + k + e / conj u + O(|u|⁻²)`,
`Re k = 1/2`: there is a petal `P` (open, preconnected, `G`-invariant, every `G ∘ G` orbit
in it tends to `∞`, and every `G ∘ G` orbit tending to `∞` ends in it), an injective
holomorphic `phi` on `P` with `phi ∘ G = conj ∘ phi + 1/2`, and a holomorphic right inverse
`chi` of `phi` on a right half-plane, tending to `∞`.
-/

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.normalized_fatou_coordinates_five

/-- The conclusion of the abstract theorem. -/
def FatouConclusion (G : ℂ → ℂ) (R1 : ℝ) (P : Set ℂ) (φ χ : ℂ → ℂ) (R₀ : ℝ) : Prop :=
  IsOpen P ∧ IsPreconnected P ∧ (∀ u ∈ P, R1 < ‖u‖) ∧ MapsTo G P P ∧
  (∀ u ∈ P, Tendsto (fun n : ℕ => (fun v => G (G v))^[n] u) atTop (cocompact ℂ)) ∧
  (∀ s : ℕ → ℂ, (∀ᶠ n in atTop, s (n + 1) = G (G (s n))) → Tendsto s atTop (cocompact ℂ) →
    ∀ᶠ n in atTop, s n ∈ P) ∧
  DifferentiableOn ℂ φ P ∧ InjOn φ P ∧ (∀ u ∈ P, φ (G u) = conj (φ u) + 1 / 2) ∧
  (∀ ξ : ℂ, R₀ < ξ.re → χ ξ ∈ P ∧ φ (χ ξ) = ξ) ∧
  DifferentiableOn ℂ χ {ξ : ℂ | R₀ < ξ.re} ∧
  Tendsto χ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | R₀ < ξ.re}) (cocompact ℂ)

/-- Translating a map tending to `∞` by a constant still tends to `∞`. -/
private theorem tendsto_cocompact_add_const {α : Type*} {l : Filter α} {f : α → ℂ} (c : ℂ)
    (h : Tendsto f l (cocompact ℂ)) : Tendsto (fun x => f x + c) l (cocompact ℂ) := by
  apply tendsto_cocompact_of_norm
  have h1 : Tendsto (fun x => ‖f x‖ + -‖c‖) l atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_norm_of_cocompact h)
  refine tendsto_atTop_mono (fun x => ?_) h1
  have h2 := norm_sub_le (f x + c) c
  rw [add_sub_cancel_right] at h2
  linarith

/-- The normalized case `k = 1/2`. -/
theorem fatou_normalized {G : ℂ → ℂ} {e : ℂ} {R1 C : ℝ} (h : FatouHyp G e R1 C) :
    ∃ (P : Set ℂ) (φ χ : ℂ → ℂ) (R₀ : ℝ), FatouConclusion G R1 P φ χ R₀ := by
  obtain ⟨K, R, hgood⟩ := h.exists_good
  have hG : Good G e R1 R K := hgood R le_rfl
  obtain ⟨chi, R₀, hchi, hdiff, htend⟩ := hG.exists_chi
  refine ⟨petal R, phi G e, chi, R₀, ?_⟩
  refine ⟨isOpen_petal R, isPreconnected_petal R, hG.norm_gt, hG.mapsG, ?_, ?_,
    hG.differentiableOn_phi, hG.phi_injOn, fun u hu => hG.phi_G hu, hchi, hdiff, htend⟩
  · intro u hu
    exact hG.tendsto_iterate hu
  · intro s hs hst
    have h1 : ∀ᶠ n in atTop, R / 2 ≤ ‖s n‖ :=
      (tendsto_norm_of_cocompact hst).eventually (eventually_ge_atTop (R / 2))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.and h1)
    have key : ∀ j : ℕ, (s N).re + 3 / 4 * (j : ℝ) ≤ (s (N + j)).re := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hj := hN (N + j) (Nat.le_add_right N j)
        have h2 := hG.stepF_re (s (N + j)) hj.2
        rw [show N + (j + 1) = (N + j) + 1 by omega, hj.1]
        push_cast
        linarith
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt ((R - (s N).re) * 4 / 3)
    rw [eventually_atTop]
    refine ⟨N + j₀, fun n hn => ?_⟩
    have hk := key (n - N)
    rw [Nat.add_sub_cancel' (by omega)] at hk
    have hj : (j₀ : ℝ) ≤ ((n - N : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [mem_petal]
    have := re_le_rho (s n)
    linarith

/-- The shift `u ↦ u + i σ` normalizes `k` to `1/2`. -/
theorem fatouHyp_shift {G : ℂ → ℂ} {k e : ℂ} {R1 C : ℝ} (hk : k.re = 1 / 2) (hR1 : 1 ≤ R1)
    (hC : 0 ≤ C)
    (hG : ∀ u : ℂ, R1 ≤ ‖u‖ → ‖G u - (conj u + k + e / conj u)‖ ≤ C / ‖u‖ ^ 2)
    (hGd : ∀ u : ℂ, R1 < ‖u‖ → DifferentiableAt ℂ (fun v => conj (G v)) u) :
    ∃ R1' C' : ℝ, R1 + |k.im| ≤ R1' ∧
      FatouHyp (fun u => G (u + (k.im / 2 : ℝ) * I) - (k.im / 2 : ℝ) * I) e R1' C' := by
  set σ : ℝ := k.im / 2 with hσ
  set w : ℂ := (σ : ℂ) * I with hw
  have hwn : ‖w‖ = |σ| := by simp [hw]
  have hkim : |k.im| = 2 * |σ| := by
    rw [hσ, abs_div]; norm_num; ring
  have hconjw : conj w = -w := by simp [hw]
  have hk2 : k = 1 / 2 + 2 * w := by
    apply Complex.ext
    · simp [hw, hk]
    · simp [hw, hσ]
      ring
  have hσ0 := abs_nonneg σ
  refine ⟨R1 + |k.im| + 1, 2 * ‖e‖ * |σ| + 4 * C, by linarith, ?_⟩
  refine ⟨by linarith, by positivity, ?_, ?_⟩
  · intro u hu
    show ‖G (u + w) - w - (conj u + 1 / 2 + e / conj u)‖ ≤ (2 * ‖e‖ * |σ| + 4 * C) / ‖u‖ ^ 2
    have hupos : 0 < ‖u‖ := by linarith
    have huw1 : ‖u‖ - |σ| ≤ ‖u + w‖ := by
      have := norm_sub_norm_le u (-w)
      rw [norm_neg, sub_neg_eq_add, hwn] at this
      exact this
    have huw2 : R1 ≤ ‖u + w‖ := by linarith
    have huw3 : ‖u‖ / 2 ≤ ‖u + w‖ := by linarith
    have huwpos : 0 < ‖u + w‖ := by linarith
    have hne1 : conj (u + w) ≠ 0 := by
      rw [map_ne_zero]
      exact norm_pos_iff.mp huwpos
    have hne2 : conj u ≠ 0 := by
      rw [map_ne_zero]
      exact norm_pos_iff.mp hupos
    have key : G (u + w) - w - (conj u + 1 / 2 + e / conj u) =
        (G (u + w) - (conj (u + w) + k + e / conj (u + w))) +
          e * w / (conj (u + w) * conj u) := by
      have hcu : conj (u + w) = conj u - w := by rw [map_add, hconjw, sub_eq_add_neg]
      rw [hcu] at hne1 ⊢
      rw [hk2]
      field_simp
      ring
    have hA : ‖G (u + w) - (conj (u + w) + k + e / conj (u + w))‖ ≤ 4 * C / ‖u‖ ^ 2 := by
      calc _ ≤ C / ‖u + w‖ ^ 2 := hG _ huw2
        _ ≤ C / (‖u‖ / 2) ^ 2 := by
          apply div_le_div_of_nonneg_left hC (by positivity)
          exact pow_le_pow_left₀ (by positivity) huw3 2
        _ = 4 * C / ‖u‖ ^ 2 := by field_simp; ring
    have hB : ‖e * w / (conj (u + w) * conj u)‖ ≤ 2 * ‖e‖ * |σ| / ‖u‖ ^ 2 := by
      rw [norm_div, norm_mul e w, norm_mul (conj (u + w)) (conj u), Complex.norm_conj,
        Complex.norm_conj, hwn]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : 0 ≤ ‖e‖ * |σ| * ‖u‖ := by positivity
      have h3 : ‖u‖ ≤ 2 * ‖u + w‖ := by linarith
      calc ‖e‖ * |σ| * ‖u‖ ^ 2 = (‖e‖ * |σ| * ‖u‖) * ‖u‖ := by ring
        _ ≤ (‖e‖ * |σ| * ‖u‖) * (2 * ‖u + w‖) := mul_le_mul_of_nonneg_left h3 h0
        _ = 2 * ‖e‖ * |σ| * (‖u + w‖ * ‖u‖) := by ring
    rw [key]
    calc _ ≤ ‖G (u + w) - (conj (u + w) + k + e / conj (u + w))‖ +
          ‖e * w / (conj (u + w) * conj u)‖ := norm_add_le _ _
      _ ≤ 4 * C / ‖u‖ ^ 2 + 2 * ‖e‖ * |σ| / ‖u‖ ^ 2 := add_le_add hA hB
      _ = (2 * ‖e‖ * |σ| + 4 * C) / ‖u‖ ^ 2 := by ring
  · intro u hu
    show DifferentiableAt ℂ (fun v => conj (G (v + w) - w)) u
    have huw1 : ‖u‖ - |σ| ≤ ‖u + w‖ := by
      have := norm_sub_norm_le u (-w)
      rw [norm_neg, sub_neg_eq_add, hwn] at this
      exact this
    have hlt : R1 < ‖u + w‖ := by linarith
    have h1 : DifferentiableAt ℂ (fun v => conj (G (v + w))) u :=
      DifferentiableAt.comp (g := fun v => conj (G v)) u (hGd (u + w) hlt)
        (differentiableAt_id.add_const w)
    have h2 := h1.sub_const (conj w)
    convert h2 using 1
    funext v
    rw [map_sub]

/-- The abstract theorem. -/
theorem fatou_abstract {G : ℂ → ℂ} {k e : ℂ} {R1 C : ℝ} (hk : k.re = 1 / 2) (hR1 : 1 ≤ R1)
    (hC : 0 ≤ C)
    (hG : ∀ u : ℂ, R1 ≤ ‖u‖ → ‖G u - (conj u + k + e / conj u)‖ ≤ C / ‖u‖ ^ 2)
    (hGd : ∀ u : ℂ, R1 < ‖u‖ → DifferentiableAt ℂ (fun v => conj (G v)) u) :
    ∃ (P : Set ℂ) (φ χ : ℂ → ℂ) (R₀ : ℝ), FatouConclusion G R1 P φ χ R₀ := by
  obtain ⟨R1', C', hR1', hshift⟩ := fatouHyp_shift hk hR1 hC hG hGd
  obtain ⟨P', φ', χ', R₀', hconc⟩ := fatou_normalized hshift
  obtain ⟨hP'open, hP'conn, hP'norm, hP'maps, hP'orb, hP'seq, hφ'diff, hφ'inj,
    hφ'G, hχ', hχ'diff, hχ'tend⟩ := hconc
  set w : ℂ := ((k.im / 2 : ℝ) : ℂ) * I with hw
  set G' : ℂ → ℂ := fun u => G (u + w) - w with hG'
  have hG'w : ∀ x, G' (x - w) = G x - w := fun x => by simp [hG']
  have hwn : ‖w‖ = |k.im| / 2 := by simp [hw]
  have hk0 := abs_nonneg k.im
  refine ⟨{u | u - w ∈ P'}, fun u => φ' (u - w), fun ξ => χ' ξ + w, R₀', ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hP'open.preimage (continuous_id.sub continuous_const)
  · have : {u | u - w ∈ P'} = (fun x => x + w) '' P' := by
      ext u
      simp only [mem_ofPred_eq, mem_image]
      constructor
      · intro hu
        exact ⟨u - w, hu, sub_add_cancel u w⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rw [this]
    exact hP'conn.image _ (continuous_id.add continuous_const).continuousOn
  · intro u hu
    have h1 := hP'norm _ hu
    have h2 : ‖u - w‖ ≤ ‖u‖ + ‖w‖ := norm_sub_le u w
    linarith
  · intro u hu
    have h1 := hP'maps hu
    show G u - w ∈ P'
    rw [← hG'w]
    exact h1
  · intro u hu
    have hit : ∀ n : ℕ, (fun v => G' (G' v))^[n] (u - w) = (fun v => G (G v))^[n] u - w := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp only [hG', sub_add_cancel]
    have h1 := hP'orb _ hu
    simp only [hit] at h1
    have h2 := tendsto_cocompact_add_const w h1
    simpa using h2
  · intro s hs hst
    have h1 : ∀ᶠ n in atTop, s (n + 1) - w = G' (G' (s n - w)) := by
      filter_upwards [hs] with n hn
      rw [hn]
      simp only [hG', sub_add_cancel]
    have h2 : Tendsto (fun n => s n - w) atTop (cocompact ℂ) := by
      have := tendsto_cocompact_add_const (-w) hst
      simpa [sub_eq_add_neg] using this
    exact hP'seq (fun n => s n - w) h1 h2
  · exact hφ'diff.comp (differentiableOn_id.sub_const w) (fun u hu => hu)
  · intro u1 hu1 u2 hu2 heq
    exact sub_left_inj.mp (hφ'inj hu1 hu2 heq)
  · intro u hu
    show φ' (G u - w) = conj (φ' (u - w)) + 1 / 2
    rw [← hG'w]
    exact hφ'G _ hu
  · intro ξ hξ
    obtain ⟨h1, h2⟩ := hχ' ξ hξ
    refine ⟨?_, ?_⟩
    · show χ' ξ + w - w ∈ P'
      simpa using h1
    · show φ' (χ' ξ + w - w) = ξ
      simpa using h2
  · exact hχ'diff.add_const w
  · exact tendsto_cocompact_add_const w hχ'tend

end Submission.Obl.normalized_fatou_coordinates_five
