/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/Cap/MixedCapBessel.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

/-
Adapted from this LOT tree, obligation o060, session x0227, branch x0227
at 0abdbddab500b086a8267953388e4c58a7640168, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/MixedCapBessel.lean.
The shared atom, synthesis, scale and moving-window modules are imported from
accepted o110; only the cap-localization helpers are adapted here.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap.MixedEntry
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap.MixedTails
import Submission.Lib.BR3PacketFinite.Schur
import Submission.Obl.br3_mixed_packet_decay_and_tails.MixedPacking

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap

open Submission.Obl.br3_packet_preliminary_rate

open MeasureTheory Finset
open scoped ContDiff ComplexConjugate
open br3_restricted_root_packet_bounds (IsRootPhase)
open br3_restricted_root_packet_bounds.GramDecay

/-- Localized Bessel from root syntheses to a larger test scale, at a
different time. The error is uniform in the ratio of the two scales. -/
theorem exists_mixed_cap_bessel_bound (R D a₀ a₁ A : ℝ) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (ha₀ : 0 < a₀) (hA : 1 ≤ A) (Js Jt : ℕ) (Ms Mt : ℕ → ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      IsRootPhase a₀ a₁ A σ ζ Φ →
      ∀ cr ct : ℝ, cr ∈ Set.Icc (0 : ℝ) 1 → ct ∈ Set.Icc (0 : ℝ) 1 →
      ∀ s ρ : ℝ, 0 < s → s ≤ 1 → s ≤ ρ → ρ ≤ 1 → lam * s ^ 2 = 1 →
      ∀ (n : ℕ) (V X : Fin n → Plane) (η : Fin n → Plane → ℂ)
        (co : Fin n → ℂ) (cols : Fin n → Fin Js),
      (∀ i j, i ≠ j → cols i = cols j → s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖) →
      (∀ j, ‖V j‖ ≤ D ∧ ‖X j‖ ≤ D) → (∀ j, IsModelWindow R Ms (η j)) →
      ∀ (m : ℕ) (W Y : Fin m → Plane) (ψ : Fin m → Plane → ℂ) (colt : Fin m → Fin Jt),
      (∀ i j, i ≠ j → colt i = colt j →
        ρ ≤ ‖W i - W j‖ ∨ (lam * ρ)⁻¹ ≤ ‖Y i - Y j‖) →
      (∀ i, ‖Y i‖ ≤ D) → (∀ i, IsModelWindow R Mt (ψ i)) →
      ∀ (P : Fin n → Prop) [DecidablePred P], ∀ T : ℝ, 1 ≤ T →
      (∀ i j, ¬P j → ‖V j - W i‖ ≤ 2 * R * ρ →
        T * ρ ≤ ‖Y i - X j - (ct - cr) • V j‖) →
      (∑ i, (ρ⁻¹ * ‖∫ v,
        Complex.exp (Complex.I * ((lam * Φ ct (Y i) v : ℝ) : ℂ)) *
          ψ i (ρ⁻¹ • (v - W i)) * scaleSynthesis Φ lam cr s V X η co v‖) ^ 2) ≤
        C * (∑ j, if P j then ‖co j‖ ^ 2 else 0) +
          (C / T ^ (2 * (N + 1))) * ∑ j, ‖co j‖ ^ 2 := by
  classical
  obtain ⟨Cs, hCs, hRowsS⟩ := exists_natural_scale_packet_rows R a₀ a₁ A hR ha₀ hA Js Ms
  obtain ⟨Ct, hCt, hRowsT⟩ := exists_natural_scale_packet_rows R a₀ a₁ A hR ha₀ hA Jt Mt
  obtain ⟨E, hE, hKernel⟩ := MixedEntry.exists_kernel_bound R D a₀ a₁ A hR hD ha₀ hA Ms Mt N
  let Ls : ℝ := Js * (400 * (16 * (2 * R) + 2) ^ 2)
  let Lt : ℝ := Jt * (100 * (8 * (2 * R) + 2) ^ 2)
  let Rs := 8 * E * Ls
  let Rt := 8 * E * Lt
  let Cnear := 2 * Ct * Cs
  let Ctail := 2 * Rs * Rt
  have hLs : 0 ≤ Ls := by dsimp [Ls]; positivity
  have hLt : 0 ≤ Lt := by dsimp [Lt]; positivity
  have hRs : 0 ≤ Rs := by dsimp [Rs]; positivity
  have hRt : 0 ≤ Rt := by dsimp [Rt]; positivity
  have hCnear : 0 ≤ Cnear := by dsimp [Cnear]; positivity
  have hCtail : 0 ≤ Ctail := by dsimp [Ctail]; positivity
  refine ⟨Cnear + Ctail, by positivity, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase cr ct hcr hct s ρ hs hs1 hsrho hρ1 hscale
    n V X η co cols hseps hcenters hη m W Y ψ colt hsept hY hψ P _ T hT hfar
  have hρ : 0 < ρ := hs.trans_le hsrho
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hK : 0 ≤ 2 * R := by positivity
  have hgap : |ct - cr| ≤ 1 := abs_le.mpr
    ⟨by linarith [hct.1, hcr.2], by linarith [hct.2, hcr.1]⟩
  let q := ρ / s
  have hq : 1 ≤ q := (one_le_div hs).mpr hsrho
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hsinv : (lam * s)⁻¹ = s := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith only [hscale]
  have hsq : s ^ 2 = lam⁻¹ := by
    apply (mul_left_cancel₀ hlam.ne')
    rw [mul_inv_cancel₀ hlam.ne']
    exact hscale
  let δ := (lam * ρ)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ = s ^ 2 / ρ := by dsimp [δ]; rw [mul_inv, ← hsq]; ring
  have hδs : δ ≤ s := by
    rw [hδeq, div_le_iff₀ hρ]
    nlinarith
  have hqeq : s / δ = q := by dsimp [q]; rw [hδeq]; field_simp
  let Ps : Fin n → Lp ℂ 2 (volume : Measure Plane) := fun j =>
    Packet.packetLp hcr hPhase.2.2.2.2.2 lam hs (V j) (X j)
      (hη j).conj.1.continuous (hη j).conj.2.1
  let Pt : Fin m → Lp ℂ 2 (volume : Measure Plane) := fun i =>
    Packet.packetLp hct hPhase.2.2.2.2.2 lam hρ (W i) (Y i)
      (hψ i).1.continuous (hψ i).2.1
  have hrowsS : ∀ j, ∑ l, ‖inner ℂ (Ps j) (Ps l)‖ ≤ Cs :=
    hRowsS lam hlam σ hσ ζ Φ hPhase cr hcr s hs hs1 n V X
      (fun j v => conj (η j v)) cols (by simpa only [hsinv] using hseps)
      (fun j => (hη j).conj)
  have hrowsT : ∀ i, ∑ l, ‖inner ℂ (Pt i) (Pt l)‖ ≤ Ct :=
    hRowsT lam hlam σ hσ ζ Φ hPhase ct hct ρ hρ hρ1 m W Y ψ colt hsept hψ
  have hcross (i : Fin m) (j : Fin n) : ‖inner ℂ (Pt i) (Ps j)‖ ≤
      if ‖V j - W i‖ ≤ 2 * R * ρ then
        E * (s / ρ) / (1 + ‖Y i - X j - (ct - cr) • V j‖ / s) ^ (N + 3) else 0 := by
    have hh := Packet.inner_packetLp_toLp hct hPhase.2.2.2.2.2 lam hρ (W i) (Y i)
      (hψ i).1.continuous (hψ i).2.1
      (Packet.memLp_packet hcr hPhase.2.2.2.2.2 lam hs (V j) (X j)
        (hη j).conj.1.continuous (hη j).conj.2.1 2)
    change inner ℂ (Pt i) (Ps j) = _ at hh
    rw [Packet.integral_conj_packet_mul] at hh
    have heq : inner ℂ (Pt i) (Ps j) =
        MixedEntry.pairing Φ lam cr ct s ρ (V j) (X j) (W i) (Y i) (η j) (ψ i) := by
      simpa only [MixedEntry.pairing, modelAtom_eq_packet] using hh
    rw [heq]
    exact hKernel lam hlam σ hσ ζ Φ hPhase cr ct hcr hct s ρ hs hs1 hsrho hscale
      (V j) (X j) (W i) (Y i) (η j) (ψ i)
      (hcenters j).1 (hcenters j).2 (hY i) (hη j) (hψ i)
  have htailS (i : Fin m) : ∑ j, ‖if P j then (0 : ℂ) else inner ℂ (Pt i) (Ps j)‖ ≤
      Rs / T ^ (N + 1) := by
    let F : Finset (Fin n) := univ.filter (fun j => ‖V j - W i‖ ≤ 2 * R * ρ)
    let d : Fin n → ℝ := fun j => ‖Y i - X j - (ct - cr) • V j‖ / s
    have hmem (j : Fin n) (hj : j ∈ F) : ‖V j - W i‖ ≤ 2 * R * ρ := (mem_filter.mp hj).2
    have hc := br3_mixed_packet_decay_and_tails.MixedPacking.coloured_transported_quadratic_count
      F V X cols hs hsrho hK hgap
      (fun j _ l _ hjl hcol => hseps j l hjl hcol) (W i) (Y i) hmem
    have hcount (r : ℝ) (hr : 1 ≤ r) :
        ((F.filter (fun j => d j ≤ r)).card : ℝ) ≤ (Ls * q ^ 2) * r ^ 2 := by
      convert hc r hr using 1 <;> dsimp [Ls, q, d] <;> ring
    have hb (j : Fin n) (hj : j ∈ F) : ‖inner ℂ (Pt i) (Ps j)‖ ≤
        (E / q) * (1 / (1 + d j) ^ (N + 3)) := by
      have hh := hcross i j
      rw [if_pos (hmem j hj)] at hh
      convert hh using 1 <;> dsimp [q, d] <;> field_simp <;> ring
    have hdist (j : Fin n) (hj : j ∈ F) (hp : ¬P j) : T * q ≤ d j := by
      dsimp [d]
      apply (le_div_iff₀ hs).mpr
      calc
        _ = T * ρ := by dsimp [q]; field_simp
        _ ≤ _ := hfar i j hp (hmem j hj)
    have hz (j : Fin n) (hj : j ∉ F) : inner ℂ (Pt i) (Ps j) = 0 := by
      have hn : ¬‖V j - W i‖ ≤ 2 * R * ρ := fun hh => hj (mem_filter.mpr ⟨mem_univ _, hh⟩)
      exact norm_eq_zero.mp (le_antisymm (by simpa only [hn, ite_false] using hcross i j) (norm_nonneg _))
    simpa only [Rs] using mixed_cross_tail_le F d (fun j => inner ℂ (Pt i) (Ps j)) P
      hq hT hE hLs (fun j _ => by dsimp [d]; positivity) N hcount hb hdist hz
  have htailT (j : Fin n) : ∑ i, ‖if P j then (0 : ℂ) else inner ℂ (Pt i) (Ps j)‖ ≤
      Rt / T ^ (N + 1) := by
    by_cases hp : P j
    · simp only [hp, ite_true, norm_zero, sum_const_zero]
      positivity
    · let F : Finset (Fin m) := univ.filter (fun i => ‖W i - V j‖ ≤ 2 * R * ρ)
      let x := X j + (ct - cr) • V j
      let d : Fin m → ℝ := fun i => ‖Y i - x‖ / s
      have hmem (i : Fin m) (hi : i ∈ F) : ‖W i - V j‖ ≤ 2 * R * ρ := (mem_filter.mp hi).2
      have hnear (i : Fin m) (hi : i ∈ F) : ‖V j - W i‖ ≤ 2 * R * ρ := by
        simpa only [norm_sub_rev] using hmem i hi
      have hdistEq (i : Fin m) : ‖Y i - X j - (ct - cr) • V j‖ = ‖Y i - x‖ := by
        congr 1
        dsimp [x]
        abel
      have hc := anisotropic_quadratic_count F W Y colt hρ hδ hs hδs hK
        (fun i _ l _ hil hcol => hsept i l hil hcol) (V j) x hmem
      have hcount (r : ℝ) (hr : 1 ≤ r) :
          ((F.filter (fun i => d i ≤ r)).card : ℝ) ≤ (Lt * q ^ 2) * r ^ 2 := by
        simpa only [Fintype.card_fin, hqeq, Lt, d, mul_assoc] using hc r hr
      have hb (i : Fin m) (hi : i ∈ F) : ‖inner ℂ (Pt i) (Ps j)‖ ≤
          (E / q) * (1 / (1 + d i) ^ (N + 3)) := by
        have hh := hcross i j
        rw [if_pos (hnear i hi), hdistEq] at hh
        convert hh using 1 <;> dsimp [q, d] <;> field_simp <;> ring
      have hdist (i : Fin m) (hi : i ∈ F) (_ : ¬False) : T * q ≤ d i := by
        dsimp [d]
        apply (le_div_iff₀ hs).mpr
        calc
          _ = T * ρ := by dsimp [q]; field_simp
          _ ≤ _ := by simpa only [hdistEq] using hfar i j hp (hnear i hi)
      have hz (i : Fin m) (hi : i ∉ F) : inner ℂ (Pt i) (Ps j) = 0 := by
        have hn : ¬‖V j - W i‖ ≤ 2 * R * ρ := by
          intro hh
          apply hi
          exact mem_filter.mpr ⟨mem_univ _, by simpa only [norm_sub_rev] using hh⟩
        exact norm_eq_zero.mp (le_antisymm (by simpa only [hn, ite_false] using hcross i j) (norm_nonneg _))
      have hh := mixed_cross_tail_le F d (fun i => inner ℂ (Pt i) (Ps j)) (fun _ => False)
        hq hT hE hLt (fun i _ => by dsimp [d]; positivity) N hcount hb hdist hz
      simpa only [hp, ite_false, Rt] using hh
  have hb := Submission.Lib.BR3PacketFinite.cap_bessel_sq_le Pt Ps co P hCt
    (by positivity : 0 ≤ Rs / T ^ (N + 1)) (by positivity : 0 ≤ Rt / T ^ (N + 1))
    hrowsT hrowsS htailS htailT
  have hf := memLp_scaleSynthesis hPhase.2.2.2.2.2 hcr lam hs V X η co hη 2
  have hp (i : Fin m) : ‖inner ℂ (Pt i) (∑ j, co j • Ps j)‖ =
      ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ ct (Y i) v : ℝ) : ℂ)) *
        ψ i (ρ⁻¹ • (v - W i)) * scaleSynthesis Φ lam cr s V X η co v‖ := by
    have hLp : (∑ j, co j • Ps j) = hf.toLp (scaleSynthesis Φ lam cr s V X η co) :=
      (toLp_scaleSynthesis hPhase.2.2.2.2.2 hcr lam hs V X η co hη).symm
    rw [hLp, Packet.inner_packetLp_toLp, Packet.integral_conj_packet_mul,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  simp only [hp] at hb
  have hEn : 0 ≤ ∑ j, if P j then ‖co j‖ ^ 2 else 0 :=
    sum_nonneg fun j _ => by split_ifs <;> positivity
  have hEt : 0 ≤ ∑ j, ‖co j‖ ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  calc
    _ ≤ 2 * Ct * Cs * (∑ j, if P j then ‖co j‖ ^ 2 else 0) +
        2 * (Rs / T ^ (N + 1)) * (Rt / T ^ (N + 1)) * ∑ j, ‖co j‖ ^ 2 := hb
    _ = Cnear * (∑ j, if P j then ‖co j‖ ^ 2 else 0) +
        (Ctail / T ^ (2 * (N + 1))) * ∑ j, ‖co j‖ ^ 2 := by
      dsimp only [Cnear, Ctail]
      rw [show T ^ (2 * (N + 1)) = T ^ (N + 1) * T ^ (N + 1) by rw [two_mul, pow_add]]
      field_simp <;> ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCtail) hEn)
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left hCnear) (by positivity)) hEt)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap
