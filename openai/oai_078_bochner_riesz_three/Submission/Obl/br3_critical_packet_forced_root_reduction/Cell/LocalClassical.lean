import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.FaithfulAperture
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.Classical

/-!
# The faithful classical bound in one localizer (paper, Section 11, eq. (faithful-classical-bound))

For one local packet system and any finite law of (atom, faithful aperture label)
pairs in which every aperture label is the faithful aperture of the atom's own line
cell at an actual endpoint box, positive transport gives

  `𝔼 w(G) + (H(T | G) + 2 H(C | T)) / ℓ ≤ g + γ t' + κ`,

where `g` is the cap parameter of the atoms' class (greedy class cap counts, clipped to
the class horizon) plus explicit logarithmic errors. Atoms may be indexed by any finite
type, with a local index map that is injective on the support.
-/

open MeasureTheory Finset
open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Transport Submission.Lib.BR3PacketCredit

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open scoped Classical
open Submission.Obl.br3_critical_packet_forced_root_reduction.FiniteCut
open Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
open Submission.Obl.br3_critical_packet_forced_root_reduction.PacketSystem

/-- Clipping a cap to the class horizon: caps finer than the horizon by at most `δ` cost
at most `2δ` in the cap exponent. -/
theorem card_capAtoms_clip_le {n : ℕ} (V X : Fin n → E2) (cls : Finset (Fin n))
    {ε ℓ γ H δ g : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hℓ : ℓ = Real.log (1 / ε)) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hδ : 0 ≤ δ)
    (hcap : ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ H →
      ((capAtoms V X cls U z w (ε ^ b) (ε ^ a)).card : ℝ) ≤
        Real.exp ((g - Submission.Obl.br3_packet_preliminary_rate.apWeight γ b a) * ℓ))
    (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) {b a : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ H + δ)
    (hH : 0 ≤ H) :
    ((capAtoms V X cls U z w (ε ^ b) (ε ^ a)).card : ℝ) ≤
      Real.exp ((g + 2 * δ - Submission.Obl.br3_packet_preliminary_rate.apWeight γ b a) * ℓ) := by
  set b₁ := min b H
  set a₁ := min a H
  have hb₁ : 0 ≤ b₁ := le_min hb hH
  have hba₁ : b₁ ≤ a₁ := min_le_min_right H hba
  have ha₁ : a₁ ≤ H := min_le_right _ _
  have hsub : capAtoms V X cls U z w (ε ^ b) (ε ^ a) ⊆
      capAtoms V X cls U z w (ε ^ b₁) (ε ^ a₁) :=
    capAtoms_mono_width V X cls U z w
      (Real.rpow_le_rpow_of_exponent_ge hε hε1.le (min_le_left _ _))
      (Real.rpow_le_rpow_of_exponent_ge hε hε1.le (min_le_left _ _))
  have hc := hcap U z w b₁ a₁ hb₁ hba₁ ha₁
  have hℓpos : 0 ≤ ℓ := by
    rw [hℓ]; exact Real.log_nonneg (by rw [one_div, one_le_inv₀ hε]; exact hε1.le)
  have hw : Submission.Obl.br3_packet_preliminary_rate.apWeight γ b a - 2 * δ ≤
      Submission.Obl.br3_packet_preliminary_rate.apWeight γ b₁ a₁ := by
    unfold Submission.Obl.br3_packet_preliminary_rate.apWeight
    have h1 : b - δ ≤ b₁ := by
      show b - δ ≤ min b H
      rcases le_total b H with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have h2 : a - δ ≤ a₁ := by
      show a - δ ≤ min a H
      rcases le_total a H with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    nlinarith
  calc _ ≤ ((capAtoms V X cls U z w (ε ^ b₁) (ε ^ a₁)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := hc
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hℓpos)

/-- `ε^(log 2/ℓ) = 1/2`. -/
theorem rpow_log_two_div_ell {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ε ^ (Real.log 2 / Real.log (1 / ε)) = 1 / 2 := by
  have hℓ : 0 < Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hε hε1)
  rw [Real.rpow_def_of_pos hε]
  have : Real.log ε * (Real.log 2 / Real.log (1 / ε)) = -Real.log 2 := by
    rw [one_div, Real.log_inv] at hℓ ⊢
    have hne : Real.log ε ≠ 0 := (Real.log_neg hε hε1).ne
    field_simp
  rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- **Faithful classical bound in one localizer.** -/
theorem exists_local_classical_bound (htransport : PositiveTransport)
    (gamma kappa K tau D : ℝ) (hgamma : 0 < gamma) (hgamma1 : gamma < 1) (hkappa : 0 < kappa)
    (htau : 0 < tau) (htauK : tau ≤ K) (hD : 1 ≤ D) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ (Sl : PacketSystem) (h : ℝ),
      0 < Sl.ε → Sl.ε < min e0 1 → 0 ≤ Sl.t →
      tau ≤ ptDuration Sl → endDepth Sl - h + ptDuration Sl ≤ K → 0 ≤ endDepth Sl - h →
      ∀ {Ω' T : Type*} [Fintype Ω'] [Fintype T] [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']
        [MeasurableSpace T] [MeasurableSingletonClass T] {N : ℕ}
        (q : Ω' → ℝ), (∀ ω, 0 ≤ q ω) → ∑ ω, q ω = 1 →
      ∀ (Tv : Ω' → T) (Gv : Ω' → T × Fin N) (loc : T → Fin Sl.n) (cls : Finset (Fin Sl.n))
        (H gcap δ : ℝ),
      (∀ ω, 0 < q ω → lineCell Sl h (loc (Tv ω)) (Gv ω).2 =
        lineCell Sl h (loc (Gv ω).1) (Gv ω).2) →
      (∀ ω, 0 < q ω → Sl.boxCenter (Gv ω).2 ∈ Set.Icc (0 : ℝ) 1) →
      (∀ ω, 0 < q ω → loc (Tv ω) ∈ cls) →
      (∀ ω ω', 0 < q ω → 0 < q ω' → loc (Tv ω) = loc (Tv ω') → Tv ω = Tv ω') →
      (∀ ω, 0 < q ω → ‖Sl.V (loc (Tv ω))‖ ≤ D / 2 ∧ ‖Sl.X (loc (Tv ω))‖ ≤ D / 2) →
      0 ≤ H → 0 ≤ δ → endDepth Sl - h + ptDuration Sl ≤ H + δ →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ H →
        ((capAtoms Sl.V Sl.X cls U z w (Sl.ε ^ b) (Sl.ε ^ a)).card : ℝ) ≤
          Real.exp ((gcap - Submission.Obl.br3_packet_preliminary_rate.apWeight gamma b a) *
            Sl.ℓ)) →
      (∑ ω, q ω * apertureWeight gamma (endDepth Sl - h) (endDepth Sl - h)) +
          (conditional (tableMeasure q) Tv Gv +
            2 * conditional (tableMeasure q) (fun ω => (Gv ω).2) Tv) / Real.log (1 / Sl.ε) ≤
        (gcap + 2 * δ + Real.log 16 / Sl.ℓ) + gamma * ptDuration Sl + kappa := by
  classical
  obtain ⟨e0, he0, hloc⟩ := localizer_classical_bound
    htransport gamma kappa K tau D hgamma hgamma1 hkappa htau htauK hD
  refine ⟨e0, he0, ?_⟩
  intro Sl h hε heSmall ht0 hτ hLK hu Ω' T _ _ _ _ _ _ N q hq hqsum Tv Gv loc cls H gcap δ
    hcell hcenter hcls hinj hbd hH hδ hLH hcap
  have hε1 : Sl.ε < 1 := heSmall.trans_le (min_le_right _ _)
  have hℓ : 0 < Sl.ℓ := by
    show 0 < Real.log (1 / Sl.ε)
    rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hε hε1)
  set u := endDepth Sl - h with hudef
  set t' := ptDuration Sl with ht'def
  -- the data for positive transport
  let V : T → ℂ := fun t => lineV Sl.V (loc t)
  let A : T → ℂ := fun t => lineA Sl.V Sl.X (loc t)
  let cG : T × Fin N → Fin N := fun g => g.2
  let tval : Fin N → ℝ := fun c => Sl.boxCenter (c : ℤ)
  have htval : Function.Injective tval := by
    intro c c' hcc
    simp only [tval, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.boxCenter] at hcc
    have hN : (0 : ℝ) < 2 ^ Sl.nt := by positivity
    have : ((c : ℤ) : ℝ) = ((c' : ℤ) : ℝ) := by
      have := (div_left_inj' hN.ne').mp hcc
      linarith
    exact Fin.ext (by exact_mod_cast this)
  let zf : T × Fin N → ℂ := fun g => planeComplex (cellVelocity Sl h (lineCell Sl h (loc g.1) g.2))
  let wf : T × Fin N → ℂ := fun g => planeComplex (cellPosition Sl h (lineCell Sl h (loc g.1) g.2))
  have hmain := hloc Sl.ε hε heSmall t' (u + t') hτ (by linarith) hLK q hq hqsum Tv Gv cG tval
    htval V A (fun _ => u) (fun _ => u) (fun _ => 1) zf wf (gcap + 2 * δ + Real.log 16 / Sl.ℓ)
    (fun ω hω => by
      obtain ⟨hV, hX⟩ := hbd ω hω
      refine ⟨?_, ?_⟩
      · simp only [V, lineV, planeComplex_norm]; linarith
      · simp only [A, lineA, planeComplex_norm]
        calc ‖Sl.X (loc (Tv ω)) - (1 / 2 : ℝ) • Sl.V (loc (Tv ω))‖
            ≤ ‖Sl.X (loc (Tv ω))‖ + ‖(1 / 2 : ℝ) • Sl.V (loc (Tv ω))‖ := norm_sub_le _ _
          _ = ‖Sl.X (loc (Tv ω))‖ + (1 / 2) * ‖Sl.V (loc (Tv ω))‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          _ ≤ D := by linarith)
    (fun ω hω => ⟨hu, le_rfl, le_rfl, hcenter ω hω, by simp⟩)
    (fun ω ω' hω hω' hne => by
      have hk : ((Gv ω).2 : ℤ) ≠ ((Gv ω').2 : ℤ) := by
        intro hk; exact hne (Fin.ext (by exact_mod_cast hk))
      have hsep := half_rpow_le_abs_boxCenter_sub Sl hε hε1 ht0 hk
      have he : Sl.ε ^ t' = Sl.ε ^ Sl.t / 2 := by
        simp only [ht'def, ptDuration]
        rw [Real.rpow_add hε, show Sl.ℓ = Real.log (1 / Sl.ε) from rfl,
          rpow_log_two_div_ell hε hε1]
        ring
      rw [he]; exact hsep)
    (fun ω hω => by
      have hf := line_mem_faithful Sl hε h (loc (Tv ω)) (Gv ω).2
      rw [hcell ω hω] at hf
      exact hf)
    (fun b0 a0 hb0 hba0 ha0 r0 z0 w0 hr0 => by
      -- the support atoms map injectively into the class
      set S₁ := Finset.univ.filter (fun i => (∃ ω, 0 < q ω ∧ Tv ω = i) ∧
        InRectangle (V i) z0 r0 (Sl.ε ^ b0) (Sl.ε ^ a0) ∧
        InRectangle (A i) w0 r0 (Sl.ε ^ b0) (Sl.ε ^ a0)) with hS₁
      have hinjOn : Set.InjOn loc S₁ := by
        intro t ht t' ht' hlt
        obtain ⟨⟨ω, hω, rfl⟩, -⟩ := (Finset.mem_filter.mp ht).2
        obtain ⟨⟨ω', hω', rfl⟩, -⟩ := (Finset.mem_filter.mp ht').2
        exact hinj ω ω' hω hω' hlt
      have himage : S₁.image loc ⊆ cls.filter (fun i =>
          InRectangle (lineV Sl.V i) z0 r0 (Sl.ε ^ b0) (Sl.ε ^ a0) ∧
          InRectangle (lineA Sl.V Sl.X i) w0 r0 (Sl.ε ^ b0) (Sl.ε ^ a0)) := by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨⟨ω, hω, rfl⟩, hrect⟩ := (Finset.mem_filter.mp ht).2
        exact Finset.mem_filter.mpr ⟨hcls ω hω, hrect⟩
      have hcard : (S₁.card : ℝ) ≤ ((cls.filter (fun i =>
          InRectangle (lineV Sl.V i) z0 r0 (Sl.ε ^ b0) (Sl.ε ^ a0) ∧
          InRectangle (lineA Sl.V Sl.X i) w0 r0 (Sl.ε ^ b0) (Sl.ε ^ a0))).card : ℝ) := by
        rw [← Finset.card_image_of_injOn hinjOn]
        exact_mod_cast Finset.card_le_card himage
      have hpos : ∀ x : ℝ, 0 < Sl.ε ^ x := fun x => Real.rpow_pos_of_pos hε x
      have hK := card_lineCap_le Sl.V Sl.X cls cls (subset_refl _) (hpos b0) (hpos a0)
        (K := Real.exp ((gcap + 2 * δ -
          Submission.Obl.br3_packet_preliminary_rate.apWeight gamma b0 a0) * Sl.ℓ))
        (fun U z w => card_capAtoms_clip_le Sl.V Sl.X cls hε hε1 rfl hgamma.le hgamma1.le hδ
          hcap U z w hb0 hba0 (by linarith) hH) r0 hr0 z0 w0
      refine hcard.trans (hK.trans (le_of_eq ?_))
      rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 / Sl.ε)]
      have hℓdef : Sl.ℓ = Real.log (1 / Sl.ε) := rfl
      have key : Real.log (1 / Sl.ε) * (gcap + 2 * δ + Real.log 16 / Sl.ℓ -
          apertureWeight gamma b0 a0) = Real.log 16 + (gcap + 2 * δ -
            Submission.Obl.br3_packet_preliminary_rate.apWeight gamma b0 a0) * Sl.ℓ := by
        rw [← hℓdef]
        unfold Submission.Obl.br3_packet_preliminary_rate.apWeight apertureWeight
        field_simp
        ring
      rw [key, Real.exp_add, Real.exp_log (by norm_num)])
  simpa only [cG] using hmain

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
