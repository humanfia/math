import Submission.Obl.br3_forced_root_gap_rate_improvement.Alignment.Entropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Attainable
import Submission.Lib.BR3PacketFinite.InformationRepayment

/-!
# The incoming credit as conditional information (paper (11.credit-information))

The incoming fine label `W_f` is the bin, at mesh `w`, of the normal component of the
site velocity along the unit frame of the incoming key `P_f`.  Given the current aperture
`D` and the key, this component is known up to the normal width of `D` plus the
frame-change error (the incoming angle times the key's velocity diameter); given the
candidate atom and the key, it is known up to the candidate's velocity error.  With lists
of keys given the observation `Z = (F_T, J)` and of observations given the key, the
pointwise incoming credit becomes conditional information:

  `(k - α) ℓ - log n_Z - log (n_P · bins_D) - log (n_P · bins_T) ≤ I(T ; D | Z)`

(`credit_information_of_geometry`), through the accepted
`incoming_information_of_credit`.  No entropy premise is assumed: every list is built
here from the geometry.

Frames are unit complex numbers and normals are taken modulo sign, as in the paper.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

/-! ## Normal components in nearby frames -/

/-- The sign of the real part of a frame ratio. -/
noncomputable def frameSign (q : ℂ) : ℝ := if 0 ≤ q.re then 1 else -1

theorem abs_frameSign (q : ℂ) : |frameSign q| = 1 := by
  unfold frameSign; split_ifs <;> simp

/-- A unit complex number is within twice its imaginary part of its sign. -/
theorem norm_sub_frameSign_le {q : ℂ} (hq : ‖q‖ = 1) :
    ‖q - (frameSign q : ℂ)‖ ≤ 2 * |q.im| := by
  have hn : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hq, one_pow]
  have him : |q.im| ≤ 1 := by rw [← hq]; exact Complex.abs_im_le_norm q
  have hsq : |q.im| * |q.im| = q.im * q.im := abs_mul_abs_self _
  have hre : |q.re - frameSign q| ≤ |q.im| := by
    unfold frameSign
    split_ifs with h
    · have h1 : q.re ≤ 1 := by nlinarith
      rw [abs_of_nonpos (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) h, mul_nonneg (abs_nonneg q.im)
        (sub_nonneg.mpr him)]
    · push Not at h
      have h1 : -1 ≤ q.re := by nlinarith
      rw [abs_of_nonneg (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q.re + 1) (by linarith : (0 : ℝ) ≤ -q.re),
        mul_nonneg (abs_nonneg q.im) (sub_nonneg.mpr him)]
  calc ‖q - (frameSign q : ℂ)‖ ≤ |(q - (frameSign q : ℂ)).re| + |(q - (frameSign q : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |q.re - frameSign q| + |q.im| := by
        rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    _ ≤ 2 * |q.im| := by linarith

/-- The predicted normal component along `r'` of a velocity in an aperture of frame `r`
and center `z`, from a reference velocity `c` of the key. -/
noncomputable def binCenter (c z r r' : ℂ) : ℝ :=
  (c * r').im - frameSign (r / r') * ((c - z) * r).im

/-- **Frame change.** A velocity within `R` of the reference `c`, in the normal strip of
half-width `A` of an aperture whose unit normal is within angle `θ` of the unit frame `r'`
(modulo sign), has its normal component along `r'` within `A + 2Rθ` of `binCenter`. -/
theorem abs_normal_sub_binCenter_le {v c z r r' : ℂ} {A R θ : ℝ} (hr : ‖r‖ = 1)
    (hr' : ‖r'‖ = 1) (hA : |((v - z) * r).im| ≤ A) (hR : ‖v - c‖ ≤ R)
    (hθ : |(r / r').im| ≤ θ) :
    |(v * r').im - binCenter c z r r'| ≤ A + 2 * R * θ := by
  set q := r / r' with hqdef
  have hr'0 : r' ≠ 0 := by
    intro h; rw [h, norm_zero] at hr'; exact zero_ne_one hr'
  have hq : ‖q‖ = 1 := by rw [hqdef, norm_div, hr, hr', div_one]
  have hqq : q * (starRingEnd ℂ) q = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hq]; norm_num
  have hr'eq : r' = r * (starRingEnd ℂ) q := by
    have h1 : r = q * r' := by rw [hqdef]; field_simp
    rw [h1, mul_comm q r', mul_assoc, hqq, mul_one]
  set s := frameSign q with hs
  have hdec : v * r' = c * r' + (s : ℂ) * ((v - z) * r) - (s : ℂ) * ((c - z) * r) +
      (v - c) * r * ((starRingEnd ℂ) q - (s : ℂ)) := by
    rw [hr'eq]; ring
  have him : (v * r').im - binCenter c z r r' =
      s * ((v - z) * r).im + ((v - c) * r * ((starRingEnd ℂ) q - (s : ℂ))).im := by
    rw [hdec]
    unfold binCenter
    rw [← hqdef, ← hs]
    simp only [Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul]
    ring
  have hconj : (starRingEnd ℂ) q - (s : ℂ) = (starRingEnd ℂ) (q - (s : ℂ)) := by
    rw [map_sub, Complex.conj_ofReal]
  have herr : |((v - c) * r * ((starRingEnd ℂ) q - (s : ℂ))).im| ≤ 2 * R * θ := by
    calc |((v - c) * r * ((starRingEnd ℂ) q - (s : ℂ))).im|
        ≤ ‖(v - c) * r * ((starRingEnd ℂ) q - (s : ℂ))‖ := Complex.abs_im_le_norm _
      _ = ‖v - c‖ * ‖q - (s : ℂ)‖ := by
          rw [norm_mul, norm_mul, hr, mul_one, hconj, Complex.norm_conj]
      _ ≤ R * (2 * θ) := by
          apply mul_le_mul hR _ (norm_nonneg _) ((norm_nonneg _).trans hR)
          exact (norm_sub_frameSign_le hq).trans (by linarith)
      _ = 2 * R * θ := by ring
  rw [him]
  calc |s * ((v - z) * r).im + ((v - c) * r * ((starRingEnd ℂ) q - (s : ℂ))).im|
      ≤ |s * ((v - z) * r).im| + |((v - c) * r * ((starRingEnd ℂ) q - (s : ℂ))).im| :=
        abs_add_le _ _
    _ ≤ A + 2 * R * θ := by
        rw [abs_mul, hs, abs_frameSign, one_mul]
        linarith

/-! ## Bins -/

theorem floor_div_mem_Icc {x m E w : ℝ} (hw : 0 < w) (h : |x - m| ≤ E) :
    ⌊x / w⌋ ∈ Finset.Icc ⌊(m - E) / w⌋ ⌊(m + E) / w⌋ := by
  have h' := abs_le.mp h
  rw [Finset.mem_Icc]
  constructor <;> apply Int.floor_mono <;> apply div_le_div_of_nonneg_right _ hw.le <;>
    linarith

theorem card_Icc_floor_le {m E w : ℝ} (hw : 0 < w) (hE : 0 ≤ E) :
    (Finset.Icc ⌊(m - E) / w⌋ ⌊(m + E) / w⌋).card ≤ ⌊2 * E / w⌋₊ + 2 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le ((m + E) / w)
  have h2 := Int.lt_floor_add_one ((m - E) / w)
  have h3 : (m + E) / w - (m - E) / w = 2 * E / w := by ring
  have h4 : ((⌊(m + E) / w⌋ - ⌊(m - E) / w⌋ - 1 : ℤ) : ℝ) ≤ 2 * E / w := by
    push_cast; linarith
  have h5 : ⌊(m + E) / w⌋ - ⌊(m - E) / w⌋ - 1 ≤ ⌊2 * E / w⌋ := Int.le_floor.mpr h4
  have h6 : (⌊2 * E / w⌋₊ : ℤ) = ⌊2 * E / w⌋ := Int.natCast_floor_eq_floor (by positivity)
  omega

/-! ## The credit information from geometry -/

section Information

variable {Ω K Z D X : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] [DecidableEq K]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **The incoming credit information (paper (11.credit-information)).** On a finite law
with candidate atoms `T`, apertures `Dl`, observations `Zl` (the faithful label and the
localizer) and incoming keys `Pf`: if the normal bins `⌊(vel · frame Pf).im / w⌋` carry the
pointwise credit `ε^(k - α)` given the key, the observation lies in a list of `n_Z` values
given the key and the key in a list of `n_P` values given the observation, the velocity
lies within `R` of the key's reference, within the normal strip of half-width `A` of the
aperture, whose unit normal is within `θ` of the key's frame (modulo sign), and within
`R'` of the candidate's velocity, then
`(k - α) ℓ - log n_Z - log (n_P (⌊2(A + 2Rθ)/w⌋ + 2)) - log (n_P (⌊2R'/w⌋ + 2)) ≤ I(T; D | Z)`.
-/
theorem credit_information_of_geometry (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (T : Ω → X) (Dl : Ω → D) (Zl : Ω → Z) (Pf : Ω → K)
    (vel : Ω → ℂ) (frame center : K → ℂ) (frameD zD : D → ℂ) (velT : X → ℂ)
    {ε w k α A R θ R' : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hw : 0 < w)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hR' : 0 ≤ R')
    (hcredit : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (⌊(vel v * frame (Pf v)).im / w⌋, Pf v))
          (⌊(vel ω * frame (Pf ω)).im / w⌋, Pf ω) ≤
        ε ^ (k - α) * fiberMass p Pf (Pf ω))
    (listZ : K → Finset Z) {nZ : ℕ} (hnZ : 0 < nZ)
    (hZ : ∀ ω, 0 < p ω → Zl ω ∈ listZ (Pf ω)) (hZcard : ∀ κ, (listZ κ).card ≤ nZ)
    (listP : Z → Finset K) {nP : ℕ} (hnP : 0 < nP)
    (hP : ∀ ω, 0 < p ω → Pf ω ∈ listP (Zl ω)) (hPcard : ∀ z, (listP z).card ≤ nP)
    (hframe : ∀ κ, ‖frame κ‖ = 1) (hframeD : ∀ d, ‖frameD d‖ = 1)
    (hcell : ∀ ω, 0 < p ω → ‖vel ω - center (Pf ω)‖ ≤ R)
    (hangle : ∀ ω, 0 < p ω → |(frameD (Dl ω) / frame (Pf ω)).im| ≤ θ)
    (hnormal : ∀ ω, 0 < p ω → |((vel ω - zD (Dl ω)) * frameD (Dl ω)).im| ≤ A)
    (hcand : ∀ ω, 0 < p ω → ‖vel ω - velT (T ω)‖ ≤ R') :
    (k - α) * Real.log (1 / ε) - Real.log nZ -
        Real.log ((nP * (⌊2 * (A + 2 * R * θ) / w⌋₊ + 2) : ℕ) : ℝ) -
        Real.log ((nP * (⌊2 * R' / w⌋₊ + 2) : ℕ) : ℝ) ≤
      information (tableMeasure p) T Dl Zl := by
  classical
  have hprob := tableMeasure_probability p hp hpsum
  obtain ⟨ω₀, -, hω₀⟩ : ∃ ω ∈ Finset.univ, 0 < p ω := by
    by_contra hcon
    push Not at hcon
    have : (∑ ω, p ω) ≤ 0 := Finset.sum_nonpos (fun ω hω => hcon ω hω)
    linarith
  have : Nonempty Z := ⟨Zl ω₀⟩
  -- the fine label on its finite range
  let bin : Ω → ℤ := fun v => ⌊(vel v * frame (Pf v)).im / w⌋
  let Fset := Finset.univ.image bin
  let Wf : Ω → Fset := fun v => ⟨bin v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  have : Nonempty Fset := ⟨Wf ω₀⟩
  -- (credit) `H(W_f | P_f) ≥ (k - α) ℓ`
  have hcred : (k - α) * Real.log (1 / ε) ≤ conditional (tableMeasure p) Wf Pf := by
    have h := conditional_ge_of_fiber_bound p hp hpsum Wf Pf
      (Real.rpow_pos_of_pos hε (k - α)) (by
        intro ω hω
        have hfib : fiberMass p (fun v => (Wf v, Pf v)) (Wf ω, Pf ω) =
            fiberMass p (fun v => (bin v, Pf v)) (bin ω, Pf ω) := by
          unfold fiberMass
          apply Finset.sum_congr rfl
          intro v _
          have : ((Wf v, Pf v) = (Wf ω, Pf ω)) ↔ ((bin v, Pf v) = (bin ω, Pf ω)) := by
            simp only [Prod.mk.injEq, Wf, Subtype.mk.injEq]
          by_cases hv : (bin v, Pf v) = (bin ω, Pf ω)
          · rw [if_pos (this.mpr hv), if_pos hv]
          · rw [if_neg (fun h => hv (this.mp h)), if_neg hv]
        rw [hfib]
        exact hcredit ω hω)
    rw [Real.log_rpow hε, one_div, Real.log_inv] at *
    linarith
  -- (coarse) `H(Z | P_f) ≤ log n_Z`
  have hcoarse := Alignment.conditional_le_log_of_support p hp hpsum Zl Pf listZ hnZ hZ hZcard
  -- (prediction from the aperture)
  set E := A + 2 * R * θ with hE
  have hE0 : 0 ≤ E := by positivity
  let listD : D × Z → Finset Fset := fun dz => Finset.univ.filter fun b =>
    b.1 ∈ (listP dz.2).biUnion fun κ =>
      Finset.Icc ⌊(binCenter (center κ) (zD dz.1) (frameD dz.1) (frame κ) - E) / w⌋
        ⌊(binCenter (center κ) (zD dz.1) (frameD dz.1) (frame κ) + E) / w⌋
  have hpredD : conditional (tableMeasure p) Wf (fun ω => (Dl ω, Zl ω)) ≤
      Real.log ((nP * (⌊2 * E / w⌋₊ + 2) : ℕ) : ℝ) := by
    apply Alignment.conditional_le_log_of_support p hp hpsum Wf _ listD
      (Nat.mul_pos hnP (by omega))
    · intro ω hω
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨Pf ω, hP ω hω, ?_⟩⟩
      exact floor_div_mem_Icc hw (abs_normal_sub_binCenter_le (hframeD _) (hframe _)
        (hnormal ω hω) (hcell ω hω) (hangle ω hω))
    · intro dz
      calc (listD dz).card ≤ ((listP dz.2).biUnion fun κ =>
            Finset.Icc ⌊(binCenter (center κ) (zD dz.1) (frameD dz.1) (frame κ) - E) / w⌋
              ⌊(binCenter (center κ) (zD dz.1) (frameD dz.1) (frame κ) + E) / w⌋).card := by
            apply Finset.card_le_card_of_injOn Subtype.val
            · intro b hb; exact (Finset.mem_filter.mp hb).2
            · intro b _ b' _ hbb; exact Subtype.ext hbb
        _ ≤ nP * (⌊2 * E / w⌋₊ + 2) := by
            apply (Finset.card_biUnion_le_card_mul _ _ _ (fun κ _ => card_Icc_floor_le hw hE0)).trans
            exact Nat.mul_le_mul_right _ (hPcard _)
  -- (prediction from the candidate)
  let listT : X × Z → Finset Fset := fun xz => Finset.univ.filter fun b =>
    b.1 ∈ (listP xz.2).biUnion fun κ =>
      Finset.Icc ⌊((velT xz.1 * frame κ).im - R') / w⌋ ⌊((velT xz.1 * frame κ).im + R') / w⌋
  have hpredT : conditional (tableMeasure p) Wf (fun ω => (T ω, Zl ω)) ≤
      Real.log ((nP * (⌊2 * R' / w⌋₊ + 2) : ℕ) : ℝ) := by
    apply Alignment.conditional_le_log_of_support p hp hpsum Wf _ listT
      (Nat.mul_pos hnP (by omega))
    · intro ω hω
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨Pf ω, hP ω hω, ?_⟩⟩
      apply floor_div_mem_Icc hw
      have h1 : (vel ω * frame (Pf ω)).im - (velT (T ω) * frame (Pf ω)).im =
          ((vel ω - velT (T ω)) * frame (Pf ω)).im := by
        rw [sub_mul, Complex.sub_im]
      rw [h1]
      calc |((vel ω - velT (T ω)) * frame (Pf ω)).im|
          ≤ ‖(vel ω - velT (T ω)) * frame (Pf ω)‖ := Complex.abs_im_le_norm _
        _ = ‖vel ω - velT (T ω)‖ := by rw [norm_mul, hframe, mul_one]
        _ ≤ R' := hcand ω hω
    · intro xz
      calc (listT xz).card ≤ ((listP xz.2).biUnion fun κ =>
            Finset.Icc ⌊((velT xz.1 * frame κ).im - R') / w⌋
              ⌊((velT xz.1 * frame κ).im + R') / w⌋).card := by
            apply Finset.card_le_card_of_injOn Subtype.val
            · intro b hb; exact (Finset.mem_filter.mp hb).2
            · intro b _ b' _ hbb; exact Subtype.ext hbb
        _ ≤ nP * (⌊2 * R' / w⌋₊ + 2) := by
            apply (Finset.card_biUnion_le_card_mul _ _ _ (fun κ _ => card_Icc_floor_le hw hR')).trans
            exact Nat.mul_le_mul_right _ (hPcard _)
  have h := incoming_information_of_credit (tableMeasure p) (X := T) (D := Dl) (Z := Zl)
    (P₀ := Pf) (W₀ := Wf) Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete (k := (k - α) * Real.log (1 / ε)) (α := 0)
    (by simpa using hcred) hcoarse hpredD hpredT
  linarith

end Information

/-! ## The chain state: buffered keys, augmented laws -/

/-- The corner of the velocity cell of a translated grid label (velocity width `wv`). -/
noncomputable def keyVelocity (wv : ℝ) (j : Fin 16) (g : ℝ × (Fin 4 → ℤ)) : ℂ :=
  ⟨((g.2 0 : ℝ) + (j : ℕ) / 16) * wv, ((g.2 1 : ℝ) + (j : ℕ) / 16) * wv⟩

theorem abs_sub_floor_cell_le {x wv : ℝ} (hw : 0 < wv) (o : ℝ) :
    |x - ((⌊x / wv - o⌋ : ℝ) + o) * wv| ≤ wv := by
  have h1 := Int.floor_le (x / wv - o)
  have h2 := Int.lt_floor_add_one (x / wv - o)
  have h3 : x = (x / wv) * wv := by field_simp
  rw [abs_le]
  constructor <;> nlinarith

/-- A site velocity is within `128 C ε^u` of the reference velocity of its buffered key. -/
theorem norm_sub_keyVelocity_le {S : PacketSystem} {C r u : ℝ} (hC : 0 < C) (hε : 0 < S.ε)
    (j : Fin 16) (c : ℝ) (W Y : E2) :
    ‖planeComplex W - keyVelocity (64 * (C * S.ε ^ u)) j
      (PacketSystem.bufferedKey S C r u j c W Y)‖ ≤ 128 * C * S.ε ^ u := by
  set wv := 64 * (C * S.ε ^ u) with hwv
  have hw : 0 < wv := by positivity
  have h0 := abs_sub_floor_cell_le (x := (planeComplex W).re) hw ((j : ℕ) / 16)
  have h1 := abs_sub_floor_cell_le (x := (planeComplex W).im) hw ((j : ℕ) / 16)
  have e0 : (planeComplex W - keyVelocity wv j (PacketSystem.bufferedKey S C r u j c W Y)).re =
      (planeComplex W).re - ((⌊(planeComplex W).re / wv - (j : ℕ) / 16⌋ : ℝ) + (j : ℕ) / 16) * wv := by
    rw [Complex.sub_re]
    rfl
  have e1 : (planeComplex W - keyVelocity wv j (PacketSystem.bufferedKey S C r u j c W Y)).im =
      (planeComplex W).im - ((⌊(planeComplex W).im / wv - (j : ℕ) / 16⌋ : ℝ) + (j : ℕ) / 16) * wv := by
    rw [Complex.sub_im]
    rfl
  calc ‖planeComplex W - keyVelocity wv j (PacketSystem.bufferedKey S C r u j c W Y)‖
      ≤ |(planeComplex W - keyVelocity wv j (PacketSystem.bufferedKey S C r u j c W Y)).re| +
        |(planeComplex W - keyVelocity wv j (PacketSystem.bufferedKey S C r u j c W Y)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ wv + wv := by rw [e0, e1]; exact add_le_add h0 h1
    _ = 128 * C * S.ε ^ u := by rw [hwv]; ring

/-- Fiber masses are unchanged by an injective relabeling. -/
theorem fiberMass_comp_injective {Ω S S' : Type*} [Fintype Ω] (p : Ω → ℝ) (f : Ω → S)
    (e : S → S') (he : Function.Injective e) (a : S) :
    fiberMass p (fun ω => e (f ω)) (e a) = fiberMass p f a := by
  classical
  unfold fiberMass
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : f ω = a
  · rw [if_pos (congrArg e h), if_pos h]
  · rw [if_neg (fun h' => h (he h')), if_neg h]

/-- Fiber masses of functions of the projection are those of the projected law. -/
theorem fiberMass_comp_marginal {Ω Ω' S : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω]
    (p : Ω → ℝ) (p' : Ω' → ℝ) (π : Ω' → Ω)
    (hmarg : ∀ ω, p ω = ∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = ω), p' ω')
    (f : Ω → S) (a : S) :
    fiberMass p' (fun ω' => f (π ω')) a = fiberMass p f a := by
  classical
  unfold fiberMass
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro ω _
  rw [hmarg ω]
  by_cases h : f ω = a
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro ω' hω'
    have hπ : π ω' = ω := (Finset.mem_filter.mp hω').2
    have h' : f (π ω') = a := hπ ▸ h
    exact if_pos h'
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro ω' hω'
    have hπ : π ω' = ω := (Finset.mem_filter.mp hω').2
    have h' : ¬ f (π ω') = a := hπ ▸ h
    exact if_neg h'

theorem pos_of_marginal {Ω Ω' : Type*} [Fintype Ω'] [DecidableEq Ω] {p : Ω → ℝ}
    {p' : Ω' → ℝ} (hp' : ∀ ω', 0 ≤ p' ω') {π : Ω' → Ω}
    (hmarg : ∀ ω, p ω = ∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = ω), p' ω')
    {ω' : Ω'} (h : 0 < p' ω') : 0 < p (π ω') := by
  rw [hmarg]
  exact lt_of_lt_of_le h (Finset.single_le_sum (fun i _ => hp' i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))

/-- **The credit information of a chain state.** Let the current test carry geometric
credit (buffered keys at depth `u - h`, frames, incoming angle `C ε^h`, pointwise credit
`ε^(k - η)`), with every support aperture of normal depth at least `u - s`. On any finite
augmented law `p'` whose projection to the state's samples is the state's law, with
candidate atoms within `R' ε^u` of the site velocity and an observation `Z` listed by the
key (`n_Z` values) and listing the key (`n_P` values),
`(k - η) ℓ - log n_Z - log (n_P (2ε^(-s) + 512C² + 2)) - log (n_P (2R' + 2)) ≤ I(T; D | Z)`. -/
theorem credit_information_of_state {Tst : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hT : Tst.Valid B γ) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (x : ExtendedLaw Tst.system Tst.aperture Ω) (j : Fin 16) {Key : Type} [DecidableEq Key]
    (key : Ω → Key) (keyGeo : Key → ℝ × (Fin 4 → ℤ)) (frame : Key → ℂ) {k η h C s : ℝ}
    (hC : 0 < C)
    (hframe : ∀ κ, ‖frame κ‖ = 1)
    (hgeo : ∀ ω, 0 < x.probability ω →
      keyGeo (key ω) = PacketSystem.bufferedKey Tst.system C Tst.system.t
        ((Tst.system.HP - Tst.system.t) / 2 - h) j (Tst.system.c (x.site ω))
        (Tst.system.W (x.site ω)) (Tst.system.Y (x.site ω)))
    (hangle : ∀ ω, 0 < x.probability ω →
      |(apertureFrame (Tst.aperture (x.label ω)) / frame (key ω)).im| ≤
        C * Tst.system.ε ^ h)
    (hpoint : ∀ ω, 0 < x.probability ω →
      fiberMass x.probability
          (fun v => (normalBin (frame (key v))
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
              (Tst.system.W (x.site v)), key v))
          (normalBin (frame (key ω))
              (Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
              (Tst.system.W (x.site ω)), key ω) ≤
        Tst.system.ε ^ (k - η) * fiberMass x.probability key (key ω))
    (hdepth : ∀ ω, 0 < x.probability ω →
      (Tst.system.HP - Tst.system.t) / 2 - s ≤ (Tst.aperture (x.label ω)).a)
    {Ω' X Z : Type} [Fintype Ω'] [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (p' : Ω' → ℝ) (hp' : ∀ ω', 0 ≤ p' ω') (π : Ω' → Ω)
    (hmarg : ∀ ω, x.probability ω =
      ∑ ω' ∈ Finset.univ.filter (fun ω' => π ω' = ω), p' ω')
    (Tc : Ω' → X) (velT : X → ℂ) {R' : ℝ} (hR' : 0 ≤ R')
    (hcand : ∀ ω', 0 < p' ω' →
      ‖planeComplex (Tst.system.W (x.site (π ω'))) - velT (Tc ω')‖ ≤
        R' * Tst.system.ε ^ ((Tst.system.HP - Tst.system.t) / 2))
    (Zl : Ω' → Z) (listZ : Key → Finset Z) {nZ : ℕ} (hnZ : 0 < nZ)
    (hZ : ∀ ω', 0 < p' ω' → Zl ω' ∈ listZ (key (π ω')))
    (hZcard : ∀ κ, (listZ κ).card ≤ nZ)
    (listP : Z → Finset Key) {nP : ℕ} (hnP : 0 < nP)
    (hP : ∀ ω', 0 < p' ω' → key (π ω') ∈ listP (Zl ω'))
    (hPcard : ∀ z, (listP z).card ≤ nP) :
    (k - η) * Real.log (1 / Tst.system.ε) - Real.log nZ -
        Real.log (nP * (2 * Tst.system.ε ^ (-s) + 512 * C ^ 2 + 2)) -
        Real.log (nP * (2 * R' + 2)) ≤
      information (tableMeasure p') Tc (fun ω' => x.label (π ω')) Zl := by
  classical
  have hS := hT.1
  have hε : 0 < Tst.system.ε := hS.1
  have hε1 : Tst.system.ε < 1 := hS.2.1
  set u := (Tst.system.HP - Tst.system.t) / 2 with hu
  have hp'sum : ∑ ω', p' ω' = 1 := by
    rw [← x.total, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := π) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl (fun ω _ => (hmarg ω).symm)
  -- keys on their finite range
  let Kset := Finset.univ.image key
  let _ : MeasurableSpace Kset := ⊤
  have : MeasurableSingletonClass Kset := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let kf : Ω → Kset := fun ω => ⟨key ω, Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩
  let Pf : Ω' → Kset := fun ω' => kf (π ω')
  let listP' : Z → Finset Kset := fun z => Finset.univ.filter fun κ => κ.1 ∈ listP z
  have hP'card : ∀ z, (listP' z).card ≤ nP := by
    intro z
    refine le_trans ?_ (hPcard z)
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro κ hκ; exact (Finset.mem_filter.mp hκ).2
    · intro κ _ κ' _ h; exact Subtype.ext h
  have hpos : ∀ ω', 0 < p' ω' → 0 < x.probability (π ω') := fun ω' h =>
    pos_of_marginal hp' hmarg h
  have hmain := credit_information_of_geometry p' hp' hp'sum Tc (fun ω' => x.label (π ω')) Zl Pf
    (fun ω' => planeComplex (Tst.system.W (x.site (π ω')))) (fun κ => frame κ.1)
    (fun κ => keyVelocity (64 * (C * Tst.system.ε ^ (u - h))) j (keyGeo κ.1))
    (fun d => apertureFrame (Tst.aperture d)) (fun d => planeComplex (Tst.aperture d).z) velT
    (ε := Tst.system.ε) (w := Tst.system.ε ^ u) (k := k) (α := η) (A := Tst.system.ε ^ (u - s))
    (R := 128 * C * Tst.system.ε ^ (u - h)) (θ := C * Tst.system.ε ^ h) (R' := R' * Tst.system.ε ^ u)
    hε hε1 (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hε _).le (by positivity)
    (by positivity) (by positivity)
    (by
      intro ω' hω'
      have e1 := fiberMass_comp_marginal x.probability p' π hmarg
        (fun ω => (⌊(planeComplex (Tst.system.W (x.site ω)) * frame (key ω)).im / Tst.system.ε ^ u⌋, kf ω))
        (⌊(planeComplex (Tst.system.W (x.site (π ω'))) * frame (key (π ω'))).im / Tst.system.ε ^ u⌋, kf (π ω'))
      have e2 := fiberMass_comp_marginal x.probability p' π hmarg kf (kf (π ω'))
      have e3 := fiberMass_comp_injective x.probability
        (fun ω => (⌊(planeComplex (Tst.system.W (x.site ω)) * frame (key ω)).im / Tst.system.ε ^ u⌋, kf ω))
        (fun q : ℤ × Kset => (q.1, q.2.1))
        (by
          intro a b hab
          simp only [Prod.mk.injEq] at hab
          exact Prod.ext hab.1 (Subtype.ext hab.2))
        (⌊(planeComplex (Tst.system.W (x.site (π ω'))) * frame (key (π ω'))).im / Tst.system.ε ^ u⌋, kf (π ω'))
      have e4 := fiberMass_comp_injective x.probability kf (fun q : Kset => q.1)
        (fun a b hab => Subtype.ext hab) (kf (π ω'))
      change fiberMass p' (fun v => (⌊(planeComplex (Tst.system.W (x.site (π v))) *
          frame (key (π v))).im / Tst.system.ε ^ u⌋, kf (π v)))
          (⌊(planeComplex (Tst.system.W (x.site (π ω'))) * frame (key (π ω'))).im / Tst.system.ε ^ u⌋,
            kf (π ω')) ≤ Tst.system.ε ^ (k - η) * fiberMass p' (fun v => kf (π v)) (kf (π ω'))
      rw [e1, e2, ← e3, ← e4]
      exact hpoint (π ω') (hpos ω' hω'))
    (fun κ => listZ κ.1) hnZ (fun ω' hω' => hZ ω' hω') (fun κ => hZcard κ.1)
    listP' hnP (fun ω' hω' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP ω' hω'⟩) hP'card
    (fun κ => hframe κ.1) (fun d => apertureFrame_norm _)
    (by
      intro ω' hω'
      change ‖planeComplex (Tst.system.W (x.site (π ω'))) -
        keyVelocity (64 * (C * Tst.system.ε ^ (u - h))) j (keyGeo (key (π ω')))‖ ≤ _
      rw [hgeo (π ω') (hpos ω' hω')]
      exact norm_sub_keyVelocity_le hC hε j _ _ _)
    (fun ω' hω' => hangle (π ω') (hpos ω' hω'))
    (by
      intro ω' hω'
      have hsupp := x.support (π ω') (hpos ω' hω')
      have hrect := ((apertureFrame_rectangle _ _ _ _ _).mp hsupp.2.1.2.1).2
      refine hrect.trans ?_
      exact Real.rpow_le_rpow_of_exponent_ge hε hε1.le (hdepth (π ω') (hpos ω' hω')))
    (fun ω' hω' => hcand ω' hω')
  -- the bin counts
  have hw : 0 < Tst.system.ε ^ u := Real.rpow_pos_of_pos hε _
  have hb1 : 2 * (Tst.system.ε ^ (u - s) + 2 * (128 * C * Tst.system.ε ^ (u - h)) * (C * Tst.system.ε ^ h)) / Tst.system.ε ^ u =
      2 * Tst.system.ε ^ (-s) + 512 * C ^ 2 := by
    have e1 : Tst.system.ε ^ (u - s) = Tst.system.ε ^ (-s) * Tst.system.ε ^ u := by
      rw [← Real.rpow_add hε]; congr 1; ring
    have e2 : Tst.system.ε ^ (u - h) * Tst.system.ε ^ h = Tst.system.ε ^ u := by
      rw [← Real.rpow_add hε]; congr 1; ring
    field_simp
    rw [e1]
    linear_combination (2 * 2 * 128 * C ^ 2) * e2
  have hb2 : 2 * (R' * Tst.system.ε ^ u) / Tst.system.ε ^ u = 2 * R' := by field_simp
  rw [hb1, hb2] at hmain
  have hpos1 : (0 : ℝ) < 2 * Tst.system.ε ^ (-s) + 512 * C ^ 2 := by positivity
  have hl1 : Real.log (((nP * (⌊2 * Tst.system.ε ^ (-s) + 512 * C ^ 2⌋₊ + 2) : ℕ) : ℝ)) ≤
      Real.log (nP * (2 * Tst.system.ε ^ (-s) + 512 * C ^ 2 + 2)) := by
    apply Real.log_le_log (by positivity)
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Nat.floor_le hpos1.le]
  have hl2 : Real.log (((nP * (⌊2 * R'⌋₊ + 2) : ℕ) : ℝ)) ≤ Real.log (nP * (2 * R' + 2)) := by
    apply Real.log_le_log (by positivity)
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * R')]
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
