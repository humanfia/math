module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionSpectra
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PhaseModeEstimate
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.WeightedGeometricSum
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Sequences

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionFourierComparison.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter
open Filter Finset
open scoped BigOperators Topology

namespace Erdos197

@[expose]
noncomputable def phaseTestAverage {modulus : ℕ} [NeZero modulus]
    (scale : ℝ) (frequency : PhaseProduct) (weight : ZMod modulus → ℂ)
    (character : ℕ →₀ ℤ) (drift : ℝ) : ℂ :=
  (modulus : ℂ)⁻¹ * ∑ entry : ZMod modulus, weight entry *
    phaseFourierTest character drift (phaseSample scale frequency (entry.val : ℤ))

theorem phaseTestAverage_eq_normalizedDft {modulus : ℕ} [NeZero modulus]
    {scale : ℝ} {frequency : PhaseProduct} (weight : ZMod modulus → ℂ)
    {character : ℕ →₀ ℤ} {drift : ℝ} {mode : ZMod modulus}
    (hmode : ZMod.toAddCircle mode = phaseCharacter character frequency +
      ((drift / scale : ℝ) : AddCircle (1 : ℝ))) :
    phaseTestAverage scale frequency weight character drift = ZMod.normalizedDft weight mode := by
  rw [phaseTestAverage, ZMod.normalizedDft, ZMod.dft_apply]
  congr 1
  refine sum_congr rfl fun entry _ ↦ ?_
  rw [smul_eq_mul, mul_comm]
  have h := stdAddChar_eq_phaseFourierTest hmode (entry.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [h]

private theorem exists_uniform_phaseFourierTest_sub_le {bound error radius : ℝ}
    (herror : 0 < error) (character : ℕ →₀ ℤ) :
    ∃ distance > (0 : ℝ), ∀ {first second : ℝ}, |first| ≤ radius → |second| ≤ radius →
      dist first second < distance → ∀ point : ℝ × PhaseProduct, point.1 ∈ Set.Icc 0 bound →
        ‖phaseFourierTest character first point - phaseFourierTest character second point‖ ≤
          error := by
  let test (point : ℝ × ℝ) := (AddCircle.toCircle
    (-((point.1 * point.2 : ℝ) : AddCircle (1 : ℝ))) : ℂ)
  have hc : Continuous test := continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
    (((AddCircle.continuous_mk' 1).comp (continuous_fst.mul continuous_snd)).neg))
  obtain ⟨distance, hdist, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc : IsCompact
      (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) bound)).uniformContinuousOn_of_continuous
      hc.continuousOn) error herror
  refine ⟨distance, hdist, fun {first second} hfirst hsecond hnear point hp ↦ ?_⟩
  have hclose := hmod (first, point.1) ⟨abs_le.mp hfirst, hp⟩ (second, point.1)
    ⟨abs_le.mp hsecond, hp⟩ (by simpa only [Prod.dist_eq, dist_self,
      max_lt_iff] using And.intro hnear hdist)
  have hfactor (drift : ℝ) : phaseFourierTest character drift point =
      (AddCircle.toCircle (-phaseCharacter character point.2) : ℂ) * test (drift, point.1) := by
    rw [phaseFourierTest, neg_add, AddCircle.toCircle_add, Circle.coe_mul]
  rw [hfactor, hfactor, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
  rw [dist_eq_norm] at hclose
  exact hclose.le

private theorem norm_phaseTestAverage_sub_le {modulus : ℕ} [NeZero modulus]
    {scale : ℝ} {frequency : PhaseProduct} {weight : ZMod modulus → ℂ}
    (hweight : ∀ entry, ‖weight entry‖ ≤ 1) {character : ℕ →₀ ℤ} {first second error : ℝ}
    (herror : ∀ entry : ZMod modulus,
      ‖phaseFourierTest character first (phaseSample scale frequency (entry.val : ℤ)) -
        phaseFourierTest character second (phaseSample scale frequency (entry.val : ℤ))‖ ≤
          error) :
    ‖phaseTestAverage scale frequency weight character first -
      phaseTestAverage scale frequency weight character second‖ ≤ error := by
  rw [phaseTestAverage, phaseTestAverage, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv,
    Complex.norm_natCast]
  have hsum : ‖∑ entry : ZMod modulus, (weight entry *
      phaseFourierTest character first (phaseSample scale frequency (entry.val : ℤ)) -
      weight entry * phaseFourierTest character second
        (phaseSample scale frequency (entry.val : ℤ)))‖ ≤ (modulus : ℝ) * error := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] using
      (sum_le_sum (s := (univ : Finset (ZMod modulus))) (g := fun _ ↦ error) fun entry _ ↦ by
        rw [← mul_sub, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hweight entry)).trans (herror entry))
  have hmod : (modulus : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne modulus)
  calc
    _ ≤ (modulus : ℝ)⁻¹ * ((modulus : ℝ) * error) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hmod, one_mul]

theorem eventually_norm_normalizedDft_sub_le_of_ranked
    {modulus : ℕ → ℕ} [∀ index, NeZero (modulus index)] {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (frequency : ℕ → PhaseProduct)
    (weight : ∀ index, ZMod (modulus index) → ℂ) (hweight : ∀ index entry,
      ‖weight index entry‖ ≤ 1) {approx : ℝ × PhaseProduct → ℝ}
    (happrox : Continuous approx) (hbound : ∀ point, approx point ∈ Set.Icc 0 1)
    {bound error : ℝ} (hboundPos : 0 < bound) (herror : 0 < error)
    (hmodulus : ∀ᶠ index in atTop, (modulus index : ℝ) / scale index ∈ Set.Icc 1 bound)
    (hretain : ∀ rank : ℕ, ∃ (character : ℕ →₀ ℤ) (drift : ℝ),
      ∀ index (hrank : rank < modulus index),
        ZMod.toAddCircle (ZMod.rankedDftFrequency (weight index) ⟨rank, hrank⟩) =
          phaseCharacter character (frequency index) +
            ((drift / scale index : ℝ) : AddCircle (1 : ℝ)))
    (htest : ∀ (character : ℕ →₀ ℤ) (drift : ℝ), ∀ᶠ index in atTop,
      ‖phaseTestAverage (scale index) (frequency index) (fun entry : ZMod (modulus index) ↦
        weight index entry - (approx (phaseSample (scale index) (frequency index)
          (entry.val : ℤ)) : ℂ)) character drift‖ < error / 2) :
    ∀ᶠ index in atTop, ∀ mode : ZMod (modulus index),
      ‖ZMod.normalizedDft (weight index) mode - ZMod.normalizedDft
        (fun entry ↦ (approx (phaseSample (scale index) (frequency index)
          (entry.val : ℤ)) : ℂ)) mode‖ ≤ error := by
  classical
  let sampled (index : ℕ) (entry : ZMod (modulus index)) : ℂ :=
    approx (phaseSample (scale index) (frequency index) (entry.val : ℤ))
  let residual (index : ℕ) : ZMod (modulus index) → ℂ := weight index - sampled index
  have htest' (character : ℕ →₀ ℤ) (drift : ℝ) : ∀ᶠ index in atTop,
      ‖phaseTestAverage (scale index) (frequency index) (residual index) character drift‖ <
        error / 2 := htest character drift
  by_contra! hbad
  have hbad' : ∃ᶠ index in atTop, ∃ mode,
      error < ‖ZMod.normalizedDft (weight index) mode -
        ZMod.normalizedDft (sampled index) mode‖ := hbad
  let mode (index : ℕ) : ZMod (modulus index) :=
    if hex : ∃ mode, error < ‖ZMod.normalizedDft (weight index) mode -
        ZMod.normalizedDft (sampled index) mode‖ then hex.choose else 0
  have hbadMode : ∃ᶠ index in atTop, error < ‖ZMod.normalizedDft (weight index) (mode index) -
      ZMod.normalizedDft (sampled index) (mode index)‖ := by
    exact hbad'.mono fun index hi ↦ by simpa only [mode, dite_eq_left hi] using hi.choose_spec
  have hsplit := hbadMode.mono (fun index hi ↦ show
      (error < ‖ZMod.normalizedDft (weight index) (mode index) -
        ZMod.normalizedDft (sampled index) (mode index)‖ ∧
        error / 2 ≤ ‖ZMod.normalizedDft (weight index) (mode index)‖) ∨
      (error < ‖ZMod.normalizedDft (weight index) (mode index) -
        ZMod.normalizedDft (sampled index) (mode index)‖ ∧
        error / 2 ≤ ‖ZMod.normalizedDft (sampled index) (mode index)‖) by
      by_contra! hsmall
      linarith [norm_sub_le (ZMod.normalizedDft (weight index) (mode index))
        (ZMod.normalizedDft (sampled index) (mode index)), hsmall.1 hi, hsmall.2 hi])
  rcases frequently_or_distrib.mp hsplit with hlarge | hlarge
  · let position (index : ℕ) : Fin (modulus index) :=
      (ZMod.rankedDftFrequency (weight index)).symm (mode index)
    have hmode (index : ℕ) : ZMod.rankedDftFrequency (weight index) (position index) =
        mode index := Equiv.apply_symm_apply _ _
    obtain ⟨cap, hcap⟩ := exists_nat_gt (1 / (error / 2) ^ 2)
    have hcap' : 1 < (cap : ℝ) * (error / 2) ^ 2 :=
      (div_lt_iff₀ (pow_pos (half_pos herror) _)).mp hcap
    have hcandidates : ∃ᶠ index in atTop, ∃ rank ∈ Iic cap,
        (position index).val = rank ∧ error < ‖ZMod.normalizedDft (residual index) (mode index)‖ :=
      hlarge.mono fun index hi ↦ by
        have hcoeff := hi.1
        rw [← ZMod.normalizedDft_sub (weight index) (sampled index) (mode index)] at hcoeff
        refine ⟨(position index).val, mem_Iic.mpr ?_, rfl, hcoeff⟩
        have hb := ZMod.le_rankedDftFrequency_of_le_norm_normalizedDft
          (rank := position index) (hweight index) (half_pos herror).le
          (by rw [hmode]; exact hi.2)
        by_contra! hh
        have hh' : (cap : ℝ) ≤ ((position index).val : ℝ) + 1 := by
          have : (cap : ℝ) < (position index).val := by exact_mod_cast hh
          linarith
        linarith [mul_le_mul_of_nonneg_right hh' (sq_nonneg (error / 2))]
    obtain ⟨rank, _, hrank⟩ := (Iic cap).frequently_exists.mp hcandidates
    obtain ⟨character, drift, hretained⟩ := hretain rank
    obtain ⟨index, hi, ht⟩ := (hrank.and_eventually (htest' character drift)).exists
    have hmatch := hretained index (hi.1 ▸ (position index).isLt)
    have heq : (⟨rank, hi.1 ▸ (position index).isLt⟩ : Fin (modulus index)) = position index :=
      Fin.ext hi.1.symm
    rw [heq, hmode] at hmatch
    rw [phaseTestAverage_eq_normalizedDft _ hmatch] at ht
    linarith [hi.2]
  · obtain ⟨modes, radius, hradius, hnear⟩ := exists_near_phaseCharacter_of_le_norm_normalizedDft
      hboundPos (half_pos herror) (Complex.continuous_ofReal.comp happrox)
    have hcandidates : ∃ᶠ index in atTop, ∃ candidate ∈ modes,
        scale index * ‖ZMod.toAddCircle (mode index) +
          phaseCharacter candidate.1 (frequency index) +
            ((candidate.2 / scale index : ℝ) : AddCircle (1 : ℝ))‖ ≤ radius ∧
        error < ‖ZMod.normalizedDft (residual index) (mode index)‖ :=
      (hlarge.and_eventually hmodulus).mono fun index hi ↦ by
        obtain ⟨candidate, hmem, hc⟩ := hnear (modulus index) (scale index) (hscale index)
          hi.2.2 hi.2.1 (frequency index) (mode index) hi.1.2
        have hcoeff := hi.1.1
        rw [← ZMod.normalizedDft_sub (weight index) (sampled index) (mode index)] at hcoeff
        exact ⟨candidate, hmem, hc, hcoeff⟩
    obtain ⟨candidate, _, hc⟩ := modes.frequently_exists.mp hcandidates
    obtain ⟨subseq, hsub, hsubprop⟩ := extraction_of_frequently_atTop hc
    let delta (index : ℕ) := ZMod.toAddCircle (mode index) +
      phaseCharacter candidate.1 (frequency index) +
        ((candidate.2 / scale index : ℝ) : AddCircle (1 : ℝ))
    choose representative hrep habs using fun index ↦ AddCircle.exists_coe_eq_and_abs_eq_norm
      (delta index)
    let drift (index : ℕ) := scale index * representative index - candidate.2
    let boundDrift := radius + |candidate.2|
    have hbounded (index : ℕ) : |drift (subseq index)| ≤ boundDrift := by
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_mul, abs_of_pos (hscale _), habs]
      exact (hsubprop index).1
    obtain ⟨limit, hlimit, further, hfurther, hconv⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc (-boundDrift) boundDrift)).tendsto_subseq
        (x := drift ∘ subseq) (fun index ↦ abs_le.mp (hbounded index))
    have hmatch (index : ℕ) : ZMod.toAddCircle (mode index) =
        phaseCharacter (-candidate.1) (frequency index) +
          ((drift index / scale index : ℝ) : AddCircle (1 : ℝ)) := by
      have hneg : phaseCharacter (-candidate.1) (frequency index) =
          -phaseCharacter candidate.1 (frequency index) := by
        unfold phaseCharacter
        rw [Finsupp.sum_neg_index (fun position ↦ zero_zsmul (frequency index position))]
        simp only [neg_zsmul, Finsupp.sum, sum_neg_distrib]
      have hreal : drift index / scale index = representative index - candidate.2 / scale index :=
        by simp only [drift, sub_div, mul_comm (scale index), mul_div_cancel_right₀ _
          (hscale index).ne']
      rw [hneg, hreal, AddCircle.coe_sub, hrep]
      dsimp only [delta]
      abel
    obtain ⟨distance, hdist, huniform⟩ := exists_uniform_phaseFourierTest_sub_le
      (bound := bound) (radius := boundDrift) (show 0 < error / 4 by positivity) (-candidate.1)
    let select := subseq ∘ further
    have hselect : Tendsto select atTop atTop := (hsub.comp hfurther).tendsto_atTop
    have hclose := hconv.eventually (Metric.ball_mem_nhds limit hdist)
    obtain ⟨index, hnearDrift, hinterval, hsmall⟩ := (hclose.and
      ((hselect.eventually hmodulus).and (hselect.eventually (htest' (-candidate.1) limit)))).exists
    have hdiff : ‖phaseTestAverage (scale (select index)) (frequency (select index))
        (residual (select index)) (-candidate.1) (drift (select index)) -
        phaseTestAverage (scale (select index)) (frequency (select index))
          (residual (select index)) (-candidate.1) limit‖ ≤ error / 2 := by
      have hdiff' : ‖phaseTestAverage (scale (select index)) (frequency (select index))
          (fun entry ↦ residual (select index) entry / 2) (-candidate.1) (drift (select index)) -
          phaseTestAverage (scale (select index)) (frequency (select index))
            (fun entry ↦ residual (select index) entry / 2) (-candidate.1) limit‖ ≤ error / 4 := by
        apply norm_phaseTestAverage_sub_le
        · intro entry
          rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_one (by norm_num : (0 : ℝ) < 2)]
          calc
            _ ≤ ‖weight (select index) entry‖ + ‖sampled (select index) entry‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (hweight _ _) (by
                dsimp only [sampled]
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbound _).1]
                exact (hbound _).2)
            _ = _ := by norm_num
        · intro entry
          apply huniform (hbounded (further index)) (abs_le.mpr hlimit) hnearDrift
          exact ⟨div_nonneg (Nat.cast_nonneg _) (hscale _).le,
            (div_le_div_of_nonneg_right (by exact_mod_cast (ZMod.val_lt entry).le)
              (hscale _).le).trans hinterval.2⟩
      have hhalf (value : ℝ) : phaseTestAverage (scale (select index)) (frequency (select index))
          (fun entry ↦ residual (select index) entry / 2) (-candidate.1) value =
          phaseTestAverage (scale (select index)) (frequency (select index))
            (residual (select index)) (-candidate.1) value / 2 := by
        unfold phaseTestAverage
        rw [mul_div_assoc, sum_div]
        congr 1
        exact sum_congr rfl fun entry _ ↦ by ring
      rw [hhalf, hhalf, ← sub_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num] at hdiff'
      linarith
    rw [phaseTestAverage_eq_normalizedDft _ (hmatch _)] at hdiff
    have htri := norm_sub_le (ZMod.normalizedDft (residual (select index)) (mode (select index)) -
      phaseTestAverage (scale (select index)) (frequency (select index))
        (residual (select index)) (-candidate.1) limit)
      (-phaseTestAverage (scale (select index)) (frequency (select index))
        (residual (select index)) (-candidate.1) limit)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    have hlarge : error < ‖ZMod.normalizedDft (residual (select index)) (mode (select index))‖ :=
      (hsubprop (further index)).2
    linarith only [hlarge, htri, hsmall, hdiff]

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
