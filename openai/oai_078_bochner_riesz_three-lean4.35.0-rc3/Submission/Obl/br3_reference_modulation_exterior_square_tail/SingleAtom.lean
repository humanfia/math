import Submission.Obl.br3_reference_modulation_exterior_square_tail.ReferencePairing
import Submission.Obl.br3_reference_modulation_exterior_square_tail.MixedGradient

namespace Submission.Obl.br3_reference_modulation_exterior_square_tail

open MeasureTheory Set Finset
open scoped ContDiff RealInnerProductSpace BigOperators

noncomputable def relativePhase (Φ : ℝ → Plane → Plane → ℝ) (lam c : ℝ) (Y v : Plane) : ℝ :=
  lam * (Φ c Y v - Φ (1 / 2) 0 v)

noncomputable def scaledRelativePhase (Φ : ℝ → Plane → Plane → ℝ) (lam ρ c : ℝ)
    (Y V z : Plane) : ℝ := ρ * relativePhase Φ lam c Y (V + ρ • z)

noncomputable def mixedJetBound (R S A : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
    (A ^ (i + 1) * (Nat.factorial i : ℝ) ^ 3) * (R + (S + 3) + 1)

noncomputable def relativeJetBound (R S A : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else mixedJetBound R S A (k - 1)

theorem mixedJetBound_nonneg {R S A : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hA : 0 ≤ A) (n : ℕ) :
    0 ≤ mixedJetBound R S A n := by
  exact sum_nonneg (fun i _ => by positivity)

theorem relativeJetBound_nonneg {R S A : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hA : 0 ≤ A)
    (k : ℕ) : 0 ≤ relativeJetBound R S A k := by
  unfold relativeJetBound
  split_ifs
  · norm_num
  · exact mixedJetBound_nonneg hR hS hA _

theorem hasFDerivAt_scaledRelativePhase
    {ζ : Plane → Plane → Plane} {Φ : ℝ → Plane → Plane → ℝ}
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {c lam ρ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hscale : lam * ρ ^ 2 = 1)
    (Y V z : Plane) :
    HasFDerivAt (scaledRelativePhase Φ lam ρ c Y V)
      (innerSL ℝ (MixedGradient.field ζ c Y (V + ρ • z))) z := by
  have hv : HasFDerivAt (fun z : Plane => V + ρ • z)
      (ρ • ContinuousLinearMap.id ℝ Plane) z := ((hasFDerivAt_id z).const_smul ρ).const_add V
  have h1 := hasGradientAt_iff_hasFDerivAt.mp (hgrad c hc Y (V + ρ • z))
  have h0 := hasGradientAt_iff_hasFDerivAt.mp
    (hgrad (1 / 2) (by constructor <;> norm_num) 0 (V + ρ • z))
  have hd := (((h1.sub h0).const_mul lam).comp z hv).const_mul ρ
  refine hd.congr_fderiv ?_
  ext u
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, innerSL_apply_apply]
  dsimp [MixedGradient.field]
  simp only [inner_sub_left, zero_sub, inner_smul_right, ← neg_smul]
  calc
    _ = (lam * ρ ^ 2) *
        (inner ℝ (ζ (V + ρ • z) (Y - c • (V + ρ • z))) u -
          inner ℝ (ζ (V + ρ • z) (-(1 / 2 : ℝ) • (V + ρ • z))) u) := by ring
    _ = _ := by rw [hscale, one_mul]

theorem scaledRelativePhase_jets
    {ζ : Plane → Plane → Plane} {Φ : ℝ → Plane → Plane → ℝ}
    (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    {A : ℝ} (hA : 0 ≤ A)
    (hjet : ∀ k q, ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
      A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3)
    (hgrad : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)
    {R S c lam ρ : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hc : c ∈ Icc (0 : ℝ) 1)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hscale : lam * ρ ^ 2 = 1)
    {Y V : Plane} (hY : ‖Y‖ ≤ R) (hV : ‖V‖ ≤ S)
    (k : ℕ) (z : Plane) (hk : 1 ≤ k) (hz : ‖z‖ ≤ 3) :
    ‖iteratedFDeriv ℝ k (scaledRelativePhase Φ lam ρ c Y V) z‖ ≤ relativeJetBound R S A k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hfd : fderiv ℝ (scaledRelativePhase Φ lam ρ c Y V) =
      fun z => innerSL ℝ (MixedGradient.field ζ c Y (V + ρ • z)) :=
    funext fun z => (hasFDerivAt_scaledRelativePhase hgrad hc hscale Y V z).fderiv
  have hG := MixedGradient.contDiff_field hζ c Y
  have hGr : ContDiff ℝ ∞ (fun z => MixedGradient.field ζ c Y (V + ρ • z)) :=
    hG.comp (contDiff_const.add (contDiff_id.const_smul ρ))
  have hv : ‖V + ρ • z‖ ≤ S + 3 := by
    calc
      _ ≤ ‖V‖ + ‖ρ • z‖ := norm_add_le _ _
      _ ≤ S + 3 := by rw [norm_smul, Real.norm_of_nonneg hρ]; nlinarith [norm_nonneg z]
  have hGj : ‖iteratedFDeriv ℝ j (fun z => MixedGradient.field ζ c Y (V + ρ • z)) z‖ ≤
      mixedJetBound R S A j := by
    have h := MixedGradient.norm_comp_rescaling _ hG hρ V z j
    have hb := MixedGradient.norm_field_jet hζ hjet hc hR
      (show 0 ≤ S + 3 by linarith) hY hv j
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (MixedGradient.field ζ c Y) (V + ρ • z)‖ * ρ ^ j := h
      _ ≤ mixedJetBound R S A j * 1 :=
        mul_le_mul hb (pow_le_one₀ hρ hρ1) (pow_nonneg hρ j)
          (mixedJetBound_nonneg hR hS hA j)
      _ = _ := mul_one _
  rw [relativeJetBound, ite_eq_right (by omega), Nat.add_sub_cancel,
    ← norm_iteratedFDeriv_fderiv, hfd]
  have hb := (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left
    (f := fun z => MixedGradient.field ζ c Y (V + ρ • z)) (x := z) (n := j)
    hGr.contDiffAt (by exact_mod_cast le_top)
  exact hb.trans ((mul_le_mul (norm_innerSL_le ℝ) hGj (norm_nonneg _) zero_le_one).trans
    (by rw [one_mul]))

theorem root_modulation_norm_ge
    {ζ : Plane → Plane → Plane} (hζ : ContDiff ℝ ∞ (Function.uncurry ζ))
    {a₀ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hdef : ∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u)
    (V X : Plane) :
    a₀ * ‖X‖ ≤ ‖ζ V (X - (1 / 2 : ℝ) • V) - ζ V (-(1 / 2 : ℝ) • V)‖ := by
  let ξ := ζ V (X - (1 / 2 : ℝ) • V) - ζ V (-(1 / 2 : ℝ) • V)
  have h := br3_restricted_root_packet_bounds.GramDecay.GramPhase.inner_gradDiff_ge
    hζ hdef (1 / 2) 1 V X 0 0
  have hlow : a₀ * ‖X‖ ^ 2 ≤ σ * inner ℝ ξ X := by
    simpa [br3_restricted_root_packet_bounds.GramDecay.GramPhase.gradDiff, ξ] using h
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcs := real_inner_le_norm (σ • ξ) X
  rw [inner_smul_left, norm_smul, Real.norm_eq_abs, hσabs, one_mul] at hcs
  simp at hcs
  by_cases hx : X = 0
  · simp [hx]
  · have hx0 : 0 < ‖X‖ := norm_pos_iff.mpr hx
    change a₀ * ‖X‖ ≤ ‖ξ‖
    nlinarith

noncomputable def endpointReferencePairing (Φ : ℝ → Plane → Plane → ℝ)
    (ζ : Plane → Plane → Plane) (lam ρ c : ℝ) (Y V X : Plane)
    (χ : Plane → ℝ) (ψ : Plane → ℂ) : ℂ :=
  ∫ v, Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ v *
    ((ρ⁻¹ : ℂ) * (χ (ρ⁻¹ • (v - V)) : ℂ) *
      Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) *
      Complex.exp (-(Complex.I * ((lam * inner ℝ
        (ζ V (X - (1 / 2 : ℝ) • V) - ζ V (-(1 / 2 : ℝ) • V)) (v - V) : ℝ) : ℂ))))

/-- The individual exterior reference atom has arbitrary-order physical
decay, uniformly in the entire frozen phase class. -/
theorem exists_reference_atom_decay (R S a₀ A C : ℝ)
    (hR : 1 ≤ R) (_hRS : R ≤ S) (hS : 2 ≤ S) (ha₀ : 0 < a₀) (hA : 1 ≤ A)
    (χ : Plane → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hsχ : ∀ z, χ z ≠ 0 → ‖z‖ ≤ 2)
    (hχjet : ∀ k z, ‖iteratedFDeriv ℝ k χ z‖ ≤ C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3)
    (M : ℕ → ℝ) (L : ℕ) :
    ∃ D T : ℝ, S ≤ D ∧ 0 ≤ T ∧ ∀ lam : ℝ, 2 ≤ lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      ContDiff ℝ ∞ (Function.uncurry (fun c => Function.uncurry (Φ c))) →
      ContDiff ℝ ∞ (Function.uncurry ζ) →
      (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u) →
      (∀ k q, ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
        A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) →
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) →
      ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) →
      ∀ V X : Plane, ‖V‖ ≤ S → D < ‖X‖ → ∀ (c : ℝ) (Y : Plane) (ψ : Plane → ℂ),
      c ∈ Icc (0 : ℝ) 1 → ‖Y‖ ≤ R → ContDiff ℝ ∞ ψ →
      (∀ k v, ‖iteratedFDeriv ℝ k ψ v‖ ≤ M k) →
      ‖endpointReferencePairing Φ ζ lam ρ c Y V X χ ψ‖ ≤ T * ρ ^ (L + 1) / ‖X‖ ^ L := by
  have hR0 : 0 ≤ R := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨d, T, hd, hT, hpair⟩ := exists_reference_pairing_decay
    (relativeJetBound R S A)
    (fun k => C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) M
    (relativeJetBound_nonneg hR0 hS0 hA0) L
  refine ⟨max S ((d + 1) / a₀), T / a₀ ^ L, le_max_left _ _, by positivity, ?_⟩
  intro lam hlam σ hσ ζ Φ hΦ hζ hdef hjet hgrad ρ hr V X hV hX c Y ψ hc hY hψ hψjet
  have hlam0 : 0 < lam := by linarith
  have hρ : 0 < ρ := by rw [hr]; exact Real.rpow_pos_of_pos hlam0 _
  have hρ1 : ρ ≤ 1 := by
    rw [hr]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hρsq : ρ ^ 2 = lam⁻¹ := by
    rw [hr, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam0.le]
    norm_num [Real.rpow_neg_one]
  have hscale : lam * ρ ^ 2 = 1 := by rw [hρsq, mul_inv_cancel₀ hlam0.ne']
  let ξ := ζ V (X - (1 / 2 : ℝ) • V) - ζ V (-(1 / 2 : ℝ) • V)
  have hξlow : a₀ * ‖X‖ ≤ ‖ξ‖ := root_modulation_norm_ge hζ hσ hdef V X
  have hXi : 0 < ‖X‖ := by linarith [le_max_left S ((d + 1) / a₀)]
  have hdξ : d ≤ ‖ξ‖ := by
    have hdx : (d + 1) / a₀ < ‖X‖ := (le_max_right S _).trans_lt hX
    have h := (div_lt_iff₀ ha₀).mp hdx
    nlinarith
  have hslice (c : ℝ) (Y : Plane) : ContDiff ℝ ∞ (Φ c Y) := by
    exact hΦ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hF : ContDiff ℝ ∞ (relativePhase Φ lam c Y) :=
    contDiff_const.mul ((hslice c Y).sub (hslice (1 / 2) 0))
  have hp := hpair χ ψ hχ hψ hsχ hχjet hψjet ρ lam hρ hρ1 hscale
    (relativePhase Φ lam c Y) V ξ hF hdξ
    (fun k z hk hz => scaledRelativePhase_jets hζ hA0 hjet hgrad hR0 hS0 hc
      hρ.le hρ1 hscale hY hV k z hk hz)
  have hi : endpointReferencePairing Φ ζ lam ρ c Y V X χ ψ =
      ∫ v, (ρ⁻¹ : ℂ) * (χ (ρ⁻¹ • (v - V)) : ℂ) * ψ v *
        Complex.exp (Complex.I * ((relativePhase Φ lam c Y v -
          lam * inner ℝ ξ (v - V) : ℝ) : ℂ)) := by
    apply integral_congr_ae
    filter_upwards [] with v
    have hexp : Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((lam * inner ℝ ξ (v - V) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((relativePhase Φ lam c Y v -
          lam * inner ℝ ξ (v - V) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      dsimp [relativePhase]
      push_cast
      ring
    rw [← hexp]
    dsimp [ξ]
    ring
  rw [hi]
  apply hp.trans
  calc
    T * ρ ^ (L + 1) / ‖ξ‖ ^ L ≤ T * ρ ^ (L + 1) / (a₀ * ‖X‖) ^ L :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hξlow L)
    _ = T / a₀ ^ L * ρ ^ (L + 1) / ‖X‖ ^ L := by rw [mul_pow]; ring

end Submission.Obl.br3_reference_modulation_exterior_square_tail
