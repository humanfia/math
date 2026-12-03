-- Adapted from this LOT tree, obligation o060, session x0229, commit 1ddc4ea,
-- file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/UnitFinal.lean.
-- Namespace/module paths changed; Final omits the unused weighted moment theorem.

import Submission.Obl.br3_gevrey_unit_population_moment.Packet.Final
import Submission.Obl.br3_restricted_root_packet_bounds.Packing

/-!
# The unit-population moment (o084's conclusion) from endpoint growth

o060 was split (under review) into a decomposition child, a weighted-coefficient child
and `br3_gevrey_unit_population_moment` (o084): exact positive transport gives
`Σ_j |endpoint pairing_j|^3 ≤ C lam^δ |F| √K` for coefficients `|u_i| ≤ 1` on `F` whose
oriented velocity caps contain at most `K lam^(-(a+b))` atoms of `F`.

This file derives o084's conclusion from `EndpointGrowth`, exactly as `Final.lean` derives
o060's: with `c_i = u_i` on `F` and `0` elsewhere, the cap energies are at most the cap
counts and the total energy is at most `|F|`, so every coefficient root score is at most
`log |F| + ½ log K`; unit caps cover the radius-`R` ball with `(R+2)^2` squares, so
`|F| ≤ (R+2)^2 K` and the norm option is at most `log ((R+2) |F| √K)`.
-/

namespace Submission.Obl.br3_gevrey_unit_population_moment

open scoped BigOperators
open Submission.Obl.br3_restricted_root_packet_bounds

/-- Unit caps (half-widths `1`) count a population in the radius-`R` velocity ball. -/
theorem card_le_of_unit_caps {n : ℕ} {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) (V : Fin n → E2)
    (F : Finset (Fin n)) (hV : ∀ i ∈ F, ‖V i‖ ≤ R)
    (hcap : ∀ cap : Finset (Fin n), cap ⊆ F → ∀ z : E2,
      (∀ i ∈ cap, |(V i - z) 0| ≤ 1 ∧ |(V i - z) 1| ≤ 1) → (cap.card : ℝ) ≤ K) :
    (F.card : ℝ) ≤ (R + 2) ^ 2 * K := by
  classical
  let key : Fin n → ℤ × ℤ := fun i => (round (V i 0 / 2), round (V i 1 / 2))
  let ctr : ℤ × ℤ → E2 := fun p => WithLp.toLp 2 ![2 * (p.1 : ℝ), 2 * (p.2 : ℝ)]
  have hcoord : ∀ i ∈ F, ∀ j : Fin 2, |V i j| ≤ R := fun i hi j => by
    refine le_trans ?_ (hV i hi)
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := (2 : ENNReal)) (V i) j
  set I : Finset ℤ := Finset.Icc ⌈-((R + 1) / 2)⌉ ⌊(R + 1) / 2⌋ with hI
  have hround : ∀ x : ℝ, |x| ≤ R → round (x / 2) ∈ I := by
    intro x hx
    have h := abs_sub_round (x / 2)
    have hx' := abs_le.mp hx
    have h' := abs_le.mp h
    rw [hI, Finset.mem_Icc]
    constructor
    · apply Int.ceil_le.mpr; linarith
    · apply Int.le_floor.mpr; linarith
  have hmaps : ∀ i ∈ F, key i ∈ I ×ˢ I := fun i hi =>
    Finset.mem_product.mpr ⟨hround _ (hcoord i hi 0), hround _ (hcoord i hi 1)⟩
  have hIcard : (I.card : ℝ) ≤ R + 2 := by
    have := card_int_interval_le (a := -((R + 1) / 2)) (b := (R + 1) / 2) (by linarith)
    rw [hI]
    linarith
  have hfiber : ∀ p ∈ I ×ˢ I, ((F.filter fun i => key i = p).card : ℝ) ≤ K := by
    intro p _
    apply hcap _ (Finset.filter_subset _ _) (ctr p)
    intro i hi
    have hkey := (Finset.mem_filter.mp hi).2
    have h0 := abs_sub_round (V i 0 / 2)
    have h1 := abs_sub_round (V i 1 / 2)
    have hp0 : (p.1 : ℝ) = round (V i 0 / 2) := by rw [← hkey]
    have hp1 : (p.2 : ℝ) = round (V i 1 / 2) := by rw [← hkey]
    simp only [ctr, PiLp.sub_apply]
    constructor
    · simp only [Matrix.cons_val_zero]
      rw [hp0]
      calc |V i 0 - 2 * (round (V i 0 / 2) : ℝ)| = 2 * |V i 0 / 2 - round (V i 0 / 2)| := by
            rw [← abs_two, ← abs_mul, abs_two]; ring_nf
        _ ≤ 2 * (1 / 2) := by gcongr
        _ = 1 := by norm_num
    · simp only [Matrix.cons_val_one]
      rw [hp1]
      calc |V i 1 - 2 * (round (V i 1 / 2) : ℝ)| = 2 * |V i 1 / 2 - round (V i 1 / 2)| := by
            rw [← abs_two, ← abs_mul, abs_two]; ring_nf
        _ ≤ 2 * (1 / 2) := by gcongr
        _ = 1 := by norm_num
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  calc (F.card : ℝ) = ∑ p ∈ I ×ˢ I, ((F.filter fun i => key i = p).card : ℝ) := by
        exact_mod_cast hsum
    _ ≤ ∑ _p ∈ I ×ˢ I, K := Finset.sum_le_sum hfiber
    _ = ((I ×ˢ I).card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R + 2) ^ 2 * K := by
        apply mul_le_mul_of_nonneg_right _ hK
        rw [Finset.card_product, Nat.cast_mul, sq]
        exact mul_le_mul hIcard hIcard (Nat.cast_nonneg _) (by linarith)

/-- **o084's conclusion from endpoint growth.** -/
theorem unit_moment_of_endpointGrowth (hEG : ∀ γ : ℝ, 0 < γ → γ < 1 → EndpointGrowth γ) :
    ∀ R a₀ a₁ A δ : ℝ, 1 ≤ R → 0 < a₀ → 1 ≤ A → 0 < δ → ∀ J : ℕ, 0 < J → ∀ M : ℕ → ℝ, ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) → (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → (∀ c ∈ Set.Icc 0 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ (n : ℕ) (V X : Fin n → EuclideanSpace ℝ (Fin 2)) (η : Fin n → EuclideanSpace ℝ (Fin 2) → ℂ) (col : Fin n → Fin J), (∀ i j, i ≠ j → col i = col j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) → (∀ i, ‖V i‖ ≤ R ∧ ‖X i‖ ≤ R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η i) ∧ (∀ v, η i v ≠ 0 → ‖v‖ ≤ 4) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (η i) v‖ ≤ R ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5) → ∀ (F : Finset (Fin n)) (u : Fin n → ℂ), (∀ i ∈ F, ‖u i‖ ≤ 1) → ∀ K : ℝ, 0 < K → (∀ (cap : Finset (Fin n)), cap ⊆ F → ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 → ∀ (U : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)), (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) → (cap.card : ℝ) ≤ K * lam ^ (-(a + b))) → ∀ (m : ℕ) (c : Fin m → ℝ) (Y : Fin m → EuclideanSpace ℝ (Fin 2)) (ψ : Fin m → EuclideanSpace ℝ (Fin 2) → ℂ), (∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖Y i - Y j‖) → (∀ i, c i ∈ Set.Icc 0 1 ∧ ‖Y i‖ ≤ R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) ∧ (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ M k) → (∑ j, ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (c j) (Y j) v : ℝ) : ℂ)) * ψ j v * (∑ i ∈ F, u i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ))))‖ ^ 3) ≤ C * lam ^ δ * F.card * Real.sqrt K := by
  intro R a₀ a₁ A δ hR ha₀ hA hδ J hJ M
  set γ : ℝ := min δ 1 / 2 with hγdef
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    have : min δ 1 ≤ 1 := min_le_right _ _
    linarith
  set ν : ℝ := δ / 4 with hνdef
  have hν0 : 0 < ν := by positivity
  have hloss : γ / 2 + ν ≤ δ := by
    have : min δ 1 ≤ δ := min_le_left _ _
    linarith
  set R' : ℝ := max R 4 with hR'
  set M' : ℕ → ℝ := fun k => max (R ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5) (M k) with hM'
  have hR'1 : 1 ≤ R' := le_trans hR (le_max_left _ _)
  obtain ⟨C, hC, hgrowth⟩ := hEG γ hγ0 hγ1 R' a₀ a₁ A hR'1 ha₀ hA J hJ M' ν hν0
  refine ⟨C * (R + 2), mul_pos hC (by linarith), ?_⟩
  intro lam hlam σ hσ ζ Φ hΦ hζ hsym hdef hgev hgrad ρ hρ n V X η col hcolsep hatoms F u hu K hK
    hcap m c Y ψ hsep hsites
  classical
  have hlam1 : 1 < lam := by linarith
  have hlam0 : 0 < lam := by linarith
  set co : Fin n → ℂ := fun i => if i ∈ F then u i else 0 with hcodef
  have hsynth : ∀ v, (∑ i ∈ F, u i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
      Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)))) =
      synth lam ρ Φ V X η co v := by
    intro v
    unfold synth
    rw [← Finset.sum_subset (Finset.subset_univ F)]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [hcodef, hi]
    · intro i _ hi
      simp [hcodef, hi]
  have hLHS : (∑ j, ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (c j) (Y j) v : ℝ) : ℂ)) * ψ j v *
      (∑ i ∈ F, u i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
        Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ))))‖ ^ 3) =
      ∑ j, ‖endpointPairing lam Φ (c j) (Y j) (ψ j) (synth lam ρ Φ V X η co)‖ ^ 3 := by
    apply Finset.sum_congr rfl
    intro j _
    unfold endpointPairing
    simp_rw [hsynth]
  rw [hLHS]
  have hRHS0 : 0 ≤ C * (R + 2) * lam ^ δ * F.card * Real.sqrt K := by
    have := Real.rpow_pos_of_pos hlam0 δ
    have : 0 ≤ R + 2 := by linarith
    positivity
  -- energies
  have hco_le : ∀ i, ‖co i‖ ^ 2 ≤ if i ∈ F then 1 else 0 := by
    intro i
    by_cases hi : i ∈ F
    · simp only [hcodef, hi, if_true]
      have := hu i hi
      nlinarith [norm_nonneg (u i)]
    · simp [hcodef, hi]
  set E := ∑ i, ‖co i‖ ^ 2 with hE
  have hEF : E ≤ F.card := by
    calc E ≤ ∑ i, (if i ∈ F then (1 : ℝ) else 0) := Finset.sum_le_sum fun i _ => hco_le i
      _ = F.card := by simp [Finset.sum_ite_mem]
  by_cases hE0 : E = 0
  · have hco0 : ∀ i, co i = 0 := by
      intro i
      have hle : ‖co i‖ ^ 2 ≤ E :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖co j‖) (Finset.mem_univ i)
      rw [hE0] at hle
      have : ‖co i‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      simpa using this
    have hs0 : ∀ v, synth lam ρ Φ V X η co v = 0 := by
      intro v; unfold synth; simp [hco0]
    have : (∑ j, ‖endpointPairing lam Φ (c j) (Y j) (ψ j) (synth lam ρ Φ V X η co)‖ ^ 3) = 0 := by
      unfold endpointPairing
      simp [hs0]
    rw [this]
    exact hRHS0
  have hEpos : 0 < E := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hE0)
  have hFpos : (0 : ℝ) < F.card := lt_of_lt_of_le hEpos hEF
  -- caps
  have hcapE : ∀ (cap : Finset (Fin n)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 →
      ∀ (U : E2 →ₗᵢ[ℝ] E2) (z : E2),
        (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) →
        (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ K * lam ^ (-(a + b)) := by
    intro cap b a hb hba ha U z hin
    have h1 : (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ ((cap.filter fun i => i ∈ F).card : ℝ) := by
      calc (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ ∑ i ∈ cap, (if i ∈ F then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun i _ => hco_le i
        _ = ((cap.filter fun i => i ∈ F).card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_one]
    refine h1.trans ?_
    apply hcap _ (fun i hi => (Finset.mem_filter.mp hi).2) b a hb hba ha U z
    intro i hi
    exact hin i (Finset.mem_filter.mp hi).1
  -- the size of the population
  have hFK : (F.card : ℝ) ≤ (R + 2) ^ 2 * K := by
    apply card_le_of_unit_caps (by linarith) hK.le V F (fun i _ => (hatoms i).1)
    intro cap hcapF z hz
    have := hcap cap hcapF 0 0 le_rfl le_rfl (by norm_num) LinearIsometry.id z (by
      intro i hi
      simp only [LinearIsometry.id_apply, neg_zero, Real.rpow_zero]
      exact hz i hi)
    simpa using this
  have hKpos : 0 < K := hK
  -- the root bound
  set K' : ℝ := Real.log ((R + 2) * F.card * Real.sqrt K) / Real.log lam with hK'def
  have hL : 0 < Real.log lam := Real.log_pos hlam1
  have hsqrtK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  have harg : 0 < (R + 2) * F.card * Real.sqrt K := by
    have : 0 < R + 2 := by linarith
    positivity
  have hK'L : K' * Real.log lam = Real.log ((R + 2) * F.card * Real.sqrt K) := by
    rw [hK'def, div_mul_cancel₀ _ hL.ne']
  have hRB : RootBounded lam γ K' V X co := by
    refine ⟨?_, ?_⟩
    · intro k q U z w b a hq hqsum hshape hcompat
      have h := rootScore_le_of_certificates (s := F.card / K) hlam1 hγ0.le hKpos V X co
        (by rw [mul_div_cancel₀ _ hKpos.ne']; exact hEF) hcapE q U z w b a hq hqsum hshape hcompat
      rw [hK'L]
      refine h.trans ?_
      rw [mul_div_cancel₀ _ hKpos.ne', Real.log_mul (by positivity) hsqrtK.ne',
        Real.log_mul (by linarith) hFpos.ne', Real.log_sqrt hKpos.le]
      have : 0 ≤ Real.log (R + 2) := Real.log_nonneg (by linarith)
      linarith
    · rw [hK'L]
      have h1 : Real.log E ≤ Real.log F.card := Real.log_le_log hEpos hEF
      have h2 : Real.log F.card ≤ Real.log ((R + 2) ^ 2 * K) := Real.log_le_log hFpos hFK
      rw [Real.log_mul (by positivity) hKpos.ne', Real.log_pow] at h2
      rw [Real.log_mul (by positivity) hsqrtK.ne', Real.log_mul (by linarith) hFpos.ne',
        Real.log_sqrt hKpos.le]
      push_cast at h2
      linarith
  -- apply endpoint growth
  have hatoms' : AtomHyp J R' ρ M' V X η col := by
    refine ⟨hcolsep, fun i => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hatoms i
    refine ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3,
      fun v hv => (h4 v hv).trans (le_max_right _ _), fun k v => (h5 k v).trans (le_max_left _ _)⟩
  have hsites' : SiteHyp lam R' M' c Y ψ := by
    refine ⟨hsep, fun i => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsites i
    refine ⟨h1, h2.trans (le_max_left _ _), h3, fun v hv => (h4 v hv).trans (le_max_left _ _),
      fun k v => (h5 k v).trans (le_max_right _ _)⟩
  have hmain := hgrowth lam hlam σ hσ ζ Φ ⟨hΦ, hζ, hsym, hdef, hgev, hgrad⟩ ρ hρ n V X η co col
    hatoms' K' hRB m c Y ψ hsites'
  have hpowK : lam ^ K' = (R + 2) * F.card * Real.sqrt K := by
    rw [Real.rpow_def_of_pos hlam0, mul_comm, hK'L, Real.exp_log harg]
  rw [hpowK] at hmain
  have hpow : lam ^ (γ / 2 + ν) ≤ lam ^ δ := Real.rpow_le_rpow_of_exponent_le hlam1.le hloss
  calc _ ≤ C * ((R + 2) * F.card * Real.sqrt K) * lam ^ (γ / 2 + ν) := hmain
    _ ≤ C * ((R + 2) * F.card * Real.sqrt K) * lam ^ δ :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = C * (R + 2) * lam ^ δ * F.card * Real.sqrt K := by ring

end Submission.Obl.br3_gevrey_unit_population_moment
