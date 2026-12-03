import Mathlib
import ChallengeDeps
import Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates.SquaredWindow
import Submission.Obl.br3_reference_phase_root_fourier_frame
import Submission.Obl.br3_reference_modulation_exterior_square_tail
import Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates.CountableTruncation
import Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates.Transfer
set_option linter.unusedVariables false

/-!
# `Submission.br3_endpoint_moment_of_finite_synthesis_estimates`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_endpoint_moment_of_finite_synthesis_estimates/`
belong to this obligation.
-/

open Finset MeasureTheory
open scoped BigOperators ContDiff
open Submission.Obl.br3_endpoint_moment_of_finite_synthesis_estimates

noncomputable section

theorem Submission.br3_endpoint_moment_of_finite_synthesis_estimates : ∀ R a₀ a₁ A B δ : ℝ, 1 ≤ R → 0 < a₀ → 1 ≤ A → 1 ≤ B → 0 < δ → ∀ M : ℕ → ℝ, ∃ (D B₁ : ℝ) (J : ℕ) (N : ℕ → ℝ) (C₀ : ℝ), R ≤ D ∧ 1 ≤ D ∧ 1 ≤ B₁ ∧ 0 < J ∧ 0 < C₀ ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) → (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → (∀ c ∈ Set.Icc 0 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ Cm : ℝ, 0 ≤ Cm → (∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ (n : ℕ) (V X : Fin n → EuclideanSpace ℝ (Fin 2)) (η : Fin n → EuclideanSpace ℝ (Fin 2) → ℂ) (co : Fin n → ℂ) (col : Fin n → Fin J) (g : EuclideanSpace ℝ (Fin 2) → ℂ), (∀ i j, i ≠ j → col i = col j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) → (∀ i, ‖V i‖ ≤ D ∧ ‖X i‖ ≤ D ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η i) ∧ (∀ v, η i v ≠ 0 → ‖v‖ ≤ D) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (η i) v‖ ≤ N k) → (∀ v, g v = ∑ i, co i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)))) → ∀ s : ℝ, 0 < s → (∑ i, ‖co i‖ ^ 2) ≤ B₁ * s → (∑ i, ‖co i‖ ^ 2) ^ ((3 : ℝ) / 2) ≤ B₁ * s → (∀ (cap : Finset (Fin n)) (b a : ℝ), 0 ≤ b → b ≤ a → a ≤ 1 / 2 → ∀ (U : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)), (∀ i ∈ cap, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) → (∑ i ∈ cap, ‖co i‖ ^ 2) ≤ B₁ * lam ^ (-(a + b))) → ∀ (m : ℕ) (c : Fin m → ℝ) (Y : Fin m → EuclideanSpace ℝ (Fin 2)) (ψ : Fin m → EuclideanSpace ℝ (Fin 2) → ℂ), (∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖Y i - Y j‖) → (∀ i, c i ∈ Set.Icc 0 1 ∧ ‖Y i‖ ≤ D ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) ∧ (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ D) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ N k) → (∑ i, ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (c i) (Y i) v : ℝ) : ℂ)) * ψ i v * g v‖ ^ 3) ≤ Cm * lam ^ (δ / 2) * s) → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp f 2 MeasureTheory.volume → (∀ v, v ∉ Metric.closedBall 0 R → f v = 0) → ∀ s : ℝ, 0 < s → MeasureTheory.eLpNorm f 2 MeasureTheory.volume ^ 3 ≤ ENNReal.ofReal (B * s) → (∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ (n : ℕ) (V X : Fin n → EuclideanSpace ℝ (Fin 2)) (ψ : Fin n → EuclideanSpace ℝ (Fin 2) → ℂ), (∀ i j, i ≠ j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) → (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) ∧ (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ 100) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) → ∀ m : Fin n → ℝ, (∀ i, m i = (ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)) * ψ i (ρ⁻¹ • (v - V i)) * f v‖) ^ 2) → (∑ i, m i) ≤ B * s ∧ ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 / 2 → ∀ (U : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)), (∀ i, |(U (V i - z)) 0| ≤ lam ^ (-b) ∧ |(U (V i - z)) 1| ≤ lam ^ (-a)) → (∑ i, m i) ≤ B * lam ^ (-(a + b))) → ∀ (n : ℕ) (c : Fin n → ℝ) (X : Fin n → EuclideanSpace ℝ (Fin 2)) (ψ : Fin n → EuclideanSpace ℝ (Fin 2) → ℂ), (∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖X i - X j‖) → (∀ i, c i ∈ Set.Icc 0 1 ∧ ‖X i‖ ≤ R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) ∧ (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ M k) → (∑ i, ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (c i) (X i) v : ℝ) : ℂ)) * ψ i v * f v‖ ^ 3) ≤ C₀ * (Cm + 1) * lam ^ δ * s := by
  classical
  intro R a₀ a₁ A B δ hR ha₀ hA hB hδ M
  obtain ⟨χ, C, hC, hχ, hχrange, hχsupp, hχjet, hpartition⟩ :=
    exists_gevrey_square_partition
  obtain ⟨S, J, hRS, hS, hJ, hprepare⟩ :=
    Submission.br3_reference_phase_root_fourier_frame χ C hC hχ hχrange hχsupp
      hχjet hpartition R a₀ a₁ A hR ha₀ hA
  obtain ⟨D, E, hSD, hE, htail⟩ :=
    Submission.br3_reference_modulation_exterior_square_tail R S a₀ a₁ A hR hRS hS
      ha₀ hA χ C hC hχ hχrange hχsupp hχjet J M hJ
  obtain ⟨K, N, hK, hframe⟩ := hprepare D hSD
  let B₁ : ℝ := max 1 (max ((J : ℝ) * K ^ 2 * B) ((K ^ 2) ^ ((3 : ℝ) / 2) * B))
  let N₁ : ℕ → ℝ := fun k => max (N k) (M k)
  let C₀ : ℝ := 4 + 4 * (3 * (8 * R + 2) ^ 2) * (K * E) ^ 3 * B
  have hB₁ : 1 ≤ B₁ := le_max_left _ _
  have hBtotal : (J : ℝ) * K ^ 2 * B ≤ B₁ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hBcubic : (K ^ 2) ^ ((3 : ℝ) / 2) * B ≤ B₁ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hD : 1 ≤ D := (by linarith : (1 : ℝ) ≤ S).trans hSD
  refine ⟨D, B₁, J, N₁, C₀, hRS.trans hSD, hD, hB₁, hJ,
    comparisonConstant_pos (mul_nonneg hK0 hE) hB0, ?_⟩
  intro lam hlam σ hσ ζ Φ hΦ hζ hsym hell hgev hgrad Cm hCm hmodel
  intro f hf hfsupp s hs hnorm hroot n c Y ψ hsep hψ
  let ρ : ℝ := lam ^ (-(1 : ℝ) / 2)
  obtain ⟨V, X, η, θ, co, col, hsites, hV, hfinite, hidentity, hatomLp,
      hlocal, henergy, hweak⟩ :=
    hframe lam hlam σ hσ ζ Φ hΦ hζ hsym hell hgev hgrad ρ rfl f hf hfsupp
  let p : Finset ℕ := (hfinite D).toFinset
  let e : Fin p.card ≃ p := p.equivFin.symm
  have hpX (i : p) : ‖X i‖ ≤ D := by
    exact (hfinite D).mem_toFinset.mp i.property
  let atom : ℕ → Plane → ℂ := fun i => rootAtom Φ lam ρ (V i) (X i) (η i)
  let g : Plane → ℂ := fun v => ∑ j : Fin p.card,
    co (e j) * ((ρ⁻¹ : ℝ) : ℂ) * η (e j) (ρ⁻¹ • (v - V (e j))) *
      Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X (e j)) v : ℝ) : ℂ)))
  have hr : RootBounds Φ lam ρ B s f := by
    intro m V' X' θ' hsep' hθ'
    exact hroot ρ rfl m V' X' θ' hsep' hθ'
      (fun i => rootMass Φ lam ρ f (V' i) (X' i) (θ' i)) (fun _ => rfl)
  have hsep' : ∀ i j : Fin p.card, i ≠ j → col (e i) = col (e j) →
      ρ ≤ ‖V (e i) - V (e j)‖ ∨ ρ ≤ ‖X (e i) - X (e j)‖ := by
    intro i j hij hc
    apply hsites _ _ _ hc
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  have hcanonical (j : Fin p.card) : CanonicalWindow (θ (e j)) :=
    (hlocal (e j) (hpX (e j))).2.2.2.1
  have hco (j : Fin p.card) : ‖co (e j)‖ ^ 2 ≤
      K ^ 2 * rootMass Φ lam ρ f (V (e j)) (X (e j)) (θ (e j)) :=
    (hlocal (e j) (hpX (e j))).2.2.2.2
  obtain ⟨htotal, hcaps⟩ := energy_and_caps_of_colored_root (sq_nonneg K) hr
    (fun j => V (e j)) (fun j => X (e j)) (fun j => θ (e j))
    (fun j => co (e j)) (fun j => col (e j)) hsep' hcanonical hco
  have hquad : (∑ j : Fin p.card, ‖co (e j)‖ ^ 2) ≤
      K ^ 2 * (eLpNorm f 2 volume).toReal ^ 2 := by
    rw [sum_equiv_finset p e (fun i => ‖co i‖ ^ 2)]
    exact henergy p
  have hcubic := energy_rpow_le_of_quadratic_bound
    (show 0 ≤ ∑ j : Fin p.card, ‖co (e j)‖ ^ 2 by positivity)
    (sq_nonneg K) ENNReal.toReal_nonneg hquad
    (toReal_cube_le_of_le_ofReal hB0 hs.le hnorm)
  have hwin (j : Fin p.card) :
      ‖V (e j)‖ ≤ D ∧ ‖X (e j)‖ ≤ D ∧ ContDiff ℝ ∞ (η (e j)) ∧
      (∀ v, η (e j) v ≠ 0 → ‖v‖ ≤ D) ∧
      ∀ k v, ‖iteratedFDeriv ℝ k (η (e j)) v‖ ≤ N₁ k := by
    have hj := hlocal (e j) (hpX (e j))
    exact ⟨(hV _).trans hSD, hpX _, hj.1,
      fun v hv => (hj.2.1 v hv).trans hSD,
      fun k v => (hj.2.2.1 k v).trans (le_max_left _ _)⟩
  have hmodelψ (i : Fin n) : c i ∈ Set.Icc (0 : ℝ) 1 ∧ ‖Y i‖ ≤ D ∧
      ContDiff ℝ ∞ (ψ i) ∧ (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ D) ∧
      ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ N₁ k := by
    have hi := hψ i
    exact ⟨hi.1, hi.2.1.trans (hRS.trans hSD), hi.2.2.1,
      fun v hv => (hi.2.2.2.1 v hv).trans (hRS.trans hSD),
      fun k v => (hi.2.2.2.2 k v).trans (le_max_right _ _)⟩
  have hmodelg := hmodel ρ rfl p.card (fun j => V (e j)) (fun j => X (e j))
    (fun j => η (e j)) (fun j => co (e j)) (fun j => col (e j)) g
    hsep' hwin (fun _ => rfl) s hs
    (htotal.trans (mul_le_mul_of_nonneg_right hBtotal hs.le))
    (hcubic.trans (mul_le_mul_of_nonneg_right hBcubic hs.le))
    (fun q b a hb hba ha U z hv => (hcaps q b a hb hba ha U z hv).trans
      (mul_le_mul_of_nonneg_right hBtotal (Real.rpow_nonneg (by linarith) _)))
    n c Y ψ hsep hmodelψ
  apply endpoint_transfer_of_approximation (by linarith) (mul_nonneg hK0 hE) hB0
    hCm (by linarith) hδ.le hs.le Φ f g hnorm c Y ψ hsep
    (fun i => (hψ i).1) (fun i => (hψ i).2.1) hmodelg
  intro j
  let h : Plane → ℂ := fun v =>
    Complex.exp (Complex.I * ((lam * Φ (c j) (Y j) v : ℝ) : ℂ)) * ψ j v
  have hh : MemLp h 2 volume :=
    endpoint_test_memLp Φ hΦ lam (c j) (Y j) (ψ j) R (hψ j).2.2.1 (hψ j).2.2.2.1
  let a : ℕ → ℂ := fun i => ∫ v, h v * atom i v
  have hpair (q : Finset ℕ) (hqp : Disjoint q p) :
      (∑ i ∈ q, ‖a i‖ ^ 2) ≤ (E * lam⁻¹ ^ 2) ^ 2 := by
    let eq : Fin q.card ≃ q := q.equivFin.symm
    have hout (i : q) : D < ‖X i‖ := by
      apply lt_of_not_ge
      intro hi
      have hip : (i : ℕ) ∈ p := (hfinite D).mem_toFinset.mpr hi
      exact Finset.disjoint_left.mp hqp i.property hip
    have hsq := htail lam hlam σ hσ ζ Φ hΦ hζ hsym hell hgev hgrad ρ rfl
      q.card (fun i => V (eq i)) (fun i => X (eq i)) (fun i => col (eq i))
      (fun i k hik hcol => hsites _ _ (fun hik' => hik (eq.injective (Subtype.ext hik'))) hcol)
      (fun i => ⟨hV _, hout _⟩) (c j) (Y j) (ψ j) (hψ j).1 (hψ j).2.1
      (hψ j).2.2.1 (hψ j).2.2.2.1 (hψ j).2.2.2.2
    rw [← sum_equiv_finset q eq (fun i => ‖a i‖ ^ 2)]
    simpa only [a, atom, rootAtom, h, hidentity] using hsq
  have herr := norm_sub_sum_le_of_hasSum p co a
    (mul_nonneg hK0 ENNReal.toReal_nonneg) (mul_nonneg hE (sq_nonneg _))
    (fun q => by simpa only [mul_pow] using henergy q) hpair (hweak h hh)
  have hgint : (∫ v, h v * g v) = ∑ i ∈ p, co i * a i := by
    simpa only [g, atom, rootAtom, a, mul_assoc] using
      integral_finite_synthesis p e co atom h hh hatomLp
  rw [← hgint] at herr
  convert herr using 1 <;> ring
