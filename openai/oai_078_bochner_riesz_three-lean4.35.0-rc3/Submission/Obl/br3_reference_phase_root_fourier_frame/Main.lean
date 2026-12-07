import Mathlib
import Submission.Obl.br3_reference_phase_root_fourier_frame.Sites
import Submission.Obl.br3_reference_phase_root_fourier_frame.ZetaInverse

/-!
# The reference-phase root Fourier frame (o067)

Assembly: windows `χ(ρ⁻¹(v - ρk))`, `k` in the finite set of lattice points whose windows meet the
input ball; Fourier modes `n ∈ ℤ²` on boxes of side `5ρ` against the reference phase
`exp(-iλΦ(1/2, 0, ·))`; positions matched to the modes through the global inverse of `ζ(V, ·)`;
colors are the mode classes modulo `⌈A⌉`. The coefficients are one fifth of the frame
coefficients, so Parseval gives the weak expansion and the energy bound, and the windows are
uniformly Gevrey once the position is bounded.
-/

open MeasureTheory Set
open scoped ContDiff Nat RealInnerProductSpace ComplexConjugate Real

namespace Submission.Obl.br3_reference_phase_root_fourier_frame.Main

open Submission.Obl.br3_restricted_root_packet_bounds.GramDecay
open GramPhase Windows Atoms PlaneFrame Sites ZetaInverse

/-- The `L²` norm squared as an integral. -/
theorem integral_norm_sq_eq {f : E2 → ℂ} (hf : MemLp f 2 volume) :
    ∫ v, ‖f v‖ ^ 2 = (eLpNorm f 2 volume).toReal ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2]
  simp_rw [Real.rpow_two]
  have h0 : 0 ≤ ∫ v, ‖f v‖ ^ 2 := integral_nonneg fun v => by positivity
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

theorem main : ∀ (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (C : ℝ), 1 ≤ C → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → (∀ v, 0 ≤ χ v ∧ χ v ≤ 1) → (∀ v, χ v ≠ 0 → ‖v‖ ≤ 2) → (∀ k v, ‖iteratedFDeriv ℝ k (χ) v‖ ≤ C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → (∀ v : EuclideanSpace ℝ (Fin 2), HasSum (fun z : Fin 2 → ℤ => χ (v - WithLp.toLp 2 (fun j => (z j : ℝ))) ^ 2) 1) → ∀ R a₀ a₁ A : ℝ, 1 ≤ R → 0 < a₀ → 1 ≤ A → ∃ (S : ℝ) (J : ℕ), R ≤ S ∧ 2 ≤ S ∧ 0 < J ∧ ∀ D : ℝ, S ≤ D → ∃ (K : ℝ) (N : ℕ → ℝ), 1 ≤ K ∧ ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ (ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) → (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) → (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) → (∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤ A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) → (∀ c ∈ Set.Icc 0 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v) → ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) → ∀ f : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp f 2 MeasureTheory.volume → (∀ v, v ∉ Metric.closedBall 0 R → f v = 0) → ∃ (V X : ℕ → EuclideanSpace ℝ (Fin 2)) (η θ : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (co : ℕ → ℂ) (col : ℕ → Fin J), (∀ i j, i ≠ j → col i = col j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) ∧ (∀ i, ‖V i‖ ≤ S) ∧ (∀ d : ℝ, Set.Finite {i : ℕ | ‖X i‖ ≤ d}) ∧ (∀ i v, ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ))) = ((ρ⁻¹ : ℝ) : ℂ) * (χ (ρ⁻¹ • (v - V i)) : ℂ) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ))) * Complex.exp (-(Complex.I * ((lam * inner ℝ (ζ (V i) (X i - (1 / 2 : ℝ) • V i) - ζ (V i) (-(1 / 2 : ℝ) • V i)) (v - V i) : ℝ) : ℂ)))) ∧ (∀ i, MeasureTheory.MemLp (fun v => ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)))) 2 MeasureTheory.volume) ∧ (∀ i, ‖X i‖ ≤ D → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η i) ∧ (∀ v, η i v ≠ 0 → ‖v‖ ≤ S) ∧ (∀ k v, ‖iteratedFDeriv ℝ k (η i) v‖ ≤ N k) ∧ (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (θ i) ∧ (∀ v, θ i v ≠ 0 → ‖v‖ ≤ 100) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (θ i) v‖ ≤ (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10) ∧ ‖co i‖ ^ 2 ≤ K ^ 2 * ((ρ⁻¹ * ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)) * θ i (ρ⁻¹ • (v - V i)) * f v‖) ^ 2)) ∧ (∀ q : Finset ℕ, (∑ i ∈ q, ‖co i‖ ^ 2) ≤ K ^ 2 * (MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal ^ 2) ∧ (∀ h : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.MemLp h 2 MeasureTheory.volume → HasSum (fun i => co i * (∫ v, h v * (((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) * Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)))))) (∫ v, h v * f v)) := by
  intro χ C hC hχ hχ01 hχs hχd hpart R a₀ a₁ A hR ha₀ hA
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈A⌉₊ := ⟨_, rfl⟩
  have hqA : A ≤ q := hq ▸ Nat.le_ceil A
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := by linarith
    exact_mod_cast this
  haveI : NeZero q := ⟨hq0.ne'⟩
  refine ⟨R + 2, q * q, by linarith, by linarith, Nat.mul_pos hq0 hq0, ?_⟩
  intro D hD
  have hD1 : 1 ≤ D := by linarith
  set B : ℝ := C + 4 * D * A ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨canonConst C B, fun k => C * B ^ k * (k ! : ℝ) ^ 3, one_le_canonConst hC hB0, ?_⟩
  intro lam hlam σ hσ ζ Φ hΦ hζ hsym hell hgev hgrad ρ hρ f hf hfsupp
  -- scale facts
  have hlam0 : 0 < lam := by linarith
  have hρpos : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos hlam0 _
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hscale : lam * ρ ^ 2 = 1 := by
    have hρsq : ρ ^ 2 = lam⁻¹ := by
      rw [hρ, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam0.le]
      norm_num [Real.rpow_neg_one]
    rw [hρsq, mul_inv_cancel₀ hlam0.ne']
  -- the phase class
  have hζ' : ContDiff ℝ ∞ (fun q : E2 × E2 => ζ q.1 q.2) := hζ
  have hgevP : ∀ (j : ℕ) (q : E2 × E2), ‖iteratedFDeriv ℝ j (pDeriv ζ) q‖ ≤
      A ^ (j + 1) * (j ! : ℝ) ^ 3 := hgev
  have hAζ : ∀ q : E2 × E2, ‖pDeriv ζ q‖ ≤ A := fun q => by
    have := hgevP 0 q
    simpa using this
  have hdef : ∀ v p u : E2, a₀ * ‖u‖ ^ 2 ≤ σ * ⟪fderiv ℝ (ζ v) p u, u⟫ :=
    fun v p u => (hell v p u).1
  have hlip : ∀ v p p', ‖ζ v p - ζ v p'‖ ≤ A * ‖p - p'‖ := norm_sub_le hζ' hAζ
  -- matched positions
  let Xs : (Fin 2 → ℤ) → (Fin 2 → ℤ) → E2 := fun k n =>
    (1 / 2 : ℝ) • ctr ρ k + zetaInv hζ' hσ ha₀ hdef hAζ (ctr ρ k)
      (ζ (ctr ρ k) (-(1 / 2 : ℝ) • ctr ρ k) + fq ρ n)
  have hXs : ∀ k n, ζ (ctr ρ k) (Xs k n - (1 / 2 : ℝ) • ctr ρ k) =
      ζ (ctr ρ k) (-(1 / 2 : ℝ) • ctr ρ k) + fq ρ n := by
    intro k n
    simp only [Xs, add_sub_cancel_left]
    exact zeta_zetaInv hζ' hσ ha₀ hdef hAζ _ _
  have hfreq : ∀ k n, freq ζ (ctr ρ k) (Xs k n) = fq ρ n := by
    intro k n
    simp only [freq]
    rw [hXs]
    abel
  -- the finitely many windows meeting the input support
  have hKfin : Set.Finite {k : Fin 2 → ℤ | ‖ctr ρ k‖ ≤ R + 2} := by
    set M : ℤ := ⌈(R + 2) / ρ⌉ with hM
    apply (Set.finite_Icc (fun _ : Fin 2 => -M) (fun _ => M)).subset
    intro k hk
    simp only [Set.mem_setOf_eq] at hk
    have hcoord : ∀ j, |(k j : ℝ)| ≤ (R + 2) / ρ := by
      intro j
      rw [le_div_iff₀ hρpos]
      calc |(k j : ℝ)| * ρ = |(ctr ρ k) j| := by
            simp [ctr, abs_mul, abs_of_pos hρpos, mul_comm]
        _ ≤ ‖ctr ρ k‖ := abs_apply_le_norm _ _
        _ ≤ R + 2 := hk
    constructor
    · intro j
      have h1 := (abs_le.mp (hcoord j)).1
      have h2 : -(M : ℝ) ≤ -((R + 2) / ρ) := by
        have := Int.le_ceil ((R + 2) / ρ)
        linarith
      have : (-M : ℝ) ≤ (k j : ℝ) := by linarith
      exact_mod_cast this
    · intro j
      have h1 := (abs_le.mp (hcoord j)).2
      have := Int.le_ceil ((R + 2) / ρ)
      have : (k j : ℝ) ≤ (M : ℝ) := by linarith
      exact_mod_cast this
  set K : Finset (Fin 2 → ℤ) := hKfin.toFinset with hKdef
  have hmemK : ∀ k, k ∈ K ↔ ‖ctr ρ k‖ ≤ R + 2 := fun k => hKfin.mem_toFinset
  have h0K : (0 : Fin 2 → ℤ) ∈ K := by
    rw [hmemK]
    have : ctr ρ 0 = 0 := by
      ext j
      simp [ctr]
    rw [this, norm_zero]
    linarith
  -- the index set
  let T := ↥({p | p.1 ∈ K} : Set ((Fin 2 → ℤ) × (Fin 2 → ℤ)))
  haveI : Infinite T := Infinite.of_injective
    (fun n : Fin 2 → ℤ => (⟨(0, n), h0K⟩ : T))
    (fun a b h => by
      have := congrArg (fun t : T => t.1.2) h
      simpa using this)
  obtain ⟨e⟩ : Nonempty (ℕ ≃ T) := nonempty_equiv_of_countable
  -- the frame
  let w : (Fin 2 → ℤ) → E2 → ℂ := frameWindow χ ρ (ctr ρ)
  let m : E2 → ℂ := refMult Φ lam
  have hw : ∀ k, Measurable (w k) := fun k =>
    (Complex.continuous_ofReal.comp (hχ.continuous.comp
      ((continuous_id.sub continuous_const).const_smul ρ⁻¹))).measurable
  have hm : Measurable m :=
    (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_phi_slice hΦ (1 / 2) 0)))).neg)).measurable
  have hm1 : ∀ v, ‖m v‖ = 1 := by
    intro v
    simp only [m, refMult]
    rw [show -(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ)) =
      Complex.I * ((-(lam * Φ (1 / 2) 0 v) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_I_mul_ofReal _
  have hshift : ∀ (k : Fin 2 → ℤ) (v : E2), ρ⁻¹ • (v - ctr ρ k) = ρ⁻¹ • v - latt k := by
    intro k v
    rw [ctr, smul_sub, smul_smul, inv_mul_cancel₀ hρpos.ne', one_smul]
  have hpart' : ∀ v, HasSum (fun k => ‖w k v‖ ^ 2) 1 := by
    intro v
    have h := hpart (ρ⁻¹ • v)
    convert h using 1
    funext k
    simp only [w, frameWindow, hshift, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  have hwsupp : ∀ k v, w k v ≠ 0 → ‖v - ctr ρ k‖ ≤ 2 * ρ := by
    intro k v hk
    have h1 : χ (ρ⁻¹ • (v - ctr ρ k)) ≠ 0 := by
      intro h0; apply hk; simp [w, frameWindow, h0]
    have h2 := hχs _ h1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρpos.le), inv_mul_le_iff₀ hρpos] at h2
    linarith
  have hsupp' : ∀ k v, w k v ≠ 0 → ∀ i, |v i - ctr ρ k i| < 5 * ρ / 2 := by
    intro k v hk i
    have h1 := hwsupp k v hk
    have h2 : |(v - ctr ρ k) i| ≤ ‖v - ctr ρ k‖ := abs_apply_le_norm _ _
    simp only [PiLp.sub_apply] at h2
    linarith
  have hs5 : 0 < 5 * ρ := by positivity
  have hwK : ∀ k v, w k v ≠ 0 → ‖v‖ ≤ R → k ∈ K := by
    intro k v hk hv
    rw [hmemK]
    have h1 := hwsupp k v hk
    calc ‖ctr ρ k‖ = ‖v - (v - ctr ρ k)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v‖ + ‖v - ctr ρ k‖ := norm_sub_le _ _
      _ ≤ R + 2 * ρ := by linarith
      _ ≤ R + 2 := by linarith
  have hcoef0 : ∀ (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)), p.1 ∉ K →
      planeCoef w m (ctr ρ) (5 * ρ) p.1 p.2 f = 0 := by
    intro p hp
    simp only [planeCoef]
    have : (fun v => conj (planeAtom w m (ctr ρ) (5 * ρ) p.1 p.2 v) * f v) = fun _ => 0 := by
      funext v
      by_cases hfv : f v = 0
      · simp [hfv]
      · have hv : ‖v‖ ≤ R := by
          by_contra hcon
          exact hfv (hfsupp v (by simpa using hcon))
        have hw0 : w p.1 v = 0 := by
          by_contra hne
          exact hp (hwK p.1 v hne hv)
        simp [planeAtom, hw0]
    rw [this, integral_zero]
  -- the data
  let V : ℕ → E2 := fun i => ctr ρ (e i).1.1
  let X : ℕ → E2 := fun i => Xs (e i).1.1 (e i).1.2
  let η : ℕ → E2 → ℂ := fun i => win χ Φ lam ρ (V i) (X i) (freq ζ (V i) (X i))
  let θ : ℕ → E2 → ℂ := fun i v => ((canonConst C B)⁻¹ : ℂ) * conj (η i v)
  let co : ℕ → ℂ := fun i => (5 : ℂ)⁻¹ * planeCoef w m (ctr ρ) (5 * ρ) (e i).1.1 (e i).1.2 f
  let colEq : ZMod q × ZMod q ≃ Fin (q * q) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, ZMod.card])
  let col : ℕ → Fin (q * q) := fun i => colEq (((e i).1.2 0 : ZMod q), ((e i).1.2 1 : ZMod q))
  -- atom identities
  have hI1 : ∀ i v, rootAtom Φ lam ρ (V i) (X i) (η i) v =
      refAtom χ Φ lam ρ (V i) (freq ζ (V i) (X i)) v := fun i v =>
    rootAtom_win χ hρpos.ne' (V i) (X i) _ v
  have hI2 : ∀ i v, rootAtom Φ lam ρ (V i) (X i) (η i) v =
      5 * planeAtom w m (ctr ρ) (5 * ρ) (e i).1.1 (e i).1.2 v := by
    intro i v
    rw [hI1]
    simp only [V, X]
    rw [hfreq]
    exact refAtom_eq_planeAtom χ hρpos hscale (ctr ρ) (e i).1.1 (e i).1.2 v
  refine ⟨V, X, η, θ, co, col, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- separation within colors
    intro i j hij hcol
    have hpq : (e i).1 ≠ (e j).1 := by
      intro h
      exact hij (e.injective (Subtype.ext h))
    have hc := colEq.injective hcol
    simp only [Prod.mk.injEq] at hc
    have hdvd : ∀ l, (q : ℤ) ∣ (e i).1.2 l - (e j).1.2 l := by
      intro l
      fin_cases l
      · have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hc.1.symm
        simpa using this
      · have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hc.2.symm
        simpa using this
    exact sites_separated hρpos hlip Xs hXs hq0 hqA (k := (e i).1.1) (k' := (e j).1.1)
      (n := (e i).1.2) (n' := (e j).1.2) (by simpa using hpq) hdvd
  · -- centers in the ball of radius S
    intro i
    exact (hmemK _).mp (e i).2
  · -- finitely many positions in each ball
    intro d
    set Mb : ℝ := A * d / ((2 * π / 5) * ρ) with hMb
    set Sb : Set T := {t | ∀ l, |((t.1.2 l : ℤ) : ℝ)| ≤ Mb} with hSb
    have hbox : Set.Finite {n : Fin 2 → ℤ | ∀ l, |((n l : ℤ) : ℝ)| ≤ Mb} := by
      apply (Set.finite_Icc (fun _ : Fin 2 => -⌈Mb⌉) (fun _ => ⌈Mb⌉)).subset
      intro n hn
      simp only [Set.mem_setOf_eq] at hn
      constructor
      · intro l
        have h1 := (abs_le.mp (hn l)).1
        have := Int.le_ceil Mb
        have : (-(⌈Mb⌉ : ℝ)) ≤ (n l : ℝ) := by linarith
        exact_mod_cast this
      · intro l
        have h1 := (abs_le.mp (hn l)).2
        have := Int.le_ceil Mb
        have : (n l : ℝ) ≤ (⌈Mb⌉ : ℝ) := by linarith
        exact_mod_cast this
    have hSfin : Sb.Finite := by
      apply Set.Finite.of_finite_image _ (Subtype.val_injective.injOn)
      apply ((K.finite_toSet).prod hbox).subset
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨t.2, ht⟩
    apply (hSfin.preimage (e.injective.injOn)).subset
    intro i hi
    simp only [Set.mem_setOf_eq] at hi
    simp only [Set.mem_preimage, hSb, Set.mem_setOf_eq]
    intro l
    exact abs_mode_le hρpos hlip Xs hXs hi (by linarith) l
  · -- the atom identity
    intro i v
    exact hI1 i v
  · -- atoms are square integrable
    intro i
    have h := memLp_refAtom (Φ := Φ) hχ.continuous hχs hΦ (lam := lam) hρpos (V i)
      (freq ζ (V i) (X i))
    have heq : (fun v => ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
        Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)))) =
        refAtom χ Φ lam ρ (V i) (freq ζ (V i) (X i)) := funext (hI1 i)
    rw [heq]
    exact h
  · -- local window bounds, canonical windows and coefficient bounds
    intro i hX
    have hwin := contDiff_win hχ hζ' hgrad lam ρ (V i) (X i) (freq ζ (V i) (X i))
    have hwins : ∀ v, η i v ≠ 0 → ‖v‖ ≤ 2 := fun v hv => hχs v (win_ne_zero hv)
    have hwind : ∀ k v, ‖iteratedFDeriv ℝ k (η i) v‖ ≤ C * B ^ k * (k ! : ℝ) ^ 3 :=
      fun k v => norm_iteratedFDeriv_win_le hC hχ hχs hχd hζ' hA hgevP hgrad hlam0.le hρpos.le
        hρ1 hscale hD1 hX k v
    refine ⟨hwin, fun v hv => (hwins v hv).trans (by linarith), hwind,
      canonical_of_gevrey hwin hwins hC hB0 hwind, ?_⟩
    -- the coefficient against the canonical window
    have hK0 : 0 < canonConst C B := lt_of_lt_of_le one_pos (one_le_canonConst hC hB0)
    have hint : planeCoef w m (ctr ρ) (5 * ρ) (e i).1.1 (e i).1.2 f =
        ((5 : ℂ)⁻¹ * (canonConst C B : ℂ) * ((ρ⁻¹ : ℝ) : ℂ)) *
          ∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)) *
            θ i (ρ⁻¹ • (v - V i)) * f v := by
      rw [← integral_const_mul]
      simp only [planeCoef]
      congr 1
      funext v
      have h5 : planeAtom w m (ctr ρ) (5 * ρ) (e i).1.1 (e i).1.2 v =
          (5 : ℂ)⁻¹ * rootAtom Φ lam ρ (V i) (X i) (η i) v := by
        rw [hI2]; field_simp
      rw [h5]
      simp only [rootAtom, θ, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj,
        map_neg, Complex.conj_I]
      have hK0C : (canonConst C B : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
      have hconj5 : (starRingEnd ℂ) (5 : ℂ) = 5 := by
        rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
      rw [hconj5]
      field_simp
    have hco : co i = ((25 : ℂ)⁻¹ * (canonConst C B : ℂ) * ((ρ⁻¹ : ℝ) : ℂ)) *
        ∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)) *
          θ i (ρ⁻¹ • (v - V i)) * f v := by
      simp only [co]
      rw [hint]
      ring
    rw [hco, norm_mul, mul_pow]
    have hn : ‖((25 : ℂ)⁻¹ * (canonConst C B : ℂ) * ((ρ⁻¹ : ℝ) : ℂ))‖ =
        (25 : ℝ)⁻¹ * canonConst C B * ρ⁻¹ := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hK0.le, Real.norm_of_nonneg (inv_nonneg.mpr hρpos.le)]
      norm_num
    rw [hn]
    have hI0 : 0 ≤ ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)) *
        θ i (ρ⁻¹ • (v - V i)) * f v‖ := norm_nonneg _
    calc ((25 : ℝ)⁻¹ * canonConst C B * ρ⁻¹) ^ 2 *
          ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)) *
            θ i (ρ⁻¹ • (v - V i)) * f v‖ ^ 2
        = ((25 : ℝ)⁻¹) ^ 2 * (canonConst C B ^ 2 * (ρ⁻¹ *
          ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)) *
            θ i (ρ⁻¹ • (v - V i)) * f v‖) ^ 2) := by ring
      _ ≤ 1 * (canonConst C B ^ 2 * (ρ⁻¹ *
          ‖∫ v, Complex.exp (Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)) *
            θ i (ρ⁻¹ • (v - V i)) * f v‖) ^ 2) := by
          gcongr
          norm_num
      _ = _ := one_mul _
  · -- coefficient energy
    intro s
    have hsq := hasSum_planeFrame_sq hw hm hm1 hpart' hs5 hsupp' hf
    have hsqN := hasSum_restrict_transport hsq K
      (fun p hp => by rw [hcoef0 p hp, norm_zero]; ring) e
    have hle := sum_le_hasSum s (fun i _ => by positivity) hsqN
    have hnorm : ∀ i, ‖co i‖ ^ 2 = (25 : ℝ)⁻¹ *
        ‖planeCoef w m (ctr ρ) (5 * ρ) (e i).1.1 (e i).1.2 f‖ ^ 2 := by
      intro i
      simp only [co, norm_mul, norm_inv, mul_pow]
      norm_num
    simp_rw [hnorm]
    rw [← Finset.mul_sum, ← integral_norm_sq_eq hf]
    have hK1 : 1 ≤ canonConst C B ^ 2 := one_le_pow₀ (one_le_canonConst hC hB0)
    have hI0 : 0 ≤ ∫ v, ‖f v‖ ^ 2 := integral_nonneg fun v => by positivity
    calc (25 : ℝ)⁻¹ * ∑ i ∈ s, ‖planeCoef w m (ctr ρ) (5 * ρ) (e i).1.1 (e i).1.2 f‖ ^ 2
        ≤ (25 : ℝ)⁻¹ * ∫ v, ‖f v‖ ^ 2 := by gcongr
      _ ≤ 1 * ∫ v, ‖f v‖ ^ 2 := by gcongr; norm_num
      _ ≤ canonConst C B ^ 2 * ∫ v, ‖f v‖ ^ 2 := by gcongr
  · -- the weak expansion
    intro h hh
    have hh' : MemLp (fun v => conj (h v)) 2 volume :=
      hh.of_le_mul (c := (1 : ℝ)) (Complex.continuous_conj.comp_aestronglyMeasurable
        hh.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => by simp)
    have hfr := hasSum_planeFrame hw hm hm1 hpart' hs5 hsupp' hf hh'
    have hfrN := hasSum_restrict_transport hfr K
      (fun p hp => by rw [hcoef0 p hp, mul_zero]) e
    simp only [Complex.conj_conj] at hfrN
    convert hfrN using 1
    funext i
    have hat : (∫ v, h v * (((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
        Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ))))) =
        5 * conj (planeCoef w m (ctr ρ) (5 * ρ) (e i).1.1 (e i).1.2 (fun v => conj (h v))) := by
      simp only [planeCoef]
      rw [← integral_conj, ← integral_const_mul]
      congr 1
      funext v
      have := hI2 i v
      simp only [rootAtom] at this
      rw [this]
      simp only [map_mul, Complex.conj_conj]
      ring
    rw [hat]
    simp only [co]
    field_simp


end Submission.Obl.br3_reference_phase_root_fourier_frame.Main
