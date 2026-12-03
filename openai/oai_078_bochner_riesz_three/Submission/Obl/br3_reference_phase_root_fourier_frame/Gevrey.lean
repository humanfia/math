import Mathlib

/-
Adapted from session x0118, o033 branch x0118, commit 189d32a,
Submission/Obl/br3_restricted_of_positive_transport/GevreyExp.lean (developed in this LOT tree),
renamed into this obligation's namespace. Additions at the end of the file are new.
-/

/-!
# Gevrey bounds for unit phase factors and products

If the derivatives of order `j ≥ 1` of a real phase `θ` at a point are at most `A^j (j!)^s`
(`s ≥ 1`), the `n`-th derivative of `v ↦ exp(i θ(v))` there is at most `(2A)^n (n!)^s`.
The proof is the Leibniz recursion `D(e^{iθ}) = e^{iθ} · i Dθ`, closed by the factorial
inequality `C(n,i) (i!)^s ((n+1-i)!)^s ≤ ((n+1)!)^s`.  Products of two Gevrey functions are
Gevrey of the same order.  These are the amplitude estimates needed to place the atoms of the
packet decomposition (Lemma 9.3 of the paper) in a fixed Gevrey window class.
-/

open scoped Nat

namespace Submission.Obl.br3_reference_phase_root_fourier_frame.Gevrey

theorem choose_mul_factorial_pow_le {n i s : ℕ} (hi : i ≤ n) (hs : 1 ≤ s) :
    n.choose i * (i ! ^ s * (n + 1 - i)! ^ s) ≤ (n + 1)! ^ s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h1 : n.choose i * i ! * (n - i)! = n ! := Nat.choose_mul_factorial_mul_factorial hi
  have h2 : (n + 1 - i)! = (n + 1 - i) * (n - i)! := by
    rw [show n + 1 - i = (n - i) + 1 by omega, Nat.factorial_succ]
  have h3 : i ! * (n + 1 - i)! ≤ (n + 1)! := by
    have hd := Nat.factorial_mul_factorial_dvd_factorial_add i (n + 1 - i)
    rw [show i + (n + 1 - i) = n + 1 by omega] at hd
    exact Nat.le_of_dvd (Nat.factorial_pos _) hd
  have h4 : n.choose i * i ! * (n + 1 - i)! ≤ (n + 1)! := by
    rw [h2, show n.choose i * i ! * ((n + 1 - i) * (n - i)!) =
      (n + 1 - i) * (n.choose i * i ! * (n - i)!) by ring, h1, Nat.factorial_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  calc n.choose i * (i ! ^ (t + 1) * (n + 1 - i)! ^ (t + 1))
      = (n.choose i * i ! * (n + 1 - i)!) * (i ! * (n + 1 - i)!) ^ t := by ring
    _ ≤ (n + 1)! * (n + 1)! ^ t := Nat.mul_le_mul h4 (Nat.pow_le_pow_left h3 t)
    _ = (n + 1)! ^ (t + 1) := by ring

theorem choose_mul_factorial_pow_le' {n i s : ℕ} (hi : i ≤ n) (hs : 1 ≤ s) :
    n.choose i * (i ! ^ s * (n - i)! ^ s) ≤ n ! ^ s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h1 : n.choose i * i ! * (n - i)! = n ! := Nat.choose_mul_factorial_mul_factorial hi
  have h3 : i ! * (n - i)! ≤ n ! := by
    have hd := Nat.factorial_mul_factorial_dvd_factorial_add i (n - i)
    rw [show i + (n - i) = n by omega] at hd
    exact Nat.le_of_dvd (Nat.factorial_pos _) hd
  calc n.choose i * (i ! ^ (t + 1) * (n - i)! ^ (t + 1))
      = (n.choose i * i ! * (n - i)!) * (i ! * (n - i)!) ^ t := by ring
    _ ≤ n ! * n ! ^ t := by rw [h1]; exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h3 t)
    _ = n ! ^ (t + 1) := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplication of a real number by `i`, as a real-linear map into `ℂ`. -/
noncomputable def mulI : ℝ →L[ℝ] ℂ := (1 : ℝ →L[ℝ] ℝ).smulRight Complex.I

theorem norm_mulI : ‖mulI‖ ≤ 1 := by
  unfold mulI
  rw [ContinuousLinearMap.norm_smulRight_apply, Complex.norm_I, mul_one]
  exact ContinuousLinearMap.norm_id_le

/-- The linear map `M ↦ i · M` from real to complex covectors; its norm is at most one. -/
noncomputable def iCovector : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℂ) :=
  ContinuousLinearMap.compL ℝ E ℝ ℂ mulI

theorem iCovector_apply (M : E →L[ℝ] ℝ) (u : E) :
    (iCovector : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℂ)) M u = Complex.I * (M u : ℂ) := by
  simp [iCovector, mulI, mul_comm]

theorem norm_iCovector_le : ‖(iCovector : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℂ))‖ ≤ 1 := by
  unfold iCovector
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => ?_
  calc ‖ContinuousLinearMap.compL ℝ E ℝ ℂ mulI M‖ ≤ ‖mulI‖ * ‖M‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖M‖ := mul_le_mul_of_nonneg_right norm_mulI (norm_nonneg _)

theorem hasFDerivAt_cexp_I {θ : E → ℝ} (hθ : Differentiable ℝ θ) (w : E) :
    HasFDerivAt (fun w => Complex.exp (Complex.I * (θ w : ℂ)))
      (Complex.exp (Complex.I * (θ w : ℂ)) • iCovector (fderiv ℝ θ w)) w := by
  have h1 : HasFDerivAt (fun w => (θ w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ θ w)) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w (hθ w).hasFDerivAt
  have h2 := (h1.const_mul Complex.I).cexp
  convert h2 using 2
  ext u
  simp [iCovector_apply]

/-- **Gevrey bound for a unit phase factor**, pointwise. -/
theorem norm_iteratedFDeriv_cexp_I_le {θ : E → ℝ}
    (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) {A : ℝ} (hA : 0 ≤ A) {s : ℕ} (hs : 1 ≤ s)
    (v : E) (hb : ∀ j : ℕ, ‖iteratedFDeriv ℝ (j + 1) θ v‖ ≤ A ^ (j + 1) * ((j + 1)! : ℝ) ^ s) :
    ∀ n : ℕ, ‖iteratedFDeriv ℝ n (fun w => Complex.exp (Complex.I * (θ w : ℂ))) v‖ ≤
      (2 * A) ^ n * (n ! : ℝ) ^ s := by
  set g : E → ℂ := fun w => Complex.exp (Complex.I * (θ w : ℂ)) with hg_def
  have hdiff : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hgsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθ)).cexp)
  set h : E → (E →L[ℝ] ℂ) := fun w => iCovector (fderiv ℝ θ w) with hh_def
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ θ) :=
    hθ.fderiv_right (by simp)
  have hhsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := iCovector.contDiff.comp hfd
  have hderiv : fderiv ℝ g = fun w => g w • h w := by
    funext w
    exact (hasFDerivAt_cexp_I hdiff w).fderiv
  have hhbound : ∀ m : ℕ, ‖iteratedFDeriv ℝ m h v‖ ≤ A ^ (m + 1) * ((m + 1)! : ℝ) ^ s := by
    intro m
    have h1 : ‖iteratedFDeriv ℝ m h v‖ ≤
        ‖(iCovector : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℂ))‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ θ) v‖ :=
      ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hfd.contDiffAt (by exact_mod_cast le_top)
    rw [norm_iteratedFDeriv_fderiv] at h1
    calc ‖iteratedFDeriv ℝ m h v‖ ≤ 1 * ‖iteratedFDeriv ℝ (m + 1) θ v‖ :=
          h1.trans (mul_le_mul_of_nonneg_right norm_iCovector_le (norm_nonneg _))
      _ ≤ A ^ (m + 1) * ((m + 1)! : ℝ) ^ s := by rw [one_mul]; exact hb m
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [norm_iteratedFDeriv_zero]
      simp [hg_def, Complex.norm_exp_I_mul_ofReal]
    · rw [← norm_iteratedFDeriv_fderiv, hderiv]
      refine (norm_iteratedFDeriv_smul_le hgsmooth hhsmooth v (by exact_mod_cast le_top)).trans ?_
      have hterm : ∀ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g v‖ * ‖iteratedFDeriv ℝ (m - i) h v‖ ≤
            ((m + 1)! : ℝ) ^ s * (2 ^ i * A ^ (m + 1)) := by
        intro i hi
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hgi := ih i (by omega)
        have hhi := hhbound (m - i)
        rw [show m - i + 1 = m + 1 - i by omega] at hhi
        have hfac : (m.choose i : ℝ) * ((i ! : ℝ) ^ s * ((m + 1 - i)! : ℝ) ^ s) ≤
            ((m + 1)! : ℝ) ^ s := by
          exact_mod_cast choose_mul_factorial_pow_le hi' hs
        calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g v‖ * ‖iteratedFDeriv ℝ (m - i) h v‖
            ≤ (m.choose i : ℝ) * ((2 * A) ^ i * (i ! : ℝ) ^ s) *
                (A ^ (m + 1 - i) * ((m + 1 - i)! : ℝ) ^ s) := by
              gcongr
          _ = ((m.choose i : ℝ) * ((i ! : ℝ) ^ s * ((m + 1 - i)! : ℝ) ^ s)) *
                (2 ^ i * (A ^ i * A ^ (m + 1 - i))) := by ring
          _ = ((m.choose i : ℝ) * ((i ! : ℝ) ^ s * ((m + 1 - i)! : ℝ) ^ s)) *
                (2 ^ i * A ^ (m + 1)) := by
              rw [← pow_add, show i + (m + 1 - i) = m + 1 by omega]
          _ ≤ ((m + 1)! : ℝ) ^ s * (2 ^ i * A ^ (m + 1)) := by
              gcongr
      calc ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g v‖ * ‖iteratedFDeriv ℝ (m - i) h v‖
          ≤ ∑ i ∈ Finset.range (m + 1), ((m + 1)! : ℝ) ^ s * (2 ^ i * A ^ (m + 1)) :=
            Finset.sum_le_sum hterm
        _ = ((m + 1)! : ℝ) ^ s * A ^ (m + 1) * ∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ((m + 1)! : ℝ) ^ s * A ^ (m + 1) * 2 ^ (m + 1) := by
            gcongr
            have := geom_sum_eq (x := (2 : ℝ)) (by norm_num) (m + 1)
            rw [this]
            norm_num
        _ = (2 * A) ^ (m + 1) * ((m + 1)! : ℝ) ^ s := by ring

end Submission.Obl.br3_reference_phase_root_fourier_frame.Gevrey

namespace Submission.Obl.br3_reference_phase_root_fourier_frame.Gevrey

open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Gevrey bound for a product**, pointwise: Gevrey bounds of the same order `s` multiply,
with the geometric constants adding. -/
theorem norm_iteratedFDeriv_mul_gevrey_le {f g : E → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    {Kf Kg Af Ag : ℝ} (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag) {s : ℕ} (hs : 1 ≤ s) (v : E)
    (hfb : ∀ k : ℕ, ‖iteratedFDeriv ℝ k f v‖ ≤ Kf * Af ^ k * (k ! : ℝ) ^ s)
    (hgb : ∀ k : ℕ, ‖iteratedFDeriv ℝ k g v‖ ≤ Kg * Ag ^ k * (k ! : ℝ) ^ s) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun w => f w * g w) v‖ ≤ Kf * Kg * (Af + Ag) ^ n * (n ! : ℝ) ^ s := by
  have hKf : 0 ≤ Kf := by
    have := (norm_nonneg _).trans (hfb 0)
    simpa using this
  have hKg : 0 ≤ Kg := by
    have := (norm_nonneg _).trans (hgb 0)
    simpa using this
  refine (norm_iteratedFDeriv_mul_le hf hg v (by exact_mod_cast le_top)).trans ?_
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (n - i) g v‖ ≤
        Kf * Kg * (n ! : ℝ) ^ s * ((n.choose i : ℝ) * (Af ^ i * Ag ^ (n - i))) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfac : (n.choose i : ℝ) * ((i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s) ≤ (n ! : ℝ) ^ s := by
      exact_mod_cast choose_mul_factorial_pow_le' hi' hs
    have hc1 : (1 : ℝ) ≤ n.choose i := by exact_mod_cast Nat.choose_pos hi'
    calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (n - i) g v‖
        ≤ (n.choose i : ℝ) * (Kf * Af ^ i * (i ! : ℝ) ^ s) *
            (Kg * Ag ^ (n - i) * ((n - i)! : ℝ) ^ s) := by
          gcongr
          · exact hfb i
          · exact hgb (n - i)
      _ = Kf * Kg * ((n.choose i : ℝ) * ((i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s)) *
            (Af ^ i * Ag ^ (n - i)) := by ring
      _ ≤ Kf * Kg * (n ! : ℝ) ^ s * (Af ^ i * Ag ^ (n - i)) := by gcongr
      _ ≤ Kf * Kg * (n ! : ℝ) ^ s * ((n.choose i : ℝ) * (Af ^ i * Ag ^ (n - i))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hc1) (by positivity)
  calc ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (n - i) g v‖
      ≤ ∑ i ∈ Finset.range (n + 1),
          Kf * Kg * (n ! : ℝ) ^ s * ((n.choose i : ℝ) * (Af ^ i * Ag ^ (n - i))) :=
        Finset.sum_le_sum hterm
    _ = Kf * Kg * (n ! : ℝ) ^ s * (Af + Ag) ^ n := by
        rw [← Finset.mul_sum, add_pow]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = Kf * Kg * (Af + Ag) ^ n * (n ! : ℝ) ^ s := by ring

end Submission.Obl.br3_reference_phase_root_fourier_frame.Gevrey

/-! ### Additions (x0230): linear compositions, real and imaginary parts, real products -/

namespace Submission.Obl.br3_reference_phase_root_fourier_frame.Gevrey

open scoped Nat ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Precomposition with a continuous linear map. -/
theorem norm_iteratedFDeriv_comp_clm_le {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F)
    (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖ ^ n := by
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  have h := (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ => L)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

/-- The real part does not increase derivative norms. -/
theorem norm_iteratedFDeriv_re_le {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => (F y).re) x‖ ≤ ‖iteratedFDeriv ℝ n F x‖ := by
  have h := Complex.reCLM.norm_iteratedFDeriv_comp_left (f := F) (x := x) (n := n)
    hF.contDiffAt (by exact_mod_cast le_top)
  rw [Complex.reCLM_norm, one_mul] at h
  exact h

/-- The imaginary part does not increase derivative norms. -/
theorem norm_iteratedFDeriv_im_le {F : E → ℂ} (hF : ContDiff ℝ ∞ F) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => (F y).im) x‖ ≤ ‖iteratedFDeriv ℝ n F x‖ := by
  have h := Complex.imCLM.norm_iteratedFDeriv_comp_left (f := F) (x := x) (n := n)
    hF.contDiffAt (by exact_mod_cast le_top)
  rw [Complex.imCLM_norm, one_mul] at h
  exact h

/-- **Gevrey bound for a product of real functions**, pointwise. -/
theorem norm_iteratedFDeriv_mul_gevrey_le_real {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {Kf Kg Af Ag : ℝ} (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag) {s : ℕ} (hs : 1 ≤ s) (v : E)
    (hfb : ∀ k : ℕ, ‖iteratedFDeriv ℝ k f v‖ ≤ Kf * Af ^ k * (k ! : ℝ) ^ s)
    (hgb : ∀ k : ℕ, ‖iteratedFDeriv ℝ k g v‖ ≤ Kg * Ag ^ k * (k ! : ℝ) ^ s) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun w => f w * g w) v‖ ≤ Kf * Kg * (Af + Ag) ^ n * (n ! : ℝ) ^ s := by
  have hKf : 0 ≤ Kf := by
    have := (norm_nonneg _).trans (hfb 0)
    simpa using this
  have hKg : 0 ≤ Kg := by
    have := (norm_nonneg _).trans (hgb 0)
    simpa using this
  refine (norm_iteratedFDeriv_mul_le hf hg v (by exact_mod_cast le_top)).trans ?_
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (n - i) g v‖ ≤
        Kf * Kg * (n ! : ℝ) ^ s * ((n.choose i : ℝ) * (Af ^ i * Ag ^ (n - i))) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfac : (n.choose i : ℝ) * ((i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s) ≤ (n ! : ℝ) ^ s := by
      exact_mod_cast choose_mul_factorial_pow_le' hi' hs
    have hc1 : (1 : ℝ) ≤ n.choose i := by exact_mod_cast Nat.choose_pos hi'
    calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (n - i) g v‖
        ≤ (n.choose i : ℝ) * (Kf * Af ^ i * (i ! : ℝ) ^ s) *
            (Kg * Ag ^ (n - i) * ((n - i)! : ℝ) ^ s) := by
          gcongr
          · exact hfb i
          · exact hgb (n - i)
      _ = Kf * Kg * ((n.choose i : ℝ) * ((i ! : ℝ) ^ s * ((n - i)! : ℝ) ^ s)) *
            (Af ^ i * Ag ^ (n - i)) := by ring
      _ ≤ Kf * Kg * (n ! : ℝ) ^ s * (Af ^ i * Ag ^ (n - i)) := by gcongr
      _ ≤ Kf * Kg * (n ! : ℝ) ^ s * ((n.choose i : ℝ) * (Af ^ i * Ag ^ (n - i))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hc1) (by positivity)
  calc ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f v‖ * ‖iteratedFDeriv ℝ (n - i) g v‖
      ≤ ∑ i ∈ Finset.range (n + 1),
          Kf * Kg * (n ! : ℝ) ^ s * ((n.choose i : ℝ) * (Af ^ i * Ag ^ (n - i))) :=
        Finset.sum_le_sum hterm
    _ = Kf * Kg * (n ! : ℝ) ^ s * (Af + Ag) ^ n := by
        rw [← Finset.mul_sum, add_pow]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = Kf * Kg * (Af + Ag) ^ n * (n ! : ℝ) ^ s := by ring

end Submission.Obl.br3_reference_phase_root_fourier_frame.Gevrey
