import Submission.Obl.br3_finite_gevrey_packet_frame.Windows
import Submission.Obl.br3_reference_phase_root_fourier_frame.Main

open MeasureTheory Set
open scoped ContDiff Nat RealInnerProductSpace ComplexConjugate Real

namespace Submission.Obl.br3_finite_gevrey_packet_frame

open Submission.Obl.br3_reference_phase_root_fourier_frame
open Atoms PlaneFrame Sites ZetaInverse
open Submission.Obl.br3_uniform_reference_root_windows (modVec)

theorem finite_centers {s : ℝ} (hs : 0 < s) (S : ℝ) :
    Set.Finite {k : Fin 2 → ℤ | ‖ctr s k‖ ≤ S} := by
  apply (Set.finite_Icc (fun _ : Fin 2 => -⌈S / s⌉) (fun _ => ⌈S / s⌉)).subset
  intro k hk
  have hb (j : Fin 2) : |(k j : ℝ)| ≤ S / s := by
    rw [le_div_iff₀ hs]
    calc
      |(k j : ℝ)| * s = |(ctr s k) j| := by
        simp [ctr, abs_mul, abs_of_pos hs, mul_comm]
      _ ≤ ‖ctr s k‖ := abs_apply_le_norm _ _
      _ ≤ S := hk
  constructor
  · intro j
    have h1 := (abs_le.mp (hb j)).1
    have h2 := Int.le_ceil (S / s)
    have : (-(⌈S / s⌉ : ℤ) : ℝ) ≤ (k j : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro j
    have h1 := (abs_le.mp (hb j)).2
    have h2 := Int.le_ceil (S / s)
    have : (k j : ℝ) ≤ (⌈S / s⌉ : ℝ) := by linarith
    exact_mod_cast this

/-- A normalized tight frame with exact coefficients and bounded velocity centers. -/
theorem exists_frame {χ : E2 → ℝ} {K : ℝ} (hpart : SquarePartition χ K)
    (R a₀ A : ℝ) (hR : 1 ≤ R) (ha₀ : 0 < a₀) (hA : 1 ≤ A) :
    ∃ J : ℕ, 0 < J ∧
    ∀ (a₁ lam σ : ℝ), 2 ≤ lam → (σ = 1 ∨ σ = -1) →
    ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ), PhaseClass a₀ a₁ A σ ζ Φ →
    ∀ s : ℝ, s = lam ^ (-(1 : ℝ) / 2) →
    ∀ f : E2 → ℂ, MemLp f 2 volume →
    (∀ v, v ∉ Metric.closedBall 0 R → f v = 0) →
    ∃ (V X : ℕ → E2) (co : ℕ → ℂ) (col : ℕ → Fin J),
      (∀ i j, i ≠ j → col i = col j → s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖) ∧
      (∀ i, ‖V i‖ ≤ R + 2) ∧
      (∀ i, co i = ∫ v, star (atom Φ lam s (V i) (X i)
        (frameEta χ ζ Φ lam s (V i) (X i)) v) * f v) ∧
      HasSum (fun i => ‖co i‖ ^ 2) ((eLpNorm f 2 volume).toReal ^ 2) ∧
      (∀ h : E2 → ℂ, MemLp h 2 volume →
        HasSum (fun i => co i * ∫ v, h v * atom Φ lam s (V i) (X i)
          (frameEta χ ζ Φ lam s (V i) (X i)) v) (∫ v, h v * f v)) := by
  classical
  let q : ℕ := ⌈A⌉₊
  have hqA : A ≤ q := Nat.le_ceil A
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := lt_of_lt_of_le (by linarith) hqA
    exact_mod_cast this
  haveI : NeZero q := ⟨hq0.ne'⟩
  refine ⟨q * q, Nat.mul_pos hq0 hq0, ?_⟩
  intro a₁ lam σ hlam hσ ζ Φ hphase s hs f hf hfsupp
  obtain ⟨hs0, hs1, hscale⟩ :=
    Submission.Obl.br3_uniform_reference_root_windows.rho_facts hlam hs
  have hζ := hphase.2.1
  have hbound : ∀ x : E2 × E2,
      ‖Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.GramPhase.pDeriv ζ x‖ ≤ A := by
    intro x
    have hb := hphase.2.2.2.2.1 0 x
    simpa [Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.GramPhase.pDeriv,
      Function.uncurry] using hb
  have hdef : ∀ v p u : E2,
      a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u :=
    fun v p u => (hphase.2.2.2.1 v p u).1
  have hlip : ∀ v p p', ‖ζ v p - ζ v p'‖ ≤ A * ‖p - p'‖ := norm_sub_le hζ hbound
  let Xs : (Fin 2 → ℤ) → (Fin 2 → ℤ) → E2 := fun k n =>
    (1 / 2 : ℝ) • ctr s k + zetaInv hζ hσ ha₀ hdef hbound (ctr s k)
      (ζ (ctr s k) (-(1 / 2 : ℝ) • ctr s k) + fq s n)
  have hXs : ∀ k n, ζ (ctr s k) (Xs k n - (1 / 2 : ℝ) • ctr s k) =
      ζ (ctr s k) (-(1 / 2 : ℝ) • ctr s k) + fq s n := by
    intro k n
    simp only [Xs, add_sub_cancel_left]
    exact zeta_zetaInv hζ hσ ha₀ hdef hbound _ _
  have hfreq : ∀ k n, modVec ζ (ctr s k) (Xs k n) = fq s n := by
    intro k n
    dsimp only [modVec]
    rw [hXs]
    abel
  let centers := (finite_centers hs0 (R + 2)).toFinset
  have hcenters (k : Fin 2 → ℤ) : k ∈ centers ↔ ‖ctr s k‖ ≤ R + 2 :=
    (finite_centers hs0 (R + 2)).mem_toFinset
  have hzero : (0 : Fin 2 → ℤ) ∈ centers := by
    rw [hcenters]
    have : ctr s 0 = 0 := by ext j; simp [ctr]
    rw [this, norm_zero]
    linarith
  let T := ↥({p | p.1 ∈ centers} : Set ((Fin 2 → ℤ) × (Fin 2 → ℤ)))
  haveI : Infinite T := Infinite.of_injective
    (fun n : Fin 2 → ℤ => (⟨(0, n), hzero⟩ : T))
    (fun a b h => congrArg (fun t : T => t.1.2) h)
  let e : ℕ ≃ T := Classical.choice nonempty_equiv_of_countable
  let w := frameWindow χ s (ctr s)
  let m := refMult Φ lam
  have hw : ∀ k, Measurable (w k) := fun k =>
    (Complex.continuous_ofReal.comp (hpart.2.1.continuous.comp
      ((continuous_id.sub continuous_const).const_smul s⁻¹))).measurable
  have hm : Measurable m :=
    (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_phi_slice hphase.1 (1 / 2) 0)))).neg)).measurable
  have hm1 : ∀ v, ‖m v‖ = 1 := by
    intro v
    dsimp only [m, refMult]
    rw [show -(Complex.I * ((lam * Φ (1 / 2) 0 v : ℝ) : ℂ)) =
      Complex.I * ((-(lam * Φ (1 / 2) 0 v) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_I_mul_ofReal _
  have hshift (k : Fin 2 → ℤ) (v : E2) :
      s⁻¹ • (v - ctr s k) = s⁻¹ • v - latt k := by
    rw [ctr, smul_sub, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  have hpartition : ∀ v, HasSum (fun k => ‖w k v‖ ^ 2) 1 := by
    intro v
    convert hpart.2.2.2.2.2 (s⁻¹ • v) using 1
    funext k
    simp only [w, frameWindow, hshift, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  have hwsupp : ∀ k v, w k v ≠ 0 → ‖v - ctr s k‖ ≤ 2 * s := by
    intro k v hk
    have hχne : χ (s⁻¹ • (v - ctr s k)) ≠ 0 := by
      intro h
      exact hk (by simp [w, frameWindow, h])
    have h := hpart.2.2.2.1 _ hχne
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le), inv_mul_le_iff₀ hs0] at h
    linarith
  have hbox : ∀ k v, w k v ≠ 0 → ∀ j, |v j - ctr s k j| < 5 * s / 2 := by
    intro k v hk j
    have h1 := hwsupp k v hk
    have h2 := abs_apply_le_norm (v - ctr s k) j
    simp only [PiLp.sub_apply] at h2
    linarith
  have hcoefzero : ∀ p : (Fin 2 → ℤ) × (Fin 2 → ℤ), p.1 ∉ centers →
      planeCoef w m (ctr s) (5 * s) p.1 p.2 f = 0 := by
    intro p hp
    unfold planeCoef
    have hz : ∀ v, conj (planeAtom w m (ctr s) (5 * s) p.1 p.2 v) * f v = 0 := by
      intro v
      by_cases hfv : f v = 0
      · simp [hfv]
      · have hv : ‖v‖ ≤ R := by
          by_contra h
          apply hfv
          apply hfsupp v
          simpa using h
        have hwz : w p.1 v = 0 := by
          by_contra h
          apply hp
          rw [hcenters]
          calc
            ‖ctr s p.1‖ = ‖v - (v - ctr s p.1)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖v‖ + ‖v - ctr s p.1‖ := norm_sub_le _ _
            _ ≤ R + 2 * s := add_le_add hv (hwsupp p.1 v h)
            _ ≤ R + 2 := by linarith
        simp [planeAtom, hwz]
    simp_rw [hz]
    simp
  let V : ℕ → E2 := fun i => ctr s (e i).1.1
  let X : ℕ → E2 := fun i => Xs (e i).1.1 (e i).1.2
  let co : ℕ → ℂ := fun i => planeCoef w m (ctr s) (5 * s) (e i).1.1 (e i).1.2 f
  let colorEquiv : ZMod q × ZMod q ≃ Fin (q * q) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, ZMod.card])
  let col : ℕ → Fin (q * q) := fun i =>
    colorEquiv (((e i).1.2 0 : ZMod q), ((e i).1.2 1 : ZMod q))
  have hatom (i : ℕ) (v : E2) :
      atom Φ lam s (V i) (X i) (frameEta χ ζ Φ lam s (V i) (X i)) v =
        planeAtom w m (ctr s) (5 * s) (e i).1.1 (e i).1.2 v := by
    calc
      _ = (5 : ℂ)⁻¹ * refAtom χ Φ lam s (V i) (modVec ζ (V i) (X i)) v :=
        frameEta_atom χ ζ Φ lam hs0.ne' (V i) (X i) v
      _ = _ := by
        dsimp only [V, X]
        rw [hfreq]
        dsimp only [fq]
        rw [refAtom_eq_planeAtom χ hs0 hscale]
        dsimp only [w, m]
        ring
  refine ⟨V, X, co, col, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hc
    have hpq : (e i).1 ≠ (e j).1 := by
      intro h
      exact hij (e.injective (Subtype.ext h))
    have hc' := colorEquiv.injective hc
    have hdvd (l : Fin 2) : (q : ℤ) ∣ (e i).1.2 l - (e j).1.2 l := by
      have hc'' := Prod.mk.inj hc'
      fin_cases l
      · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hc''.1.symm
      · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hc''.2.symm
    exact sites_separated hs0 hlip Xs hXs hq0 hqA hpq hdvd
  · intro i
    exact (hcenters _).mp (e i).2
  · intro i
    dsimp only [co, planeCoef]
    congr 1
    ext v
    rw [hatom]
    rfl
  · have hsum := hasSum_planeFrame_sq hw hm hm1 hpartition (by positivity) hbox hf
    have hsumN := hasSum_restrict_transport hsum centers
      (fun p hp => by rw [hcoefzero p hp, norm_zero]; ring) e
    rwa [Main.integral_norm_sq_eq hf] at hsumN
  · intro h hh
    have hh' : MemLp (fun v => conj (h v)) 2 volume :=
      hh.of_le_mul (c := (1 : ℝ))
        (Complex.continuous_conj.comp_aestronglyMeasurable hh.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun v => by simp)
    have hsum := hasSum_planeFrame hw hm hm1 hpartition (by positivity) hbox hf hh'
    have hsumN := hasSum_restrict_transport hsum centers
      (fun p hp => by rw [hcoefzero p hp, mul_zero]) e
    simp only [Complex.conj_conj] at hsumN
    convert hsumN using 1
    funext i
    have hpair : (∫ v, h v * atom Φ lam s (V i) (X i)
        (frameEta χ ζ Φ lam s (V i) (X i)) v) =
        conj (planeCoef w m (ctr s) (5 * s) (e i).1.1 (e i).1.2 (fun v => conj (h v))) := by
      rw [planeCoef, ← integral_conj]
      apply integral_congr_ae
      filter_upwards [] with v
      rw [hatom]
      simp only [map_mul, Complex.conj_conj]
      ring
    rw [hpair]
    change _ * _ = _ * _
    ring

end Submission.Obl.br3_finite_gevrey_packet_frame
