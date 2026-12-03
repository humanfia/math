import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.RootSmooth
import Submission.Lib.K4CubicTests.PolynomialTaylor

/-!
# Actual implicit derivatives of the fixed quadratic root graphs

The graph equation is valid on its genuine open domain. Differentiating that equation along
an actual base curve supplies the implicit derivative, and hence the relative derivative of
any old polynomial on the class graph. The denominator is the actual nonzero hidden partial.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open MeasureTheory Set MvPolynomial Filter
open Submission.Lib.K4QuadraticSheets
open scoped Topology

noncomputable section

/-- The true derivative of a fixed root graph along any differentiable base curve. -/
theorem realRootGraph_hasDerivAt_curve (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (positive : Bool) (γ : ℝ → Fin 3 → ℝ) (v : Fin 3 → ℝ) (t : ℝ)
    (hγ : HasDerivAt γ v t) (hbase : γ t ∈ realRootDomain P) :
    let x := Fin.snoc (γ t) (realRootGraph P positive (γ t))
    HasDerivAt (fun s => realRootGraph P positive (γ s))
      (-(∑ i : Fin 3, eval x (pderiv i.castSucc P) * v i) /
        eval x (pderiv (3 : Fin 4) P)) t := by
  obtain ⟨hl, hq⟩ := (mem_realRootDomain_iff P (γ t)).mp hbase
  have hf := realRootGraph_contDiffAt P positive 1 (γ t) hl hq
  let w' := fderiv ℝ (realRootGraph P positive) (γ t) v
  have hw : HasDerivAt (fun s => realRootGraph P positive (γ s)) w' t :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hγ
  let zcurve (s : ℝ) : Fin 4 → ℝ := Fin.snoc (γ s) (realRootGraph P positive (γ s))
  let z' : Fin 4 → ℝ := Fin.snoc v w'
  have hz' (i : Fin 4) : HasDerivAt (fun s => zcurve s i) (z' i) t := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [zcurve, z', Fin.snoc_last] using hw
    · simpa only [zcurve, z', Fin.snoc_castSucc] using hasDerivAt_pi.mp hγ i
  have hpoly := Submission.Lib.K4CubicTests.hasDerivAt_eval_finite_polynomial_curve P zcurve z' t hz'
  have hstay : ∀ᶠ s in 𝓝 t, γ s ∈ realRootDomain P :=
    hγ.continuousAt.preimage_mem_nhds ((isOpen_realRootDomain P).mem_nhds hbase)
  have hzero : (fun s => eval (zcurve s) P) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [hstay] with s hs
    obtain ⟨hls, hqs⟩ := (mem_realRootDomain_iff P (γ s)).mp hs
    exact (realRootGraph_spec P hP positive (γ s) hls hqs).1
  have hrel := (hpoly.congr_of_eventuallyEq hzero.symm).unique (hasDerivAt_const t (0 : ℝ))
  rw [Fin.sum_univ_castSucc] at hrel
  simp only [z', Fin.snoc_castSucc, Fin.snoc_last] at hrel
  have hden := (realRootGraph_spec P hP positive (γ t) hl hq).2
  apply hw.congr_deriv
  apply (eq_div_iff hden).mpr
  change w' * eval (zcurve t) (pderiv (3 : Fin 4) P) = _
  change (∑ i : Fin 3, eval (zcurve t) (pderiv i.castSucc P) * v i) +
    eval (zcurve t) (pderiv (3 : Fin 4) P) * w' = 0 at hrel
  nlinarith only [hrel]

/-- Differentiating an old packet test on the SAME class root graph. This is the actual
relative derivative used by a slab-area estimate. -/
theorem old_test_on_root_hasDerivAt_curve (P R : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (positive : Bool)
    (γ : ℝ → Fin 3 → ℝ) (v : Fin 3 → ℝ) (t : ℝ)
    (hγ : HasDerivAt γ v t) (hbase : γ t ∈ realRootDomain P) :
    let x := Fin.snoc (γ t) (realRootGraph P positive (γ t))
    HasDerivAt (fun s => eval (Fin.snoc (γ s) (realRootGraph P positive (γ s))) R)
      ((∑ i : Fin 3, eval x (pderiv i.castSucc R) * v i) -
        eval x (pderiv (3 : Fin 4) R) *
          (∑ i : Fin 3, eval x (pderiv i.castSucc P) * v i) /
            eval x (pderiv (3 : Fin 4) P)) t := by
  let w' := -(∑ i : Fin 3,
    eval (Fin.snoc (γ t) (realRootGraph P positive (γ t))) (pderiv i.castSucc P) * v i) /
      eval (Fin.snoc (γ t) (realRootGraph P positive (γ t))) (pderiv (3 : Fin 4) P)
  have hw := realRootGraph_hasDerivAt_curve P hP positive γ v t hγ hbase
  let zcurve (s : ℝ) : Fin 4 → ℝ := Fin.snoc (γ s) (realRootGraph P positive (γ s))
  let z' : Fin 4 → ℝ := Fin.snoc v w'
  have hz' (i : Fin 4) : HasDerivAt (fun s => zcurve s i) (z' i) t := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [zcurve, z', Fin.snoc_last] using hw
    · simpa only [zcurve, z', Fin.snoc_castSucc] using hasDerivAt_pi.mp hγ i
  have h := Submission.Lib.K4CubicTests.hasDerivAt_eval_finite_polynomial_curve R zcurve z' t hz'
  apply h.congr_deriv
  rw [Fin.sum_univ_castSucc]
  simp only [z', Fin.snoc_castSucc, Fin.snoc_last]
  change (∑ i : Fin 3, eval (zcurve t) (pderiv i.castSucc R) * v i) +
    eval (zcurve t) (pderiv (3 : Fin 4) R) * w' = _
  dsimp only [w', zcurve]
  ring

/-- The directional Frechet derivative is the same explicit implicit formula. -/
theorem realRootGraph_fderiv_apply (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (positive : Bool) (z v : Fin 3 → ℝ) (hz : z ∈ realRootDomain P) :
    let x := Fin.snoc z (realRootGraph P positive z)
    fderiv ℝ (realRootGraph P positive) z v =
      -(∑ i : Fin 3, eval x (pderiv i.castSucc P) * v i) / eval x (pderiv (3 : Fin 4) P) := by
  have hγ : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (z i)
  have hbase : z + (0 : ℝ) • v ∈ realRootDomain P := by simpa only [zero_smul, add_zero] using hz
  have hcurve := realRootGraph_hasDerivAt_curve P hP positive (fun s => z + s • v) v 0 hγ hbase
  obtain ⟨hl, hq⟩ := (mem_realRootDomain_iff P z).mp hz
  have hf := realRootGraph_contDiffAt P positive 1 z hl hq
  have hder0 : HasFDerivAt (realRootGraph P positive)
      (fderiv ℝ (realRootGraph P positive) z) (z + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hchain := hder0.comp_hasDerivAt 0 hγ
  have heq := hchain.unique hcurve
  simpa only [zero_smul, add_zero] using heq

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
