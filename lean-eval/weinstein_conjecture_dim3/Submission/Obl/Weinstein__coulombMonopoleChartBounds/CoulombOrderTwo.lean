-- Adapted from this LOT tree, o041/x0078 at 6fc1e5e, CoulombOrderTwo.lean.
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.CoulombBootstrap

/-! # The first two Sobolev estimates for a Coulomb monopole -/

noncomputable section

namespace Submission.Obl.Weinstein__coulombMonopoleChartBounds

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock Submission.Lib.ReebFlow
open Submission.Obl.Weinstein__hessianSpectralWindows
open HessianGradient MeasureTheory Set Metric
open scoped ContDiff Manifold

private def spinBlock : Variation →L[ℝ] Variation :=
  (0 : Variation →L[ℝ] (Fin 3 → ℝ)).prod (spinPart.prod 0)

private def hodgeBlock : Variation →L[ℝ] Variation := formPart.prod ((0 : Variation →L[ℝ] Spinor).prod gaugePart)

private theorem hodge_spin (v : Variation) : hodgeBlock v + spinBlock v = v := by
  ext <;> simp [hodgeBlock,spinBlock,formPart,spinPart,gaugePart]

private theorem hodge_symbol (j : Fin 3) (v : Variation) :
    hessianSymbolRow j (hodgeBlock v) = hodgeBlock (hessianSymbolRow j v) := by
  change hessianSymbol (Pi.single j 1) (v.1,0,v.2.2) = ((hessianSymbolRow j v).1,0,(hessianSymbolRow j v).2.2)
  have hz (k : Fin 3) : cliff k 0 = 0 := by
    simpa only [Submission.Lib.SpinorFrame.cliffL_apply] using (Submission.Lib.SpinorFrame.cliffL k).map_zero
  simp only [hessianSymbolRow_apply,hessianSymbol,hz,smul_zero,Finset.sum_const_zero]

private theorem hodge_magnetic (v w : Variation) : hodgeBlock (magneticQuadratic v w) = magneticQuadratic (spinBlock v) (spinBlock w) := by
  change ((magneticQuadratic v w).1,0,-(0:ℝ)) = _
  apply Prod.ext
  · rfl
  · change ((0:Spinor),-(0:ℝ)) = (-0,-0)
    simp

private theorem hodge_dirac (v w : Variation) : hodgeBlock (diracQuadratic v w) = 0 := by
  change (-(0 : Fin 3 → ℝ), (0:Spinor),-(0:ℝ)) = 0
  simp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) (h : OneForm I (M := M))

/-- Given the spinor sup bound, the magnetic row has one bounded derivative as soon as the
full field has one. The H² bound on the resulting Hodge field then controls its sup norm. -/
theorem coulomb_order_two_of_embedding {s : ℕ → ℝ} (hs : ∃ R : ℝ, ∀ n, |s n| ≤ R)
    {w : ℕ → Configuration I M} (hw : ∀ n, Solves g h (s n) (w n))
    (hd : ∀ n x, g.frame.divergence (g.frame.components (w n).potential) x = 0)
    (em : ProductEmbeddings g.frame g.vol Variation) (hspin : ∃ C : ℝ, ∀ n x, ‖(w n).spinor x‖ ≤ C)
    (u₀ : UniformOrder g.frame g.vol 0 (fun n => monopoleVariation g.frame (w n))) :
    UniformOrder g.frame g.vol 2 (fun n => monopoleVariation g.frame (w n)) := by
  let := framed_volume_finite g
  let U n := monopoleVariation g.frame (w n)
  have uS n : ContMDiff I 𝓘(ℝ,Variation) ∞ (U n) := monopoleVariation_smooth g.frame (hw n).1
  let S n x := spinBlock (U n x)
  let H₀ n x := hodgeBlock (U n x)
  have sS n : ContMDiff I 𝓘(ℝ,Variation) ∞ (S n) := spinBlock.contDiff.contMDiff.comp (uS n)
  have hS n : ContMDiff I 𝓘(ℝ,Variation) ∞ (H₀ n) := hodgeBlock.contDiff.contMDiff.comp (uS n)
  have sf : ∃ C : ℝ, ∀ n x, ‖S n x‖ ≤ C := by
    obtain ⟨C,hC⟩ := hspin
    refine ⟨C,fun n x => ?_⟩
    change max ‖(0 : Fin 3 → ℝ)‖ (max ‖(w n).spinor x‖ ‖(0:ℝ)‖) ≤ C
    simpa only [norm_zero, max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _)] using hC n x
  have qp (B : Variation →L[ℝ] Variation →L[ℝ] Variation) :
      UniformOrder g.frame g.vol 0 (fun n x => B (S n x) (U n x)) :=
    uniformOrder_zero_bilinear_sup _ _ B (fun n => (sS n).continuous) (fun n => (uS n).continuous) sf u₀
  have u₁ : UniformOrder g.frame g.vol 1 U := framePrincipal_gain g 0 uS u₀ <|
    coulomb_principal_order g h hs hw hd 0 u₀ (by
      intro Q hQ
      rcases hQ with h | h
      · subst Q; exact qp magneticQuadratic
      · rw [Set.mem_singleton_iff] at h; subst Q; exact qp diracQuadratic)
  have s₁ : UniformOrder g.frame g.vol 1 S := uniformOrder_coefficient _ _ 1 (A := fun _ => spinBlock) contMDiff_const uS u₁
  have b₁ : UniformOrder g.frame g.vol 1 H₀ := uniformOrder_coefficient _ _ 1 (A := fun _ => hodgeBlock) contMDiff_const uS u₁
  have hm : UniformOrder g.frame g.vol 1 (fun n x => magneticQuadratic (S n x) (S n x)) :=
    uniformOrder_one_bilinear_sup _ _ magneticQuadratic sS sS sf sf s₁ s₁
  have heq n x : framePrincipal g.frame (H₀ n) x = hodgeBlock (framePrincipal g.frame (U n) x) := by
    unfold framePrincipal
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change hessianSymbolRow j (g.frame.deriv j (fun y => hodgeBlock (U n y)) x) = _
    rw [frame_deriv_linear g.frame _ (uS n), hodge_symbol]
  have h₂ : UniformOrder g.frame g.vol 2 H₀ := framePrincipal_gain g 1 hS b₁ (by
    change UniformOrder _ _ 1 (fun n x => framePrincipal g.frame (H₀ n) x)
    simp_rw [heq]
    apply coulomb_projected_principal_order g h hodgeBlock hs hw hd 1 u₁
    intro Q hQ
    rcases hQ with h | h
    · subst Q
      simp_rw [hodge_magnetic]
      exact hm
    · rw [Set.mem_singleton_iff] at h
      subst Q
      simp_rw [hodge_dirac]
      exact uniformOrder_fixed _ _ 1 0)
  obtain ⟨B,hB⟩ := em.sup H₀ hS h₂
  obtain ⟨C,hC⟩ := sf
  have us : ∃ D : ℝ, ∀ n x, ‖U n x‖ ≤ D := ⟨B+C, fun n x => by
    rw [← hodge_spin (U n x)]
    exact (norm_add_le ..).trans (add_le_add (hB n x) (hC n x))⟩
  exact framePrincipal_gain g 1 uS u₁ (coulomb_principal_order g h hs hw hd 1 u₁
    (fun Q _ => uniformOrder_one_bilinear_sup _ _ Q uS uS us us u₁ u₁))

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] in
/-- The connection L² mass and spinor sup bound control the L² mass of the extended field. -/
theorem monopoleVariation_mass {w : ℕ → Configuration I M} {A S : ℝ}
    (hs : ∀ n, ContMDiff I 𝓘(ℝ,Spinor) ∞ (w n).spinor)
    (hb : ∀ n, (∫ x, ∑ j, (g.frame.components (w n).potential x j)^2 ∂g.vol) ≤ A)
    (hψ : ∀ n x, ‖(w n).spinor x‖ ≤ S) : UniformOrder g.frame g.vol 0 (fun n => monopoleVariation g.frame (w n)) := by
  let := framed_volume_finite g
  refine ⟨A + (∫ _ : M, S^2 ∂g.vol), fun n => ?_⟩
  let b := g.frame.components (w n).potential
  have hpc : Continuous (fun x => ∑ j, (b x j)^2) := continuous_finsetSum _ fun j _ =>
    (contMDiff_oneForm_apply (w n).potential (g.frame.vec j)).continuous.pow 2
  have hp := hpc.integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  calc
    _ ≤ ∫ x, (∑ j, (b x j)^2) + S^2 ∂g.vol := by
      apply integral_mono (((monopoleVariation_smooth g.frame (hs n)).continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        (hp.add (integrable_const _))
      intro x
      let D := ∑ j, (b x j)^2
      have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have bnorm : ‖b x‖ ≤ Real.sqrt D := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun j =>
        Real.le_sqrt_of_sq_le (by rw [Real.norm_eq_abs,sq_abs]; exact Finset.single_le_sum (fun k _ => sq_nonneg (b x k)) (Finset.mem_univ j)))
      change (max ‖b x‖ (max ‖(w n).spinor x‖ ‖(0:ℝ)‖))^2 ≤ D + S^2
      rw [norm_zero,max_eq_left (norm_nonneg _)]
      apply (sq_le_sq₀ (le_max_of_le_left (norm_nonneg _)) (Real.sqrt_nonneg _)).mpr ?_ |>.trans (Real.sq_sqrt (add_nonneg hD (sq_nonneg S))).le
      apply max_le (bnorm.trans (Real.sqrt_le_sqrt (by linarith only [sq_nonneg S])))
      apply Real.le_sqrt_of_sq_le
      exact (pow_le_pow_left₀ (norm_nonneg _) (hψ n x) 2).trans (le_add_of_nonneg_left hD)
    _ ≤ _ := by rw [integral_add hp (integrable_const _)]; exact add_le_add (hb n) le_rfl

/-- The two Sobolev embeddings alone suffice for the frozen uniform Coulomb chart estimate. -/
theorem coulomb_chart_bounds_of_embeddings (em : ProductEmbeddings g.frame g.vol Variation) (R A S : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ (s : ℝ) (w : Configuration I M), |s| ≤ R → Solves g h s w →
      (∀ x, g.frame.divergence (g.frame.components w.potential) x = 0) →
      (∫ x, ∑ j, (g.frame.components w.potential x j)^2 ∂g.vol) ≤ A → (∀ x, ‖w.spinor x‖ ≤ S) →
      ∀ i x, x ∈ closedBall (0:BoxSpace) 1 →
        ‖iteratedFDeriv ℝ m ((fun y => (g.frame.components w.potential y, w.spinor y)) ∘ c.chart i) x‖ ≤ C := by
  classical
  by_contra! bad
  choose s w hs hw hd hb hψ i x hx hbad using fun n : ℕ => bad n
  have ub := monopoleVariation_mass g (fun n => (hw n).1) hb hψ
  have h₂ := coulomb_order_two_of_embedding g h ⟨R,hs⟩ hw hd em ⟨S,hψ⟩ ub
  obtain ⟨C,hC⟩ := coulomb_chart_bounds_of_order_two g h ⟨R,hs⟩ hw hd em h₂ m
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact (not_lt_of_ge (hC n (i n) (x n) (hx n))) (hn.trans (hbad n))

end Submission.Obl.Weinstein__coulombMonopoleChartBounds
