import Mathlib
import Submission.Obl.iharm_semiconvex_contact_jets.TaylorBound

noncomputable section
open Set Filter
open Submission.Lib.IHarmQuadratic
open scoped Topology BigOperators

namespace Submission.Obl.iharm_semiconvex_contact_jets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma bilinearTest_semiconcave (a : ℝ) (p : V →L[ℝ] ℝ)
    (H : V →L[ℝ] V →L[ℝ] ℝ) (z : V) :
    ∃ Q : V →L[ℝ] V →L[ℝ] ℝ,
      ConvexOn ℝ univ (fun y => Q y y - bilinearTest a p H z y) := by
  let L : V →L[ℝ] ℝ := -p + (2 : ℝ)⁻¹ • (H z + H.flip z)
  let c : ℝ := -a + p z - H z z / 2
  refine ⟨(2 : ℝ)⁻¹ • H, ?_⟩
  have heq : (fun y => ((2 : ℝ)⁻¹ • H) y y - bilinearTest a p H z y) =
      (fun y => L y + c) := by
    ext y
    simp only [L, c, bilinearTest, map_sub, sub_apply, smul_apply, add_apply,
      neg_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  rw [heq]
  exact L.toLinearMap.convexOn convex_univ |>.add_const c

lemma bilinearTest_recenter (a : ℝ) (p : V →L[ℝ] ℝ)
    (H : V →L[ℝ] V →L[ℝ] ℝ) (z x y : V) :
    bilinearTest a p H z y = bilinearTest a p H z x +
      fderiv ℝ (bilinearTest a p H z) x (y - x) + H (y - x) (y - x) / 2 := by
  rw [bilinearTest_fderiv]
  have hyz : y - z = (x - z) + (y - x) := by abel
  simp only [bilinearTest, hyz, map_add, add_apply, smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

variable {N : ℕ}

/-- The linear inclusion of one coordinate into a finite product. -/
def coordinateInclusion (j : Fin N) : V →L[ℝ] (Fin N → V) :=
  ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ V))

lemma fderiv_update_eq_comp {f : (Fin N → V) → ℝ} {z : Fin N → V}
    (hf : DifferentiableAt ℝ f z) (j : Fin N) :
    fderiv ℝ (fun y => f (Function.update z j y)) (z j) =
      (fderiv ℝ f z).comp (coordinateInclusion j) := by
  have hd : HasFDerivAt f (fderiv ℝ f z) (Function.update z j (z j)) := by
    simpa only [Function.update_eq_self] using hf.hasFDerivAt
  exact (hd.comp (z j) (hasFDerivAt_update z (z j))).fderiv

/-- The local selection property needed to construct the jet sequences. -/
def QuadraticContactSelection (U : Fin N → Set V) (g : Fin N → V → ℝ)
    (z : Fin N → V) : Prop :=
  ∀ (a : ℝ) (D : (Fin N → V) →L[ℝ] ℝ)
    (H : (Fin N → V) →L[ℝ] (Fin N → V) →L[ℝ] ℝ),
    (∀ᶠ y in 𝓝 z, (∑ j, g j (y j)) - bilinearTest a D H z y ≤
      (∑ j, g j (z j)) - bilinearTest a D H z z) →
    ∀ (ρ η : ℝ), 0 < ρ → 0 < η →
    ∃ x : Fin N → V, ‖x - z‖ < ρ ∧ (∀ j, x j ∈ U j) ∧
      (∀ j, ∃ (p : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : V, ‖h‖ < δ →
          |g j (x j + h) - (g j (x j) + p h + A h h / 2)| ≤ ε * ‖h‖ ^ 2) ∧
      ∃ ℓ : (Fin N → V) →L[ℝ] ℝ, ‖ℓ‖ ≤ η ∧
        ∀ᶠ y in 𝓝 x, (∑ j, g j (y j)) - bilinearTest a D H z y ≤
          (∑ j, g j (x j)) - bilinearTest a D H z x +
            ℓ (y - x) + η * ‖y - x‖ ^ 2

theorem jets_of_quadratic_selection [FiniteDimensional ℝ V]
    {U : Fin N → Set V} {g : Fin N → V → ℝ}
    {Ψ : (Fin N → V) → ℝ} {zh : Fin N → V}
    (hΨ : ContDiffAt ℝ 2 Ψ zh)
    (hmax : ∀ᶠ y in 𝓝 zh, (∑ j, g j (y j)) - Ψ y ≤ (∑ j, g j (zh j)) - Ψ zh)
    (hselect : QuadraticContactSelection U g zh) :
    ∃ (x : ℕ → Fin N → V) (p : ℕ → Fin N → (V →L[ℝ] ℝ))
      (A : ℕ → Fin N → V →L[ℝ] V →L[ℝ] ℝ)
      (B : ℕ → (Fin N → V) →L[ℝ] (Fin N → V) →L[ℝ] ℝ),
      (∀ j, Tendsto (fun n => p n j) atTop
        (𝓝 (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j)))) ∧
      Tendsto B atTop (𝓝 (fderiv ℝ (fderiv ℝ Ψ) zh)) ∧
      ∀ n, (∀ j, x n j ∈ U j) ∧
        (∀ j, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : V, ‖h‖ < δ →
          g j (x n j + h) ≤ g j (x n j) + p n j h + A n j h h / 2 + ε * ‖h‖ ^ 2) ∧
        ∀ v : Fin N → V, (∑ j, A n j (v j) (v j)) ≤ B n v v := by
  classical
  let W := Fin N → V
  letI : NormedAddCommGroup W := inferInstanceAs (NormedAddCommGroup (Fin N → V))
  letI : NormedSpace ℝ W := inferInstanceAs (NormedSpace ℝ (Fin N → V))
  letI : NormedAddCommGroup (W →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (W →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) := inferInstance
  let D : W →L[ℝ] ℝ := fderiv ℝ Ψ zh
  let H : W →L[ℝ] W →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ Ψ) zh
  obtain ⟨G, hG⟩ := exists_bilinear_norm_sq_le (V := W)
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have helim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Hn : ℕ → W →L[ℝ] W →L[ℝ] ℝ := fun n => H + (2 * e n) • G
  let Φ := fun n => bilinearTest (Ψ zh) D (Hn n) zh
  have hΦmax (n : ℕ) : ∀ᶠ y in 𝓝 zh,
      (∑ j, g j (y j)) - Φ n y ≤ (∑ j, g j (zh j)) - Φ n zh := by
    filter_upwards [hmax, eventually_le_quadratic_test hΨ hG (he n)] with y hy hΦy
    have hcenter : Φ n zh = Ψ zh := bilinearTest_apply_center _ _ _ _
    change (∑ j, g j (y j)) - Ψ y ≤ (∑ j, g j (zh j)) - Ψ zh at hy
    change Ψ y ≤ Φ n y at hΦy
    rw [hcenter]
    linarith
  have hchosen (n : ℕ) := hselect (Ψ zh) D (Hn n) (hΦmax n) (e n) (e n) (he n) (he n)
  choose x hxnear hxU hxexp ℓ hℓ hcontact using hchosen
  choose p A hpA using hxexp
  let dn := fun n => fderiv ℝ (Φ n) (x n) + ℓ n
  let B := fun n => Hn n + (2 * e n) • G
  let φ := fun n => bilinearTest (Φ n (x n)) (dn n) (B n) (x n)
  have hφmax (n : ℕ) : ∀ᶠ y in 𝓝 (x n),
      (∑ j, g j (y j)) - φ n y ≤ (∑ j, g j (x n j)) - φ n (x n) := by
    filter_upwards [hcontact n] with y hy
    have hr := bilinearTest_recenter (Ψ zh) D (Hn n) zh (x n) y
    change Φ n y = Φ n (x n) + fderiv ℝ (Φ n) (x n) (y - x n) +
      Hn n (y - x n) (y - x n) / 2 at hr
    have hdom := mul_le_mul_of_nonneg_left (hG (y - x n)) (he n).le
    change (∑ j, g j (y j)) - Φ n y ≤
      (∑ j, g j (x n j)) - Φ n (x n) + ℓ n (y - x n) + e n * ‖y - x n‖ ^ 2 at hy
    rw [show φ n (x n) = Φ n (x n) from bilinearTest_apply_center _ _ _ _]
    simp only [φ, bilinearTest, dn, B, add_apply, smul_apply, smul_eq_mul]
    linarith
  have hconditions (n : ℕ) := sum_contact_conditions
    (φ := φ n) (p := p n) (A := A n)
    (bilinearTest_contDiff _ _ _ _).contDiffAt (hφmax n) (by
      intro j w hw
      obtain ⟨δ, hδ, hb⟩ := hpA n j w hw
      refine ⟨δ, hδ, fun h hh => ?_⟩
      have hl := (abs_le.mp (hb h hh)).1
      linarith)
  have hp (n : ℕ) (j : Fin N) : p n j = (dn n).comp (coordinateInclusion j) := by
    rw [(hconditions n).1 j,
      fderiv_update_eq_comp ((bilinearTest_contDiff _ _ _ _).contDiffAt.differentiableAt (by norm_num)),
      bilinearTest_fderiv_center]
  have hdx : Tendsto (fun n => x n - zh) atTop (𝓝 (0 : W)) :=
    squeeze_zero_norm (fun n => (hxnear n).le) helim
  have hℓlim : Tendsto ℓ atTop (𝓝 0) := squeeze_zero_norm hℓ helim
  have hεG : Tendsto (fun n => (2 * e n) • G) atTop (𝓝 (0 : W →L[ℝ] W →L[ℝ] ℝ)) := by
    simpa only [mul_zero, zero_smul] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul helim).smul (tendsto_const_nhds (x := G))
  have hHn : Tendsto Hn atTop (𝓝 H) := by
    simpa [Hn] using (tendsto_const_nhds (x := H)).add hεG
  have hB : Tendsto B atTop (𝓝 H) := by
    simpa [B] using hHn.add hεG
  have hflip : Tendsto (fun n => (Hn n).flip) atTop (𝓝 H.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ W W ℝ).continuous.continuousAt.tendsto.comp hHn
  have hEval : Continuous (fun q : (W →L[ℝ] W →L[ℝ] ℝ) × W => q.1 q.2) := by fun_prop
  have hHx : Tendsto (fun n => Hn n (x n - zh)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hEval.tendsto (H, 0)).comp (hHn.prodMk_nhds hdx)
  have hHfx : Tendsto (fun n => (Hn n).flip (x n - zh)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hEval.tendsto (H.flip, 0)).comp (hflip.prodMk_nhds hdx)
  have hdn : Tendsto dn atTop (𝓝 D) := by
    have h := ((tendsto_const_nhds (x := D)).add
      ((tendsto_const_nhds (x := (2 : ℝ)⁻¹)).smul (hHx.add hHfx))).add hℓlim
    simpa only [dn, Φ, bilinearTest_fderiv, add_zero, zero_add, smul_zero] using h
  refine ⟨x, p, A, B, ?_, hB, ?_⟩
  · intro j
    have hc : Continuous (fun L : W →L[ℝ] ℝ => L.comp (coordinateInclusion (V := V) j)) := by
      fun_prop
    rw [fderiv_update_eq_comp (hΨ.differentiableAt (by norm_num))]
    simpa only [Function.comp_def, ← hp] using (hc.tendsto D).comp hdn
  · intro n
    refine ⟨hxU n, ?_, ?_⟩
    · intro j ε hε
      obtain ⟨δ, hδ, hb⟩ := hpA n j ε hε
      refine ⟨δ, hδ, fun h hh => ?_⟩
      have hu := (abs_le.mp (hb h hh)).2
      linarith
    · intro v
      simpa only [φ, bilinearTest_hessian] using (hconditions n).2 v

end Submission.Obl.iharm_semiconvex_contact_jets
