import Mathlib

/-! # Simultaneous smooth compactness for uniformly bounded coordinate derivatives -/

noncomputable section
namespace Submission.Obl.Weinstein__gradedMonopoleTubeCompactness

set_option backward.isDefEq.respectTransparency false

open Set Metric Function Filter
open scoped Topology ContDiff BoundedContinuousFunction NNReal

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem jet_finite (m : ℕ) : FiniteDimensional ℝ (X [×m]→L[ℝ] V) := by
  induction m with
  | zero => exact (continuousMultilinearCurryFin0 ℝ X V).symm.toLinearEquiv.finiteDimensional
  | succ m ih =>
    let : FiniteDimensional ℝ (X [×m]→L[ℝ] V) := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => X) V).symm.toLinearEquiv.finiteDimensional

/-- On a compact convex set the bounds for two consecutive derivatives give compact
closure of the lower derivatives, in the uniform topology. -/
private theorem compact_jet_range {K : Set X} [CompactSpace K] (hK : Convex ℝ K)
    (F : ℕ → X → V) (hs : ∀ n x, x ∈ K → ContDiffAt ℝ ∞ (F n) x)
    (C : ℕ → ℝ≥0) (hC : ∀ n m x, x ∈ K → ‖iteratedFDeriv ℝ m (F n) x‖ ≤ C m)
    (m : ℕ) (J : ℕ → K →ᵇ (X [×m]→L[ℝ] V))
    (hJ : ∀ n x, J n x = iteratedFDeriv ℝ m (F n) x.1) : IsCompact (closure (range J)) := by
  let : FiniteDimensional ℝ (X [×m]→L[ℝ] V) := jet_finite m
  let : ProperSpace (X [×m]→L[ℝ] V) := FiniteDimensional.proper ℝ _
  have lip (n : ℕ) : LipschitzOnWith (C (m+1)) (iteratedFDeriv ℝ m (F n)) K :=
    hK.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx => (hs n x hx).differentiableAt_iteratedFDeriv (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)))
      (fun x hx => by change ‖fderiv ℝ _ x‖ ≤ (C (m+1) : ℝ); rw [norm_fderiv_iteratedFDeriv]; exact hC n (m+1) x hx)
  apply BoundedContinuousFunction.arzela_ascoli (closedBall 0 (C m : ℝ)) (isCompact_closedBall ..)
  · rintro _ x ⟨n,rfl⟩
    rw [mem_closedBall_zero_iff, hJ]
    exact hC _ _ _ x.2
  · apply (LipschitzWith.uniformEquicontinuous _ (C (m+1)) _).equicontinuous
    rintro ⟨_,n,rfl⟩
    intro x y
    change edist (J n x) (J n y) ≤ _
    rw [hJ, hJ]
    exact lip n x.2 y.2

/-- Countably many sequences with bounded derivatives of all orders have one common
subsequence on which all derivatives converge uniformly on the closed ball. -/
theorem extract_jets {ι : Type*} [Countable ι] (F : ι → ℕ → X → V)
    {K : Set X} (hc : IsCompact K) (hv : Convex ℝ K)
    (hs : ∀ i n x, x ∈ K → ContDiffAt ℝ ∞ (F i n) x)
    (hb : ∀ i m, ∃ C : ℝ, ∀ n x, x ∈ K → ‖iteratedFDeriv ℝ m (F i n) x‖ ≤ C) :
    ∃ (k : ℕ → ℕ), StrictMono k ∧ ∀ i, ∃ J : (m : ℕ) → X → (X [×m]→L[ℝ] V),
      ∀ m, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (F i (k n))) (J m) atTop K := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  choose C hC using hb
  let A (a : ι × ℕ) := K →ᵇ (X [×a.2]→L[ℝ] V)
  let jet (n : ℕ) (a : ι × ℕ) : A a := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => iteratedFDeriv ℝ a.2 (F a.1 n) x.1, continuousOn_iff_continuous_domRestrict.mp
      (fun x hx => ((hs a.1 n x hx).differentiableAt_iteratedFDeriv (m := a.2) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))).continuousAt.continuousWithinAt)⟩
  have hcomp (a : ι × ℕ) : IsCompact (closure (range (fun n => jet n a))) :=
    compact_jet_range hv (F a.1) (hs a.1) (fun m => (C a.1 m).toNNReal)
      (fun n m x hx => (hC _ _ _ _ hx).trans (Real.le_coe_toNNReal _)) a.2 _ (fun _ _ => rfl)
  obtain ⟨lim,_,k,hk,hlim⟩ := (isCompact_univ_pi hcomp).tendsto_subseq
    (x := jet) (fun n a _ => subset_closure (mem_range_self n))
  refine ⟨k,hk,fun i => ⟨fun m x => if hx : x ∈ K then lim (i,m) ⟨x,hx⟩ else 0,fun m => ?_⟩⟩
  have hl := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ((tendsto_pi_nhds.mp hlim) (i,m))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hl ε hε] with n hn x hx
  simp only [hx, ↓reduceDIte]
  exact hn ⟨x,hx⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] in
/-- Uniform limits of all derivatives on an open set are the derivatives of a smooth
function. In particular the original functions and their first derivatives converge. -/
theorem smooth_limit_of_convergent_jets (F : ℕ → X → V) {U : Set X} (hU : IsOpen U)
    (hs : ∀ n x, x ∈ U → ContDiffAt ℝ ∞ (F n) x)
    (J : (m : ℕ) → X → (X [×m]→L[ℝ] V))
    (ht : ∀ m, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (F n)) (J m) atTop U) :
    ∃ f, ContDiffOn ℝ ∞ f U ∧ TendstoUniformlyOn F f atTop U ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (F n)) (fderiv ℝ f) atTop U := by
  let L (m : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => X) V
  have h' (m : ℕ) (x : X) (hx : x ∈ U) : HasFDerivAt (J m) (L m (J (m+1) x)) x := by
    apply hasFDerivAt_of_tendstoUniformlyOn hU
      ((L m).isometry.uniformContinuous.comp_tendstoUniformlyOn (ht (m+1)))
      (f := fun n => iteratedFDeriv ℝ m (F n))
    · intro n y hy
      exact ((hs n y hy).differentiableAt_iteratedFDeriv (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))).hasFDerivAt
    · exact fun y hy => (ht m).tendsto_at hy
    · exact hx
  have hreg (l : ℕ) (m : ℕ) : ContDiffOn ℝ l (J m) U := by
    induction l generalizing m with
    | zero => exact contDiffOn_zero.mpr fun x hx => (h' m x hx).continuousAt.continuousWithinAt
    | succ l ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun x hx => (h' m x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have hLI := @LinearIsometryEquiv.contDiff ℝ (X [×m+1]→L[ℝ] V) (X →L[ℝ] (X [×m]→L[ℝ] V)) _ _ _ _ _ (l : ℕ∞ω) (L m)
      have hsmooth := hLI.comp_contDiffOn (ih (m+1))
      exact hsmooth.congr (fun x hx => (h' m x hx).fderiv)
  let e := continuousMultilinearCurryFin0 ℝ X V
  let f := e ∘ J 0
  have hF : TendstoUniformlyOn F f atTop U := by
    simpa only [iteratedFDeriv_zero_eq_comp, ← comp_assoc, LinearIsometryEquiv.self_comp_symm,
      id_comp, e, f] using! e.isometry.uniformContinuous.comp_tendstoUniformlyOn (ht 0)
  refine ⟨f,e.contDiff.comp_contDiffOn (contDiffOn_infty.mpr fun l => hreg l 0),hF,?_⟩
  let e₁ := continuousMultilinearCurryFin1 ℝ X V
  have hD : TendstoUniformlyOn (fun n => fderiv ℝ (F n)) (e₁ ∘ J 1) atTop U := by
    have ident (n : ℕ) : e₁ ∘ iteratedFDeriv ℝ 1 (F n) = fderiv ℝ (F n) := by
      ext x v
      exact iteratedFDeriv_one_apply _
    simpa only [ident] using e₁.isometry.uniformContinuous.comp_tendstoUniformlyOn (ht 1)
  have hfd (x : X) (hx : x ∈ U) : HasFDerivAt f ((e₁ ∘ J 1) x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hU hD
      (fun n y hy => ((hs n y hy).differentiableAt (by simp)).hasFDerivAt)
      (fun y hy => hF.tendsto_at hy) hx
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hD ε hε] with n hn x hx
  rw [(hfd x hx).fderiv]
  exact hn x hx

end Submission.Obl.Weinstein__gradedMonopoleTubeCompactness
