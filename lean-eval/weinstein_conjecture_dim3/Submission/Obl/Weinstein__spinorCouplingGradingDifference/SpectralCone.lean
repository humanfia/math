import Mathlib

/-! # Local speed of smooth eigenvalues in a graph-compact family -/

noncomputable section

open Set Filter
open scoped Topology

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference

/-- For smooth unit modes of a symmetric family, testing two eigenvalue
equations against one another controls the eigenvalue difference times the
overlap of their vectors. Compactness makes the overlap bounded away from zero
along a subsequence near a given level, even if the limit is only a weak mode. -/
theorem spectral_cone {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (mode : ℝ → ℝ → X → Prop) (D : Set ℝ) {t z B : ℝ}
    (hunit : ∀ s e v, mode s e v → ‖v‖ = 1)
    (hpair : ∀ s ∈ D, ∀ s' ∈ D, ∀ e e' v v', mode s e v → mode s' e' v' →
      |e-e'| * |inner ℝ v v'| ≤ B * |s-s'|)
    (hcompact : ∀ (p : ℕ → ℝ × ℝ) (v : ℕ → X), Tendsto p atTop (𝓝 (t,z)) →
      (∀ n, (p n).1 ∈ D ∧ mode (p n).1 (p n).2 (v n)) →
      ∃ u : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 u)) :
    ∃ ε > 0, ∀ s ∈ D, ∀ e : ℝ, |s-t| < ε → |e-z| < ε →
      2*B*|s-t| < |e-z| → ∀ v, ¬mode s e v := by
  suffices H : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,z), p.1 ∈ D →
      2*B*|p.1-t| < |p.2-z| → ∀ v, ¬mode p.1 p.2 v by
    obtain ⟨ε, hε, hh⟩ := Metric.mem_nhds_iff.mp H
    exact ⟨ε, hε, fun s hs e hst hez ↦ hh (show (s,e) ∈ Metric.ball (t,z) ε by
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using And.intro hst hez) hs⟩
  by_contra! h
  obtain ⟨p, hp, hbad⟩ := exists_seq_forall_of_frequently h
  choose v hv using fun n ↦ (hbad n).2.2
  obtain ⟨u, φ, hφ, hu⟩ := hcompact p v hp fun n ↦ ⟨(hbad n).1, hv n⟩
  have hp' := hp.comp hφ.tendsto_atTop
  have hs : Tendsto (fun n ↦ (p (φ n)).1) atTop (𝓝 t) := (continuous_fst.tendsto _).comp hp'
  have he : Tendsto (fun n ↦ (p (φ n)).2) atTop (𝓝 z) := (continuous_snd.tendsto _).comp hp'
  have hn : ‖u‖ = 1 := tendsto_nhds_unique hu.norm (by
    simpa only [Function.comp_apply, hunit _ _ _ (hv _)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1)))
  have hip : Tendsto (fun n ↦ |inner ℝ (v (φ n)) u|) atTop (𝓝 1) := by
    simpa [real_inner_self_eq_norm_sq, hn] using
      (hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u))).abs
  obtain ⟨n, hn'⟩ := (hip.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1))).exists
  have H : |(p (φ n)).2-z| * |inner ℝ (v (φ n)) u| ≤ B*|(p (φ n)).1-t| :=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub he).abs.mul
      ((tendsto_const_nhds (x := v (φ n))).inner hu).abs)
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hs).abs)
      (.of_forall fun m ↦ hpair _ (hbad (φ n)).1 _ (hbad (φ m)).1 _ _ _ _ (hv _) (hv _))
  nlinarith only [H, (hbad (φ n)).2.1,
    mul_nonneg (abs_nonneg ((p (φ n)).2-z)) (sub_nonneg.mpr hn'.le)]

/-- A common smooth domain, a compact graph embedding at the initial operator,
and a norm bound on the order-zero displacement give the local gap cone. -/
theorem symmetric_family_cone {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (j : V →ₗᵢ[ℝ] X)
    (A : ℝ → V →ₗ[ℝ] V) (hsymm : ∀ s, (A s).IsSymmetric) {B : ℝ} (hB : 0 ≤ B)
    (hLip : ∀ s s' v, ‖A s v - A s' v‖ ≤ (B * |s-s'|)*‖v‖)
    (hcompact : ∀ v : ℕ → V, (∀ n, ‖v n‖ = 1) → (∃ C : ℝ, ∀ n, ‖A 0 (v n)‖ ≤ C) →
      ∃ u : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ j (v (φ n))) atTop (𝓝 u))
    (t z : ℝ) : ∃ ε > 0, ∀ s ∈ Icc (0:ℝ) 1, ∀ e : ℝ,
      |s-t| < ε → |e-z| < ε → 2*B*|s-t| < |e-z| → ∀ v, A s v = e • v → v = 0 := by
  let mode (s e : ℝ) (x : X) := ∃ v : V, ‖v‖ = 1 ∧ A s v = e • v ∧ x = j v
  have pair (s s' e e' : ℝ) (v v' : V) (hn : ‖v‖ = 1) (hn' : ‖v'‖ = 1)
      (hev : A s v = e • v) (hev' : A s' v' = e' • v') :
      |e-e'| * |inner ℝ (j v) (j v')| ≤ B * |s-s'| := by
    have eq : inner ℝ (A s v - A s' v) v' = (e-e')*inner ℝ v v' := by
      rw [inner_sub_left, hev, hsymm s' v v', hev',real_inner_smul_left,real_inner_smul_right]
      ring
    rw [j.inner_map_map, ← abs_mul, ← eq]
    simpa only [hn,hn',mul_one] using
      (abs_real_inner_le_norm (A s v - A s' v) v').trans
        (mul_le_mul_of_nonneg_right (hLip s s' v) (norm_nonneg v'))
  have comp (p : ℕ → ℝ × ℝ) (v : ℕ → X) (hp : Tendsto p atTop (𝓝 (t,z)))
      (hv : ∀ n, (p n).1 ∈ Icc (0:ℝ) 1 ∧ mode (p n).1 (p n).2 (v n)) :
      ∃ u : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 u) := by
    choose f hf heq hembed using fun n ↦ (hv n).2
    have he : Tendsto (fun n ↦ |(p n).2|) atTop (𝓝 |z|) :=
      ((continuous_snd.tendsto (t,z)).comp hp).abs
    obtain ⟨C, hC⟩ := he.bddAbove_range
    have hnorm (n : ℕ) : ‖A 0 (f n)‖ ≤ C+B := by
      have hparam : |0 - (p n).1| ≤ 1 := by simpa [abs_of_nonneg (hv n).1.1] using (hv n).1.2
      have h := norm_le_norm_add_norm_sub (A ((p n).1) (f n)) (A 0 (f n))
      rw [norm_sub_rev, heq, norm_smul, Real.norm_eq_abs, hf, mul_one] at h
      have hl := hLip 0 (p n).1 (f n)
      rw [heq,hf,mul_one] at hl
      linarith [hC (mem_range_self n),mul_le_mul_of_nonneg_left hparam hB]
    simpa only [Function.comp_def, hembed] using hcompact f hf ⟨C+B,hnorm⟩
  obtain ⟨ε,hε,H⟩ := spectral_cone mode (Icc (0:ℝ) 1) (t := t) (z := z)
    (fun _ _ _ ⟨v,hn,_,hv⟩ ↦ hv ▸ (j.norm_map v).trans hn)
    (fun s _ s' _ e e' _ _ ⟨v,hn,hev,hx⟩ ⟨v',hn',hev',hx'⟩ ↦
      hx ▸ hx' ▸ pair s s' e e' v v' hn hn' hev hev') comp
  refine ⟨ε,hε,fun s hs e hst hez hsl v hev ↦ ?_⟩
  by_contra hn
  let y := ‖v‖⁻¹ • v
  apply H s hs e hst hez hsl (j y)
  exact ⟨y,norm_smul_inv_norm hn,by simp only [y,map_smul,hev,smul_comm (‖v‖⁻¹) e],rfl⟩

end Submission.Obl.Weinstein__spinorCouplingGradingDifference
