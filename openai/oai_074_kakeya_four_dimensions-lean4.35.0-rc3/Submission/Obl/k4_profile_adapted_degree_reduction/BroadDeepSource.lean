import Submission.Obl.k4_profile_adapted_degree_reduction.BroadOriginalGroups
import Submission.Obl.k4_profile_adapted_degree_reduction.DeepSourceSelection

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory

noncomputable section

/-- One further slack power pays the constant in actual deep-packet selection. -/
theorem deep_pair_density_power {N α : ℝ} (hN : 0 < N) (hlarge : 2 ≤ N^α) :
    N^(-6*α) ≤ N^(-4*α)/(2*N^α) := by
  have hh := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hN.le (-6*α))
  have he : N^α*N^(-6*α) = N^(-5*α) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  rw [he] at hh
  apply (le_div_iff₀ (by positivity : 0 < 2*N^α)).mpr
  have he' : N^(-6*α)*(2*N^α) = 2*N^(-5*α) := by
    calc
      _ = 2*(N^α*N^(-6*α)) := by ring
      _ = _ := by rw [he]
  rw [he']
  have hmul := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hN.le (-5*α))
  rw [← Real.rpow_add hN] at hmul
  convert hmul using 1 <;> congr 1 <;> ring

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

set_option maxHeartbeats 1200000 in
/-- A genuine broad original family contains an actual deep original packet
source. Its floor is charged to the FULL ORIGINAL `ν(A_b)/2^T_b`, while
all witnesses remain in their real preselection intercept groups. -/
theorem AtlasData.Valid.exists_broad_deep_source
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 0 < Nk) (hlarge : 2 ≤ Nk^α)
    (hprob : ∀ w, IsProbabilityMeasure (ν w)) (hω : ∀ w, 0 ≤ ω w) (hωsum : ∑ w, ω w = 1)
    (hH : ∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m-1 ∧ γ b = w ∧ p ∈ F b})
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (bad : Fin W → Set Ev)
    (hbroad : d.BroadOriginalGroups Nk α e (gain*L) q hq r T j γ R H B ω ν E hj (δ Nk L) bad)
    (iFine : ℕ) (hiFine : iFine < m) (hideep : d.i < iFine)
    (hdeep : (2 : ℝ)^T d.i*Nk^(d.β*L+|nw d.i|+4*α) ≤ (2 : ℝ)^T iFine) :
    ∃ a : Fin d.C₂, ∃ b : Fin C, ∃ Source : Set Ev,
      lev b = iFine ∧ γ (d.Χ a) = γ b ∧ ENNReal.ofReal (ω (γ b)) ≠ 0 ∧ ν (γ b) (A b) ≠ 0 ∧
      MeasurableSet Source ∧ Source ⊆ d.F₂ a ∩ F b ∩ H (γ b) ∧
      ENNReal.ofReal (Nk^(-6*α)) *
        (ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹)*ν (γ b) (A b)) ≤
          ((ν (γ b)).prod volume) Source ∧
      (∀ p ∈ Source, p ∉ bad (γ b)) ∧
      ∃ G : Finset ℤ, ∃ U V : (Fin d.C₂ × G) → Set Ev,
        (∀ a', MeasurableSet (U a') ∧
          U a' ⊆ d.groupSource T j R γ hj (fun _ => True) H
            (4*d.originalFitError Nk r T α e) G a') ∧
        (∀ p ∈ Source, ∃ g : G, p ∈ V (a, g) ∧ V (a, g) ⊆ U (a, g) ∧
          d.ManyJetsAt (2*q+1) Nk α e r T j γ B (δ Nk L)
            (Nk^(-(narrowPowerCost q : ℝ)*(gain*L)))
            (Nk^(-(narrowPowerCost q : ℝ)*(gain*L))) q hq a (U (a, g)) p) := by
  obtain ⟨hfin, G, U, V, hPrep, hV, hMass, hUnion⟩ := hbroad
  letI := hfin
  have hUF (a : Fin d.C₂) : d.groupUnion G V a ⊆ d.F₂ a :=
    fun p hp => (hUnion a).2 hp |>.2.1
  have hUH (a : Fin d.C₂) : d.groupUnion G V a ⊆ H (γ (d.Χ a)) :=
    fun p hp => (hUnion a).2 hp |>.2.2
  obtain ⟨a, b, hb, hw, hωb, hprior, hSm, hSF, hfloor⟩ := hd.exists_dense_deep_pair
    hpath hN hprob hω hωsum hH iFine hiFine hideep hdeep (d.groupUnion G V)
    (fun a => (hUnion a).1) hUF hUH (Real.rpow_pos_of_pos hN _) hMass
  refine ⟨a, b, d.groupUnion G V a ∩ F b, hb, hw, hωb, hprior, hSm, hSF,
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (deep_pair_density_power hN hlarge)) le_rfl).trans hfloor,
    ?_, G, U, V, ?_, ?_⟩
  · intro p hp
    obtain ⟨g, hg⟩ := mem_iUnion.mp hp.1
    have hUp := (hV (a, g)).2.1 hg
    have hh := ((hPrep (a, g)).2.2 p hUp).2.1
    simpa only [hw] using hh
  · intro a'
    exact ⟨(hPrep a').1, (hPrep a').2.1⟩
  · intro p hp
    obtain ⟨g, hg⟩ := mem_iUnion.mp hp.1
    exact ⟨g, hg, (hV (a, g)).2.1, (hV (a, g)).2.2.1 p hg⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
