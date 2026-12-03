import Submission.Obl.iharm_visc_stability
import Submission.Lib.IHarmTransform

open Filter Set Topology

namespace Submission.Obl.iharm_rescaled_limit_equation

open Submission.Seed.IHarm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The direction of the equation before the anisotropy parameter vanishes. -/
noncomputable def direction (a : ℝ) (L : (E × ℝ) →L[ℝ] ℝ) : E × ℝ :=
  ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)),
    1 + a * L (0, 1))

lemma continuous_direction : Continuous (fun p : ℝ × ((E × ℝ) →L[ℝ] ℝ) =>
    direction p.1 p.2) := by
  unfold direction
  exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (continuous_snd.clm_comp continuous_const)).prodMk
      (continuous_const.add (continuous_fst.mul (continuous_snd.clm_apply continuous_const)))

/-- Joint continuity of the direction gives locally uniform convergence as `a → 0`. -/
lemma direction_tendsto {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun n => direction (E := E) (a n)) (direction 0) atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro L
  have hL : Tendsto (fun p : ℕ × ((E × ℝ) →L[ℝ] ℝ) => p.2)
      (atTop ×ˢ 𝓝 L) (𝓝 L) := tendsto_snd
  have ha' : Tendsto (fun p : ℕ × ((E × ℝ) →L[ℝ] ℝ) => a p.1)
      (atTop ×ˢ 𝓝 L) (𝓝 0) := ha.comp tendsto_fst
  have h1 := ((continuous_direction (E := E)).comp
    ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).tendsto L |>.comp hL
  have h2 := (continuous_direction (E := E)).tendsto (0, L) |>.comp
    (ha'.prodMk_nhds hL)
  exact (h1.prodMk_nhds h2).mono_right (nhds_le_uniformity _)

/-- Stability still applies when continuity and the equation hold after a finite prefix. -/
lemma eventual_dirSubsolution_limit
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Set V} {u : ℕ → V → ℝ} {g : V → ℝ}
    {ξ : ℕ → (V →L[ℝ] ℝ) → V} {ξ₀ : (V →L[ℝ] ℝ) → V}
    (hΩ : IsOpen Ω) (hc : ∀ᶠ n in atTop, ContinuousOn (u n) Ω)
    (hu : TendstoLocallyUniformlyOn u g atTop Ω)
    (hξ₀ : Continuous ξ₀) (hξ : TendstoLocallyUniformly ξ ξ₀ atTop)
    (hs : ∀ᶠ n in atTop, IsDirSubsolution (ξ n) Ω (u n)) :
    IsDirSubsolution ξ₀ Ω g := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.and hs)
  have ht : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hu' : TendstoLocallyUniformlyOn (fun n => u (n + N)) g atTop Ω := by
    intro W hW z hz
    obtain ⟨t, ht', he⟩ := hu W hW z hz
    exact ⟨t, ht', ht.eventually he⟩
  have hξ' : TendstoLocallyUniformly (fun n => ξ (n + N)) ξ₀ atTop := by
    intro W hW L
    obtain ⟨t, ht', he⟩ := hξ W hW L
    exact ⟨t, ht', ht.eventually he⟩
  exact Submission.iharm_visc_stability V Ω (fun n => u (n + N)) g
    (fun n => ξ (n + N)) ξ₀ hΩ (fun n => (hN (n + N) (by omega)).1)
    hu' hξ₀ hξ' (Eventually.of_forall fun n => (hN (n + N) (by omega)).2)

end Submission.Obl.iharm_rescaled_limit_equation
