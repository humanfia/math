import Submission.Obl.k4_profile_adapted_degree_reduction.NativeGroupDichotomy
import Submission.Obl.k4_profile_adapted_degree_reduction.ProblemGridCuts
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPathScale
import Submission.Obl.k4_profile_adapted_degree_reduction.LargeTailPreparationNumerics

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Filter

noncomputable section

set_option maxHeartbeats 2000000 in
/-- Full original-problem preparation of the large-tail branch, with the
frozen quantifier order. It closes the narrow side as `wi` and otherwise
constructs an actual broad group family on the genuine half-mass atlas. -/
theorem large_tail_original_preparation (q : ℕ) (hq : 2 ≤ q)
    {κ₁ S η ρ e : ℝ} (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1)
    (hS : 0 < S) (hη : 0 < η) (he : 0 < e) (he8 : e ≤ 1/8) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ (m : ℕ) (s : ℕ → ℝ) (gain δ₀ u0 : ℝ),
      Ο κ₁ ρ m s gain δ₀ u0 → gain ≤ e0 → gain ≤ e*κ₁^2/64 →
    ∀ N K L d W ω ν E P B f g G, pb N K L d S η W ω ν E P B f g G →
    let u := min (gain*L) (η*L)/2
    let ζ := S*u/100
    ∀ Mp Dp Mf Df : ℕ, ∃ M₀ D₀ : ℕ, ∀ Mi Di : ℕ, M₀ ≤ Mi → D₀ ≤ Di →
    ∀ τ : ℝ, 0 < τ → ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ 2*α ≤ gain*L/100 ∧
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 2*α ∧
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
    ∀ r T nw κ C lev par γ j c uChart Q R A F lst,
      Ψ (N k) L (W k) (ω k) (ν k) (E k) (B k) f κ₁ m s δ₀ Mp Dp σ r T nw κ C
        lev par γ j c uChart Q R A F lst →
    ∀ H : Fin (W k) → Set Ev, (∀ w, MeasurableSet (H w)) →
    ∀ dd : AtlasData (W k) C,
      dd.Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ Mf Df q α e
        C lev γ j R A F H →
    ∀ keep : Fin dd.C₂ → Prop,
      (∀ b, keep b → δ (N k) (r dd.i+(e/2)*(Real.log ((2 : ℝ)^T dd.i)/Real.log (N k))) <
        4*2^q*(N k)^((2*q : ℝ)*α)*dd.higherMass T j b) →
      ENNReal.ofReal ((N k)^(-α)*κ⁻¹/32) ≤ (dd.mask keep).mass (ω k) (ν k) γ H →
    wi (N k) L (W k) (ω k) (ν k) (E k) (B k) m r T nw gain Mi Di τ ∨
      ∃ hj : (∀ b, j ((dd.mask keep).Χ b) < 2^T (dd.mask keep).i),
        (dd.mask keep).Valid (N k) L (W k) (ω k) (ν k) (E k) (B k) m s r T nw gain κ
          Mf Df q (2*α) e C lev γ j R A F H ∧
        (∀ b, ((dd.mask keep).F₂ b).Nonempty →
          δ (N k) (r (dd.mask keep).i+(e/2)*
            (Real.log ((2 : ℝ)^T (dd.mask keep).i)/Real.log (N k))) <
          4*2^q*(N k)^((2*q : ℝ)*(2*α))*(dd.mask keep).higherMass T j b) ∧
        (dd.mask keep).BroadOriginalGroups (N k) (2*α) e (gain*L) q hq r T j γ R H (B k) (ω k)
          (ν k) (E k) hj (δ (N k) L)
          (originalPreparationBad (N k) L S u ζ (B k) f
            (fun i : Fin m => s i*L) (g k) (G k)) := by
  let e0 := e*κ₁/(100*(narrowPowerCost q : ℝ))
  have hcost : 0 < (narrowPowerCost q : ℝ) := by unfold narrowPowerCost; positivity
  refine ⟨e0, by dsimp only [e0]; positivity, ?_⟩
  intro m s gain δ₀ u0 hgrid hgain0 hge N K L d W ω ν E P B f g G hp
  dsimp only
  have hgrid0 := hgrid
  obtain ⟨hgridFirst, hgain, hgain8, hδ, hδρ, heven, hm2, hs, hstep, hδg, hδu,
    hδρ100, hu0, hu0cap⟩ := hgrid0
  have hL : 0 < L := hp.2.2.2.1
  let gainL := gain*L
  let u := min gainL (η*L)/2
  let ζ := S*u/100
  let t := e*κ₁*L/10
  have hgL : 0 < gainL := mul_pos hgain hL
  have hu : 0 < u := by dsimp only [u]; positivity
  have hug : u ≤ gainL := by
    have hh := min_le_left gainL (η*L)
    dsimp only [u]
    linarith
  have huη : u ≤ η*L := by
    have hh := min_le_right gainL (η*L)
    dsimp only [u]
    nlinarith [mul_pos hη hL]
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have hgap : (narrowPowerCost q : ℝ)*gainL < t := narrow_time_gain_budget q he hκ₁ hL hgain0
  have hoption := option_scale_bounds hκ₁ hκ₁1 hgain hgain8 hδ hδg he he8 hge
  let depth := fun i : Fin m => s i*L
  have hdepth : ∀ i, depth i ∈ Icc (0 : ℝ) L := by
    intro i
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hsi0 : 0 ≤ s i := by rw [hs]; positivity
    have hsi1 : s i ≤ 1 := by
      rw [hs, div_le_one hm]
      exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    exact ⟨mul_nonneg hsi0 hL.le, by dsimp only [depth]; nlinarith⟩
  obtain ⟨cCut, hcCut, hcuts⟩ := problem_eventually_grid_cuts hp hu huη hζ depth hdepth
  intro Mp Dp Mf Df
  let Mt := ⌈2*L⌉₊
  refine ⟨40*narrowFormatPower Mf Mt q gainL, max (max Df q) 1, ?_⟩
  intro Mi Di hMi hDi τ hτ
  obtain ⟨a, ha, ha1, haτ, hag, hau, haball, hac, hagSmall⟩ :=
    exists_group_preparation_slack hgL hu hτ hcCut hS
  let α := a/2
  have hα : 0 < α := by dsimp only [α]; positivity
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith
  have hαa : 2*α = a := by dsimp only [α]; ring
  have hProto := eventually_native_group_dichotomy q hq Mf Df Mt Mi Di hgL hgap hτ ha ha1
    haτ hag hu hau hug haball hac hMi hDi
  have hProtoN := hp.2.1.eventually hProto
  have hpower : ∀ᶠ k in atTop, 2 ≤ (N k)^α :=
    ((tendsto_rpow_atTop hα).comp hp.2.1).eventually_ge_atTop 2
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hProtoN.and (hcuts.and hpower))
  refine ⟨α, hα, hα1, ?_, α, hα, (by linarith), k₀, ?_⟩
  · rw [hαa]
    exact hagSmall
  intro k hk r T nw κ C lev par γ j c uChart Q R A F lst hpath H hH dd hd keep hlarge hmass
  have hkFacts := hk₀ k hk
  have hN2 : 2 ≤ N k := hp.1 k
  have hN : 1 ≤ N k := by linarith
  have hκ : 0 < κ := zero_lt_one.trans_le hpath.1
  obtain ⟨hprob, hω, hωsum, hB, hEm, hEs⟩ := problem_original_world_facts hp k
  letI : ∀ w, IsFiniteMeasure (originalLaw (ν k) (E k) w) :=
    fun w => problem_original_law_finite hp k w
  have hMask := hd.mask_of_half_mass hN hκ.le (fun w => (hB w).le) hα.le
    hkFacts.2.2 keep hmass
  rw [hαa] at hMask
  have hMaskHigh := dd.mask_large_tail T j r keep hN hα.le hlarge
  rw [hαa] at hMaskHigh
  have hscales := hMask.original_path_scales hpath hN2 hL.le hκ₁ hκ₁1 hδ.le
    hoption.1 hoption.2.1 hoption.2.2
  have hwindow := hMask.original_fit_depth_le hpath hN2 hL.le hκ₁ hκ₁1 hδ.le
    hoption.2.1 hoption.2.2 he8
  have hprecision : t ≤ (e/2)*(Real.log ((2 : ℝ)^T (dd.mask keep).i)/Real.log (N k)) := by
    have hh := mul_le_mul_of_nonneg_left hscales.2.2.2.2.1 (show 0 ≤ e/2 by positivity)
    dsimp only [t]
    nlinarith
  have hκa : κ ≤ (N k)^a := hpath.2.1.trans
    (Real.rpow_le_rpow_of_exponent_le hN (by dsimp only [α]; linarith))
  let bad := originalPreparationBad (N k) L S u ζ (B k) f depth (g k) (G k)
  have hgood : ∀ w p, p ∉ bad w →
      G k w u (obs (B k w) (δ (N k) L) p, fun i => ⌊v p.1 i/δ (N k) u⌋) ≤
        ENNReal.ofReal ((N k)^(-f L-S*u+ζ)) ∧
      ENNReal.ofReal ((N k)^(-f L-ζ)) ≤ g k w L (obs (B k w) (δ (N k) L) p) := by
    intro w p hpnot
    constructor
    · exact le_of_not_gt (fun hh => hpnot (Or.inl (Or.inl hh)))
    · exact le_of_not_gt (fun hh => hpnot (Or.inl (Or.inr hh)))
  have hres := hkFacts.1 (dd.mask keep) hMask hL.le hB hscales.1 hH hscales.2.2.2.1
    rfl hscales.2.2.1 hwindow hprecision hMaskHigh hκ hκa (problem_original_mass_le_one hp k)
    (fun w => g k w L)
    (fun w => (hp.2.2.2.2.2.2.2.2.2.1 k w L hL.le le_rfl).1)
    (fun w => (hp.2.2.2.2.2.2.2.2.2.1 k w L hL.le le_rfl).2)
    (fun w => G k w u)
    (fun w => (hp.2.2.2.2.2.2.2.2.2.2.1 k w u hu huη).1)
    (fun w => (hp.2.2.2.2.2.2.2.2.2.2.1 k w u hu huη).2)
    (f L) bad hkFacts.2.1.1 hkFacts.2.1.2 hgood
  rw [hαa]
  exact hres.elim Or.inl (fun hb => Or.inr ⟨hscales.1, hMask, hMaskHigh, hb⟩)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
