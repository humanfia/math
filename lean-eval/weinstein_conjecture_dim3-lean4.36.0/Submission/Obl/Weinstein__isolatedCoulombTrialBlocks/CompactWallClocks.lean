import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.TranslatedProfiles
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.PenalizedAction

/-! # Compactness and quantitative bounds of all translated affine driver clocks -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric

open Set Filter CappedProfile
open scoped Topology ContDiff NNReal

def clockBox (r₀ : ℝ≥0) : Set Driver :=
  Icc (0:ℝ) 1 ×ˢ (Icc (-(r₀:ℝ)) (r₀:ℝ) ×ˢ Icc (0:ℝ) 1)

theorem clockBox_compact (r₀ : ℝ≥0) : IsCompact (clockBox r₀) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

def affineClock (a b : Driver) (θ : C(ℝ,ℝ)) : C(ℝ,Driver) :=
  ⟨fun t => (1-θ t) • a+θ t • b,((continuous_const.sub θ.continuous).smul continuous_const).add (θ.continuous.smul continuous_const)⟩

def translatedStep (s : ℝ) : C(ℝ,ℝ) := ⟨fun t => step (t+s),smooth.continuous.comp (continuous_id.add continuous_const)⟩

def movedClock (a b : Driver) (s : ℝ) := affineClock a b (translatedStep s)

theorem step_lipschitz : LipschitzWith 2 step := by
  apply lipschitzWith_of_nnNorm_deriv_le (smooth.differentiable (by simp))
  intro t
  change ‖deriv step t‖ ≤ (2:ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (speed t).1]
  exact (speed t).2

theorem translatedStep_lipschitz (s : ℝ) : LipschitzWith 2 (translatedStep s) := by
  apply LipschitzWith.of_dist_le_mul
  intro t u
  change dist (step (t+s)) (step (u+s)) ≤ (2:ℝ≥0)*dist t u
  simpa only [dist_add_right] using step_lipschitz.dist_le_mul (t+s) (u+s)

theorem interval_clock {l u a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    (θ : C(ℝ,ℝ)) (st : ContDiff ℝ ∞ θ) (lt : LipschitzWith 2 θ) (mt : ∀ t, θ t ∈ Icc (0:ℝ) 1) :
    let f (t : ℝ) := (1-θ t)*a+θ t*b
    ContDiff ℝ ∞ f ∧ (∀ t, f t ∈ Icc l u) ∧ LipschitzWith (2*(u-l).toNNReal) f := by
  refine ⟨((contDiff_const.sub st).mul contDiff_const).add (st.mul contDiff_const),?_,?_⟩
  · intro t
    exact (convex_Icc l u) ha hb (sub_nonneg.mpr (mt t).2) (mt t).1 (sub_add_cancel _ _)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have bd : |b-a| ≤ u-l := abs_le.mpr ⟨by linarith [ha.1,ha.2,hb.1,hb.2],by linarith [ha.1,hb.2]⟩
    have tv : |θ x-θ y| ≤ 2*dist x y := lt.dist_le_mul x y
    change |((1-θ x)*a+θ x*b)-((1-θ y)*a+θ y*b)| ≤ _
    rw [show ((1-θ x)*a+θ x*b)-((1-θ y)*a+θ y*b) = (θ x-θ y)*(b-a) by ring,abs_mul,
      NNReal.coe_mul,NNReal.coe_ofNat,Real.coe_toNNReal _ (sub_nonneg.mpr (ha.1.trans ha.2))]
    exact (mul_le_mul tv bd (abs_nonneg _) (by positivity)).trans_eq (by ring)

structure BoundedClock (r₀ : ℝ≥0) (q : C(ℝ,Driver)) : Prop where
  smooth : ContDiff ℝ ∞ q
  box : ∀ t, q t ∈ clockBox r₀
  twist_lip : LipschitzWith 2 (fun t => (q t).1)
  coupling_lip : LipschitzWith (4*r₀) (fun t => (q t).2.1)
  penalty_lip : LipschitzWith 2 (fun t => (q t).2.2)

theorem BoundedClock.lipschitz {r₀ : ℝ≥0} {q : C(ℝ,Driver)} (b : BoundedClock r₀ q) :
    LipschitzWith (max 2 (max (4*r₀) 2)) q :=
  b.twist_lip.prodMk (b.coupling_lip.prodMk b.penalty_lip)

theorem bounded_affine_clock {r₀ : ℝ≥0} {a b : Driver} (ha : a ∈ clockBox r₀) (hb : b ∈ clockBox r₀)
    (θ : C(ℝ,ℝ)) (st : ContDiff ℝ ∞ θ) (lt : LipschitzWith 2 θ) (mt : ∀ t, θ t ∈ Icc (0:ℝ) 1) :
    BoundedClock r₀ (affineClock a b θ) := by
  obtain ⟨s₀,b₀,l₀⟩ := interval_clock ha.1 hb.1 θ st lt mt
  obtain ⟨s₁,b₁,l₁⟩ := interval_clock ha.2.1 hb.2.1 θ st lt mt
  obtain ⟨s₂,b₂,l₂⟩ := interval_clock ha.2.2 hb.2.2 θ st lt mt
  have one : 2*(1-(0:ℝ)).toNNReal = (2:ℝ≥0) := by norm_num
  have twice : 2*((r₀:ℝ)-(-r₀)).toNNReal = 4*r₀ := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_ofNat,Real.coe_toNNReal _ (by linarith [r₀.coe_nonneg])] 
    ring
  rw [one] at l₀ l₂
  rw [twice] at l₁
  exact ⟨((contDiff_const.sub st).smul contDiff_const).add (st.smul contDiff_const),
    fun t => ⟨b₀ t,b₁ t,b₂ t⟩,l₀,l₁,l₂⟩

theorem bounded_moved_clock {r₀ : ℝ≥0} {a b : Driver} (ha : a ∈ clockBox r₀) (hb : b ∈ clockBox r₀) (s : ℝ) :
    BoundedClock r₀ (movedClock a b s) := bounded_affine_clock ha hb (translatedStep s)
      (smooth.comp (contDiff_id.add contDiff_const)) (translatedStep_lipschitz s) (fun t => range_step (t+s))

set_option maxHeartbeats 900000 in
/-- All pairs of endpoints and all time translations admit a single subsequence
whose limiting clock is smooth with the same fixed coordinate speed bounds. -/
theorem compact_moved_clocks (r₀ : ℝ≥0) (a b : ℕ → Driver) (s : ℕ → ℝ) (ha : ∀ n, a n ∈ clockBox r₀)
    (hb : ∀ n, b n ∈ clockBox r₀) :
    ∃ (φ : ℕ → ℕ) (u v : Driver) (q : C(ℝ,Driver)), StrictMono φ ∧
      Tendsto (a ∘ φ) atTop (𝓝 u) ∧ Tendsto (b ∘ φ) atTop (𝓝 v) ∧ BoundedClock r₀ q ∧
      Tendsto (fun n => movedClock (a (φ n)) (b (φ n)) (s (φ n))) atTop (𝓝 q) := by
  obtain ⟨τ,σ,hτ,_,st,inside,der,conv⟩ := translated_steps s
  let θ : C(ℝ,ℝ) := ⟨translated σ step 0 1,st.continuous⟩
  have lθ : LipschitzWith 2 θ := by
    apply lipschitzWith_of_nnNorm_deriv_le (st.differentiable (by simp))
    intro t
    change ‖deriv (translated σ step 0 1) t‖ ≤ (2:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (der t).1]
    exact (der t).2
  have θlim : Tendsto (fun n => translatedStep (s (τ n))) atTop (𝓝 θ) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
      (tendstoLocallyUniformly_iff_forall_isCompact.mp conv)
  obtain ⟨uv,huv,ψ,hψ,cuv⟩ := ((clockBox_compact r₀).prod (clockBox_compact r₀)).tendsto_subseq
    (x := fun n => (a (τ n),b (τ n))) (fun n => ⟨ha _,hb _⟩)
  let φ := τ ∘ ψ
  have ca : Tendsto (a ∘ φ) atTop (𝓝 uv.1) := continuous_fst.continuousAt.tendsto.comp cuv
  have cb : Tendsto (b ∘ φ) atTop (𝓝 uv.2) := continuous_snd.continuousAt.tendsto.comp cuv
  refine ⟨φ,uv.1,uv.2,affineClock uv.1 uv.2 θ,hτ.comp hψ,ca,cb,bounded_affine_clock huv.1 huv.2 θ st lθ inside,?_⟩
  let mix : C(Driver × Driver × ℝ, Driver) := ⟨fun z => (1-z.2.2) • z.1 + z.2.2 • z.2.1,
    ((continuous_const.sub continuous_snd.snd).smul continuous_fst).add (continuous_snd.snd.smul continuous_snd.fst)⟩
  have ac := (ContinuousMap.continuous_const' (X := ℝ)).continuousAt.tendsto.comp ca
  have bc := (ContinuousMap.continuous_const' (X := ℝ)).continuousAt.tendsto.comp cb
  have pair := ContinuousMap.continuous_prodMk'.continuousAt.tendsto.comp (bc.prodMk_nhds (θlim.comp hψ.tendsto_atTop))
  have all := ContinuousMap.continuous_prodMk'.continuousAt.tendsto.comp (ac.prodMk_nhds pair)
  have out := mix.continuous_postcomp.continuousAt.tendsto.comp all
  have eq (u v : Driver) (f : C(ℝ,ℝ)) :
      mix.comp ((ContinuousMap.const ℝ u).prodMk ((ContinuousMap.const ℝ v).prodMk f)) = affineClock u v f :=
    ContinuousMap.ext fun t => rfl
  change Tendsto (fun n => mix.comp ((ContinuousMap.const ℝ (a (φ n))).prodMk
    ((ContinuousMap.const ℝ (b (φ n))).prodMk (translatedStep (s (φ n)))))) atTop
    (𝓝 (mix.comp ((ContinuousMap.const ℝ uv.1).prodMk ((ContinuousMap.const ℝ uv.2).prodMk θ)))) at out
  simpa only [eq,movedClock] using out

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
