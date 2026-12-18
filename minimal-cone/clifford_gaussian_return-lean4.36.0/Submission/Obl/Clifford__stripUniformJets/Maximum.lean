import Submission.Obl.Clifford__stripUniformJets.Charts

/-! # Uniform graph estimates of all orders

Maximize a quantity defined on root germs. At a strict cutoff level a
maximizer gives a local maximum on the entire half space. At the cutoff
boundary the highest energy vanishes from the test. Halving the level
at each induction step gives bounds at any fixed positive slope margin.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordCollarForm
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets
open CliffordStationary (mass)
namespace Graph
open Bernstein CollarMax
variable {i : Fin 5} {p : Point} {H U V : Profile} {z : Point × ℝ} {l M δ : ℝ}

variable {n : ℕ} {D Q P : ℝ}

theorem energy_congr (he : U =ᶠ[𝓝 p] V) (n : ℕ) : energy n U p = energy n V p := by
  have hw (w : Word) : partials U w =ᶠ[𝓝 p] partials V w := by
    induction w with
    | nil => exact he
    | cons a w ih =>
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy using DFunLike.congr_fun hy (basis a)
  unfold energy
  simp only [fun w => (hw w).eq_of_nhds]

theorem test_congr (hs : Simple (H ∘ base i) z)
    (hu : Root (H ∘ base i) z U) (hv : Root (H ∘ base i) z V) (n : ℕ) (D Q δ : ℝ) :
    test n D Q U (cutF i H δ U) z.1 = test n D Q V (cutF i H δ V) z.1 := by
  have he := hs.unique hu hv
  simp only [test,cut,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,barrier,cutF,hu.self,hv.self,
    energy_congr he]

theorem maximum (h : Good l M H) (hd : 0 < δ) (hz : z ∈ K i H δ)
    (hu : Root (H ∘ base i) z U) (n : ℕ) (D Q : ℝ) :
    ∃ w ∈ K i H δ, ∃ V, Root (H ∘ base i) w V ∧
      test n D Q U (cutF i H δ U) z.1 ≤ test n D Q V (cutF i H δ V) w.1 ∧
      (0 < cutF i H δ V w.1 → IsLocalMaxOn (test n D Q V (cutF i H δ V)) Collar.half w.1) := by
  classical
  choose! A ha using fun w (hw : w ∈ K i H δ) =>
    ((simple h hd hw).local_root.imp fun _ hu => hu.1 :
      ∃ V, Root (H ∘ base i) w V)
  let T := fun V => test n D Q V (cutF i H δ V)
  let value := fun w => T (A w) w.1
  have he {w} (hw : w ∈ K i H δ) {V} (hv : Root (H ∘ base i) w V) :
      value w = T V w.1 := test_congr (simple h hd hw) (ha w hw) hv n D Q δ
  have hc : ContinuousOn value (K i H δ) := by
    intro w hw
    obtain ⟨V,hv,hnear⟩ := (simple h hd hw).local_root
    have ht : ContinuousAt (T V ∘ Prod.fst) w :=
      (test_sm n D Q hv.sm (cut_sm h hw hv)).continuousAt.comp continuousAt_fst
    apply ht.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hw
    filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with y hy hh
    exact he hy (hh hy.2.2.1)
  obtain ⟨w,hw,hmax⟩ := (compact h i δ).exists_isMaxOn ⟨z,hz⟩ hc
  have hv := ha w hw
  refine ⟨w,hw,A w,hv,(he hz hu).symm.le.trans (hmax hz),fun hf => ?_⟩
  filter_upwards [interior h hd hw hv hf,((simple h hd hw).near hv).filter_mono
    nhdsWithin_le_nhds] with y hy hy'
  exact (he hy hy').symm.le.trans (hmax hy)

def cost (n : ℕ) : ℝ := max ((1:ℝ) + (words n).card) (((6:ℝ)^n)^2)

theorem test_bound (h : Good l M H) (hd : 0 < δ) (hz : z ∈ K i H δ)
    (hu : Root (H ∘ base i) z U) (hQ : 0 ≤ Q) {B N : ℝ}
    (hb : Size n U z.1 B) (hn : Size 2 (cutF i H δ U) z.1 N)
    (hm : 0 < cutF i H δ U z.1 →
      IsLocalMaxOn (test n D Q U (cutF i H δ U)) Collar.half z.1)
    (hp : ∀ p ∈ Metric.closedBall (0 : Point) 8, 0 ≤ p.2 → ∀ U F : Profile,
      (∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ U y) → ContDiffAt ℝ ∞ F p →
      Size n U p B → Size 2 F p N → Hom U p → fderiv ℝ U p (space i) = 0 →
      (∀ᶠ y in 𝓝[Collar.half] p, (law i).eval l 0 U y = 0) →
      0 < F p → IsLocalMaxOn (test n D Q U F) Collar.half p →
      test n D Q U F p ≤ P) :
    test n D Q U (cutF i H δ U) z.1 ≤ max P (Q*(8^2*(cost n*B))) := by
  have hs := near h hd hz hu
  have hb' := (norm_fst_le z).trans (box hz.1).2.2
  have hf : 0 ≤ cutF i H δ U z.1 := by
    rw [cutF,hu.self]
    exact sub_nonneg.mpr hz.2.2.2
  rcases hf.eq_or_lt with hf|hf
  · refine le_trans ?_ (le_max_right ..)
    simp only [test,cut,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,barrier,← hf,smul_eq_mul,
      zero_pow (by decide : 5 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),
      mul_zero,add_zero,zero_mul,zero_add]
    have hh := (norm_snd_le _).trans hb'
    rw [Real.norm_eq_abs] at hh
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hh'
    have he : energy n U z.1 ≤ cost n * B :=
      (energy_compares hu.sm n (c := cost n) (le_max_left ..) (le_max_right ..)).2 B hb
    exact mul_le_mul_of_nonneg_left (mul_le_mul hh' he
      (zero_le_one.trans (energy_one ..)) (sq_nonneg _)) hQ
  · refine le_trans ?_ (le_max_left ..)
    refine hp z.1 (by simpa [Metric.mem_closedBall] using hb') hz.2.1 _ _
      (hs.mono fun _ h => h.1.sm) (cut_sm h hz hu) hb hn ?_ hs.self_of_nhds.1.flat ?_ hf (hm hf)
    · filter_upwards [hs] with y hy
      exact hy.1.euler (h.hom _ hy.2 hy.1.zero.eq_of_nhds)
    · filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hs
      exact hy.1.eqn (h.eqn _ hy.2 (by rw [lift,base_time]; exact hs) hy.1.zero.eq_of_nhds)

theorem test_controls (hu : ContDiffAt ℝ ∞ U p) {F : Profile} (hd : 0 < δ) (hf : δ ≤ F p)
    (hs : 0 ≤ p.2) (hD : 1 ≤ D) (hQ : 0 ≤ Q) (hp : test n D Q U F p ≤ P) :
    Size (n+1) U p (max 1 (((6:ℝ)^(n+1))^2 * (P / (δ^5)^2))) := by
  have hb : δ^5 ≤ barrier D F p := calc
    _ ≤ F p ^ 5 := pow_le_pow_left₀ hd.le hf _
    _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hD)
      (mul_nonneg hs (pow_nonneg (hd.le.trans hf) _)))
  have he : energy (n+1) U p ≤ P / (δ^5)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact le_trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2)
      (zero_le_one.trans (energy_one (n+1) U p))).trans (le_add_of_nonneg_right
        (mul_nonneg hQ (mul_nonneg (sq_nonneg p.2) (zero_le_one.trans (energy_one n U p)))))) hp
  exact ⟨le_max_left ..,fun j hj => le_max_of_le_right ((energy_controls hu hj).trans
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)))⟩

theorem high (i : Fin 5) (M : ℝ) (n : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ∀ H, Good (scale k) M H → ∀ z ∈ K i H δ, ∀ U,
      Root (H ∘ base i) z U → Size n U z.1 B := by
  induction n using Nat.strong_induction_on generalizing δ with
  | ind n ih =>
    by_cases hn : n ≤ 3
    · obtain ⟨B,N,h⟩ := start i M hd
      refine ⟨B,Eventually.of_forall fun k H hh z hz U hu => ?_⟩
      have hb := (h _ _ hh _ hz _ hu).1
      exact ⟨hb.1,fun j hj => hb.2 j (hj.trans hn)⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hd' := half_pos hd
    obtain ⟨B,hb⟩ := ih n (by omega) _ hd'
    obtain ⟨_,N,hN⟩ := start i M hd'
    obtain ⟨D,Q,P,hD,hQ,hp⟩ := peak i (n := n) (by omega) _ (isCompact_closedBall 0 8) B N
    refine ⟨max 1 (((6:ℝ)^(n+1))^2 * (max P (Q*(8^2*(cost n*B))) / ((δ/2)^5)^2)),?_⟩
    filter_upwards [hb,hp] with k hk hp
    intro H h z hz U hu
    have he : z ∈ K i H (δ/2) :=
      ⟨hz.1,hz.2.1,hz.2.2.1,(half_le_self hd.le).trans hz.2.2.2⟩
    obtain ⟨w,hw,V,hv,hm,hm'⟩ := maximum h hd' he hu n D Q
    have ht := test_bound h hd' hw hv hQ (hk _ h _ hw _ hv) (hN _ _ h _ hw _ hv).2 hm' hp
    apply test_controls hu.sm hd' _ hz.2.1 hD hQ (hm.trans ht)
    rw [cutF,hu.self]
    linarith [hz.2.2.2]

theorem centered (i : Fin 5) (p : Point) : base i (p,-p.1 i) = p := by
  change p - (p.1 i + -p.1 i) • space i = _
  simp

theorem unit_mem {η : ℝ} (hp : p ∈ unitSection) (hz : H p = 0) (hi : η ≤ |gx H p i|)
    (he : 0 < η) : (p,-p.1 i) ∈ K i H (η^2/2) := by
  have hx : (p.1 i)^2 ≤ dot p.1 p.1 := by
    have hh := norm_le_pi_norm p.1 i
    rw [Real.norm_eq_abs] at hh
    have ht := (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans (CliffordJacobi.norm_sq_le p.1)
    rwa [sq_abs] at ht
  have hr : 1/2 ≤ room i (p,-p.1 i) := by
    rw [room,centered,mass,hp.2,neg_sq]
    have hs := hp.2
    have ht := hp.1
    have ht' : p.2 ≤ 1 := by linarith [dot_nonneg p.1]
    nlinarith
  have hr' := (show (0:ℝ) ≤ 1/2 by norm_num).trans hr
  refine ⟨hr',hp.1,by rwa [centered],?_⟩
  rw [quality,centered,div_eq_inv_mul,← one_div]
  exact mul_le_mul hr (by simpa using pow_le_pow_left₀ he.le hi 2) (sq_nonneg _) hr'

theorem uniform_graph (M : ℝ) {η : ℝ} (he : 0 < η) (n : ℕ) :
    ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ∀ H, Good (scale k) M H → ∀ p ∈ unitSection, H p = 0 →
      ∀ i : Fin 5, η ≤ |gx H p i| → Simple (H ∘ base i) (p,-p.1 i) ∧
        ∀ U, Root (H ∘ base i) (p,-p.1 i) U → Size n U p B := by
  have hd : 0 < η^2/2 := by positivity
  choose B hb using fun i => high i M n _ hd
  obtain ⟨C,hc⟩ := (finite_range B).bddAbove
  refine ⟨C,?_⟩
  filter_upwards [eventually_all.mpr hb] with k hk
  intro H h p hp hz i hi
  have hw := unit_mem hp hz hi he
  refine ⟨simple h hd hw,fun U hu => ?_⟩
  have hb := hk i _ h _ hw _ hu
  have ht : B i ≤ C := hc (mem_range_self i)
  exact ⟨hb.1.trans ht,fun j hj => (hb.2 j hj).trans ht⟩
end Graph
end Submission.Obl.Clifford__stripUniformJets
