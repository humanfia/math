import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_final_fitted_limit.Frame
import Submission.Obl.iharm_fitted_envelope_covariance
import Submission.Obl.iharm_quadratic_envelopes_limit
import Submission.Obl.iharm_final_fitted_limit.Nonaffine
import Submission.Obl.iharm_final_fitted_limit.LimitGlue

open Filter
open scoped Topology
open Submission.Obl.iharm_final_fitted_limit

theorem Submission.iharm_final_fitted_limit : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C0 : ℝ) (A : (E × ℝ → ℝ) → Prop) (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (P M C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ v : E × ℝ → ℝ, A v ↔ Continuous v ∧ (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)) ∧ ∀ (x : E) (t r : ℝ), 0 < r → ∃ (p : E) (a : ℝ), (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r)) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), M r f z = sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), C r f z = sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}) → (∃ G : ℝ, 0 < G ∧ ∀ v : E × ℝ → ℝ, A v → (v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0) → ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → (∀ v : ℕ → E × ℝ → ℝ, (∀ n, A (v n) ∧ ((v n) (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |(v n) (h, 1 + ℓ)| ≤ C0)) → ∃ f : E × ℝ → ℝ, A f ∧ (f (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |f (h, 1 + ℓ)| ≤ C0) ∧ ∃ s : ℕ → ℕ, StrictMono s ∧ TendstoLocallyUniformly (fun n => v (s n)) f Filter.atTop) → ∀ (κ : ℝ) (v : E × ℝ → ℝ), 0 < κ → A v → (∃ (b : E) (K : ℝ) (r : ℕ → ℝ) (x p : ℕ → E) (a : ℕ → ℝ), 0 ≤ K ∧ (∀ n, 0 < r n) ∧ Filter.Tendsto r Filter.atTop (nhds 0) ∧ (∃ H : ℝ, Filter.Tendsto (fun ℓ : ℝ => (P ℓ v (b, 0) - v (b, 0)) / ℓ) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun ℓ : ℝ => (v (b, 0) - M ℓ v (b, 0)) / ℓ) (nhdsWithin 0 (Set.Ioi 0)) (nhds H)) ∧ ∀ n, (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ (r n) → ‖h - ℓ • (p n)‖ ≤ (r n) → |v ((x n) + h, (r n) + ℓ) - v ((x n), (r n)) - inner ℝ (p n) h - ((a n) - ‖(p n)‖ ^ 2 / 2) * ℓ| ≤ C0 * (r n)) ∧ C (r n) v (x n, r n) - v (x n, r n) = κ ^ 2 * r n / 2 ∧ ‖b - x n + r n • p n‖ ≤ K * r n) → ∃ f : E × ℝ → ℝ, A f ∧ ¬ (∃ (p : E) (q c : ℝ), ∀ (x : E) (t : ℝ), f (x, t) = inner ℝ p x + q * t + c) ∧ ∃ (b : E) (B : ℝ), (∀ r : ℝ, 0 < r → P r f (b, 0) - f (b, 0) = B * r ∧ f (b, 0) - M r f (b, 0) = B * r) := by
  classical
  intro E _ _ _ C0 A d P M C hd hA hP hM hC hgrowth hcompact κ v hκ hv hdata
  obtain ⟨b, K, r, x, p, a, hK, hr, hr0, ⟨H, hplus, hminus⟩, hmarks⟩ := hdata
  obtain ⟨G, hG, hgrowth⟩ := hgrowth
  let u : ℕ → E × ℝ → ℝ := fun n z =>
    (v (x n + r n • z.1 + (r n * (z.2 - 1)) • p n, r n * z.2) -
      v (x n, r n)) / r n - inner ℝ (p n) z.1 -
      (a n + ‖p n‖ ^ 2 / 2) * (z.2 - 1)
  have hu (n : ℕ) : A (u n) ∧ Centered C0 (u n) :=
    frame_mem C0 A d hd hA hv (hr n) (x n) (p n) (a n) (hmarks n).1
  have huc (n : ℕ) : Continuous (u n) := ((hA (u n)).1 (hu n).1).1
  have hug (n : ℕ) := hgrowth (u n) (hu n).1 (hu n).2
  have hcov (n : ℕ) := Submission.iharm_fitted_envelope_covariance E P M C hP hM hC
    v (u n) G (r n) (x n) (p n) (a n) hG (hr n) (huc n) (hug n) (fun _ => rfl)
  let bs : ℕ → E := fun n => (r n)⁻¹ • (b - x n + r n • p n)
  have hbs (n : ℕ) : ‖bs n‖ ≤ K :=
    terminal_bound b (x n) (p n) (hr n) (hmarks n).2.2
  obtain ⟨f, hf, hfc, s, hs, huf⟩ := hcompact u hu
  obtain ⟨b₀, _, t, ht, hbt⟩ := (isCompact_closedBall (0 : E) K).tendsto_subseq
    (fun n => show bs (s n) ∈ Metric.closedBall (0 : E) K by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hbs (s n))
  let q : ℕ → ℕ := fun n => s (t n)
  let g : ℕ → E × ℝ → ℝ := fun n => u (q n)
  have hq : StrictMono q := hs.comp ht
  have hgf : TendstoLocallyUniformly g f atTop := locally_uniform_subseq huf ht
  have hgc (n : ℕ) : Continuous (g n) := huc (q n)
  have hgg (n : ℕ) := hug (q n)
  have hfg := hgrowth f hf hfc
  have hcontf : Continuous f := ((hA f).1 hf).1
  have henv := Submission.iharm_quadratic_envelopes_limit E P M hP hM g f G
    hG hgc hcontf hgg hfg hgf (fun n => bs (q n)) b₀ hbt
  have hgap (n : ℕ) : C 1 (g n) (0, 1) = κ ^ 2 / 2 := by
    have hc : C 1 (g n) (0, 1) - g n (0, 1) =
        (C (r (q n)) v (x (q n), r (q n)) - v (x (q n), r (q n))) / r (q n) := by
      simpa only [g, Prod.fst, Prod.snd, sub_self, mul_zero, zero_smul,
        smul_zero, add_zero, mul_one] using (hcov (q n) (0, 1) 1 zero_lt_one).2.2
    rw [(hmarks (q n)).2.1] at hc
    have hc0 : g n (0, 1) = 0 := (hu (q n)).2.1
    rw [hc0, sub_zero] at hc
    calc
      C 1 (g n) (0, 1) = (κ ^ 2 * r (q n) / 2) / r (q n) := hc
      _ = κ ^ 2 / 2 := by field_simp [(hr (q n)).ne']
  have hnonaff : ¬ (∃ (p₀ : E) (q₀ c₀ : ℝ), ∀ (y : E) (τ : ℝ),
      f (y, τ) = inner ℝ p₀ y + q₀ * τ + c₀) := by
    apply nonaffine_of_positive_barycentric_gap C hC (δ := κ ^ 2 / 2)
      (by positivity) hgg hgf hfc.1 (fun n => (hu (q n)).2.1)
    intro n
    simpa only [(hu (q n)).2.1, sub_zero] using hgap n
  refine ⟨f, hf, hnonaff, b₀, P 1 f (b₀, 0) - f (b₀, 0), ?_⟩
  have hrq : Tendsto (fun n => r (q n)) atTop (nhds 0) := hr0.comp hq.tendsto_atTop
  have hrs (ℓ : ℝ) (hℓ : 0 < ℓ) :
      Tendsto (fun n => r (q n) * ℓ) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨by simpa using hrq.mul_const ℓ,
      Eventually.of_forall (fun n => mul_pos (hr (q n)) hℓ)⟩
  have heqs (n : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) :
      ((P ℓ (g n) (bs (q n), 0) - g n (bs (q n), 0)) / ℓ =
        (P (r (q n) * ℓ) v (b, 0) - v (b, 0)) / (r (q n) * ℓ) - a (q n)) ∧
      ((g n (bs (q n), 0) - M ℓ (g n) (bs (q n), 0)) / ℓ =
        (v (b, 0) - M (r (q n) * ℓ) v (b, 0)) / (r (q n) * ℓ) - a (q n)) := by
    have hc := hcov (q n) (bs (q n), 0) ℓ hℓ
    have hi := terminal_image b (x (q n)) (p (q n)) (hr (q n))
    change (x (q n) + r (q n) • bs (q n) + (r (q n) * (0 - 1)) • p (q n),
      r (q n) * 0) = (b, 0) at hi
    rw [hi] at hc
    exact ⟨hc.1, hc.2.1⟩
  intro ℓ hℓ
  have hp0 := (hplus.comp (hrs ℓ hℓ)).sub (hplus.comp (hrs 1 zero_lt_one))
  have hm0 := (hminus.comp (hrs ℓ hℓ)).sub (hplus.comp (hrs 1 zero_lt_one))
  have hpzero : Tendsto (fun n =>
      (P ℓ (g n) (bs (q n), 0) - g n (bs (q n), 0)) / ℓ -
      (P 1 (g n) (bs (q n), 0) - g n (bs (q n), 0)) / 1)
      atTop (nhds 0) := by
    have he : (fun n =>
        (P ℓ (g n) (bs (q n), 0) - g n (bs (q n), 0)) / ℓ -
        (P 1 (g n) (bs (q n), 0) - g n (bs (q n), 0)) / 1) =
        (fun n => (P (r (q n) * ℓ) v (b, 0) - v (b, 0)) / (r (q n) * ℓ) -
          (P (r (q n) * 1) v (b, 0) - v (b, 0)) / (r (q n) * 1)) := by
      funext n
      rw [(heqs n ℓ hℓ).1, (heqs n 1 zero_lt_one).1]
      ring
    rw [he]
    simpa only [Function.comp_apply, sub_self] using hp0
  have hmzero : Tendsto (fun n =>
      (g n (bs (q n), 0) - M ℓ (g n) (bs (q n), 0)) / ℓ -
      (P 1 (g n) (bs (q n), 0) - g n (bs (q n), 0)) / 1)
      atTop (nhds 0) := by
    have he : (fun n =>
        (g n (bs (q n), 0) - M ℓ (g n) (bs (q n), 0)) / ℓ -
        (P 1 (g n) (bs (q n), 0) - g n (bs (q n), 0)) / 1) =
        (fun n => (v (b, 0) - M (r (q n) * ℓ) v (b, 0)) / (r (q n) * ℓ) -
          (P (r (q n) * 1) v (b, 0) - v (b, 0)) / (r (q n) * 1)) := by
      funext n
      rw [(heqs n ℓ hℓ).2, (heqs n 1 zero_lt_one).1]
      ring
    rw [he]
    simpa only [Function.comp_apply, sub_self] using hm0
  have hpfit := (((henv.2 ℓ hℓ).1.sub henv.1).div_const ℓ).sub
    (((henv.2 1 zero_lt_one).1.sub henv.1).div_const 1)
  have hmfit := ((henv.1.sub (henv.2 ℓ hℓ).2).div_const ℓ).sub
    (((henv.2 1 zero_lt_one).1.sub henv.1).div_const 1)
  have ep := sub_eq_zero.mp (tendsto_nhds_unique hpfit hpzero)
  have em := sub_eq_zero.mp (tendsto_nhds_unique hmfit hmzero)
  constructor
  · simpa only [div_one] using (div_eq_iff hℓ.ne').1 ep
  · simpa only [div_one] using (div_eq_iff hℓ.ne').1 em
