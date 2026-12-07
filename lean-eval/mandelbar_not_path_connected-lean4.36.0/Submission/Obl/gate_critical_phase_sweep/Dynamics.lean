import Submission.Port.RealIrreducible
import Submission.Obl.gate_critical_phase_sweep.Topology

set_option maxHeartbeats 800000

open Filter Topology Set Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.gate_critical_phase_sweep

lemma attracting_F {c : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ}
    (hmap : MapsTo (Tantibar c)^[5] U U)
    (he : ∀ w ∈ U, Φ ((Tantibar c)^[5] w) = conj (Φ w) + 1 / 2) :
    MapsTo (F c) U U ∧ ∀ w ∈ U, Φ (F c w) = Φ w + 1 := by
  constructor
  · intro w hw
    exact hmap (hmap hw)
  · intro w hw
    change Φ ((Tantibar c)^[10] w) = Φ w + 1
    rw [show (10 : ℕ) = 5 + 5 from rfl, iterate_add_apply, he _ (hmap hw), he _ hw]
    simp only [map_add, map_div₀, map_one, map_ofNat, Complex.conj_conj]
    ring

lemma attracting_iterate {c : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ}
    (hm : MapsTo (F c) U U) (he : ∀ w ∈ U, Φ (F c w) = Φ w + 1)
    {w : ℂ} (hw : w ∈ U) (n : ℕ) :
    (F c)^[n] w ∈ U ∧ Φ ((F c)^[n] w) = Φ w + n := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [iterate_succ_apply']
    refine ⟨hm ih.1, ?_⟩
    rw [he _ ih.1, ih.2]
    push_cast
    ring

lemma critical_tendsto {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => (F c)^[n] c) atTop (𝓝 z) := by
  have h := ht.comp (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 2))
  simpa only [Function.comp_def, id_eq, F_iterate, Nat.mul_assoc, show (5 : ℕ) * 2 = 10 from rfl,
    Nat.mul_left_comm, Nat.mul_comm] using h

lemma tail_avoids {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {w | w.re < -R})
    (hi : InjOn Ψ {w | w.re < -R})
    (he : ∀ w : ℂ, w.re < -R - 1 → F c (Ψ w) = Ψ (w + 1))
    (hz : F c z = z)
    (ht : Tendsto (fun n : ℕ => (F c)^[n] c) atTop (𝓝 z)) (L : ℝ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ w : ℂ, w.re ≤ -R - 4 → |w.im| ≤ L →
      (F c)^[n] c ≠ Ψ w := by
  let K := rectangle (-R - 4) (-R - 3) L
  have hKD : K ⊆ {w | w.re < -R} := by
    rintro w ⟨_, hw, _⟩
    dsimp; linarith
  have hclosed : IsClosed (Ψ '' K) :=
    ((rectangle_compact _ _ _).image_of_continuousOn (hd.continuousOn.mono hKD)).isClosed
  have hzK : z ∉ Ψ '' K := by
    rintro ⟨w, hw, heq⟩
    exact repelling_ne_fixed hi he hz (by have := hw.2.1; dsimp [K, rectangle] at *; linarith) heq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht (hclosed.isOpen_compl.mem_nhds hzK))
  refine ⟨N, ?_⟩
  intro n hn w hw him heq
  let k : ℕ := ⌈-R - 4 - w.re⌉₊
  have hk1 : -R - 4 - w.re ≤ (k : ℝ) := Nat.le_ceil _
  have hk2 : (k : ℝ) < -R - 4 - w.re + 1 := Nat.ceil_lt_add_one (by linarith)
  have hwK : w + (k : ℂ) ∈ K := by
    simp only [K, rectangle, mem_ofPred_eq, Complex.add_re, Complex.add_im,
      Complex.natCast_re, Complex.natCast_im, add_zero]
    exact ⟨by linarith, by linarith, him⟩
  apply hN (k + n) (by omega)
  refine ⟨w + k, hwK, ?_⟩
  change Ψ (w + ↑k) = (F c)^[k + n] c
  rw [iterate_add_apply, heq, repelling_iterate he w k (hKD hwK)]

lemma incoming_choice {c : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ} {h : ℝ}
    (hm : MapsTo (F c) U U) (he : ∀ w ∈ U, Φ (F c w) = Φ w + 1)
    (hU : ∀ᶠ n : ℕ in atTop, (F c)^[n] c ∈ U)
    (hh : ∀ᶠ n : ℕ in atTop, (Φ ((F c)^[n] c)).im = h)
    (N₀ : ℕ) (X : ℝ) :
    ∃ N : ℕ, N₀ ≤ N ∧ (F c)^[N] c ∈ U ∧ X < (Φ ((F c)^[N] c)).re ∧
      (Φ ((F c)^[N] c)).im = h := by
  obtain ⟨n, hn, hUn, hhn⟩ := ((eventually_ge_atTop N₀).and (hU.and hh)).exists
  obtain ⟨m, hm'⟩ := exists_nat_gt (X - (Φ ((F c)^[n] c)).re)
  have hiter := attracting_iterate hm he hUn m
  refine ⟨m + n, by omega, ?_, ?_, ?_⟩
  · simpa only [iterate_add_apply] using hiter.1
  · rw [iterate_add_apply, hiter.2]
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  · rw [iterate_add_apply, hiter.2]
    simpa using hhn

lemma uniform_iterates {c : ℂ} {K : Set ℂ} (hK : IsCompact K)
    (J : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in 𝓝 c, ∀ j ≤ J, ∀ w ∈ K,
      dist ((F a)^[j] w) ((F c)^[j] w) < η := by
  apply (Filter.eventually_all_finite (Set.finite_Iic J)).mpr
  intro j hj
  obtain ⟨V, hV, h⟩ := hK.mem_uniformity_of_prod
    (f := fun a w => (F a)^[j] w) (s := Set.univ)
    (continuous_iterate j).continuousOn (Set.mem_univ c)
    (Metric.dist_mem_uniformity hη)
  rw [nhdsWithin_univ] at hV
  exact Filter.mem_of_superset hV h

lemma right_segment {T : Type*} [TopologicalSpace T] [LinearOrder T] [OrderTopology T]
    [DenselyOrdered T] {t₀ t₁ : T} (ht : t₀ < t₁) {P : T → Prop}
    (hp : ∀ᶠ t in 𝓝 t₀, P t) : ∃ b, t₀ < b ∧ b < t₁ ∧ ∀ t ∈ Icc t₀ b, P t := by
  obtain ⟨u, hu, huP⟩ := exists_Ico_subset_of_mem_nhds hp ⟨t₁, ht⟩
  obtain ⟨b, hb, hbu⟩ := exists_between (lt_min hu ht)
  refine ⟨b, hb, lt_of_lt_of_le hbu (min_le_right _ _), ?_⟩
  intro t ht
  exact huP ⟨ht.1, ht.2.trans_lt (hbu.trans_le (min_le_left _ _))⟩

lemma phase_unbounded_below {T : Type*} [TopologicalSpace T]
    {S : Set T} {t₀ : T} (hclosure : t₀ ∈ closure S)
    {Ψ : ℂ → ℂ} {y : ℕ → T → ℂ} {B : T → ℂ} {x L e : ℝ}
    (hc : ∀ n, Continuous (y n))
    (hΨ : ContinuousOn Ψ (rectangle x (x + 2) L))
    (havoid : ∀ n, y n t₀ ∉ Ψ '' rectangle x (x + 2) L)
    (h : ∀ t ∈ S, Nonempty (Landing Ψ (fun n => y n t) (B t) x L e)) :
    ∀ v : ℝ, ∃ t ∈ S, (B t).re < v := by
  intro v
  obtain ⟨N, hN⟩ := exists_nat_gt (x + 2 + e - v)
  have hclosed := ((rectangle_compact x (x + 2) L).image_of_continuousOn hΨ).isClosed
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ n ∈ Set.Iic N, y n t ∉ Ψ '' rectangle x (x + 2) L := by
    apply (Filter.eventually_all_finite (Set.finite_Iic N)).mpr
    intro n hn
    exact (hc n).continuousAt.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds (havoid n))
  obtain ⟨t, ht, htS⟩ := mem_closure_iff_nhds.mp hclosure _ hev
  obtain ⟨d⟩ := h t htS
  have hn : N < d.n := by
    by_contra hle
    exact ht d.n (le_of_not_gt hle) ⟨d.ξ, ⟨d.lo, d.hi.le, d.height⟩, d.hit.symm⟩
  have herr := (abs_lt.mp (re_error d.error)).1
  simp only [Complex.add_re, Complex.natCast_re] at herr
  have hnr : (N : ℝ) < d.n := by exact_mod_cast hn
  refine ⟨t, htS, ?_⟩
  linarith [d.hi]

end Submission.Obl.gate_critical_phase_sweep
