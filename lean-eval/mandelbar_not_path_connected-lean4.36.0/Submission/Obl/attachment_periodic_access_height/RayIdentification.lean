import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.Rays

/-!
# Identifying an equivariant escaping curve with a dynamic ray

Let `b` be a Böttcher conjugacy of `f_c`. A continuous curve `η` of escaping points with
`f_c^10 (η t) = η (t + 1)` that agrees with the ray `ray b k` on one fundamental interval
`[s₁ - 1, s₁]` agrees with it on its whole interval below `s₁` (`eqOn_ray_of_equivariant`).
Indeed `b (η t) / rayPoint k t` is continuous with values in the `1024`-th roots of unity, hence
constant on each fundamental interval, and it equals `1` at the right end. In particular, if such a
curve tends to `p` at `-∞`, the ray lands at `p` (`ray_tendsto_of_equivariant`).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate Real
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

lemma finite_pow_eq_one (n : ℕ) (hn : 0 < n) : {w : ℂ | w ^ n = 1}.Finite := by
  apply (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet.subset
  intro w hw
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_nthRoots hn).mpr hw

lemma rayPoint_ne_zero (k : ℤ) (s : ℝ) : rayPoint k s ≠ 0 := by
  rw [rayPoint]
  exact Complex.exp_ne_zero _

/-- **Ray identification on an interval.** -/
theorem eqOn_ray_of_equivariant_Icc {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} (h : Bottcher c b)
    (k : ℤ) {η : ℝ → ℂ} {lo s₁ : ℝ}
    (hη : ContinuousOn η (Icc lo s₁)) (hesc : ∀ t ∈ Icc lo s₁, η t ∈ Escaping c)
    (hF : ∀ t ∈ Icc lo (s₁ - 1), (Tantibar c)^[10] (η t) = η (t + 1))
    (hstart : ∀ t ∈ Icc (s₁ - 1) s₁, η t = ray b k t) :
    ∀ t ∈ Icc lo s₁, η t = ray b k t := by
  have hdisc : IsDiscrete {w : ℂ | w ^ 1024 = 1} :=
    (finite_pow_eq_one 1024 (by norm_num)).isDiscrete
  have hsrc : ∀ t ∈ Icc lo s₁, η t ∈ b.source := fun t ht => by
    rw [h.source_eq]; exact hesc t ht
  -- from `b (η t) = rayPoint k t` to `η t = ray b k t`
  have hconv : ∀ t ∈ Icc lo s₁, b (η t) = rayPoint k t → η t = ray b k t := by
    intro t ht he
    rw [ray, ← he, b.left_inv (hsrc t ht)]
  have key : ∀ m : ℕ, ∀ t ∈ Icc (max lo (s₁ - (m + 1))) s₁, η t = ray b k t := by
    intro m
    induction m with
    | zero =>
      intro t ht
      have h1 := (le_max_right _ _).trans ht.1
      simp only [Nat.cast_zero, zero_add] at h1
      exact hstart t ⟨h1, ht.2⟩
    | succ m ih =>
      intro t ht
      have htlo : lo ≤ t := (le_max_left _ _).trans ht.1
      by_cases hte : s₁ - (m + 1) ≤ t
      · exact ih t ⟨max_le htlo hte, ht.2⟩
      · rw [not_le] at hte
        -- the fundamental interval `I = [max lo (s₁ - (m + 2)), s₁ - (m + 1)]`
        set e : ℝ := s₁ - (m + 1) with he
        set a₀ : ℝ := max lo (s₁ - ((m + 1 : ℕ) + 1)) with ha₀
        have hloe : lo ≤ e := htlo.trans hte.le
        have hIsub : Icc a₀ e ⊆ Icc lo s₁ := by
          intro u hu
          refine ⟨(le_max_left _ _).trans hu.1, ?_⟩
          have : e ≤ s₁ := by rw [he]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
          exact hu.2.trans this
        have hshift : ∀ u ∈ Icc a₀ e, u + 1 ∈ Icc (max lo (s₁ - (m + 1))) s₁ := by
          intro u hu
          have h1 : s₁ - ((m + 1 : ℕ) + 1) ≤ u := (le_max_right _ _).trans hu.1
          push_cast at h1
          have h2 : lo ≤ u := (le_max_left _ _).trans hu.1
          refine ⟨max_le (by linarith) (by linarith), ?_⟩
          have := hu.2
          rw [he] at this
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith
        have hFI : ∀ u ∈ Icc a₀ e, (Tantibar c)^[10] (η u) = η (u + 1) := by
          intro u hu
          refine hF u ⟨(le_max_left _ _).trans hu.1, ?_⟩
          have := hu.2
          rw [he] at this
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith
        set ω : ℝ → ℂ := fun u => b (η u) / rayPoint k u with hω
        have hωc : ContinuousOn ω (Icc a₀ e) := by
          apply ContinuousOn.div _ (continuous_rayPoint k).continuousOn
            (fun u _ => rayPoint_ne_zero k u)
          exact b.continuousOn.comp (hη.mono hIsub) (fun u hu => hsrc u (hIsub hu))
        have hωroot : MapsTo ω (Icc a₀ e) {w : ℂ | w ^ 1024 = 1} := by
          intro u hu
          simp only [mem_ofPred_eq, hω, div_pow]
          rw [← h.conj_ten (hesc u (hIsub hu)), hFI u hu, ih (u + 1) (hshift u hu), h.b_ray,
            rayPoint_pow, div_self (rayPoint_ne_zero k _)]
        have hea₀ : a₀ ≤ e := max_le hloe (by rw [he]; push_cast; linarith)
        have heI : e ∈ Icc a₀ e := ⟨hea₀, le_rfl⟩
        have htI : t ∈ Icc a₀ e := ⟨ht.1, hte.le⟩
        have hωe : ω e = 1 := by
          have hee : η e = ray b k e := ih e ⟨max_le hloe le_rfl, by
            rw [he]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith⟩
          simp only [hω]
          rw [hee, h.b_ray, div_self (rayPoint_ne_zero k _)]
        have hωt : ω t = 1 := by
          rw [← hωe]
          exact isPreconnected_Icc.constant_of_mapsTo hdisc hωc hωroot htI heI
        apply hconv t ⟨htlo, ht.2⟩
        simp only [hω] at hωt
        exact (div_eq_one_iff_eq (rayPoint_ne_zero k t)).mp hωt
  intro t ht
  obtain ⟨m, hm⟩ := exists_nat_ge (s₁ - t)
  exact key m t ⟨max_le ht.1 (by linarith), ht.2⟩

/-- **Ray identification below `s₁`.** -/
theorem eqOn_ray_of_equivariant {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} (h : Bottcher c b)
    (k : ℤ) {η : ℝ → ℂ} {s₁ : ℝ}
    (hη : ContinuousOn η (Iic s₁)) (hesc : ∀ t ≤ s₁, η t ∈ Escaping c)
    (hF : ∀ t ≤ s₁ - 1, (Tantibar c)^[10] (η t) = η (t + 1))
    (hstart : ∀ t ∈ Icc (s₁ - 1) s₁, η t = ray b k t) :
    ∀ t ≤ s₁, η t = ray b k t := by
  intro t ht
  exact eqOn_ray_of_equivariant_Icc h k (lo := t) (hη.mono fun u hu => hu.2)
    (fun u hu => hesc u hu.2) (fun u hu => hF u hu.2) hstart t ⟨le_rfl, ht⟩

/-- **Landing from an equivariant curve.** If a continuous equivariant escaping curve agrees with
the ray on one fundamental interval and tends to `p` at `-∞`, the ray lands at `p`. -/
theorem ray_tendsto_of_equivariant {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ} (h : Bottcher c b)
    (k : ℤ) {η : ℝ → ℂ} {s₁ : ℝ} {p : ℂ}
    (hη : ContinuousOn η (Iic s₁)) (hesc : ∀ t ≤ s₁, η t ∈ Escaping c)
    (hF : ∀ t ≤ s₁ - 1, (Tantibar c)^[10] (η t) = η (t + 1))
    (hstart : ∀ t ∈ Icc (s₁ - 1) s₁, η t = ray b k t)
    (hlim : Tendsto η atBot (𝓝 p)) : Tendsto (ray b k) atBot (𝓝 p) := by
  apply hlim.congr'
  filter_upwards [Filter.eventually_le_atBot s₁] with t ht
  exact eqOn_ray_of_equivariant h k hη hesc hF hstart t ht

end Submission.Obl.attachment_periodic_access_height
