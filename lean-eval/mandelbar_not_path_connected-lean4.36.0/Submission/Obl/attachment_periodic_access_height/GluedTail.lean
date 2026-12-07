import Submission.Port.RealIrreducible
import Mathlib

/-!
# Gluing a fundamental arc along a contracting inverse branch

Let `G : D → D` be continuous with `G^n → p` uniformly on `D`, and `ψ : [S-1, S] → D` continuous
with `G (ψ S) = ψ (S - 1)`. The pieces `t ↦ G^n (ψ (t + n))` glue to a continuous tail
`γ : (-∞, S] → D` with `γ = ψ` on `[S-1, S]`, `γ t = G (γ (t + 1))` and `γ t → p` as `t → -∞`
(`glued_tail`). If moreover `V (G z) = V z / 1024` on `D` and `V (ψ t) = 1024^t`, then
`V (γ t) = 1024^t` (`glued_tail_potential`), and `u ↦ γ (log₁₀₂₄ u)` (with value `p` at `0`) is a
continuous path on `[0, 1024^S]` with `V = u` (`glued_radial_path`).
-/

open Set Filter Topology Function Metric

namespace Submission.Obl.attachment_periodic_access_height

section Glue

variable {X : Type*} [MetricSpace X]

/-- **Gluing.** -/
theorem glued_tail {D : Set X} {G : X → X} (hGc : ContinuousOn G D) (hGD : MapsTo G D D)
    {p : X} (hconv : TendstoUniformlyOn (fun n : ℕ => G^[n]) (fun _ => p) atTop D)
    {ψ : ℝ → X} {S : ℝ} (hψc : ContinuousOn ψ (Icc (S - 1) S))
    (hψD : ∀ t ∈ Icc (S - 1) S, ψ t ∈ D) (hglue : G (ψ S) = ψ (S - 1)) :
    ∃ γ : ℝ → X, ContinuousOn γ (Iic S) ∧ (∀ t ∈ Icc (S - 1) S, γ t = ψ t) ∧
      (∀ t ≤ S - 1, γ t = G (γ (t + 1))) ∧ (∀ t ≤ S, γ t ∈ D) ∧
      Tendsto γ atBot (𝓝 p) ∧
      (∀ t ≤ S, ∃ n : ℕ, t + n ∈ Icc (S - 1) S ∧ γ t = G^[n] (ψ (t + n))) := by
  classical
  -- extend `ψ` by one step to `[S - 2, S]`
  set φ : ℝ → X := fun t => if S - 1 ≤ t then ψ t else G (ψ (t + 1)) with hφ
  have hφle : ∀ t, S - 1 ≤ t → φ t = ψ t := fun t h => by simp only [hφ]; exact if_pos h
  have hφlt : ∀ t, t < S - 1 → φ t = G (ψ (t + 1)) := fun t h => by
    simp only [hφ]; exact if_neg (not_le.mpr h)
  have hφD : ∀ t ∈ Icc (S - 2) S, φ t ∈ D := by
    intro t ht
    rcases le_or_gt (S - 1) t with h | h
    · rw [hφle t h]; exact hψD t ⟨h, ht.2⟩
    · rw [hφlt t h]
      exact hGD (hψD (t + 1) ⟨by linarith [ht.1], by linarith⟩)
  have hφc : ContinuousOn φ (Icc (S - 2) S) := by
    have h1 : ContinuousOn φ (Icc (S - 1) S) :=
      hψc.congr (fun t ht => hφle t ht.1)
    have h2 : ContinuousOn φ (Icc (S - 2) (S - 1)) := by
      have hc : ContinuousOn (fun t => G (ψ (t + 1))) (Icc (S - 2) (S - 1)) := by
        refine hGc.comp (hψc.comp (continuousOn_id.add continuousOn_const) ?_) ?_
        · intro t ht
          exact ⟨by simp only [id]; linarith [ht.1], by simp only [id]; linarith [ht.2]⟩
        · intro t ht
          exact hψD (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine hc.congr (fun t ht => ?_)
      rcases lt_or_eq_of_le ht.2 with h | h
      · exact hφlt t h
      · rw [h, hφle (S - 1) le_rfl]
        show ψ (S - 1) = G (ψ (S - 1 + 1))
        rw [show S - 1 + 1 = S by ring, hglue]
    have := h2.union_of_isClosed h1 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at this
  have hφstep : ∀ t ∈ Icc (S - 2) (S - 1), φ t = G (φ (t + 1)) := by
    intro t ht
    have h1 : φ (t + 1) = ψ (t + 1) := hφle (t + 1) (by linarith [ht.1])
    rw [h1]
    rcases lt_or_eq_of_le ht.2 with h | h
    · exact hφlt t h
    · rw [h, hφle (S - 1) le_rfl, show S - 1 + 1 = S by ring, hglue]
  have hφψ : ∀ t ∈ Icc (S - 1) S, φ t = ψ t := fun t ht => hφle t ht.1
  -- number of pullbacks
  set N : ℝ → ℕ := fun t => ⌈S - 1 - t⌉₊ with hNdef
  have hN1 : ∀ t : ℝ, S - 1 ≤ t + N t := by
    intro t
    have := Nat.le_ceil (S - 1 - t)
    simp only [hNdef]
    linarith
  have hN2 : ∀ t : ℝ, t ≤ S → t + N t ≤ S := by
    intro t ht
    by_cases h : t ≤ S - 1
    · have := Nat.ceil_lt_add_one (show 0 ≤ S - 1 - t by linarith)
      simp only [hNdef]
      linarith
    · push Not at h
      have : N t = 0 := Nat.ceil_eq_zero.mpr (by linarith)
      rw [this]
      simpa using ht
  have hiterD : ∀ n : ℕ, ∀ z ∈ D, G^[n] z ∈ D := by
    intro n
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih => intro z hz; rw [Function.iterate_succ_apply']; exact hGD (ih z hz)
  have hiterC : ∀ n : ℕ, ContinuousOn (G^[n]) D := by
    intro n
    induction n with
    | zero => exact continuousOn_id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact hGc.comp ih (fun z hz => hiterD n z hz)
  -- independence of the number of pullbacks
  have hindep : ∀ (t : ℝ) (m : ℕ), t + m ∈ Icc (S - 2) S → t + (m + 1 : ℕ) ∈ Icc (S - 2) S →
      G^[m] (φ (t + m)) = G^[m + 1] (φ (t + (m + 1 : ℕ))) := by
    intro t m h1 h2
    rw [Function.iterate_succ_apply]
    congr 1
    push_cast at h2 ⊢
    rw [show t + (m + 1) = t + m + 1 by ring]
    exact hφstep _ ⟨h1.1, by linarith [h2.2]⟩
  have hindep' : ∀ (t : ℝ) (m m' : ℕ), m ≤ m' → S - 2 ≤ t + m → t + m' ≤ S →
      G^[m] (φ (t + m)) = G^[m'] (φ (t + m')) := by
    intro t m m' hmm hm hm'
    induction m' with
    | zero =>
      have : m = 0 := by omega
      subst this
      rfl
    | succ k ih =>
      rcases Nat.lt_or_eq_of_le hmm with h | h
      · have hk : m ≤ k := by omega
        rw [ih hk (by push_cast at hm' ⊢; linarith)]
        exact hindep t k ⟨by have : (m : ℝ) ≤ k := by exact_mod_cast hk
                             linarith, by push_cast at hm' ⊢; linarith⟩
          ⟨by push_cast; have : (m : ℝ) ≤ k := by exact_mod_cast hk
              linarith, hm'⟩
      · rw [h]
  set γ : ℝ → X := fun t => G^[N t] (φ (t + N t)) with hγdef
  have hγD : ∀ t ≤ S, γ t ∈ D := fun t ht =>
    hiterD _ _ (hφD _ ⟨by linarith [hN1 t], hN2 t ht⟩)
  have hγψ : ∀ t ∈ Icc (S - 1) S, γ t = ψ t := by
    intro t ht
    have : N t = 0 := Nat.ceil_eq_zero.mpr (by linarith [ht.1])
    simp only [hγdef, this, Function.iterate_zero, id, CharP.cast_eq_zero, add_zero]
    exact hφψ t ht
  -- local continuity
  have hcont : ∀ t₀ ≤ S, ContinuousWithinAt γ (Iic S) t₀ := by
    intro t₀ ht₀
    set m := N t₀
    have hlo : S - 1 ≤ t₀ + m := hN1 t₀
    have hhi : t₀ + m ≤ S := hN2 t₀ ht₀
    have hf : Tendsto (fun t : ℝ => t + (m : ℝ)) (𝓝[Iic S] t₀) (𝓝 (t₀ + m)) :=
      (tendsto_id.add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    -- near `t₀` (within `Iic S`), `γ t = G^[m] (φ (t + m))`
    have hev : ∀ᶠ t : ℝ in 𝓝[Iic S] t₀, t + (m : ℝ) ∈ Icc (S - 2) S ∧
        γ t = G^[m] (φ (t + m)) := by
      have e1 : ∀ᶠ t : ℝ in 𝓝[Iic S] t₀, S - 2 < t + (m : ℝ) :=
        hf.eventually (Ioi_mem_nhds (by linarith))
      have e2 : ∀ᶠ t : ℝ in 𝓝[Iic S] t₀, t ≤ S := self_mem_nhdsWithin
      have e3 : ∀ᶠ t : ℝ in 𝓝[Iic S] t₀, t + (m : ℝ) ≤ S := by
        by_cases hm0 : m = 0
        · filter_upwards [e2] with t ht
          rw [hm0]
          simpa using ht
        · have hpos : 0 < S - 1 - t₀ := by
            by_contra h
            push Not at h
            exact hm0 (Nat.ceil_eq_zero.mpr h)
          have hc := Nat.ceil_lt_add_one hpos.le
          have : t₀ + m < S := by
            have : (m : ℝ) < S - 1 - t₀ + 1 := hc
            linarith
          exact (hf.eventually (Iio_mem_nhds this)).mono fun t ht => ht.le
      filter_upwards [e1, e2, e3] with t h1 h2 h3
      refine ⟨⟨h1.le, h3⟩, ?_⟩
      simp only [hγdef]
      rcases le_total (N t) m with h | h
      · exact (hindep' t (N t) m h (by linarith [hN1 t]) h3)
      · exact (hindep' t m (N t) h h1.le (hN2 t h2)).symm
    have hφt : ContinuousWithinAt (fun t => G^[m] (φ (t + m))) (Iic S) t₀ := by
      have hφa : ContinuousWithinAt φ (Icc (S - 2) S) (t₀ + m) :=
        hφc _ ⟨by linarith, hhi⟩
      have h1 : Tendsto (fun t : ℝ => φ (t + m)) (𝓝[Iic S] t₀) (𝓝 (φ (t₀ + m))) := by
        have hf' : Tendsto (fun t : ℝ => t + (m : ℝ)) (𝓝[Iic S] t₀) (𝓝[Icc (S - 2) S] (t₀ + m)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hf, hev.mono fun t ht => ht.1⟩
        exact hφa.tendsto.comp hf'
      have h2 : Tendsto (fun t : ℝ => φ (t + m)) (𝓝[Iic S] t₀) (𝓝[D] (φ (t₀ + m))) :=
        tendsto_nhdsWithin_iff.mpr ⟨h1, hev.mono fun t ht => hφD _ ht.1⟩
      exact (hiterC m _ (hφD _ ⟨by linarith, hhi⟩)).tendsto.comp h2
    have hval : γ t₀ = G^[m] (φ (t₀ + m)) := rfl
    refine (hφt.congr_of_eventuallyEq (hev.mono fun t ht => ht.2) hval)
  refine ⟨γ, fun t ht => hcont t ht, hγψ, ?_, hγD, ?_, ?_⟩
  · -- the functional equation
    intro t ht
    have hN : N t = N (t + 1) + 1 ∨ (t = S - 1) := by
      by_cases h : t = S - 1
      · exact Or.inr h
      · left
        have hpos : 0 < S - 1 - t := by
          rcases lt_or_eq_of_le ht with h' | h'
          · linarith
          · exact absurd h' h
        simp only [hNdef]
        rw [show S - 1 - (t + 1) = S - 1 - t - 1 by ring]
        rw [Nat.ceil_sub_one, Nat.sub_add_cancel]
        exact Nat.one_le_iff_ne_zero.mpr (by
          rw [Ne, Nat.ceil_eq_zero]; push Not; exact hpos)
    rcases hN with hN | hN
    · simp only [hγdef]
      rw [hN, Function.iterate_succ_apply']
      congr 2
      push_cast
      ring
    · rw [hN, hγψ (S - 1) ⟨le_rfl, by linarith⟩, show S - 1 + 1 = S by ring,
        hγψ S ⟨by linarith, le_rfl⟩, hglue]
  · -- convergence to `p`
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := (Metric.tendstoUniformlyOn_iff.mp hconv ε hε).exists_forall_of_atTop
    rw [Filter.eventually_atBot]
    refine ⟨S - 1 - n₀, fun t ht => ?_⟩
    have hNt : n₀ ≤ N t := by
      have := Nat.le_ceil (S - 1 - t)
      have h' : (n₀ : ℝ) ≤ N t := by simp only [hNdef]; linarith
      exact_mod_cast h'
    have hz := hφD _ ⟨by linarith [hN1 t], hN2 t (by linarith)⟩
    rw [dist_comm]
    exact hn₀ (N t) hNt _ hz
  · -- the explicit form
    intro t ht
    refine ⟨N t, ⟨hN1 t, hN2 t ht⟩, ?_⟩
    simp only [hγdef]
    rw [hφψ _ ⟨hN1 t, hN2 t ht⟩]

/-- **Gluing with a potential.** If `V (G z) = V z / 1024` on `D` and `V (ψ t) = 1024^t` on the
fundamental interval, the glued tail satisfies `V (γ t) = 1024^t`, and `u ↦ γ (log₁₀₂₄ u)`
(with value `p` at `0`) is a continuous path on `[0, 1024^S]` along which `V = u`. -/
theorem glued_radial_path {D : Set X} {G : X → X} (hGc : ContinuousOn G D) (hGD : MapsTo G D D)
    {p : X} (hconv : TendstoUniformlyOn (fun n : ℕ => G^[n]) (fun _ => p) atTop D)
    {ψ : ℝ → X} {S : ℝ} (hψc : ContinuousOn ψ (Icc (S - 1) S))
    (hψD : ∀ t ∈ Icc (S - 1) S, ψ t ∈ D) (hglue : G (ψ S) = ψ (S - 1))
    {V : X → ℝ} (hVG : ∀ z ∈ D, V (G z) = V z / 1024)
    (hVψ : ∀ t ∈ Icc (S - 1) S, V (ψ t) = (1024 : ℝ) ^ t) :
    ∃ ρ : ℝ → X, ContinuousOn ρ (Icc 0 ((1024 : ℝ) ^ S)) ∧ ρ 0 = p ∧
      (∀ u ∈ Ioc 0 ((1024 : ℝ) ^ S), ρ u ∈ D ∧ V (ρ u) = u) ∧
      (∀ u ∈ Icc ((1024 : ℝ) ^ (S - 1)) ((1024 : ℝ) ^ S), ρ u = ψ (Real.logb 1024 u)) ∧
      (∀ u ∈ Ioc 0 ((1024 : ℝ) ^ (S - 1)), ρ u = G (ρ (1024 * u))) := by
  obtain ⟨γ, hγc, hγψ, hγG, hγD, hγp, hγform⟩ := glued_tail hGc hGD hconv hψc hψD hglue
  -- the potential along the tail
  have hViter : ∀ n : ℕ, ∀ z ∈ D, V (G^[n] z) = V z / 1024 ^ n := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have hzn : G^[n] z ∈ D := by
        clear ih
        induction n with
        | zero => simpa using hz
        | succ m ihm => rw [Function.iterate_succ_apply']; exact hGD ihm
      rw [Function.iterate_succ_apply', hVG _ hzn, ih z hz, pow_succ]
      field_simp
  have hVγ : ∀ t ≤ S, V (γ t) = (1024 : ℝ) ^ t := by
    intro t ht
    obtain ⟨n, hn, he⟩ := hγform t ht
    rw [he, hViter n _ (hψD _ hn), hVψ _ hn, Real.rpow_add (by norm_num), Real.rpow_natCast]
    field_simp
  have hlogb_le : ∀ u : ℝ, 0 < u → u ≤ (1024 : ℝ) ^ S → Real.logb 1024 u ≤ S := by
    intro u hu huS
    have := Real.logb_le_logb_of_le (b := 1024) (by norm_num) hu huS
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  set ρ : ℝ → X := fun u => if u ≤ 0 then p else γ (Real.logb 1024 u) with hρ
  have hρpos : ∀ u, 0 < u → ρ u = γ (Real.logb 1024 u) := fun u hu => by
    simp only [hρ]; exact if_neg (not_le.mpr hu)
  refine ⟨ρ, ?_, by simp [hρ], ?_, ?_, ?_⟩
  · -- continuity
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | hpos
    · -- at `0`
      subst h0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hev := (Metric.tendsto_nhds.mp hγp) ε hε
      rw [Filter.eventually_atBot] at hev
      obtain ⟨T, hT⟩ := hev
      refine ⟨(1024 : ℝ) ^ T, by positivity, fun v hv hvd => ?_⟩
      rcases eq_or_lt_of_le hv.1 with hv0 | hvpos
      · rw [← hv0]; simpa [hρ] using hε
      · rw [hρpos v hvpos, show ρ 0 = p by simp [hρ]]
        apply hT
        rw [Real.dist_eq, sub_zero, abs_of_pos hvpos] at hvd
        have := (Real.logb_lt_logb_iff (b := 1024) (by norm_num) hvpos (by positivity)).mpr hvd
        rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
        exact this.le
    · -- at a positive point
      have hl := hlogb_le u hpos hu.2
      have hc : ContinuousWithinAt (fun v => γ (Real.logb 1024 v)) (Icc 0 ((1024 : ℝ) ^ S)) u := by
        have h1 : ContinuousWithinAt γ (Iic S) (Real.logb 1024 u) := hγc _ hl
        have h2 : ContinuousWithinAt (Real.logb 1024) (Icc 0 ((1024 : ℝ) ^ S) ∩ Ioi 0) u :=
          (Real.continuousAt_logb hpos.ne').continuousWithinAt
        have hc' := h1.comp h2 (fun v hv => hlogb_le v hv.2 hv.1.2)
        exact (continuousWithinAt_inter (Ioi_mem_nhds hpos)).mp hc'
      have hev : ρ =ᶠ[𝓝[Icc 0 ((1024 : ℝ) ^ S)] u] fun v => γ (Real.logb 1024 v) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpos)] with v hv
        exact hρpos v hv
      exact hc.congr_of_eventuallyEq hev (hρpos u hpos)
  · intro u hu
    rw [hρpos u hu.1]
    have hl := hlogb_le u hu.1 hu.2
    refine ⟨hγD _ hl, ?_⟩
    rw [hVγ _ hl, Real.rpow_logb (by norm_num) (by norm_num) hu.1]
  · intro u hu
    have hpos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    rw [hρpos u hpos]
    apply hγψ
    refine ⟨?_, hlogb_le u hpos hu.2⟩
    have := Real.logb_le_logb_of_le (b := 1024) (by norm_num) (by positivity) hu.1
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
  · intro u hu
    have h1024 : 0 < 1024 * u := mul_pos (by norm_num) hu.1
    rw [hρpos u hu.1, hρpos _ h1024]
    have hl : Real.logb 1024 u ≤ S - 1 := by
      have := Real.logb_le_logb_of_le (b := 1024) (by norm_num) hu.1 hu.2
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    rw [hγG _ hl, Real.logb_mul (by norm_num) hu.1.ne', Real.logb_self_eq_one (by norm_num),
      add_comm]

end Glue

end Submission.Obl.attachment_periodic_access_height
