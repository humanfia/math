import Submission.Port.RealIrreducible
import Submission.Obl.periodic_access_height_normalization.RepellingUnique

/-!
# The tail of a periodic escaping access lies in every repelling parametrization

For a periodic escaping access `γ` landing at the simple parabolic point `z`
(`Access c z γ`) and any normalized repelling parametrization `Ψ` (`Rep c z Ψ R`), there is a
cutoff `a` such that every `γ q` with `q < a` is `Ψ ξ` for some `ξ` with `Re ξ` below any
prescribed bound.

For the standard parametrization this is absorption of the backward orbits `γ (q - n)`,
made uniform in `q` by compactness of a fundamental interval and by local injectivity of
`f_c^10` (once the access is in the image, it stays there going backward). The general case
follows from `rep_eq_translate`.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.periodic_access_height_normalization

/-- A fixed point of `f_c^5` has a bounded orbit. -/
theorem bounded_orbit_of_fixed {c z : ℂ} (hz5 : (Tantibar c)^[5] z = z) :
    ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] z‖ ≤ M := by
  refine ⟨∑ i ∈ Finset.range 5, ‖(Tantibar c)^[i] z‖, fun n => ?_⟩
  have hmod : (Tantibar c)^[n] z = (Tantibar c)^[n % 5] z := by
    conv_lhs => rw [← Nat.mod_add_div n 5]
    rw [iterate_add_apply]
    congr 1
    induction n / 5 with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, iterate_add_apply, hz5, ih]
  rw [hmod]
  exact Finset.single_le_sum (f := fun i => ‖(Tantibar c)^[i] z‖) (fun i _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.mod_lt n (by norm_num)))

/-- An escaping access never meets `z`. -/
theorem access_ne {c z : ℂ} {γ : ℝ → ℂ} (hz5 : (Tantibar c)^[5] z = z) (hγ : Access c z γ)
    (q : ℝ) : γ q ≠ z := by
  intro h
  apply hγ.2.2.2.2.1 q
  rw [h]
  exact bounded_orbit_of_fixed hz5

/-- The tail of an access lies in the image of a far half-plane under an absorbing
parametrization. -/
theorem access_tail_of_absorbing {c z : ℂ} (hz5 : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    {Ψ₀ : ℂ → ℂ} {R₀ : ℝ} (h₀ : Rep c z Ψ₀ R₀)
    (habs : ∀ s : ℕ → ℂ, (∀ n, (Tantibar c)^[10] (s (n + 1)) = s n) → Tendsto s atTop (𝓝 z) →
      (∀ n, s n ≠ z) → ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, ∃ ξ : ℂ, ξ.re < -M ∧ Ψ₀ ξ = s n)
    {γ : ℝ → ℂ} (hγ : Access c z γ) (M : ℝ) :
    ∃ a : ℝ, ∀ q : ℝ, q < a → ∃ ξ : ℂ, ξ.re < -M ∧ Ψ₀ ξ = γ q := by
  have hγc := hγ.1
  have hγt := hγ.2.2.1
  have hγs := hγ.2.2.2.1
  obtain ⟨ε', hε', hinj⟩ := return_locally_injective hd1
  obtain ⟨L₀, hL₀R, hL₀⟩ := rep_far h₀ hε'
  set A : ℝ := max M L₀ + 3 with hA
  have hAM : M ≤ A := by have := le_max_left M L₀; linarith
  have hAL : L₀ + 3 ≤ A := by have := le_max_right M L₀; linarith
  set D : Set ℂ := {η : ℂ | η.re < -A} with hD
  have hDo : IsOpen D := isOpen_lt continuous_re continuous_const
  have hDsub : D ⊆ {ξ : ℂ | ξ.re < -R₀} := fun η hη => by
    simp only [hD, mem_ofPred_eq] at hη ⊢; linarith
  set Ω : Set ℂ := Ψ₀ '' D with hΩ
  have hΩo : IsOpen Ω := isOpen_image_of_injOn hDo (h₀.1.mono hDsub) (h₀.2.1.mono hDsub)
  -- the access is near `z` below some `a₁`
  obtain ⟨a₁, ha₁⟩ := (hγt.eventually (Metric.ball_mem_nhds z hε')).exists_forall_of_atBot
  -- once in `Ω` (below `a₁`), always in `Ω` going backward
  have hstay : ∀ q : ℝ, q ≤ a₁ → γ q ∈ Ω → γ (q - 1) ∈ Ω := by
    rintro q hq ⟨η, hη, he⟩
    have hηre : η.re < -A := hη
    have h1 : (Tantibar c)^[10] (Ψ₀ (η - 1)) = Ψ₀ η := by
      rw [rep_step h₀ (by simp only [sub_re, one_re]; linarith), sub_add_cancel]
    have h2 : (Tantibar c)^[10] (γ (q - 1)) = γ q := by rw [hγs, sub_add_cancel]
    have hd1' : dist (Ψ₀ (η - 1)) z < ε' := hL₀ _ (by simp only [sub_re, one_re]; linarith)
    have hd2' : dist (γ (q - 1)) z < ε' := ha₁ _ (by linarith)
    have heq : γ (q - 1) = Ψ₀ (η - 1) := hinj _ _ hd2' hd1' (by rw [h1, h2, he])
    exact ⟨η - 1, by show (η - 1).re < -A; simp only [sub_re, one_re]; linarith, heq.symm⟩
  have hstays : ∀ q : ℝ, q ≤ a₁ → γ q ∈ Ω → ∀ k : ℕ, γ (q - k) ∈ Ω := by
    intro q hq hm k
    induction k with
    | zero => simpa using hm
    | succ k ih =>
      have := hstay (q - k) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) ih
      rwa [show q - (k : ℝ) - 1 = q - ((k + 1 : ℕ) : ℝ) by push_cast; ring] at this
  -- every point eventually enters `Ω` going backward
  have henter : ∀ q : ℝ, ∃ n : ℕ, γ (q - n) ∈ Ω := by
    intro q
    have hs : ∀ n : ℕ, (Tantibar c)^[10] (γ (q - (n + 1 : ℕ))) = γ (q - n) := by
      intro n
      rw [hγs]
      congr 1
      push_cast
      ring
    have h1 : Tendsto (fun n : ℕ => q - (n : ℝ)) atTop atBot := by
      rw [tendsto_atBot]
      intro b
      filter_upwards [eventually_ge_atTop ⌈q - b⌉₊] with n hn
      have h2 := Nat.le_ceil (q - b)
      have h3 : (⌈q - b⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have ht : Tendsto (fun n : ℕ => γ (q - n)) atTop (𝓝 z) := hγt.comp h1
    have hne : ∀ n : ℕ, γ (q - n) ≠ z := fun n => access_ne hz5 hγ _
    have hev := habs (fun n : ℕ => γ (q - n)) hs ht hne A
    obtain ⟨n, η, hη, he⟩ := hev.exists
    exact ⟨n, η, hη, he⟩
  -- uniformity on a fundamental interval
  set U : ℕ → Set ℝ := fun N => {q | a₁ < q} ∪ {q | γ (q - N) ∈ Ω} with hU
  have hUo : ∀ N, IsOpen (U N) := by
    intro N
    refine (isOpen_lt continuous_const continuous_id).union ?_
    exact hΩo.preimage (hγc.comp (continuous_id.sub continuous_const))
  have hUmono : Monotone U := by
    apply monotone_nat_of_le_succ
    intro N q hq
    rcases hq with hq | hq
    · exact Or.inl hq
    · by_cases hqa : a₁ < q
      · exact Or.inl hqa
      · right
        have := hstay (q - N) (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N), not_lt.mp hqa]) hq
        show γ (q - ((N + 1 : ℕ) : ℝ)) ∈ Ω
        rwa [show q - (N : ℝ) - 1 = q - ((N + 1 : ℕ) : ℝ) by push_cast; ring] at this
  have hcover : Icc (a₁ - 1) a₁ ⊆ ⋃ N, U N := by
    intro q _
    obtain ⟨n, hn⟩ := henter q
    exact mem_iUnion.mpr ⟨n, Or.inr hn⟩
  obtain ⟨N, hN⟩ := isCompact_Icc.elim_directed_cover U hUo hcover hUmono.directed_le
  refine ⟨a₁ - N - 1, fun q hq => ?_⟩
  -- shift `q` into the fundamental interval
  set k : ℕ := ⌈a₁ - 1 - N - q⌉₊ with hk
  have hk1 : a₁ - 1 - N - q ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < a₁ - N - q := by
    have h0 : 0 ≤ a₁ - 1 - N - q := by linarith
    have := Nat.ceil_lt_add_one h0
    linarith
  set q' : ℝ := q + N + k with hq'
  have hq'I : q' ∈ Icc (a₁ - 1) a₁ := ⟨by linarith, by linarith⟩
  have hmem := hN hq'I
  rcases hmem with hbad | hgood
  · exact absurd hbad (not_lt.mpr hq'I.2)
  · have hgood' : γ (q' - N) ∈ Ω := hgood
    have := hstays (q' - N) (by linarith [hq'I.2, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hgood' k
    rw [show q' - (N : ℝ) - (k : ℝ) = q by rw [hq']; ring] at this
    obtain ⟨η, hη, he⟩ := this
    exact ⟨η, by have : η.re < -A := hη; linarith, he⟩

end Submission.Obl.periodic_access_height_normalization
