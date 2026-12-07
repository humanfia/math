import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Angle
import Submission.Obl.root_essential_loop_component_classification.Vitali
import Submission.Obl.root_essential_loop_component_classification.Flower

/-!
# Accesses: landing of the ray of an essential loop, and injectivity of the angle

Let `ℓ` have angle `m` with curve `ζ` (`HasAngle`). Put `θ = m/1023` and
`h k ω = b.symm (exp (2π i θ + ω / 1024^k))` for `Re ω > 0`. These are holomorphic and
uniformly bounded on `D = {0 < Re ω} ∩ ball 0 A` (bounded potential), and
`h k (ζ s) = Ψ (ℓ s - k) → z` uniformly in `s` (since `ℓ s - k → ∞` inside the half-plane).
`ζ` is not constant (`ζ 1 = 1024 ζ 0 ≠ ζ 0`), so its image has accumulation points; by
`tendstoUniformlyOn_const_of_accPt`, `h k → z` uniformly on compact subsets of `D`
(`access_tendstoUniformlyOn`).

* Landing: `Bpt b ρ θ = h k (1024^k ρ)`; use the compact segment `[1/1024, 1]`.
* Injectivity: if `ℓ'` has angle `m' ≡ m`, both loops use the same `h k`; join `ζ 0` and
  `ζ' 0` by a segment `Q` in the right half-plane. For large `k`, `h k '' Q` lies in
  `ball z ε` and in `Ω`, hence (flower) in `Ψ '' {Re < -R}`; `Ψ⁻¹ ∘ h k` is a path in
  `Eset` from `ℓ 0 - k` to `ℓ' 0 - k` (`continuousOn_invFunOn_Ψ`). Translate by `k`.
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis

variable {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {b : OpenPartialHomeomorph ℂ ℂ}

/-- Modulus of `exp (θ + ω / 1024 ^ k)` for purely imaginary `θ`. -/
theorem access_norm_exp {θ : ℂ} (hθ : θ.re = 0) (k : ℕ) (ω : ℂ) :
    ‖Complex.exp (θ + ω / 1024 ^ k)‖ = Real.exp (ω.re / 1024 ^ k) := by
  rw [Complex.norm_exp]
  congr 1
  have : (1024 : ℂ) ^ k = (((1024 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; ring
  rw [add_re, hθ, zero_add, this, Complex.div_ofReal_re]

theorem access_one_lt {θ : ℂ} (hθ : θ.re = 0) (k : ℕ) {ω : ℂ} (hω : 0 < ω.re) :
    1 < ‖Complex.exp (θ + ω / 1024 ^ k)‖ := by
  rw [access_norm_exp hθ k ω, ← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by positivity)

theorem access_le {θ : ℂ} (hθ : θ.re = 0) (k : ℕ) {ω : ℂ} (hω : 0 ≤ ω.re) {A : ℝ}
    (hA : ω.re ≤ A) : ‖Complex.exp (θ + ω / 1024 ^ k)‖ ≤ Real.exp A := by
  rw [access_norm_exp hθ k ω]
  apply Real.exp_le_exp.2
  calc ω.re / 1024 ^ k ≤ ω.re := div_le_self hω (one_le_pow₀ (by norm_num))
    _ ≤ A := hA

theorem access_differentiableOn (hB : BoettcherHyp c b) {θ : ℂ} (hθ : θ.re = 0) (k : ℕ) :
    DifferentiableOn ℂ (fun ω => b.symm (Complex.exp (θ + ω / 1024 ^ k)))
      {ω : ℂ | 0 < ω.re} := by
  have h1 : DifferentiableOn ℂ (fun ω : ℂ => Complex.exp (θ + ω / 1024 ^ k))
      {ω : ℂ | 0 < ω.re} :=
    (by fun_prop : Differentiable ℂ (fun ω : ℂ => Complex.exp (θ + ω / 1024 ^ k))).differentiableOn
  exact (differentiableOn_symm hB).comp h1 (fun ω hω => access_one_lt hθ k hω)

/-- The initial point of a path with two distinct endpoints is an accumulation point of its
image. -/
theorem access_accPt {γ : C(unitInterval, ℂ)} (h : γ 1 ≠ γ 0) :
    AccPt (γ 0) (𝓟 (range γ)) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hdpos : 0 < dist (γ 0) (γ 1) := dist_pos.2 (Ne.symm h)
  set r' := min (r / 2) (dist (γ 0) (γ 1) / 2) with hr'
  have hr'pos : 0 < r' := lt_min (by linarith) (by linarith)
  have hcont : Continuous (fun t : unitInterval => dist (γ 0) (γ t)) := by fun_prop
  have hmem : r' ∈ Icc (dist (γ 0) (γ 0)) (dist (γ 0) (γ 1)) := by
    rw [dist_self]
    exact ⟨hr'pos.le, (min_le_right _ _).trans (by linarith)⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hcont hmem
  simp only at ht
  refine ⟨γ t, ⟨hrU ?_, mem_range_self t⟩, ?_⟩
  · rw [Metric.mem_ball, dist_comm, ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  · intro heq
    rw [heq, dist_self] at ht
    linarith

/-- The key convergence statement: `b⁻¹ (exp (θ + ω / 1024 ^ k)) → z` uniformly on compact
subsets of the right half-plane. -/
theorem access_tendstoUniformlyOn (hRep : RepHyp c z Ψ R) (hB : BoettcherHyp c b)
    {ℓ : C(unitInterval, ℂ)} (hℓ : ∀ s, (ℓ s).re < -R - 1)
    {θ : ℂ} (hθ : θ.re = 0) {ζ : C(unitInterval, ℂ)} (hζ : ∀ s, 0 < (ζ s).re)
    (hζ1 : ζ 1 = 1024 * ζ 0)
    (hΨ : ∀ (s : unitInterval) (k : ℕ),
      Ψ (ℓ s - (k : ℂ)) = b.symm (Complex.exp (θ + ζ s / 1024 ^ k)))
    {C : Set ℂ} (hC : IsCompact C) (hCre : ∀ ω ∈ C, 0 < ω.re) :
    TendstoUniformlyOn (fun (k : ℕ) ω => b.symm (Complex.exp (θ + ω / 1024 ^ k)))
      (fun _ => z) atTop C := by
  obtain ⟨A, hA⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).1
    (hC.union (isCompact_range ζ.continuous)).isBounded
  set D : Set ℂ := {ω : ℂ | 0 < ω.re} ∩ Metric.ball 0 A with hD
  have hDo : IsOpen D :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hDc : IsPreconnected D :=
    ((convex_halfSpace_re_gt 0).inter (convex_ball 0 A)).isPreconnected
  have hd : ∀ k : ℕ, DifferentiableOn ℂ (fun ω => b.symm (Complex.exp (θ + ω / 1024 ^ k))) D :=
    fun k => (access_differentiableOn hB hθ k).mono inter_subset_left
  obtain ⟨M, hM⟩ := norm_symm_le hB (Real.exp A)
  have hb : ∀ k : ℕ, ∀ ω ∈ D, ‖b.symm (Complex.exp (θ + ω / 1024 ^ k))‖ ≤ M := by
    intro k ω hω
    apply hM _ (access_one_lt hθ k hω.1)
    apply access_le hθ k hω.1.le
    have := hω.2
    rw [Metric.mem_ball, dist_zero_right] at this
    exact (Complex.re_le_norm ω).trans this.le
  have hSD : range ζ ⊆ D := by
    rintro _ ⟨s, rfl⟩
    exact ⟨hζ s, hA (Or.inr (mem_range_self s))⟩
  have hCD : C ⊆ D := fun ω hω => ⟨hCre ω hω, hA (Or.inl hω)⟩
  have hp : AccPt (ζ 0) (𝓟 (range ζ)) := by
    apply access_accPt
    rw [hζ1]
    intro h
    have h0 : ζ 0 ≠ 0 := fun h0 => by simpa [h0] using hζ 0
    apply h0
    linear_combination h / 1023
  have hconv : TendstoUniformlyOn (fun (k : ℕ) ω => b.symm (Complex.exp (θ + ω / 1024 ^ k)))
      (fun _ => z) atTop (range ζ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.1 hRep.2.2.2) ε hε
    rw [eventually_inf_principal, hasBasis_cocompact.eventually_iff] at h1
    obtain ⟨K, hK, hKε⟩ := h1
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hK.isBounded
    rw [eventually_atTop]
    refine ⟨⌈r - R⌉₊, fun k hk => ?_⟩
    rintro _ ⟨s, rfl⟩
    rw [← hΨ s k, dist_comm]
    have hkr : r - R ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hre : (ℓ s - (k : ℂ)).re = (ℓ s).re - k := by simp
    have hℓs := hℓ s
    apply hKε
    · intro hmem
      have h2 := hr hmem
      rw [Metric.mem_closedBall, dist_zero_right] at h2
      have h3 := Complex.abs_re_le_norm (ℓ s - (k : ℂ))
      rw [hre] at h3
      have h5 := neg_le_abs ((ℓ s).re - k)
      linarith
    · show (ℓ s - (k : ℂ)).re < -R
      rw [hre]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  exact tendstoUniformlyOn_const_of_accPt hDo hDc hd hb hSD (hSD (mem_range_self 0)) hp hconv
    hC hCD

theorem rayLands_of_hasAngle (hData : DataHyp c z) (hRep : RepHyp c z Ψ R)
    (hB : BoettcherHyp c b) {ℓ : C(unitInterval, ℂ)}
    (hℓ : ∀ s, (ℓ s).re < -R - 1 ∧ Ψ (ℓ s) ∉ Kset c) {m : ℤ} (h : HasAngle Ψ b ℓ m) :
    RayLands b ((m : ℝ) / 1023) z := by
  have _ := hData
  obtain ⟨ζ, hζre, hζ1, hζ⟩ := h
  have hθ : (2 * (Real.pi : ℂ) * I * ((m : ℂ) / 1023)).re = 0 := by simp
  set C : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Icc (1 / 1024) 1 with hCdef
  have hC : IsCompact C := isCompact_Icc.image continuous_ofReal
  have hCre : ∀ ω ∈ C, 0 < ω.re := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [ofReal_re]
    linarith [ht.1]
  have hU := access_tendstoUniformlyOn hRep hB (fun s => (hℓ s).1) hθ hζre hζ1 hζ hC hCre
  rw [RayLands, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hU ε hε)
  have hδ : (0 : ℝ) < ((1024 : ℝ) ^ K)⁻¹ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
  obtain ⟨hρ0, hρ1⟩ := hρ
  have hρinv : (1024 : ℝ) ^ K < ρ⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hρ0]; exact hρ1
  have hρle : 1 ≤ ρ⁻¹ := le_trans (one_le_pow₀ (by norm_num)) hρinv.le
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hρle (by norm_num : (1 : ℝ) < 1024)
  have hnK : K ≤ n := by
    have h1 : (1024 : ℝ) ^ K < 1024 ^ (n + 1) := hρinv.trans hn2
    have h2 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 1024)).1 h1
    omega
  have hρρ : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0.ne'
  have e1 : ρ * 1024 ^ n ≤ 1 := by
    calc ρ * 1024 ^ n ≤ ρ * ρ⁻¹ := mul_le_mul_of_nonneg_left hn1 hρ0.le
      _ = 1 := hρρ
  have e2 : 1 < ρ * 1024 ^ n * 1024 := by
    calc (1 : ℝ) = ρ * ρ⁻¹ := hρρ.symm
      _ < ρ * 1024 ^ (n + 1) := mul_lt_mul_of_pos_left hn2 hρ0
      _ = ρ * 1024 ^ n * 1024 := by ring
  have hmem : ((ρ * 1024 ^ n : ℝ) : ℂ) ∈ C := by
    refine ⟨ρ * 1024 ^ n, ⟨?_, e1⟩, rfl⟩
    linarith
  have := hK n hnK _ hmem
  rw [dist_comm]
  convert this using 2
  simp only [Bpt]
  congr 2
  push_cast
  field_simp
  ring

theorem joinedIn_of_hasAngle (hData : DataHyp c z) (hRep : RepHyp c z Ψ R)
    (hB : BoettcherHyp c b) {ℓ ℓ' : C(unitInterval, ℂ)}
    (hℓ : ∀ s, (ℓ s).re < -R - 1 ∧ Ψ (ℓ s) ∉ Kset c)
    (hℓ' : ∀ s, (ℓ' s).re < -R - 1 ∧ Ψ (ℓ' s) ∉ Kset c) {m m' : ℤ}
    (h : HasAngle Ψ b ℓ m) (h' : HasAngle Ψ b ℓ' m') (hmm : (m : ZMod 1023) = m') :
    JoinedIn (Eset c Ψ R) (ℓ 0) (ℓ' 0) := by
  obtain ⟨ζ, hζre, hζ1, hζ⟩ := h
  obtain ⟨ζ', hζre', -, hζ'⟩ := h'
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℂ, θ = 2 * (Real.pi : ℂ) * I * ((m : ℂ) / 1023) := ⟨_, rfl⟩
  have hθ : θ.re = 0 := by simp [hθdef]
  -- the angles `m` and `m'` give the same family `h k`
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub m m' 1023).1 hmm
  have hm' : (m' : ℂ) = m + 1023 * j := by
    have : ((m' - m : ℤ) : ℂ) = ((((1023 : ℕ) : ℤ) * j : ℤ) : ℂ) := by rw [hj]
    push_cast at this
    linear_combination this
  have hexp : ∀ x : ℂ, Complex.exp (2 * (Real.pi : ℂ) * I * ((m' : ℂ) / 1023) + x) =
      Complex.exp (θ + x) := by
    intro x
    have : 2 * (Real.pi : ℂ) * I * ((m' : ℂ) / 1023) + x = (θ + x) + j * (2 * Real.pi * I) := by
      rw [hθdef, hm']; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [← hθdef] at hζ
  have hζ'' : ∀ (s : unitInterval) (k : ℕ),
      Ψ (ℓ' s - (k : ℂ)) = b.symm (Complex.exp (θ + ζ' s / 1024 ^ k)) := by
    intro s k; rw [hζ' s k, hexp]
  -- the segment from `ζ 0` to `ζ' 0`, in the right half-plane
  obtain ⟨ε, hε, hfl⟩ := flower hData hRep
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℂ, L = fun t : ℝ => ζ 0 + (t : ℂ) * (ζ' 0 - ζ 0) := ⟨_, rfl⟩
  have hLc : Continuous L := by rw [hL]; fun_prop
  have hLre : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (L t).re := by
    intro t ht
    rw [hL]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, sub_re, sub_im, zero_mul, sub_zero]
    have h0 := hζre 0
    have h1 := hζre' 0
    rcases le_total (ζ 0).re (ζ' 0).re with hab | hab
    · nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hab)]
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hab)]
  have hQc : IsCompact (L '' Icc 0 1) := isCompact_Icc.image hLc
  have hQre : ∀ ω ∈ L '' Icc 0 1, 0 < ω.re := by rintro _ ⟨t, ht, rfl⟩; exact hLre t ht
  have hU := access_tendstoUniformlyOn hRep hB (fun s => (hℓ s).1) hθ hζre hζ1 hζ hQc hQre
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 hU ε hε).exists
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun ω => b.symm (Complex.exp (θ + ω / 1024 ^ k)) :=
    ⟨_, rfl⟩
  have hgc : ContinuousOn g {ω : ℂ | 0 < ω.re} := by
    rw [hg]; exact (access_differentiableOn hB hθ k).continuousOn
  have hgK : ∀ t ∈ Icc (0 : ℝ) 1, g (L t) ∉ Kset c := by
    intro t ht
    rw [hg]
    exact symm_not_mem_Kset hB (access_one_lt hθ k (hLre t ht))
  -- `h k` maps the segment into the petal `Ψ {Re < -R}`
  have hgΨ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ ξ ∈ {ξ : ℂ | ξ.re < -R}, Ψ ξ = g (L t) := by
    intro t ht
    have h1 : dist (g (L t)) z < ε := by
      rw [dist_comm, hg]; exact hk (L t) ⟨t, ht, rfl⟩
    obtain ⟨ξ, hξ, hξe⟩ := hfl _ h1 (hgK t ht)
    exact ⟨ξ, hξ, hξe⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ,
      f = fun t => Function.invFunOn Ψ {ξ : ℂ | ξ.re < -R} (g (L t)) := ⟨_, rfl⟩
  have hfc : ContinuousOn f unitInterval := by
    have h1 : ContinuousOn (fun t => g (L t)) (Icc 0 1) :=
      hgc.comp hLc.continuousOn (fun t ht => hLre t ht)
    rw [hf]
    exact (continuousOn_invFunOn_Ψ hRep).comp h1 (fun t ht => hgΨ t ht)
  have hinv : ∀ ξ ∈ {ξ : ℂ | ξ.re < -R}, Function.invFunOn Ψ {ξ : ℂ | ξ.re < -R} (Ψ ξ) = ξ :=
    fun ξ hξ => hRep.2.1.leftInvOn_invFunOn hξ
  have hmemH : ∀ l : C(unitInterval, ℂ), (∀ s, (l s).re < -R - 1) →
      l 0 - (k : ℂ) ∈ {ξ : ℂ | ξ.re < -R} := by
    intro l hl
    have h1 := hl 0
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    show (l 0 - (k : ℂ)).re < -R
    simp only [sub_re, natCast_re]
    linarith
  have hf0 : f 0 = ℓ 0 - k := by
    have : g (L 0) = Ψ (ℓ 0 - k) := by rw [hζ 0 k, hg, hL]; simp
    rw [hf]
    simp only
    rw [this]
    exact hinv _ (hmemH ℓ fun s => (hℓ s).1)
  have hf1 : f 1 = ℓ' 0 - k := by
    have : g (L 1) = Ψ (ℓ' 0 - k) := by rw [hζ'' 0 k, hg, hL]; simp
    rw [hf]
    simp only
    rw [this]
    exact hinv _ (hmemH ℓ' fun s => (hℓ' s).1)
  have hfE : f '' unitInterval ⊆ Eset c Ψ R := by
    rintro _ ⟨t, ht, rfl⟩
    have hex := hgΨ t ht
    have h1 : f t ∈ {ξ : ℂ | ξ.re < -R} := by rw [hf]; exact Function.invFunOn_mem hex
    have h2 : Ψ (f t) = g (L t) := by rw [hf]; exact Function.invFunOn_eq hex
    exact mem_Eset_of h1 (by rw [h2]; exact hgK t ht)
  have hJ : JoinedIn (Eset c Ψ R) (ℓ 0 - k) (ℓ' 0 - k) := JoinedIn.ofLine hfc hf0 hf1 hfE
  simpa using joinedIn_add_nat hJ k

end Submission.Obl.root_essential_loop_component_classification
