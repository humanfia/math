import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.TransitChart
import Submission.Obl.attachment_periodic_access_height.StripTail

/-!
# Pulling an outgoing arc back through the gate

For open-gate `a` near `c` and the transit time `n` of `transit_chart`, every continuous arc
`ξ` on `[u₀, u₀ + 1]` in an outgoing window (in the coordinate `Ψ`) with
`F_a (Ψ (ξ u₀)) = Ψ (ξ (u₀ + 1))` is the image under `F_a^n` of a continuous arc `σ` in the
incoming window: `F_a^n (σ t) = Ψ (ξ t)`, `Φ (σ t) ≈ ξ t - n - τ a`, and again
`F_a (σ u₀) = σ (u₀ + 1)` (`transit_curve`).

Proof: in the coordinates, `F_a^n` is a near-translation by `n + τ a` on a rectangle
(`transit_chart`), hence has a holomorphic inverse (`near_translation_inverse`); `σ` is the pulled back
arc. The junction holds because both `F_a (σ u₀)` and `σ (u₀ + 1)` lie in the rectangle, where the
near-translation is injective, and have the same image.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

theorem transit_curve {c : ℂ} {gate : ℝ → ℂ → Prop} {Φ Ψ : ℂ → ℂ} {U : Set ℂ} {R : ℝ}
    {τ : ℂ → ℂ} {M : ℝ} (hUo : IsOpen U) (hΦd : DifferentiableOn ℂ Φ U) (hΦi : InjOn Φ U)
    (hU5 : MapsTo ((Tantibar c)^[5]) U U)
    (hΦ5 : ∀ w ∈ U, Φ ((Tantibar c)^[5] w) = conj (Φ w) + 1 / 2)
    (hcover : ∃ R₀ : ℝ, ∀ ξ : ℂ, R₀ < ξ.re → ∃ w ∈ U, Φ w = ξ)
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨf : ∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hTT : ForwardTransit c gate Φ Ψ U τ M) {A B : ℝ} (hAB : A ≤ B) :
    ∀ ρ H ε : ℝ, 0 < ρ → 0 < H → 0 < ε → ∃ X : ℝ, ∀ xin xout : ℝ, X ≤ xin → xout ≤ -X →
      ∀ᶠ a in 𝓝 c, gate ρ a → |(τ a).im| ≤ M ∧ ∃ n : ℕ,
        xout - 1 ≤ xin + n + (τ a).re ∧ xin + n + (τ a).re ≤ xout + 2 ∧
        ∀ (ξ : ℝ → ℂ) (u₀ : ℝ), ContinuousOn ξ (Icc u₀ (u₀ + 1)) →
          (∀ t ∈ Icc u₀ (u₀ + 1), xout + A ≤ (ξ t).re ∧ (ξ t).re ≤ xout + B ∧
            |(ξ t).im| ≤ H) →
          (Tantibar a)^[10] (Ψ (ξ u₀)) = Ψ (ξ (u₀ + 1)) →
          ∃ σ : ℝ → ℂ, ContinuousOn σ (Icc u₀ (u₀ + 1)) ∧
            (∀ t ∈ Icc u₀ (u₀ + 1), σ t ∈ U ∧ ‖Φ (σ t) - (ξ t - n - τ a)‖ ≤ ε ∧
              (Tantibar a)^[10 * n] (σ t) = Ψ (ξ t)) ∧
            (Tantibar a)^[10] (σ u₀) = σ (u₀ + 1) := by
  intro ρ H ε hρ hH hε
  obtain ⟨R₀, hR₀⟩ := hcover
  -- the incoming chart
  obtain ⟨χ, hΦUo, hχU, hχΦ, hΦχ, hχd⟩ := exists_holomorphic_inverse hUo hΦd hΦi
  have hχi : InjOn χ (Φ '' U) := fun u hu u' hu' he => by
    rw [← hΦχ u hu, ← hΦχ u' hu', he]
  have hhalf : ∀ u : ℂ, R₀ < u.re → u ∈ Φ '' U := fun u hu => by
    obtain ⟨w, hw, hwu⟩ := hR₀ u hu
    exact ⟨w, hw, hwu⟩
  have hF10 : ∀ w ∈ U, (Tantibar c)^[10] w ∈ U ∧
      Φ ((Tantibar c)^[10] w) = Φ w + 1 := by
    intro w hw
    have h1 := hU5 hw
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]
    refine ⟨hU5 h1, ?_⟩
    rw [hΦ5 _ h1, hΦ5 w hw]
    simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
    ring
  have hχF : ∀ u ∈ Φ '' U, (Tantibar c)^[10] (χ u) = χ (u + 1) ∧ u + 1 ∈ Φ '' U := by
    intro u hu
    obtain ⟨h1, h2⟩ := hF10 (χ u) (hχU hu)
    rw [hΦχ u hu] at h2
    have hmem : u + 1 ∈ Φ '' U := ⟨_, h1, h2⟩
    refine ⟨?_, hmem⟩
    rw [← h2, hχΦ _ h1]
  -- constants
  set D : Set ℂ := {ξ : ℂ | ξ.re < -R} with hD
  have hDo : IsOpen D := isOpen_lt Complex.continuous_re continuous_const
  obtain ⟨Ψi, hΨDo, hΨiD, hΨiΨ, hΨΨi, hΨid⟩ := exists_holomorphic_inverse hDo hΨd hΨi
  set ε₂ : ℝ := min (ε / 2) (1 / 32) with hε₂
  have hε₂pos : 0 < ε₂ := lt_min (by positivity) (by norm_num)
  have hε₂le : ε₂ ≤ 1 / 32 := min_le_right _ _
  have hε₂ε : ε₂ ≤ ε / 2 := min_le_left _ _
  obtain ⟨W, hW⟩ := exists_nat_ge (|A| + |B| + 6)
  set H₂ : ℝ := H + |M| + 2 with hH₂
  have hH₂pos : 0 < H₂ := by positivity
  obtain ⟨X₁, hX₁⟩ := transit_chart hUo hΦd hΦi ⟨R₀, hR₀⟩ hΨd hΨi hΨf hTT W ρ H₂ ε₂ hρ hH₂pos
    hε₂pos
  refine ⟨max X₁ (|R₀| + |A| + |B| + |R| + 10) + |A| + |B| + 10, fun xin xout hxin hxout => ?_⟩
  have hm1 := le_max_left X₁ (|R₀| + |A| + |B| + |R| + 10)
  have hm2 := le_max_right X₁ (|R₀| + |A| + |B| + |R| + 10)
  have hA1 := neg_abs_le A
  have hA2 := le_abs_self A
  have hB1 := neg_abs_le B
  have hB2 := le_abs_self B
  have hR1 := le_abs_self R₀
  have hR2 := neg_abs_le R
  have hR3 := le_abs_self R
  have hR0abs := abs_nonneg R₀
  have hAabs := abs_nonneg A
  have hBabs := abs_nonneg B
  have hRabs := abs_nonneg R
  -- the incoming and outgoing compact sets for the one-step near-conjugacies
  set Kin : Set ℂ := rect (xin + A - 3) (xin + B + 2) (H + |M| + 1) with hKin
  have hKinU : ∀ u ∈ Kin, u ∈ Φ '' U := fun u hu => hhalf u (by linarith [hu.1])
  have hncin := chart_near_conjugacy (m := 10) (v := 1) hΦUo hχd hχi
    (isCompact_rect (xin + A - 3) (xin + B + 2) (H + |M| + 1))
    (hχd.continuousOn.mono hKinU) (fun u hu => (hχF u (hKinU u hu)).2)
    (fun u hu => (hχF u (hKinU u hu)).1) hε₂pos
  set Kout : Set ℂ := rect (xout + A - 1) (xout + B + 1) (H + 1) with hKout
  have hKoutR : ∀ ξ ∈ Kout, ξ.re < -R - 3 := fun ξ hξ => by
    obtain ⟨-, h2, -⟩ := hξ
    linarith
  have hncout := repelling_near_conjugacy hΨd hΨi hΨf (isCompact_rect _ _ _) hKoutR hε₂pos
  filter_upwards [hX₁ xin xout (by linarith) (by linarith), hncin, hncout] with a hta hna hnb
  intro hg
  obtain ⟨hτM, n, hn1, hn2, htr⟩ := hta hg
  refine ⟨hτM, n, hn1, hn2, ?_⟩
  intro ξ u₀ hξc hξw hξj
  have hτ1 := abs_le.mp (hτM.trans (le_abs_self M))
  -- the near-translation `T`
  set T : ℂ → ℂ := fun u => Ψi ((Tantibar a)^[10 * n] (χ u)) - n - τ a with hT
  set Rt : Set ℂ := rect (xin + A - 2) (xin + B + 1) (H + |M|) with hRt
  have hthRt : ∀ u ∈ thickening (1 / 2) Rt, xin - W ≤ u.re ∧ u.re ≤ xin + W ∧
      |u.im| ≤ H₂ ∧ u ∈ Kin := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := mem_rect_of_mem_thickening hu
    refine ⟨by linarith, by linarith, by linarith, ⟨by linarith, by linarith, by linarith⟩⟩
  have hTval : ∀ u ∈ thickening (1 / 2) Rt, ∃ ξ' : ℂ, ξ'.re < -R ∧
      (Tantibar a)^[10 * n] (χ u) = Ψ ξ' ∧ T u = ξ' - n - τ a ∧
      ‖ξ' - (u + n + τ a)‖ < ε₂ := by
    intro u hu
    obtain ⟨h1, h2, h3, h4⟩ := hthRt u hu
    obtain ⟨-, htr'⟩ := htr u h1 h2 h3
    obtain ⟨ξ', hξ'D, he, hd⟩ := htr' (χ u) (hχU (hKinU u h4)) (hΦχ u (hKinU u h4))
    refine ⟨ξ', hξ'D, he, ?_, hd⟩
    simp only [hT]
    rw [he, hΨiΨ ξ' hξ'D]
  have hdiffn : Differentiable ℂ ((Tantibar a)^[10 * n]) := by
    rw [show 10 * n = 2 * (5 * n) by ring]
    exact differentiable_iterate_two_mul a (5 * n)
  have hTd : DifferentiableOn ℂ T (thickening (1 / 2) Rt) := by
    intro u hu
    obtain ⟨ξ', hξ'D, he, -, -⟩ := hTval u hu
    have huU := hKinU u (hthRt u hu).2.2.2
    have h1 : DifferentiableAt ℂ χ u := (hχd u huU).differentiableAt (hΦUo.mem_nhds huU)
    have hmem : (Tantibar a)^[10 * n] (χ u) ∈ Ψ '' D := by rw [he]; exact ⟨ξ', hξ'D, rfl⟩
    have h3 : DifferentiableAt ℂ Ψi ((Tantibar a)^[10 * n] (χ u)) :=
      (hΨid _ hmem).differentiableAt (hΨDo.mem_nhds hmem)
    exact (((h3.comp u ((hdiffn _).comp u h1)).sub_const _).sub_const _).differentiableWithinAt
  have hTclose : ∀ u ∈ thickening (1 / 2) Rt, ‖T u - (u + 0)‖ ≤ ε₂ := by
    intro u hu
    obtain ⟨ξ', -, -, hTu, hd⟩ := hTval u hu
    rw [hTu, add_zero]
    have e : ξ' - n - τ a - u = ξ' - (u + n + τ a) := by ring
    rw [e]
    exact hd.le
  obtain ⟨hTinj, Tinv, -, hTinvd, hTcover, hTinvprop, -⟩ :=
    near_translation_inverse (convex_rect _ _ _) (by norm_num : (0 : ℝ) < 1 / 2) hε₂pos.le
      (by linarith) hTd hTclose
  -- the target points
  have hyR : ∀ t ∈ Icc u₀ (u₀ + 1), ξ t - n - τ a ∈ Rt := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hξw t ht
    have h3' := abs_le.mp h3
    refine ⟨?_, ?_, ?_⟩
    · simp only [Complex.sub_re, Complex.natCast_re]; linarith
    · simp only [Complex.sub_re, Complex.natCast_re]; linarith
    · simp only [Complex.sub_im, Complex.natCast_im, sub_zero]
      rw [abs_le]
      constructor <;> linarith [abs_nonneg M]
  have hycover : ∀ t ∈ Icc u₀ (u₀ + 1), ξ t - n - τ a ∈ T '' thickening (1 / 2 / 2) Rt :=
    fun t ht => hTcover _ (by rw [sub_zero]; exact hyR t ht)
  have hth4 : thickening (1 / 2 / 2) Rt ⊆ thickening (1 / 2) Rt :=
    thickening_mono (by norm_num) Rt
  set σ : ℝ → ℂ := fun t => χ (Tinv (ξ t - n - τ a)) with hσ
  have hσin : ∀ t ∈ Icc u₀ (u₀ + 1), Tinv (ξ t - n - τ a) ∈ thickening (1 / 2 / 2) Rt :=
    fun t ht => (hTinvprop _ (hycover t ht)).1
  have hσU : ∀ t ∈ Icc u₀ (u₀ + 1), Tinv (ξ t - n - τ a) ∈ Φ '' U :=
    fun t ht => hKinU _ (hthRt _ (hth4 (hσin t ht))).2.2.2
  have hσF : ∀ t ∈ Icc u₀ (u₀ + 1), (Tantibar a)^[10 * n] (σ t) = Ψ (ξ t) := by
    intro t ht
    obtain ⟨ξ', hξ'D, he, hTu, -⟩ := hTval _ (hth4 (hσin t ht))
    have h2 := (hTinvprop _ (hycover t ht)).2.1
    rw [hTu] at h2
    have : ξ' = ξ t := by linear_combination h2
    simp only [hσ]
    rw [he, this]
  refine ⟨σ, ?_, fun t ht => ⟨hχU (hσU t ht), ?_, hσF t ht⟩, ?_⟩
  · -- continuity
    have h1 : ContinuousOn (fun t => ξ t - n - τ a) (Icc u₀ (u₀ + 1)) :=
      (hξc.sub continuousOn_const).sub continuousOn_const
    have h2 : ContinuousOn (fun t => Tinv (ξ t - n - τ a)) (Icc u₀ (u₀ + 1)) :=
      hTinvd.continuousOn.comp h1 (fun t ht => hycover t ht)
    exact hχd.continuousOn.comp h2 (fun t ht => hσU t ht)
  · -- the coordinate estimate
    simp only [hσ]
    rw [hΦχ _ (hσU t ht)]
    have := (hTinvprop _ (hycover t ht)).2.2
    rw [sub_zero] at this
    exact this.trans (by linarith)
  · -- the junction
    have hu₀ : u₀ ∈ Icc u₀ (u₀ + 1) := ⟨le_rfl, by linarith⟩
    have hu₁ : u₀ + 1 ∈ Icc u₀ (u₀ + 1) := ⟨by linarith, le_rfl⟩
    set v₀ := Tinv (ξ u₀ - n - τ a) with hv₀
    have hv₀K : v₀ ∈ Kin := (hthRt _ (hth4 (hσin u₀ hu₀))).2.2.2
    obtain ⟨v'', hv''U, he'', hd''⟩ := hna v₀ hv₀K
    -- the outgoing step
    have hξ₀K : ξ u₀ ∈ Kout := by
      obtain ⟨h1, h2, h3⟩ := hξw u₀ hu₀
      exact ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨ξ₃, hξ₃D, he₃, hd₃⟩ := hnb (ξ u₀) hξ₀K
    have hξ₁D : ξ (u₀ + 1) ∈ D := by
      show (ξ (u₀ + 1)).re < -R
      linarith [(hξw (u₀ + 1) hu₁).2.1]
    have hξ₃eq : ξ₃ = ξ (u₀ + 1) := hΨi hξ₃D hξ₁D (by rw [← he₃, hξj])
    rw [hξ₃eq] at hd₃
    have hd₀ := (hTinvprop _ (hycover u₀ hu₀)).2.2
    rw [sub_zero] at hd₀
    have hmem : v'' ∈ thickening (1 / 2 / 2) Rt := by
      rw [mem_thickening_iff]
      refine ⟨ξ (u₀ + 1) - n - τ a, hyR (u₀ + 1) hu₁, ?_⟩
      rw [dist_eq_norm]
      calc ‖v'' - (ξ (u₀ + 1) - n - τ a)‖
          = ‖(v'' - (v₀ + 1)) + (v₀ - (ξ u₀ - n - τ a)) + ((ξ u₀ + 1) - ξ (u₀ + 1))‖ := by
            ring_nf
        _ ≤ ‖v'' - (v₀ + 1)‖ + ‖v₀ - (ξ u₀ - n - τ a)‖ + ‖(ξ u₀ + 1) - ξ (u₀ + 1)‖ :=
            norm_add₃_le
        _ < 1 / 2 / 2 := by
          have h3 : ‖(ξ u₀ + 1) - ξ (u₀ + 1)‖ < ε₂ := by
            rw [← norm_neg]; convert hd₃ using 2; ring
          linarith
    have hTv'' : T v'' = ξ (u₀ + 1) - n - τ a := by
      obtain ⟨ξ', hξ'D, he, hTu, -⟩ := hTval v'' (hth4 hmem)
      rw [hTu]
      have hcomm : (Tantibar a)^[10 * n] ((Tantibar a)^[10] (χ v₀)) =
          (Tantibar a)^[10] ((Tantibar a)^[10 * n] (χ v₀)) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
      have h1 : (Tantibar a)^[10 * n] (χ v₀) = Ψ (ξ u₀) := hσF u₀ hu₀
      have h2 : Ψ ξ' = Ψ (ξ (u₀ + 1)) := by
        rw [← he, ← he'', hcomm, h1, hξj]
      rw [hΨi hξ'D hξ₁D h2]
    have hgg := (hTinvprop _ (hycover (u₀ + 1) hu₁)).2.1
    have heq : v'' = Tinv (ξ (u₀ + 1) - n - τ a) :=
      hTinj hmem (hσin (u₀ + 1) hu₁) (by rw [hTv'', hgg])
    show (Tantibar a)^[10] (χ v₀) = χ (Tinv (ξ (u₀ + 1) - n - τ a))
    rw [he'', heq]

end Submission.Obl.attachment_periodic_access_height
