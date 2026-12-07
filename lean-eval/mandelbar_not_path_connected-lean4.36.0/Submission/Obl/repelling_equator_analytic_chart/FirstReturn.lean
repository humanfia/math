import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.repelling_equator_analytic_chart.Repelling

/-!
# The first return of the extended repelling equator

The forward images `F^k ∘ Ψ` of the repelling equator form a connected curve in the filled
Julia set. If the parabolic point separates the characteristic basin from the equator and an
`F`-iterate of an equator point lies in that basin, the curve passes through the parabolic
point. Take the first such time. Every equator point close to the parabolic point that cuts it
from the next fundamental domain must then lie on the arc through which the curve first
returns. If such cut points accumulate at finite parameters, this gives the accumulating arc
overlap that `Chart.lean` turns into an analytic chart.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.repelling_equator_analytic_chart

/-- The filled Julia set is forward invariant. -/
lemma filled_iterate_mem {c w : ℂ} (hw : ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M)
    (j : ℕ) : ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] ((Tantibar c)^[j] w)‖ ≤ M := by
  obtain ⟨M, hM⟩ := hw
  exact ⟨M, fun n => by rw [← Function.iterate_add_apply]; exact hM (n + j)⟩

lemma continuous_tantibar (c : ℂ) : Continuous (Tantibar c) := by
  unfold Tantibar
  exact (Complex.continuous_conj.pow 2).add continuous_const

lemma continuousOn_equator_iterate {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R}) (j : ℕ) :
    ContinuousOn (fun t : ℝ => (Tantibar c)^[j] (Ψ (t : ℂ))) (Iio (-R)) := by
  have h : ContinuousOn (fun t : ℝ => Ψ (t : ℂ)) (Iio (-R)) := by
    apply hΨ.continuousOn.comp Complex.continuous_ofReal.continuousOn
    intro t ht
    simpa using ht
  exact ((continuous_tantibar c).iterate j).comp_continuousOn h

/-- Real form of the return translation on the repelling equator. -/
lemma equator_iterate_real {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hshift : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (k : ℕ) {t : ℝ} (ht : t + k < -R - 2) :
    (Tantibar c)^[10 * k] (Ψ (t : ℂ)) = Ψ ((t + k : ℝ) : ℂ) := by
  rw [repelling_return_iterate_eq hshift k (by simpa using ht)]
  push_cast
  rfl

/-- If the parabolic point separates a set `U₁` from the repelling equator inside the
filled Julia set, and an `F`-iterate of an equator point lies in `U₁`, then an equator point
lands exactly on the parabolic point after a number of steps divisible by ten. -/
lemma equator_returns {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {U₁ : Set ℂ}
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hshift : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hK : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M)
    (hsep : ∀ C : Set ℂ, C ⊆ {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} →
      IsPreconnected C → (∃ w : ℂ, w ∈ C ∧ w ∈ U₁) →
        (∃ x : ℝ, x < -R ∧ Ψ (x : ℂ) ∈ C) → z ∈ C)
    (hmeet : ∃ x : ℝ, x < -R - 2 ∧ ∃ k : ℕ, (Tantibar c)^[10 * k] (Ψ (x : ℂ)) ∈ U₁) :
    ∃ a : ℝ, a < -R ∧ ∃ k : ℕ, (Tantibar c)^[10 * k] (Ψ (a : ℂ)) = z := by
  obtain ⟨x, hx, k, hk⟩ := hmeet
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsub : Icc (x - k) x ⊆ Iio (-R) := fun t ht => by
    simp only [mem_Iio]
    linarith [ht.2]
  have hzC : z ∈ (fun t : ℝ => (Tantibar c)^[10 * k] (Ψ (t : ℂ))) '' Icc (x - k) x := by
    apply hsep
    · rintro _ ⟨t, ht, rfl⟩
      exact filled_iterate_mem (hK t (hsub ht)) (10 * k)
    · exact isPreconnected_Icc.image _ ((continuousOn_equator_iterate hΨ _).mono hsub)
    · exact ⟨_, ⟨x, ⟨by linarith, le_rfl⟩, rfl⟩, hk⟩
    · refine ⟨x, by linarith, x - k, ⟨le_rfl, by linarith⟩, ?_⟩
      show (Tantibar c)^[10 * k] (Ψ ((x - k : ℝ) : ℂ)) = Ψ (x : ℂ)
      rw [equator_iterate_real hshift k (t := x - k) (by linarith)]
      congr 1
      push_cast
      ring
  obtain ⟨t, ht, hzt⟩ := hzC
  exact ⟨t, hsub ht, k, hzt⟩

/-- The first time at which the curve `F^k ∘ Ψ` reaches the parabolic point. -/
lemma exists_first_return {c z : ℂ} {Ψ : ℂ → ℂ} {R a₀ : ℝ} {k : ℕ}
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hshift : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (ha₀ : a₀ < -R) (hret : (Tantibar c)^[10 * k] (Ψ (a₀ : ℂ)) = z) :
    ∃ a : ℝ, a < -R ∧ (Tantibar c)^[10 * k] (Ψ (a : ℂ)) = z ∧
      ∀ t : ℝ, t < a → (Tantibar c)^[10 * k] (Ψ (t : ℂ)) ≠ z := by
  set L : ℝ := -R - 2 - k with hL
  have hlow : ∀ t : ℝ, t < L → (Tantibar c)^[10 * k] (Ψ (t : ℂ)) ≠ z := by
    intro t ht
    rw [equator_iterate_real hshift k (by linarith)]
    apply repelling_omits_limit hΨ hΨi hΨt
    simp only [Complex.ofReal_re]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hLa : L ≤ a₀ := by
    by_contra h
    exact hlow a₀ (not_le.mp h) hret
  have hsub : Icc L a₀ ⊆ Iio (-R) := fun t ht => by
    simp only [mem_Iio]
    linarith [ht.2]
  set S := Icc L a₀ ∩ (fun t : ℝ => (Tantibar c)^[10 * k] (Ψ (t : ℂ))) ⁻¹' {z} with hS
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset
      (((continuousOn_equator_iterate hΨ _).mono hsub).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton) inter_subset_left
  have hSne : S.Nonempty := ⟨a₀, ⟨hLa, le_rfl⟩, hret⟩
  obtain ⟨a, haS, hamin⟩ := hSc.exists_isLeast hSne
  refine ⟨a, lt_of_le_of_lt haS.1.2 ha₀, haS.2, fun t ht hzt => ?_⟩
  by_cases htL : t < L
  · exact hlow t htL hzt
  · have htS : t ∈ S := ⟨⟨not_lt.mp htL, (ht.trans_le haS.1.2).le⟩, hzt⟩
    exact absurd (hamin htS) (not_le.mpr ht)

/-- Cut points of the equator, close to the parabolic point, lie on the arc through which
the curve `F^k ∘ Ψ` first returns to the parabolic point. -/
lemma overlap_of_first_return {c z : ℂ} {Ψ : ℂ → ℂ} {R a : ℝ} {k : ℕ}
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hshift : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hK : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M)
    (ha : a < -R) (hret : (Tantibar c)^[10 * k] (Ψ (a : ℂ)) = z)
    (hfirst : ∀ t : ℝ, t < a → (Tantibar c)^[10 * k] (Ψ (t : ℂ)) ≠ z)
    (hcut : ∀ X : ℝ, ∃ b : ℝ, b < X ∧ ∃ᶠ (x : ℝ) in 𝓝[≠] b, x < -R - 1 ∧
      ∀ C : Set ℂ, C ⊆ {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} →
        IsPreconnected C → z ∈ C → Ψ ((x : ℂ) + 1) ∈ C → Ψ (x : ℂ) ∈ C) :
    AccumulatingArcOverlap (fun ξ => (Tantibar c)^[2 * (5 * k)] (Ψ ξ)) Ψ a := by
  intro ε hε B
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h10 : 2 * (5 * k) = 10 * k := by ring
  set β : ℝ → ℂ := fun t => (Tantibar c)^[10 * k] (Ψ (t : ℂ)) with hβ
  set L : ℝ := -R - 2 - k with hL
  have hβc : ContinuousOn β (Iio (-R)) := continuousOn_equator_iterate hΨ _
  -- the part of the curve before `a - ε` stays away from the parabolic point
  set T := β '' Icc L (a - ε) with hT
  have hTc : IsCompact T :=
    isCompact_Icc.image_of_continuousOn (hβc.mono fun t ht => by
      simp only [mem_Iio]
      linarith [ht.2])
  have hzT : z ∉ T := by
    rintro ⟨t, ht, hzt⟩
    exact hfirst t (by linarith [ht.2]) hzt
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (hTc.isClosed.isOpen_compl.mem_nhds hzT)
  obtain ⟨X₁, hX₁⟩ := eventually_atBot.mp
    ((repelling_real_tendsto hΨt).eventually (ball_mem_nhds z hη))
  set X := min (min B X₁) (min (a + k - 1) (-R - 3)) with hX
  obtain ⟨b, hbX, hfreq⟩ := hcut X
  have hXB : X ≤ B := (min_le_left _ _).trans (min_le_left _ _)
  have hXX₁ : X ≤ X₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hXa : X ≤ a + k - 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hXR : X ≤ -R - 3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b, lt_of_lt_of_le hbX hXB, ?_⟩
  have hev : ∀ᶠ (x : ℝ) in 𝓝[≠] b, x < X :=
    eventually_nhdsWithin_of_eventually_nhds (isOpen_Iio.mem_nhds hbX)
  refine (hfreq.and_eventually hev).mono ?_
  rintro y ⟨⟨-, hycut⟩, hyX⟩
  have hsub : Icc (y + 1 - k) a ⊆ Iio (-R) := fun t ht => lt_of_le_of_lt ht.2 ha
  have hmem : Ψ (y : ℂ) ∈ β '' Icc (y + 1 - k) a := by
    apply hycut
    · rintro _ ⟨t, ht, rfl⟩
      exact filled_iterate_mem (hK t (hsub ht)) (10 * k)
    · exact isPreconnected_Icc.image _ (hβc.mono hsub)
    · exact ⟨a, ⟨by linarith, le_rfl⟩, hret⟩
    · refine ⟨y + 1 - k, ⟨le_rfl, by linarith⟩, ?_⟩
      simp only [hβ]
      rw [equator_iterate_real hshift k (by linarith)]
      congr 1
      push_cast
      ring
  obtain ⟨s, hs, hsy⟩ := hmem
  have hyR : y < -R := by linarith
  have hsa : s ≠ a := by
    rintro rfl
    exact repelling_omits_limit hΨ hΨi hΨt (ξ := (y : ℂ)) (by simpa using hyR) (hsy ▸ hret)
  have hsL : L ≤ s := by
    by_contra hlt
    rw [not_le] at hlt
    have hβs : β s = Ψ ((s + k : ℝ) : ℂ) := equator_iterate_real hshift k (by linarith)
    have heq : ((s + k : ℝ) : ℂ) = (y : ℂ) :=
      hΨi (by simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith)
        (by simpa using hyR) (hβs ▸ hsy)
    have : s + k = y := by exact_mod_cast heq
    linarith [hs.1]
  have hsε : a - ε < s := by
    by_contra hle
    rw [not_lt] at hle
    have hyT : Ψ (y : ℂ) ∈ T := ⟨s, ⟨hsL, hle⟩, hsy⟩
    exact hball (hX₁ y (by linarith)) hyT
  refine ⟨s, ?_, ?_⟩
  · rw [abs_sub_lt_iff]
    constructor <;> linarith [lt_of_le_of_ne hs.2 hsa]
  · rw [← hsy]
    simp only [hβ, h10]

/-- The analytic chart from the four geometric inputs: separation of the characteristic
basin from the equator by the parabolic point, an equator orbit meeting that basin, the
cut property of Fatou-free equator points, and the accumulation of such points. -/
theorem chart_of_children {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {U₁ : Set ℂ} {N : ℝ → Prop}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hRep : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧
      (∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) ∧
      Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hK : ∀ x : ℝ, x < -R → ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] (Ψ (x : ℂ))‖ ≤ M)
    (hsep : ∀ C : Set ℂ, C ⊆ {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} →
      IsPreconnected C → (∃ w : ℂ, w ∈ C ∧ w ∈ U₁) →
        (∃ x : ℝ, x < -R ∧ Ψ (x : ℂ) ∈ C) → z ∈ C)
    (hmeet : ∃ x : ℝ, x < -R - 2 ∧ ∃ k : ℕ, (Tantibar c)^[10 * k] (Ψ (x : ℂ)) ∈ U₁)
    (hcut : ∀ x : ℝ, x < -R - 1 → N x →
      ∀ C : Set ℂ, C ⊆ {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} →
        IsPreconnected C → z ∈ C → Ψ ((x : ℂ) + 1) ∈ C → Ψ (x : ℂ) ∈ C)
    (hacc : ∀ X : ℝ, ∃ b : ℝ, b < X ∧
      Filter.Frequently (fun x : ℝ => x < -R - 1 ∧ N x) (nhdsWithin b ({b}ᶜ : Set ℝ))) :
    ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ z ∧ deriv σ z ≠ 0 ∧
      ∃ x₀ : ℝ, x₀ < -R ∧ ∀ x : ℝ, x < x₀ → (σ (Ψ (x : ℂ))).im = 0 := by
  obtain ⟨hΨ, hΨi, hshift, hΨt⟩ := hRep
  obtain ⟨a₀, ha₀, k, hret₀⟩ := equator_returns hΨ hshift hK hsep hmeet
  obtain ⟨a, ha, hret, hfirst⟩ := exists_first_return hΨ hΨi hΨt hshift ha₀ hret₀
  have hcut' : ∀ X : ℝ, ∃ b : ℝ, b < X ∧ ∃ᶠ (x : ℝ) in 𝓝[≠] b, x < -R - 1 ∧
      ∀ C : Set ℂ, C ⊆ {w : ℂ | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} →
        IsPreconnected C → z ∈ C → Ψ ((x : ℂ) + 1) ∈ C → Ψ (x : ℂ) ∈ C := by
    intro X
    obtain ⟨b, hb, hfreq⟩ := hacc X
    exact ⟨b, hb, hfreq.mono fun x hx => ⟨hx.1, hcut x hx.1 hx.2⟩⟩
  have hland : (Tantibar c)^[2 * (5 * k)] (Ψ (a : ℂ)) = z := by
    rw [show 2 * (5 * k) = 10 * k by ring]
    exact hret
  exact chart_of_preparabolic_accumulation hinj hz hΨ hΨi hΨt ha hland
    (overlap_of_first_return hΨ hΨi hΨt hshift hK ha hret hfirst hcut')

end Submission.Obl.repelling_equator_analytic_chart
