import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RadialPortrait

/-!
# Combining finitely many radial continuations

Pointwise continuation around the ten points of an orbit can be restricted
to one parameter neighborhood, one initial-point radius and one potential.
Joint continuity of the iterates keeps the continued orbit in all the
prescribed landing neighborhoods.
-/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma uniform_closedBall_of_joint_eventually {c p : ℂ} {P : ℂ → ℂ → Prop}
    (hP : ∀ᶠ x : ℂ × ℂ in 𝓝 (c, p), P x.1 x.2) :
    ∃ r > 0, ∀ᶠ a in 𝓝 c, ∀ q ∈ closedBall p r, P a q := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hP
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [hA] with a ha q hq
  apply hAB (a := (a, q))
  refine ⟨ha, hball ?_⟩
  exact hq.trans_lt (half_lt_self hr)

/-- Pointwise radial paths for all ten orbit points yield a common radial
portrait for every nearby fixed point in one uniform ball. -/
theorem finite_radial_portrait_continuation {c₀ p : ℂ} (hc₀ : c₀ ∈ Mandelbar) (k : ℤ)
    (hpaths : ∀ i : Fin 10, ∃ r > 0, ∃ U > 0,
      ∀ᶠ a in 𝓝 c₀, ∀ q ∈ closedBall ((Tantibar c₀)^[i.val] p) r,
        (Tantibar a)^[10] q = q → ∃ γ : ℝ → ℂ,
          ContinuousOn γ (Icc 0 U) ∧ γ 0 = q ∧
          (∀ u ∈ Icc 0 U, green a (γ u) = u) ∧
          ∀ u ∈ Ioc (green a 0) U,
            γ u = bpt a u ((portraitNumerator k i.val : ℝ) / 1023)) :
    ∃ r > 0, ∃ S > 0, ∀ᶠ a in 𝓝 c₀, green a 0 < S ∧
      ∀ q ∈ closedBall p r, (Tantibar a)^[10] q = q → RadialLandingPortrait a k q S := by
  classical
  choose r hr U hU hpath using hpaths
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ U Finset.univ_nonempty
  have hS : 0 < U j := hU j
  have hSle (i : Fin 10) : U j ≤ U i := hmin i (Finset.mem_univ i)
  have hnear : ∀ᶠ x : ℂ × ℂ in 𝓝 (c₀, p),
      ∀ i : Fin 10, (Tantibar x.1)^[i.val] x.2 ∈ closedBall ((Tantibar c₀)^[i.val] p) (r i) := by
    rw [eventually_all]
    intro i
    exact (continuous_iterate_tantibar i.val).continuousAt.eventually
      (closedBall_mem_nhds _ (hr i))
  obtain ⟨r₀, hr₀, hwithin⟩ := uniform_closedBall_of_joint_eventually
    (c := c₀) (p := p)
    (P := fun a q => ∀ i : Fin 10,
      (Tantibar a)^[i.val] q ∈ closedBall ((Tantibar c₀)^[i.val] p) (r i)) hnear
  have hgreen : ∀ᶠ a in 𝓝 c₀, green a 0 < U j :=
    (continuous_green.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by
        change green c₀ 0 < U j
        rw [(mem_mandelbar_iff_green c₀).mp hc₀]
        exact hS))
  refine ⟨r₀, hr₀, U j, hS, ?_⟩
  filter_upwards [hwithin, hgreen, (eventually_all.mpr hpath)] with a ha haG hapath
  refine ⟨haG, ?_⟩
  intro q hq hqfix
  refine ⟨hqfix, ?_⟩
  intro i hi
  let ii : Fin 10 := ⟨i, hi⟩
  have hifixed : (Tantibar a)^[10] ((Tantibar a)^[i] q) = (Tantibar a)^[i] q := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hqfix]
  obtain ⟨γ, hγ, hγ₀, hγG, hγext⟩ := hapath ii ((Tantibar a)^[i] q) (ha q hq ii) hifixed
  refine ⟨γ, hγ.mono (Icc_subset_Icc le_rfl (hSle ii)), hγ₀, ?_, ?_⟩
  · intro u hu
    exact hγG u ⟨hu.1, hu.2.trans (hSle ii)⟩
  · intro u hu
    exact hγext u ⟨hu.1, hu.2.trans (hSle ii)⟩

end Submission.Obl.attachment_periodic_access_height
