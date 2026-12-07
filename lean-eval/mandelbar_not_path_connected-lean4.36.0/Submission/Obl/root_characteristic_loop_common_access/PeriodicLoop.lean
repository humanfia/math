import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.Realization
import Submission.Obl.periodic_escaping_access_fundamental_loop

open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

open periodic_escaping_access_fundamental_loop

lemma exists_standard_repelling_petal {c z : ℂ}
    (hf : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) :
    Nonempty (Petal ((Tantibar c)^[5]) z) := by
  obtain ⟨W, φ, L, ε, hε, hWo, hWz, hφd, hφi, hstep, hleft, habs⟩ :=
    exists_repelling_petal hf hd hd2
  refine ⟨⟨W, φ, L, ε, hε, hWo, hWz, hφd, hφi, ?_, ?_, ?_⟩⟩
  · simpa only [← Function.iterate_add_apply] using hstep
  · simpa only [← Function.iterate_add_apply] using hleft
  · simpa only [← Function.iterate_add_apply] using habs

/-- A lift of an escaping periodic access lies in one path component of the saturated
escaping set, including the part of the lift outside the original half-plane. -/
lemma lifted_access_mem {c : ℂ} {ψ : ℂ → ℂ} {R a : ℝ} {γ η : ℝ → ℂ}
    (h : RepellingData c ψ R)
    (hη1 : ∀ s, η (s + 1) = η s + 1)
    (hηa : ∀ s ≤ a, (η s).re < -R - 2 ∧ ψ (η s) = γ s)
    (hγ : ∀ s, γ s ∉ filledSet c) (s : ℝ) : η s ∈ escapingCoordinates c ψ R := by
  obtain ⟨n, hn⟩ := exists_nat_gt (s - a)
  have hs : s - (n : ℝ) ≤ a := by linarith
  have he : η s = η (s - (n : ℝ)) + (n : ℂ) := by
    simpa only [Int.cast_natCast, sub_add_cancel] using
      lift_add_int hη1 (s - (n : ℝ)) (n : ℤ)
  rw [he, h.mem_escapingCoordinates_add_nat_iff]
  refine ⟨0, ?_, ?_⟩
  · simpa only [Nat.cast_zero, sub_zero] using
      (show (η (s - (n : ℝ))).re < -R by linarith [(hηa _ hs).1])
  · simpa only [Nat.cast_zero, sub_zero, (hηa _ hs).2] using hγ (s - (n : ℝ))

/-- The accepted periodic-access lifting theorem supplies the full loop block and identifies
its component with the component of every point on the lifted access. The corresponding
half-return component is identified at the same time. -/
lemma loop_components_of_periodic_access_with_tail {c z : ℂ} {ψ : ℂ → ℂ} {R : ℝ} {γ : ℝ → ℂ}
    (h : RepellingData c ψ R)
    (ht : Tendsto ψ (cocompact ℂ ⊓ 𝓟 {w : ℂ | w.re < -R}) (𝓝 z))
    (hf : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hγ : Access ((Tantibar c)^[5]) z γ)
    (hγe : ∀ s, γ s ∉ filledSet c)
    (hγd : ∀ s t : ℝ, γ s ≠ (Tantibar c)^[5] (γ t)) :
    ∃ (η : ℝ → ℂ) (σ : C(unitInterval, ℂ)),
      Continuous η ∧ (∀ s, η (s + 1) = η s + 1) ∧
      (∀ s, η s ∈ escapingCoordinates c ψ R) ∧
      (∃ a : ℝ, ∀ s ≤ a, (η s).re < -R - 2 ∧ ψ (η s) = γ s) ∧
      GoodLoop c ψ R σ ∧
      pathComponentIn (escapingCoordinates c ψ R) (σ 0) =
        pathComponentIn (escapingCoordinates c ψ R) (η 0) ∧
      pathComponentIn (escapingCoordinates c ψ R) (conj (σ 0) + 1 / 2) =
        pathComponentIn (escapingCoordinates c ψ R) (conj (η 0) + 1 / 2) := by
  obtain ⟨P⟩ := exists_standard_repelling_petal hf hd hd2
  have hg : Continuous ((Tantibar c)^[5]) :=
    (parabolic_characteristic_component_properties.continuous_tantibar c).iterate 5
  have hOut : Outgoing ((Tantibar c)^[5]) z ψ R := ⟨h.diff, h.inj, h.half, ht⟩
  obtain ⟨a, η, hηc, hη1, hηi, hηa⟩ := exists_lift hg hf P hOut hγ
  have hηE := lifted_access_mem h hη1 hηa hγe
  have hq : a - 1 < a := by linarith
  obtain ⟨σ, hσ1, hσa, hσi, hσd, hσ0⟩ :=
    loop_of_lift h.inj h.half hγd hηc hη1 hηi hηa hq
      (hηa _ hq.le).1 (hηa _ hq.le).2
  have hloop : GoodLoop c ψ R σ := by
    refine ⟨hσ1, fun s => ⟨(hσa s).1, ?_⟩, hσi, hσd⟩
    rw [(hσa s).2]
    exact hγe _
  have hσ0' : σ 0 = η (a - 1 - 1) := by
    rw [hσ0]
    have he := hη1 (a - 1 - 1)
    rw [sub_add_cancel] at he
    linear_combination he
  have hpc : pathComponentIn (escapingCoordinates c ψ R) (σ 0) =
      pathComponentIn (escapingCoordinates c ψ R) (η 0) := by
    apply pathComponentIn_congr
    rw [hσ0']
    exact (isPathConnected_range hηc).subset_pathComponentIn
      (mem_range_self 0) (by rintro _ ⟨s, rfl⟩; exact hηE s) (mem_range_self _)
  refine ⟨η, σ, hηc, hη1, hηE, ⟨a, hηa⟩, hloop, hpc, ?_⟩
  have hh := congrArg (fun U : Set ℂ => (fun v : ℂ => conj v + 1 / 2) '' U) hpc
  rwa [h.half_component, h.half_component] at hh

/-- Compatibility form that forgets the deep-tail identity. -/
lemma loop_components_of_periodic_access {c z : ℂ} {ψ : ℂ → ℂ} {R : ℝ} {γ : ℝ → ℂ}
    (h : RepellingData c ψ R)
    (ht : Tendsto ψ (cocompact ℂ ⊓ 𝓟 {w : ℂ | w.re < -R}) (𝓝 z))
    (hf : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hγ : Access ((Tantibar c)^[5]) z γ)
    (hγe : ∀ s, γ s ∉ filledSet c)
    (hγd : ∀ s t : ℝ, γ s ≠ (Tantibar c)^[5] (γ t)) :
    ∃ (η : ℝ → ℂ) (σ : C(unitInterval, ℂ)),
      Continuous η ∧ (∀ s, η (s + 1) = η s + 1) ∧
      (∀ s, η s ∈ escapingCoordinates c ψ R) ∧ GoodLoop c ψ R σ ∧
      pathComponentIn (escapingCoordinates c ψ R) (σ 0) =
        pathComponentIn (escapingCoordinates c ψ R) (η 0) ∧
      pathComponentIn (escapingCoordinates c ψ R) (conj (σ 0) + 1 / 2) =
        pathComponentIn (escapingCoordinates c ψ R) (conj (η 0) + 1 / 2) := by
  obtain ⟨η, σ, hηc, hη1, hηE, -, hloop, hpc, hpcHalf⟩ :=
    loop_components_of_periodic_access_with_tail h ht hf hd hd2 hγ hγe hγd
  exact ⟨η, σ, hηc, hη1, hηE, hloop, hpc, hpcHalf⟩

end Submission.Obl.root_characteristic_loop_common_access
