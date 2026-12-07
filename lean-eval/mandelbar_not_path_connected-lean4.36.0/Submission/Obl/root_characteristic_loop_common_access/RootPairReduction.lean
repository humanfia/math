import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.HalfFixedRays

open Set Filter Topology Function Complex
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

/-- A two-ray bound for each positive iterate implies the same bound for the
whole root fiber. The three rays can be put over one common positive period. -/
lemma BoettcherData.root_fiber_at_most_two_of_iterate_bound {c z : ℂ}
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : BoettcherData c b)
    (hl : UniformRadialLanding b.symm) (hf : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z ≠ 0)
    (hbound : ∀ n : ℕ, 0 < n → ∀ ξ ζ θ : Circle,
      externalLanding b.symm ξ = z → externalLanding b.symm ζ = z →
      externalLanding b.symm θ = z → ξ ^ (1024 ^ n) = ξ →
      ζ ^ (1024 ^ n) = ζ → θ ^ (1024 ^ n) = θ → ξ = ζ ∨ ξ = θ ∨ ζ = θ) :
    ∀ ξ ζ θ : Circle,
      externalLanding b.symm ξ = z → externalLanding b.symm ζ = z →
      externalLanding b.symm θ = z → ξ = ζ ∨ ξ = θ ∨ ζ = θ := by
  intro ξ ζ θ hξ hζ hθ
  obtain ⟨n, hn, hnx⟩ := hb.root_landing_periodic hl hf hd hξ
  obtain ⟨m, hm, hmz⟩ := hb.root_landing_periodic hl hf hd hζ
  obtain ⟨k, hk, hkt⟩ := hb.root_landing_periodic hl hf hd hθ
  have hpξ : IsPeriodicPt (fun α : Circle => α ^ 1024) n ξ := by
    simpa only [IsPeriodicPt, IsFixedPt, iterate_circle_return] using hnx
  have hpζ : IsPeriodicPt (fun α : Circle => α ^ 1024) m ζ := by
    simpa only [IsPeriodicPt, IsFixedPt, iterate_circle_return] using hmz
  have hpθ : IsPeriodicPt (fun α : Circle => α ^ 1024) k θ := by
    simpa only [IsPeriodicPt, IsFixedPt, iterate_circle_return] using hkt
  apply hbound (n * m * k) (mul_pos (mul_pos hn hm) hk) ξ ζ θ hξ hζ hθ
  · simpa only [IsPeriodicPt, IsFixedPt, iterate_circle_return, Nat.mul_assoc] using
      hpξ.mul_const (m * k)
  · simpa only [IsPeriodicPt, IsFixedPt, iterate_circle_return, Nat.mul_comm m n] using
      (hpζ.mul_const n).mul_const k
  · simpa only [IsPeriodicPt, IsFixedPt, iterate_circle_return] using hpθ.const_mul (n * m)

/-- Local univalence also makes the antiholomorphic angle return injective. -/
lemma BoettcherData.half_injOn_landing_fiber {c z : ℂ}
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : BoettcherData c b)
    (hl : UniformRadialLanding b.symm) (hd : deriv ((Tantibar c)^[10]) z ≠ 0) :
    InjOn (fun ξ : Circle => ξ⁻¹ ^ 32) {ξ | externalLanding b.symm ξ = z} := by
  intro ξ hξ ζ hζ he
  apply hb.return_injOn_landing_fiber hl hd hξ hζ
  calc
    ξ ^ 1024 = (ξ⁻¹ ^ 32)⁻¹ ^ 32 := by group
    _ = (ζ⁻¹ ^ 32)⁻¹ ^ 32 := congrArg (fun θ : Circle => θ⁻¹ ^ 32) he
    _ = ζ ^ 1024 := by group

/-- A bound of two on the entire landing fiber suffices for the exact exchanged
portrait. It need not assume that these rays already have first-return period one. -/
lemma BoettcherData.root_pair_of_at_most_two {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : BoettcherData c b)
    (hl : UniformRadialLanding b.symm) (h : RepellingData c Ψ R)
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {w : ℂ | w.re < -R}) (𝓝 z))
    (hf : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hroot : ¬ IsPreconnected (filledSet c \ {z}))
    (hcard : ∀ ξ ζ θ : Circle,
      externalLanding b.symm ξ = z → externalLanding b.symm ζ = z →
      externalLanding b.symm θ = z → ξ = ζ ∨ ξ = θ ∨ ζ = θ) :
    ∃ ξ ζ : Circle, ξ ≠ ζ ∧ externalLanding b.symm ξ = z ∧
      externalLanding b.symm ζ = z ∧ ξ⁻¹ ^ 32 = ζ ∧ ζ⁻¹ ^ 32 = ξ ∧
      ξ ^ 1024 = ξ ∧ ζ ^ 1024 = ζ ∧
      ∀ θ : Circle, externalLanding b.symm θ = z ↔ θ = ξ ∨ θ = ζ := by
  obtain ⟨ξ, hξ, hne⟩ := hb.exists_not_half_fixed_root hl h ht hf hd hd2 hroot
  let ζ : Circle := ξ⁻¹ ^ 32
  have hζ : externalLanding b.symm ζ = z := by
    rw [← hb.landing_half hl ξ, hξ, hf]
  have hexhaust (θ : Circle) (hθ : externalLanding b.symm θ = z) : θ = ξ ∨ θ = ζ := by
    rcases hcard ξ ζ θ hξ hζ hθ with he | he | he
    · exact (hne he).elim
    · exact Or.inl he.symm
    · exact Or.inr he.symm
  have hζhalf : ζ⁻¹ ^ 32 = ξ := by
    have hζ' : externalLanding b.symm (ζ⁻¹ ^ 32) = z := by
      rw [← hb.landing_half hl ζ, hζ, hf]
    rcases hexhaust _ hζ' with he | he
    · exact he
    · exfalso
      apply hne
      exact hb.half_injOn_landing_fiber hl (by rw [hd]; exact one_ne_zero) hξ hζ he.symm
  have hξret : ξ ^ 1024 = ξ := by
    calc ξ ^ 1024 = (ξ⁻¹ ^ 32)⁻¹ ^ 32 := by group
         _ = ξ := hζhalf
  have hζret : ζ ^ 1024 = ζ := by
    calc ζ ^ 1024 = (ζ⁻¹ ^ 32)⁻¹ ^ 32 := by group
         _ = ξ⁻¹ ^ 32 := congrArg (fun θ : Circle => θ⁻¹ ^ 32) hζhalf
         _ = ζ := rfl
  refine ⟨ξ, ζ, hne, hξ, hζ, rfl, hζhalf, hξret, hζret, fun θ => ⟨hexhaust θ, ?_⟩⟩
  rintro (rfl | rfl) <;> assumption

/-- Once the entire root landing fiber has at most two elements, a good loop
exists; common boundary geometry remains an independent input. -/
lemma BoettcherData.goodLoop_of_at_most_two_root_landings {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    {b : OpenPartialHomeomorph ℂ ℂ} (hb : BoettcherData c b)
    (hl : UniformRadialLanding b.symm) (h : RepellingData c Ψ R)
    (ht : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {w : ℂ | w.re < -R}) (𝓝 z))
    (hf : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hroot : ¬ IsPreconnected (filledSet c \ {z}))
    (hcard : ∀ ξ ζ θ : Circle,
      externalLanding b.symm ξ = z → externalLanding b.symm ζ = z →
      externalLanding b.symm θ = z → ξ = ζ ∨ ξ = θ ∨ ζ = θ) :
    ∃ σ : C(unitInterval, ℂ), GoodLoop c Ψ R σ := by
  obtain ⟨ξ, ζ, hne, hξ, -, he, -, hfix, -, -⟩ :=
    hb.root_pair_of_at_most_two hl h ht hf hd hd2 hroot hcard
  obtain ⟨η, σ, -, -, -, -, hσ, -, -⟩ :=
    loop_components_of_periodic_access_with_tail h ht hf hd hd2
      (hb.externalRay_access hl hξ hfix) (hb.externalRay_escaping ξ)
      (hb.externalRay_disjoint_half (he.symm ▸ hne))
  exact ⟨σ, hσ⟩

end Submission.Obl.root_characteristic_loop_common_access
