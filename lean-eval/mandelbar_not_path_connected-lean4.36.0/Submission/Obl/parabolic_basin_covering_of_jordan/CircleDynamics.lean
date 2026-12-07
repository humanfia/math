import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_covering_of_jordan.CircleLift

open Set Filter Topology Function

namespace Submission.Obl.parabolic_basin_covering_of_jordan

/-- A nonstationary arc at a fixed point covers the whole invariant Jordan curve
if convergent boundary orbits always land. -/
lemma jordan_arc_covers_of_landing {F : ℂ → ℂ} {γ : Circle → ℂ}
    (hF : Continuous F) (hγ : Continuous γ) (hi : Injective γ)
    (hm : MapsTo F (range γ) (range γ))
    (hloc : ∀ w ∈ range γ, ∃ s ∈ 𝓝 w, InjOn F s)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ≤ Real.pi) (ht₁ : t₀ < t₁)
    (hfix : F (γ (Circle.exp t₀)) = γ (Circle.exp t₀))
    (hnon : F^[2] (γ (Circle.exp t₁)) ≠ γ (Circle.exp t₁))
    (hland : ∀ a : ℂ,
      Tendsto (fun n : ℕ => (F^[2])^[n] (γ (Circle.exp t₁))) atTop (𝓝 a) →
      ∃ N : ℕ, (F^[2])^[N] (γ (Circle.exp t₁)) = a) :
    ∀ x ∈ range γ, ∃ n : ℕ, ∃ y ∈ (γ ∘ Circle.exp) '' Icc t₀ t₁, F^[n] y = x := by
  obtain ⟨f, hf, hf0, hsemi, hmono⟩ := jordan_real_lift hF hγ hi hm hfix hloc
  let P : ℝ → ℂ := γ ∘ Circle.exp
  let g : ℝ → ℝ := f^[2]
  have hg : Continuous g := hf.iterate 2
  have hg0 : g t₀ = t₀ := (show IsFixedPt f t₀ from hf0).iterate 2
  have hsg : Semiconj P g (F^[2]) := hsemi.iterate_right 2
  have hgnon : g t₁ ≠ t₁ := by
    intro he
    apply hnon
    change F^[2] (P t₁) = P t₁
    rw [← hsg t₁, he]
  have hP : Continuous P := hγ.comp Circle.exp.continuous
  intro x hx
  by_contra hmissing
  push Not at hmissing
  obtain ⟨v, hv⟩ := hx
  let T : ℝ := Complex.arg (v : ℂ) + 2 * Real.pi
  have hT : t₀ < T := by
    dsimp [T]
    linarith [Complex.neg_pi_lt_arg (v : ℂ)]
  have hPT : P T = x := by
    dsimp [P, T]
    rw [Circle.exp_add_two_pi, Circle.exp_arg, hv]
  have hupper : ∀ n : ℕ, g^[n] t₁ < T := by
    intro n
    by_contra! hn
    have hf0n : g^[n] t₀ = t₀ := (show IsFixedPt g t₀ from hg0).iterate n
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc ht₁.le (hg.iterate n).continuousOn
      (show T ∈ Icc (g^[n] t₀) (g^[n] t₁) by rw [hf0n]; exact ⟨hT.le, hn⟩)
    apply hmissing (2 * n) (P r) (mem_image_of_mem P hr)
    rw [iterate_mul, ← hsg.iterate_right n r, hre, hPT]
  have hlower : ∀ n : ℕ, t₀ < g^[n] t₁ := by
    intro n
    have hh := hmono.iterate n ht₁
    change g^[n] t₀ < g^[n] t₁ at hh
    rwa [(show IsFixedPt g t₀ from hg0).iterate n] at hh
  have hconverges : ∃ a : ℝ, Tendsto (fun n : ℕ => g^[n] t₁) atTop (𝓝 a) := by
    rcases lt_or_gt_of_ne hgnon with hlt | hgt
    · refine ⟨_, tendsto_atTop_ciInf
        (hmono.strictAnti_iterate_of_map_lt hlt).antitone ⟨t₀, ?_⟩⟩
      rintro _ ⟨n, rfl⟩
      exact (hlower n).le
    · refine ⟨_, tendsto_atTop_ciSup
        (hmono.strictMono_iterate_of_lt_map hgt).monotone ⟨T, ?_⟩⟩
      rintro _ ⟨n, rfl⟩
      exact (hupper n).le
  obtain ⟨a, ha⟩ := hconverges
  have hconv : Tendsto (fun n : ℕ => (F^[2])^[n] (P t₁)) atTop (𝓝 (P a)) := by
    convert (hP.tendsto a).comp ha using 1
    ext n
    exact (hsg.iterate_right n t₁).symm
  have hPloc : ∃ s ∈ 𝓝 a, InjOn P s := by
    obtain ⟨s, hs, hsi⟩ := circle_exp_locally_injective a
    exact ⟨s, hs, hi.injOn.comp hsi (mapsTo_univ _ _)⟩
  exact hgnon (lifted_convergent_orbit_is_fixed hg hmono.injective hsg ha hPloc
    (hland (P a) hconv))

end Submission.Obl.parabolic_basin_covering_of_jordan
