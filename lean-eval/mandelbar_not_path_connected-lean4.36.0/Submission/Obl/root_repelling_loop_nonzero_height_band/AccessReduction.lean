import Submission.Port.RealIrreducible
import Submission.Obl.root_repelling_loop_nonzero_height_band.TranslatedCurves

-- v4.36 port: noncomputable section
noncomputable section


open Set Complex
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_repelling_loop_nonzero_height_band

/-- A point accessible by a curve whose other points lie in the given set. -/
def AccessibleFrom (U : Set ℂ) (p : ℂ) : Prop :=
  ∃ γ : C(unitInterval, ℂ), γ 0 = p ∧ ∀ s, s ≠ 0 → γ s ∈ U

/-- An access into an open connected set can be continued to any chosen
point of that set. This supplies the closed endpoint of a height band. -/
theorem accessibleFrom_to_point {U : Set ℂ} {p q : ℂ}
    (hU : IsOpen U) (hUc : IsConnected U) (hp : AccessibleFrom U p) (hq : q ∈ U) :
    ∃ γ : C(unitInterval, ℂ), γ 0 = p ∧ γ 1 = q ∧
      ∀ s, s ≠ 0 → γ s ∈ U := by
  obtain ⟨γ, hγ0, hγU⟩ := hp
  have hγ1 : γ 1 ∈ U := hγU 1 (by norm_num)
  obtain ⟨δ, hδU⟩ := (hU.isConnected_iff_isPathConnected.mp hUc).joinedIn
    (γ 1) hγ1 q hq
  let γ₀ : Path p (γ 1) :=
    { toContinuousMap := γ, source' := hγ0, target' := rfl }
  refine ⟨(γ₀.trans δ).toContinuousMap, (γ₀.trans δ).source,
    (γ₀.trans δ).target, ?_⟩
  intro s hs
  change (γ₀.trans δ) s ∈ U
  rw [Path.trans_apply]
  split_ifs with h
  · apply hγU
    intro hzero
    apply hs
    apply Subtype.ext
    have hz := congrArg (fun t : unitInterval => (t : ℝ)) hzero
    change 2 * (s : ℝ) = 0 at hz
    change (s : ℝ) = 0
    linarith
  · exact hδU _

/-- Opposite endpoint heights need not be given in increasing order. -/
theorem nonzero_height_band_of_opposite_curves {c : ℂ} {Ψ : ℂ → ℂ} {R a : ℝ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hhalf : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (γ₁ γ₂ : C(unitInterval, ℂ))
    (hescape₁ : ∀ s, s ≠ 0 → TranslatedEscape c Ψ R (γ₁ s))
    (hescape₂ : ∀ s, s ≠ 0 → TranslatedEscape c Ψ R (γ₂ s))
    (hstart : (γ₁ 0).im = (γ₂ 0).im)
    (hend₁ : (γ₁ 1).im = a) (hend₂ : (γ₂ 1).im = -a)
    {t : ℝ} (ht : |t| ≤ |a|) (hne : t ≠ 0) : EscapingHeight c Ψ R t := by
  by_cases ha : 0 ≤ a
  · exact nonzero_height_band_of_translated_curves hd hhalf γ₂ γ₁ hescape₂ hescape₁
      rfl hstart hend₂ hend₁ (by simpa only [abs_of_nonneg ha] using ht) hne
  · have ha' : a ≤ 0 := (lt_of_not_ge ha).le
    exact nonzero_height_band_of_translated_curves hd hhalf γ₁ γ₂ hescape₁ hescape₂
      hstart rfl (by simpa only [neg_neg] using hend₁) hend₂
      (by simpa only [abs_of_nonpos ha'] using ht) hne

/-- Once two escaping components have a common accessible point, their
chosen opposite-height representatives determine the whole nonzero band. -/
theorem nonzero_height_band_of_common_access
    {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ} {U V : Set ℂ} {p u : ℂ}
    (hd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hhalf : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hU : IsOpen U) (hUc : IsConnected U)
    (hV : IsOpen V) (hVc : IsConnected V)
    (hUesc : ∀ ξ ∈ U, TranslatedEscape c Ψ R ξ)
    (hVesc : ∀ ξ ∈ V, TranslatedEscape c Ψ R ξ)
    (hpU : AccessibleFrom U p) (hpV : AccessibleFrom V p)
    (hu : u ∈ U) (hv : starRingEnd ℂ u + 1 / 2 ∈ V)
    {t : ℝ} (ht : |t| ≤ |u.im|) (hne : t ≠ 0) : EscapingHeight c Ψ R t := by
  obtain ⟨γ₁, hγ₁0, hγ₁1, hγ₁U⟩ := accessibleFrom_to_point hU hUc hpU hu
  obtain ⟨γ₂, hγ₂0, hγ₂1, hγ₂V⟩ := accessibleFrom_to_point hV hVc hpV hv
  apply nonzero_height_band_of_opposite_curves hd hhalf γ₁ γ₂
    (fun s hs => hUesc _ (hγ₁U s hs))
    (fun s hs => hVesc _ (hγ₂V s hs)) (a := u.im) ?_ ?_ ?_ ht hne
  · rw [hγ₁0, hγ₂0]
  · rw [hγ₁1]
  · simp [hγ₂1]

end Submission.Obl.root_repelling_loop_nonzero_height_band
