import Submission.Obl.br3_ren_wang.CertifiedMenuPower
import Submission.Obl.br3_ren_wang.WeightedChart.ScalarSchemeMatch

/-! The complete finite scalar menu supplies literal source certificates. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.FiniteSourceMenu

open ControlledWindowInformation

theorem certified_chain_scheme_of_finS2 {s d γ e ε lo hi : ℝ}
    {ψ rate : ℝ → ℝ} {H : ℕ} {h f : ℕ → ℝ} (he : 0 < e)
    (hS : Narrow.Scalar.FinS2 s d γ e ψ H h f) :
    CertifiedChainScheme ψ rate e ε lo hi s γ ((d + s) / 2 - γ) H h f := by
  obtain ⟨a, b, i, k, hel, _hks, hki, hi1, hab, hbH, hprefix, hgain⟩ := hS
  have hg : 0 < (k : ℝ) * e := he.trans_le hel
  have hnonneg := mul_nonneg hg.le (Nat.cast_nonneg H)
  have habNat : a ≤ b := by
    have hh : (a : ℝ) ≤ b := by linarith only [hab, hnonneg]
    exact_mod_cast hh
  refine ⟨k * e, hel, Or.inl ⟨i * e, a, b, hki, hi1, habNat, hbH, hprefix, ?_⟩⟩
  intro oP oQ p q u v hopq hoqa hap hpq hqb hbu huv hvH
  have hh := hgain oP oQ p q u v ⟨hopq, hoqa, hap, hpq, hqb, hbu, huv, hvH⟩
  exact hh

theorem certified_chain_scheme_of_finB {s d γ e eB ε lo hi : ℝ}
    {ψ : ℝ → ℝ} {H : ℕ} {h f : ℕ → ℝ}
    (hB : Narrow.Scalar.FinB s d γ e eB ε lo hi H h) :
    CertifiedChainScheme ψ (fun v => (v + s) / 2 - γ + eB)
      e ε lo hi s γ ((d + s) / 2 - γ) H h f := by
  obtain ⟨a, b, D, hab, hbH, hlength, _htail, hDlo, hDhi, hD, hchord, hgain⟩ := hB
  refine ⟨e, le_rfl, Or.inr ⟨D, a, b, hab, hbH.le, hlength, hD, ⟨hDlo, hDhi⟩, ?_, ?_⟩⟩
  · intro j haj hjb
    have hh := hchord (j - a) (by omega)
    have hja : a + (j - a) = j := by omega
    simpa only [hja, Nat.cast_sub haj] using hh
  · intro oP oQ u v hopq hoqa hbu huv hvH
    exact hgain oP oQ u v hopq hoqa hbu huv hvH

/-- Every branch of the checked finite selector feeds the complete
actual-source menu, with the same point and pencil arrays and allowance. -/
theorem certified_menu_scheme_of_finMenu {s d γ e eB ε lo hi : ℝ}
    {ψ : ℝ → ℝ} {H : ℕ} {h f : ℕ → ℝ} (hs : 0 < s) (he : 0 < e)
    (hMenu : Narrow.Scalar.FinMenu s d γ e ψ eB ε lo hi H h f) :
    CertifiedMenuScheme ψ (fun v => (v + s) / 2 - γ + eB)
      e ε lo hi s γ ((d + s) / 2 - γ) H h f := by
  rcases hMenu with hTube | hFull | hB
  · exact Or.inl (WeightedChart.certifiedTubeScheme_of_finS1 hs he hTube)
  · exact Or.inr (certified_chain_scheme_of_finS2 he hFull)
  · exact Or.inr (certified_chain_scheme_of_finB hB)

end Submission.Obl.br3_ren_wang.FiniteSourceMenu
