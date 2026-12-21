import Submission.Obl.k4_scalar_guarded_tangent_obstruction.Accessors

namespace Submission.Obl.k4_scalar_guarded_tangent_obstruction

theorem ChartData.relax_false {p : RawData} {B k T n : ℕ}
    {r r' b h h' ε ε' : ℝ}
    {γ : Fin n → Fin (p.1 k)} {j : Fin n → Fin (2 ^ T)}
    {A : Fin n → Set Coeff} {C : Fin n → Set Incidence}
    {u v J : Fin n → ℝ} {P : Fin n → MvPolynomial (Fin 2) ℝ}
    {Λ : Fin (p.1 k) → ((Fin 2 → ℝ) × ℤ) → Finset (Fin n)}
    (hN : 1 ≤ p.N k) (hr : r' ≤ r) (hh : h ≤ h') (hε : ε ≤ ε')
    (hc : ChartData p B r b h ε false k T n γ j A C u v J P Λ) :
    ChartData p B r' b h' ε' false k T n γ j A C u v J P Λ := by
  obtain ⟨hT, hn, hmeas, hdisj, hsubset, hcharts, hcard, hmlist, hknown, hmass⟩ := hc
  have hεpow := Real.rpow_le_rpow_of_exponent_le hN hε
  have hrpow := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hr)
  have hNpos : 0 < p.N k := lt_of_lt_of_le zero_lt_one hN
  refine ⟨hT.trans (Real.rpow_le_rpow_of_exponent_le hN hh), hn, hmeas, hdisj,
    hsubset, ?_, ?_, hmlist, hknown, ?_⟩
  · intro i
    obtain ⟨hmpos, hJpos, hJinv, hJub, huv, hdeg, hcoeff, hcoord,
      hFA, hFC, happrox, hfloor⟩ := hcharts i
    refine ⟨hmpos, hJpos, hJinv,
      hJub.trans (div_le_div_of_nonneg_right hεpow (by positivity)),
      huv.trans hεpow, hdeg, hcoeff, ?_, hFA, hFC, ?_, ?_⟩
    · intro l hl
      exact ⟨(hcoord l hl).1, fun e => ((hcoord l hl).2 e).trans hεpow⟩
    · intro l hl t ht
      obtain ⟨hy, hx⟩ := happrox l hl t ht
      refine ⟨hy.trans (mul_le_mul_of_nonneg_right hεpow hJpos.le), hx.trans ?_⟩
      exact mul_le_mul hεpow hrpow (Real.rpow_nonneg hNpos.le _)
        (Real.rpow_nonneg hNpos.le _)
    · intro hfalse
      cases hfalse
  · intro a z
    exact (hcard a z).trans hεpow
  · exact (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hε))).trans hmass

theorem Chart.relax_false {p : RawData} {B k : ℕ} {r r' b h h' ε ε' : ℝ}
    (hN : 1 ≤ p.N k) (hr : r' ≤ r) (hh : h ≤ h') (hε : ε ≤ ε')
    (hc : Chart p B r b h ε false k) : Chart p B r' b h' ε' false k := by
  obtain ⟨T, n, γ, j, A, C, u, v, J, P, Λ, hc⟩ := hc
  exact ⟨T, n, γ, j, A, C, u, v, J, P, Λ, ChartData.relax_false hN hr hh hε hc⟩

end Submission.Obl.k4_scalar_guarded_tangent_obstruction
