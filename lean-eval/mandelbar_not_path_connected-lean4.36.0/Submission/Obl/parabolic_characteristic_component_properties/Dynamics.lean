import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties.Parabolic

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.parabolic_characteristic_component_properties

lemma isOpenMap_tantibar (c : ℂ) : IsOpenMap (Tantibar c) := by
  have hq : Differentiable ℂ (fun w : ℂ => w ^ 2 + c) :=
    (differentiable_id.pow 2).add_const c
  have hopen : IsOpenMap (fun w : ℂ => w ^ 2 + c) := by
    rcases (show AnalyticOnNhd ℂ (fun w : ℂ => w ^ 2 + c) univ from
      fun w _ => hq.analyticAt w).is_constant_or_isOpenMap with ⟨v, hv⟩ | h
    · have hz := hv 0
      have ho := hv 1
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, one_pow] at hz ho
      have : (1 : ℂ) = 0 := by linear_combination ho - hz
      exact (one_ne_zero this).elim
    · exact h
  exact hopen.comp Complex.conjCLE.toHomeomorph.isOpenMap

lemma isOpenMap_iterate {F : ℂ → ℂ} (ho : IsOpenMap F) (n : ℕ) : IsOpenMap (F^[n]) := by
  induction n with
  | zero => exact fun _ hs => by simpa using hs
  | succ n ih => rw [Function.iterate_succ']; exact ho.comp ih

lemma mapsTo_basin_of_commute {F T : ℂ → ℂ} {z : ℂ}
    (hT : Continuous T) (hc : Function.Commute T F) (hz : T z = z) :
    MapsTo T (basin F z) (basin F z) := by
  intro w hw
  have hh := (hT.tendsto z).comp hw
  rw [hz] at hh
  exact hh.congr fun n => (hc.iterate_right n) w

lemma mapsTo_interior_of_mapsTo {F : ℂ → ℂ} {S : Set ℂ}
    (ho : IsOpenMap F) (hm : MapsTo F S S) : MapsTo F (interior S) (interior S) := by
  intro w hw
  exact (interior_maximal (image_subset_iff.mpr fun v hv => hm (interior_subset hv))
    (ho _ isOpen_interior)) (mem_image_of_mem F hw)

lemma mapsTo_component {F : ℂ → ℂ} {S : Set ℂ} {a : ℂ}
    (hF : Continuous F) (hm : MapsTo F S S) (ha : a ∈ S)
    (hFa : F a ∈ connectedComponentIn S a) :
    MapsTo F (connectedComponentIn S a) (connectedComponentIn S a) := by
  have hsub : F '' connectedComponentIn S a ⊆ connectedComponentIn S (F a) :=
    (isPreconnected_connectedComponentIn.image F hF.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem F (mem_connectedComponentIn ha))
      (by rintro _ ⟨v, hv, rfl⟩; exact hm (connectedComponentIn_subset _ _ hv))
  rw [← connectedComponentIn_eq hFa] at hsub
  exact mapsTo_iff_image_subset.mpr hsub

lemma firstReturn_mapsTo_component {c z a : ℂ} {P : Set ℂ}
    (hfix : (Tantibar c)^[5] z = z)
    (hPc : IsPreconnected P) (hPa : a ∈ P)
    (hPS : P ⊆ interior (basin (returnMap c) z)) (hPm : MapsTo ((Tantibar c)^[5]) P P) :
    MapsTo ((Tantibar c)^[5]) (connectedComponentIn (interior (basin (returnMap c) z)) a)
      (connectedComponentIn (interior (basin (returnMap c) z)) a) := by
  have hsub := hPc.subset_connectedComponentIn hPa hPS
  apply mapsTo_component ((continuous_tantibar c).iterate 5) ?_ (hPS hPa) (hsub (hPm hPa))
  exact mapsTo_interior_of_mapsTo (isOpenMap_iterate (isOpenMap_tantibar c) 5)
    (mapsTo_basin_of_commute ((continuous_tantibar c).iterate 5)
      (Commute.iterate_iterate_self (Tantibar c) 5 10) hfix)

lemma critical_of_iterate {F : ℂ → ℂ} (hF : Differentiable ℂ F) (n : ℕ) (w : ℂ)
    (hz : deriv (F^[n]) w = 0) : ∃ k < n, deriv F (F^[k] w) = 0 := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
      rw [Function.iterate_succ', deriv_comp w (hF _) ((hF.iterate n) w)] at hz
      rcases mul_eq_zero.mp hz with h | h
      · exact ⟨n, Nat.lt_succ_self n, h⟩
      · obtain ⟨k, hk, hk0⟩ := ih h
        exact ⟨k, hk.trans (Nat.lt_succ_self n), hk0⟩

lemma critical_returnMap_hits_zero {c w : ℂ} (hw : deriv (returnMap c) w = 0) :
    ∃ j < 10, (Tantibar c)^[j] w = 0 := by
  let q := Submission.Seed.Mandelbar.secondIterate c
  have hf : returnMap c = (fun v => q.eval v)^[5] := by
    exact Submission.Seed.Mandelbar.iterate_two_mul c 5
  rw [hf] at hw
  obtain ⟨k, hk, hk0⟩ := critical_of_iterate (Polynomial.differentiable q) 5 w hw
  let u := (fun v => q.eval v)^[k] w
  have hu : u = (Tantibar c)^[2 * k] w := by
    rw [Submission.Seed.Mandelbar.iterate_two_mul]
  have hc : u = 0 ∨ u ^ 2 + conj c = 0 := by
    change deriv (fun v => q.eval v) u = 0 at hk0
    rw [Polynomial.deriv, Submission.Seed.Mandelbar.derivative_secondIterate] at hk0
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_pow, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using hk0
  rcases hc with h | h
  · exact ⟨2 * k, by omega, hu ▸ h⟩
  · refine ⟨2 * k + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply', ← hu]
    apply (starRingEnd ℂ).injective
    simpa only [Tantibar, map_add, map_pow, Complex.conj_conj, map_zero] using h

lemma short_period_multiple_five {f : ℂ → ℂ} {z : ℂ}
    (hf : f^[5] z = z) (hper : ∀ n : ℕ, 0 < n → n < 5 → f^[n] z ≠ z)
    {k : ℕ} (hk0 : 0 < k) (hk10 : k ≤ 10) (hk : f^[k] z = z) : k = 5 ∨ k = 10 := by
  by_cases hsmall : k < 5
  · exact (hper k hk0 hsmall hk).elim
  by_cases heq : k = 5
  · exact Or.inl heq
  by_cases hten : k = 10
  · exact Or.inr hten
  exfalso
  apply hper (k - 5) (by omega) (by omega)
  calc
    f^[k - 5] z = f^[k - 5] (f^[5] z) := by rw [hf]
    _ = f^[k] z := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    _ = z := hk

end Submission.Obl.parabolic_characteristic_component_properties
