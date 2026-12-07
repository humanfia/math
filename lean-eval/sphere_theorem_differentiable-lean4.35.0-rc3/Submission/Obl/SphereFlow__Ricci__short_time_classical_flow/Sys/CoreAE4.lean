import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreADefs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1a
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreAE1b

/-!
# Group E4 — Euclidean interpolation and local Sobolev bound

`d`-dimensional version of o071's `An/CoreAE4.lean`.

* `interp_euclid`: `‖u‖²_{H^k} ≲ ‖u‖_{L²} ‖u‖_{H^{2k}}`, by integrating by parts word by word
  and the Cauchy–Schwarz inequality (same statement as in o071, for every `d`).
* `sobolev_local`: `H^{j+d} ⊂ C^j` for functions supported in a fixed compact set, from the
  black box `sobolevNd` and the Cauchy–Schwarz inequality on the compact set. In dimension `d`
  the embedding costs `d` derivatives (o071: `H^{j+2} ⊂ C^j`) and needs `0 < d`; the new form is

  ```
  theorem sobolev_local (hd : 0 < d) (j : ℕ) {K : Set (Rn d)} (hK : IsCompact K) :
      ∃ C : ℝ, ∀ u : Rn d → ℝ, SC u → tsupport u ⊆ K → ∀ z,
        ‖iteratedFDeriv ℝ j u z‖ ≤ C * Real.sqrt (Nm (j + d) u)
  ```

  (the constant is `√(d ^ j · d ^ j · vol K)`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}
namespace CA

/-! ### Auxiliary lemmas -/

/-- The Cauchy–Schwarz inequality for real functions on `Rn d`. -/
lemma e4_cs {f g : Rn d → ℝ} (hf : Integrable (fun z => f z ^ 2))
    (hg : Integrable (fun z => g z ^ 2)) (hfg : Integrable (fun z => f z * g z)) :
    |∫ z, f z * g z| ≤ Real.sqrt (∫ z, f z ^ 2) * Real.sqrt (∫ z, g z ^ 2) := by
  have hA : 0 ≤ ∫ z, f z ^ 2 := MeasureTheory.integral_nonneg (fun z => sq_nonneg _)
  have key : ∀ t : ℝ, 0 ≤ (∫ z, f z ^ 2) * (t * t) + (2 * ∫ z, f z * g z) * t +
      ∫ z, g z ^ 2 := by
    intro t
    have h1 : ∫ z, (t * f z + g z) ^ 2 =
        (∫ z, f z ^ 2) * (t * t) + (2 * ∫ z, f z * g z) * t + ∫ z, g z ^ 2 := by
      have hpt : ∀ z, (t * f z + g z) ^ 2 =
          (t * t) * f z ^ 2 + (2 * t) * (f z * g z) + g z ^ 2 := by
        intro z; ring
      simp_rw [hpt]
      have i1 : Integrable (fun z => (t * t) * f z ^ 2) := hf.const_mul _
      have i2 : Integrable (fun z => (2 * t) * (f z * g z)) := hfg.const_mul _
      have i12 : Integrable (fun z => (t * t) * f z ^ 2 + (2 * t) * (f z * g z)) := i1.add i2
      rw [MeasureTheory.integral_add i12 hg, MeasureTheory.integral_add i1 i2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      ring
    rw [← h1]
    exact MeasureTheory.integral_nonneg (fun z => sq_nonneg _)
  have hd := discrim_le_zero key
  unfold discrim at hd
  have hI : (∫ z, f z * g z) ^ 2 ≤ (∫ z, f z ^ 2) * ∫ z, g z ^ 2 := by nlinarith
  rw [← Real.sqrt_mul hA]
  exact Real.abs_le_sqrt hI

/-- `pd` of a word starting with `k`, for a smooth function. -/
lemma e4_pd_cons {n : ℕ} (k : Fin d) (β : Fin n → Fin d) {g : Rn d → ℝ}
    (hg : ContDiff ℝ ∞ g) :
    pd (Fin.cons k β : Fin (n + 1) → Fin d) g = dk k (pd β g) :=
  funext fun z => pd_cons_on k β isOpen_univ hg.contDiffOn (mem_univ z)

/-- Moving all derivatives of the left factor to the right factor by integration by parts. -/
lemma e4_ibp {u : Rn d → ℝ} (hu : SC u) (n : ℕ) :
    ∀ (N : ℕ) (β : Fin n → Fin d) (m : ℕ) (δ : Fin m → Fin d), n + m = N →
      ∃ γ : Fin N → Fin d, ∫ z, pd β u z * pd δ u z = (-1) ^ n * ∫ z, u z * pd γ u z := by
  induction n with
  | zero =>
    intro N β m δ hmN
    obtain rfl : m = N := by omega
    refine ⟨δ, ?_⟩
    simp only [pd_zero, pow_zero, one_mul]
  | succ n ih =>
    intro N β m δ hmN
    obtain ⟨k, β', rfl⟩ : ∃ k β', β = (Fin.cons k β' : Fin (n + 1) → Fin d) :=
      ⟨β 0, Fin.tail β, (Fin.cons_self_tail β).symm⟩
    obtain ⟨γ, hγ⟩ := ih N β' (m + 1) (Fin.cons k δ) (by omega)
    refine ⟨γ, ?_⟩
    have hβ' : SC (pd β' u) := hu.pd β'
    have hδ : SC (pd δ u) := hu.pd δ
    have hibp : ∫ z, pd β' u z * fderiv ℝ (pd δ u) z (eb k) =
        -∫ z, fderiv ℝ (pd β' u) z (eb k) * pd δ u z :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        ((hβ'.dk k).mul_right hδ.1).integrable
        (hβ'.mul_right (hδ.dk k).1).integrable
        (hβ'.mul_right hδ.1).integrable
        (fun x _ => (hβ'.1.differentiable (by simp)).differentiableAt)
        (fun x _ => (hδ.1.differentiable (by simp)).differentiableAt)
    have h2 : ∫ z, dk k (pd β' u) z * pd δ u z =
        -∫ z, pd β' u z * pd (Fin.cons k δ : Fin (m + 1) → Fin d) u z := by
      rw [e4_pd_cons k δ hu.1]
      unfold dk
      linarith
    rw [e4_pd_cons k β' hu.1, h2, hγ]
    ring

/-- The `L²` norm of a derivative of order `r ≤ k` is controlled by interpolation. -/
lemma e4_word_sq_le {u : Rn d → ℝ} (hu : SC u) {k r : ℕ} (hr : r ≤ k) (β : Fin r → Fin d) :
    ∫ z, (pd β u z) ^ 2 ≤ Real.sqrt (Nm 0 u) * Real.sqrt (Nm (2 * k) u) := by
  obtain ⟨γ, hγ⟩ := e4_ibp hu r (2 * r) β r β (by omega)
  have h1 : ∫ z, (pd β u z) ^ 2 = (-1) ^ r * ∫ z, u z * pd γ u z := by
    rw [← hγ]
    congr 1
    funext z
    ring
  have hcs := e4_cs (f := u) (g := pd γ u) hu.sq_integrable (hu.pd γ).sq_integrable
    (hu.mul_right (hu.pd γ).1).integrable
  have h2 : ∫ z, (pd γ u z) ^ 2 ≤ Nm (2 * k) u := integral_pd_sq_le_Nm (by omega) γ hu
  rw [h1]
  calc (-1) ^ r * ∫ z, u z * pd γ u z ≤ |(-1) ^ r * ∫ z, u z * pd γ u z| := le_abs_self _
    _ = |∫ z, u z * pd γ u z| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ Real.sqrt (∫ z, u z ^ 2) * Real.sqrt (∫ z, (pd γ u z) ^ 2) := hcs
    _ ≤ Real.sqrt (Nm 0 u) * Real.sqrt (Nm (2 * k) u) := by
      rw [← Nm_zero_eq]
      gcongr

/-- A partial derivative (along a word of length `m`) of a partial derivative (along a word of
length `n`) of a smooth function is a partial derivative of order `m + n`. -/
lemma e4_pd_pd {u : Rn d → ℝ} (hu : ContDiff ℝ ∞ u) {n : ℕ} (β : Fin n → Fin d) (m : ℕ) :
    ∀ α : Fin m → Fin d, ∃ (r : ℕ) (γ : Fin r → Fin d), r = m + n ∧ pd α (pd β u) = pd γ u := by
  induction m with
  | zero =>
    intro α
    exact ⟨n, β, by omega, funext fun y => pd_zero α _ y⟩
  | succ m ih =>
    intro α
    obtain ⟨k, α', rfl⟩ : ∃ k α', α = (Fin.cons k α' : Fin (m + 1) → Fin d) :=
      ⟨α 0, Fin.tail α, (Fin.cons_self_tail α).symm⟩
    obtain ⟨r, γ, hr, hγ⟩ := ih α'
    refine ⟨r + 1, Fin.cons k γ, by omega, ?_⟩
    rw [e4_pd_cons k α' (pd_contDiff β hu), hγ, e4_pd_cons k γ hu]

/-- The mixed derivative `∂₀ ⋯ ∂_{d-1}` of `pd β u` is a partial derivative of `u` of order
`d + n`. -/
lemma e4_mixed {n : ℕ} (β : Fin n → Fin d) {u : Rn d → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∃ (r : ℕ) (γ : Fin r → Fin d), r = d + n ∧
      ∀ y, iteratedFDeriv ℝ d (pd β u) y (fun m => eb m) = pd γ u y := by
  obtain ⟨r, γ, hr, hγ⟩ := e4_pd_pd hu β d (fun m => m)
  exact ⟨r, γ, hr, fun y => congrFun hγ y⟩

/-- On a compact set, `∫ |F| ≤ √(vol K) ‖F‖_{L²}`. -/
lemma e4_int_abs_le {K : Set (Rn d)} (hK : IsCompact K) {F : Rn d → ℝ} (hF : SC F)
    (hFK : ∀ y, y ∉ K → F y = 0) :
    ∫ y, |F y| ≤ Real.sqrt (volume.real K) * Real.sqrt (∫ y, (F y) ^ 2) := by
  have hKm : MeasurableSet K := hK.measurableSet
  have hfg : ∀ y, K.indicator (1 : Rn d → ℝ) y * |F y| = |F y| := by
    intro y
    by_cases hy : y ∈ K
    · simp [hy]
    · simp [hy, hFK y hy]
  have hf2 : ∀ y, K.indicator (1 : Rn d → ℝ) y ^ 2 = K.indicator (1 : Rn d → ℝ) y := by
    intro y
    by_cases hy : y ∈ K <;> simp [hy]
  have hfint : Integrable (K.indicator (1 : Rn d → ℝ)) :=
    (integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator hKm
  have hcs := e4_cs (f := K.indicator (1 : Rn d → ℝ)) (g := fun y => |F y|)
    (by simp_rw [hf2]; exact hfint) (by simp_rw [sq_abs]; exact hF.sq_integrable)
    (by simp_rw [hfg]; exact hF.integrable.abs)
  simp_rw [hfg, hf2, sq_abs] at hcs
  rw [integral_indicator_one hKm] at hcs
  exact le_trans (le_abs_self _) hcs

/-- The pointwise bound of one partial derivative of order `j`. -/
lemma e4_sob_word (hd : 0 < d) {K : Set (Rn d)} (hK : IsCompact K) {u : Rn d → ℝ} (hu : SC u)
    (hsupp : tsupport u ⊆ K) {j : ℕ} (β : Fin j → Fin d) (z : Rn d) :
    (pd β u z) ^ 2 ≤ volume.real K * Nm (j + d) u := by
  have hh : SC (pd β u) := hu.pd β
  obtain ⟨r, γ, hr, hγ⟩ := e4_mixed β hu.1
  have h1 : |pd β u z| ≤ ∫ y, |pd γ u y| := by
    have := sobolevNd hd (pd β u) (contDiff_infty.1 hh.1 d) hh.2 z
    simpa only [hγ] using this
  have hγK : ∀ y, y ∉ K → pd γ u y = 0 := by
    intro y hy
    exact pd_eq_zero_of_eventually γ
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hsupp h)))
  have h2 := e4_int_abs_le hK (hu.pd γ) hγK
  have h3 : ∫ y, (pd γ u y) ^ 2 ≤ Nm (j + d) u := integral_pd_sq_le_Nm (by omega) γ hu
  have hV : 0 ≤ volume.real K := measureReal_nonneg
  have h4 : |pd β u z| ≤ Real.sqrt (volume.real K) * Real.sqrt (Nm (j + d) u) := by
    calc |pd β u z| ≤ ∫ y, |pd γ u y| := h1
      _ ≤ Real.sqrt (volume.real K) * Real.sqrt (∫ y, (pd γ u y) ^ 2) := h2
      _ ≤ _ := by gcongr
  calc (pd β u z) ^ 2 = |pd β u z| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (volume.real K) * Real.sqrt (Nm (j + d) u)) ^ 2 := by gcongr
    _ = volume.real K * Nm (j + d) u := by
      rw [mul_pow, Real.sq_sqrt hV, Real.sq_sqrt (Nm_nonneg _ _)]

/-! ### The two theorems -/

/-- Interpolation: `‖u‖²_{H^k} ≲ ‖u‖_{L²} ‖u‖_{H^{2k}}` for smooth compactly supported `u`. -/
theorem interp_euclid (k : ℕ) :
    ∃ C : ℝ, ∀ u : Rn d → ℝ, SC u → Nm k u ≤ C * Real.sqrt (Nm 0 u) * Real.sqrt (Nm (2 * k) u) := by
  refine ⟨∑ r ∈ Finset.range (k + 1), (Fintype.card (Fin r → Fin d) : ℝ), ?_⟩
  intro u hu
  have key : ∀ r ∈ Finset.range (k + 1), ∫ z, hs2 r u z ≤
      (Fintype.card (Fin r → Fin d) : ℝ) * (Real.sqrt (Nm 0 u) * Real.sqrt (Nm (2 * k) u)) := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    show ∫ z, ∑ β : Fin r → Fin d, (pd β u z) ^ 2 ≤ _
    rw [MeasureTheory.integral_finsetSum _ (fun β _ => (hu.pd β).sq_integrable)]
    calc ∑ β : Fin r → Fin d, ∫ z, (pd β u z) ^ 2
        ≤ ∑ _β : Fin r → Fin d, Real.sqrt (Nm 0 u) * Real.sqrt (Nm (2 * k) u) :=
          Finset.sum_le_sum (fun β _ => e4_word_sq_le hu hrk β)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc Nm k u = ∑ r ∈ Finset.range (k + 1), ∫ z, hs2 r u z := rfl
    _ ≤ ∑ r ∈ Finset.range (k + 1), (Fintype.card (Fin r → Fin d) : ℝ) *
          (Real.sqrt (Nm 0 u) * Real.sqrt (Nm (2 * k) u)) := Finset.sum_le_sum key
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

/-- Sobolev embedding `H^{j+d} ⊂ C^j` for functions supported in a fixed compact set
(o071: `H^{j+2} ⊂ C^j` in dimension `2`). -/
theorem sobolev_local (hd : 0 < d) (j : ℕ) {K : Set (Rn d)} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ u : Rn d → ℝ, SC u → tsupport u ⊆ K → ∀ z,
      ‖iteratedFDeriv ℝ j u z‖ ≤ C * Real.sqrt (Nm (j + d) u) := by
  refine ⟨Real.sqrt ((d : ℝ) ^ j * ((Fintype.card (Fin j → Fin d) : ℝ) * volume.real K)), ?_⟩
  intro u hu hsupp z
  have hN : 0 ≤ Nm (j + d) u := Nm_nonneg _ _
  have hhs : hs2 j u z ≤ (Fintype.card (Fin j → Fin d) : ℝ) * (volume.real K * Nm (j + d) u) := by
    calc hs2 j u z = ∑ β : Fin j → Fin d, (pd β u z) ^ 2 := rfl
      _ ≤ ∑ _β : Fin j → Fin d, volume.real K * Nm (j + d) u :=
          Finset.sum_le_sum (fun β _ => e4_sob_word hd hK hu hsupp β z)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn := norm_sq_le_hs2 j u z
  rw [← Real.sqrt_mul' _ hN, ← Real.sqrt_sq (norm_nonneg (iteratedFDeriv ℝ j u z))]
  apply Real.sqrt_le_sqrt
  calc ‖iteratedFDeriv ℝ j u z‖ ^ 2 ≤ (d : ℝ) ^ j * hs2 j u z := hn
    _ ≤ (d : ℝ) ^ j * ((Fintype.card (Fin j → Fin d) : ℝ) * (volume.real K * Nm (j + d) u)) := by
        gcongr
    _ = _ := by ring

end CA
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
