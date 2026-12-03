import Submission.Obl.br3_isotropic_uniform_rate_gap.StarDeficit

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport
open scoped Classical

/-- Real coordinates of a complex velocity. -/
def complexVector (v : ℂ) : Fin 2 → ℝ := ![v.re, v.im]

/-- A point fiber is narrow if one normalized velocity strip has mass above t. -/
def narrowFiber {I J : Type*} [Fintype J] (q : I → J → ℝ) (μ : I → ℝ)
    (v : J → ℂ) (δ t : ℝ) (i : I) : Prop :=
  ∃ (n : Fin 2 → ℝ) (b : ℝ), (∑ k, (n k) ^ 2) = 1 ∧
    t < ∑ j ∈ univ.filter (fun j =>
      |(∑ k, n k * complexVector (v j) k) - b| ≤ 8 * δ), q i j / μ i

/-- Choose one strip on every point fiber, recentering at a supported velocity.
This doubles the width and keeps the strip centers uniformly bounded. -/
theorem exists_strip_selection {I J : Type*} [Fintype I] [Fintype J]
    (q : I → J → ℝ) (μ : I → ℝ) (v : J → ℂ)
    (hq : ∀ i j, 0 ≤ q i j) (hrow : ∀ i, ∑ j, q i j = μ i)
    (hv : ∀ j, ‖v j‖ ≤ 2) {δ t : ℝ} (ht : 0 ≤ t) :
    ∃ R Z : I → ℂ, (∀ i, ‖R i‖ = 1) ∧ (∀ i, ‖Z i‖ ≤ 2) ∧
      t * (∑ i, if narrowFiber q μ v δ t i then μ i else 0) ≤
        ∑ i, ∑ j, if |((v j - Z i) * R i).im| ≤ 16 * δ then q i j else 0 := by
  classical
  have hμ (i : I) : 0 ≤ μ i := by rw [← hrow]; exact sum_nonneg fun j _ => hq i j
  have hcell (i : I) : ∃ R Z : ℂ, ‖R‖ = 1 ∧ ‖Z‖ ≤ 2 ∧
      t * (if narrowFiber q μ v δ t i then μ i else 0) ≤
        ∑ j, if |((v j - Z) * R).im| ≤ 16 * δ then q i j else 0 := by
    by_cases hN : narrowFiber q μ v δ t i
    · have hN' := hN
      obtain ⟨n, b, hn, hmass⟩ := hN
      have hi : μ i ≠ 0 := by
        intro hi
        simp only [hi, div_zero, sum_const_zero] at hmass
        linarith
      have hipos : 0 < μ i := lt_of_le_of_ne (hμ i) (Ne.symm hi)
      let S := univ.filter (fun j => |(∑ k, n k * complexVector (v j) k) - b| ≤ 8 * δ)
      have hmpos : 0 < ∑ j ∈ S, q i j / μ i := lt_of_le_of_lt ht hmass
      obtain ⟨j₀, hj₀, hq₀⟩ := exists_lt_of_sum_lt (s := S)
        (f := fun _ => (0 : ℝ)) (g := fun j => q i j / μ i) (by simpa using hmpos)
      have hj₀' := (mem_filter.mp hj₀).2
      let R : ℂ := ⟨n 1, n 0⟩
      have hR : ‖R‖ = 1 := by
        have hn' : (n 0) ^ 2 + (n 1) ^ 2 = 1 := by simpa only [Fin.sum_univ_two] using hn
        have hs : ‖R‖ ^ 2 = 1 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          change n 1 * n 1 + n 0 * n 0 = 1
          nlinarith only [hn']
        nlinarith only [hs, norm_nonneg R]
      have hcenter (j : J) (hj : j ∈ S) : |((v j - v j₀) * R).im| ≤ 16 * δ := by
        have hj' := (mem_filter.mp hj).2
        have heq : ((v j - v j₀) * R).im =
            (∑ k, n k * complexVector (v j) k) -
              (∑ k, n k * complexVector (v j₀) k) := by
          simp [R, complexVector, Fin.sum_univ_two, Complex.mul_im]
          ring
        rw [heq]
        calc
          _ ≤ |(∑ k, n k * complexVector (v j) k) - b| +
              |(∑ k, n k * complexVector (v j₀) k) - b| := by
            simpa only [sub_sub_sub_cancel_right] using
              abs_sub ((∑ k, n k * complexVector (v j) k) - b)
                ((∑ k, n k * complexVector (v j₀) k) - b)
          _ ≤ 16 * δ := by linarith only [hj', hj₀']
      refine ⟨R, v j₀, hR, hv j₀, ?_⟩
      rw [if_pos hN']
      calc
        t * μ i ≤ (∑ j ∈ S, q i j / μ i) * μ i :=
          mul_le_mul_of_nonneg_right hmass.le (hμ i)
        _ = ∑ j ∈ S, q i j := by
          rw [sum_mul]
          exact sum_congr rfl fun j _ => div_mul_cancel₀ _ hi
        _ ≤ ∑ j, if |((v j - v j₀) * R).im| ≤ 16 * δ then q i j else 0 := by
          rw [sum_filter]
          apply sum_le_sum
          intro j hj
          by_cases hs : j ∈ S
          · have hcen := hcenter j hs
            have hstrip := (mem_filter.mp hs).2
            simp only [if_pos hstrip, if_pos hcen]
            exact le_rfl
          · have hstrip : ¬ |(∑ k, n k * complexVector (v j) k) - b| ≤ 8 * δ := by
              intro h
              exact hs (mem_filter.mpr ⟨mem_univ _, h⟩)
            rw [if_neg hstrip]
            exact ite_nonneg (hq i j) (le_refl 0)
    · refine ⟨1, 0, norm_one, by norm_num, ?_⟩
      rw [if_neg hN, mul_zero]
      exact sum_nonneg fun j _ => ite_nonneg (hq i j) (le_refl 0)
  choose R Z hR hZ hmass using hcell
  refine ⟨R, Z, hR, hZ, ?_⟩
  rw [mul_sum]
  exact sum_le_sum fun i _ => hmass i

/-- Quantitative strip extraction in a finite point--velocity law, with an
entropy deficit rather than any regularity assumption on the time profile. -/
theorem star_strip_mass {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (q : I → J → ℝ) (μ : I → ℝ) (Q : I → Fin 3 → ℤ) (hQ : Function.Injective Q)
    (v : J → ℂ) (hv : ∀ j, ‖v j‖ ≤ 2)
    (hq : ∀ i j, 0 ≤ q i j) (hrow : ∀ i, ∑ j, q i j = μ i) (hprob : ∑ i, μ i = 1)
    {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t)
    (L Δ E : ℝ) (hL : 0 ≤ L)
    (hcap : ∀ js, 0 < fiberMass (Function.uncurry (replicaLaw q μ 3)) Prod.snd js →
      Obs.ent (Obs.condLaw (Function.uncurry (replicaLaw q μ 3)) Prod.snd js)
        (fun iv => Q iv.1) ≤ L)
    (hproj : Obs.condEnt (Function.uncurry q)
      (fun iv => singleIntercept (complexVector (v iv.2)) (Q iv.1)) Prod.snd ≤
        massEntropy μ - Δ + E) :
    ∃ R Z : I → ℂ, (∀ i, ‖R i‖ = 1) ∧ (∀ i, ‖Z i‖ ≤ 2) ∧
      t * (3 * Δ - massEntropy μ - 6 * tableInformation q - 3 * E -
        (6 * Real.log (84 / δ ^ 2) + 3 * Real.log 441) - 4 * L * t) ≤
        2 * L * (∑ i, ∑ j,
          if |((v j - Z i) * R i).im| ≤ 16 * δ then q i j else 0) := by
  classical
  have hvcoord (j : J) (k : Fin 2) : |complexVector (v j) k| ≤ 2 := by
    fin_cases k
    · exact (Complex.abs_re_le_norm (v j)).trans (hv j)
    · exact (Complex.abs_im_le_norm (v j)).trans (hv j)
  have hbroad (i : I) (_hi : 0 < μ i) (hN : ¬narrowFiber q μ v δ t i)
      (n : Fin 2 → ℝ) (b : ℝ) (hn : (∑ k, (n k) ^ 2) = 1) :
      (∑ j ∈ univ.filter (fun j =>
        |(∑ k, n k * complexVector (v j) k) - b| ≤ 8 * δ), q i j / μ i) ≤ t := by
    by_contra h
    exact hN ⟨n, b, hn, lt_of_not_ge h⟩
  have hdef := star_deficit_narrow q μ Q hQ (fun j => complexVector (v j)) hvcoord
    hq hrow hprob hδ hδ1 ht (narrowFiber q μ v δ t) hbroad L Δ E hL hcap hproj
  obtain ⟨R, Z, hR, hZ, hmass⟩ := exists_strip_selection q μ v hq hrow hv ht
  refine ⟨R, Z, hR, hZ, ?_⟩
  have hdef' := mul_le_mul_of_nonneg_left hdef ht
  have hmass' := mul_le_mul_of_nonneg_left hmass
    (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hL)
  nlinarith only [hdef', hmass']

end Submission.Obl.br3_isotropic_uniform_rate_gap
