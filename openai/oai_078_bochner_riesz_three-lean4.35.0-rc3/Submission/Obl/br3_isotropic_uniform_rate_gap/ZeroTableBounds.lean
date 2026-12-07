import Submission.Obl.br3_isotropic_uniform_rate_gap.TableUniv
import Submission.Obl.br3_isotropic_uniform_rate_gap.GridBudgets
import Submission.Lib.BR3CapRoot.CapRelation

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization

/-- A point observation of the column that predicts time controls the score. -/
theorem score_le_point_deficit {Ω T J C Q : Type*} [Fintype Ω]
    [DecidableEq T] [DecidableEq J] [DecidableEq C] [DecidableEq Q]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (particle : Ω → T) (column : Ω → J) (clock : Ω → C) (point : Ω → Q)
    (hclock : ∀ ω ω', point ω' = point ω → clock ω' = clock ω)
    (hcolumn : ∀ ω ω', column ω' = column ω → point ω' = point ω) :
    Obs.score P particle column clock ≤
      3 * Obs.condEnt P point particle - Obs.ent P point := by
  have hi := Obs.mutInf_le_of_factor hP hP1 particle column point hcolumn
  have hc := Obs.ent_le_of_factor hP (fun ω => (point ω, particle ω))
    (fun ω => (clock ω, particle ω)) (fun ω ω' h => by
      have hp : point ω' = point ω := congrArg Prod.fst h
      have ht : particle ω' = particle ω := congrArg Prod.snd h
      exact Prod.ext (hclock ω ω' hp) ht)
  unfold Obs.mutInf at hi
  rw [Obs.ent_pair_comm P particle point] at hi
  unfold Obs.score Obs.condEnt Obs.mutInf
  linarith only [hi, hc]

/-- At the terminal precision the time grid predicts the exact separated time. -/
theorem scalarPrefix_determines_time {M N : ℕ} {ε : ℝ} (hscale : 1 ≤ ε * (M : ℝ) ^ N)
    {a b : ℝ} (hsep : a ≠ b → ε ≤ |a - b|)
    (hgrid : scalarPrefix M N a = scalarPrefix M N b) : a = b := by
  by_contra hne
  have hS : 0 ≤ (M : ℝ) ^ N := pow_nonneg (Nat.cast_nonneg _) _
  have hh := Int.abs_sub_lt_one_of_floor_eq_floor hgrid
  have heq : |(M : ℝ) ^ N * a - (M : ℝ) ^ N * b| = (M : ℝ) ^ N * |a - b| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hS]
  rw [heq] at hh
  have hl := mul_le_mul_of_nonneg_left (hsep hne) hS
  nlinarith only [hscale, hh, hl]

theorem zero_table_terminal_score {ε γ h : ℝ} {n m M N : ℕ}
    {p : Fin n → Fin m → ℝ} {V A : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (H : ZeroTable ε γ h p V A c r z w) (hscale : 1 ≤ ε * (M : ℝ) ^ N) :
    tabScore p c ≤
      3 * Obs.condEnt (lawOf p) (fun ij => vectorPrefix M N
        (anchoredPoint (fun ij => c ij.2) (fun ij => complexVector (w ij.2)) ij)) Prod.fst -
      Obs.ent (lawOf p) (fun ij => vectorPrefix M N
        (anchoredPoint (fun ij => c ij.2) (fun ij => complexVector (w ij.2)) ij)) := by
  have hp (ij : Fin n × Fin m) : 0 ≤ lawOf p ij := H.1 ij.1 ij.2
  have hp1 : (∑ ij, lawOf p ij) = 1 := by rw [Fintype.sum_prod_type]; exact H.2.1
  apply score_le_point_deficit (lawOf p) hp hp1 Prod.fst Prod.snd (fun ij => c ij.2)
  · intro ij ij' hgrid
    exact scalarPrefix_determines_time hscale (H.2.2.2.2.1 ij'.2 ij.2) (congrFun hgrid 0)
  · intro ij ij' h
    exact congrArg (fun j : Fin m => vectorPrefix M N
      (Fin.cases (c j) (complexVector (w j)))) h

/-- The zero-depth cap cover bounds the table's level from below. -/
theorem zero_table_level_lower {ε γ h : ℝ} {n m : ℕ}
    {p : Fin n → Fin m → ℝ} {V A : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (hε : 0 < ε) (H : ZeroTable ε γ h p V A c r z w) :
    -Real.log 16 ≤ h * Real.log (1 / ε) := by
  classical
  let μ := fun i => ∑ j, p i j
  have hμ (i : Fin n) : 0 ≤ μ i := sum_nonneg fun j _ => H.1 i j
  have hμ1 : (∑ i, μ i) = 1 := H.2.1
  obtain ⟨d, hd, hcover⟩ := Submission.Lib.BR3CapRoot.capRelation_zero_cover
    (ρ := ε) (γ := γ) (L := 1) (by norm_num) V A H.2.2.1
  have hcap (j : Fin 16) : (∑ i ∈ d j, μ i) ≤ ε ^ (-h) := by
    obtain ⟨B, A', R, Z, W, hB, hBA, hA, hR, hweight, hgeom⟩ := hd j
    have hc := H.2.2.2.2.2.2 B A' R Z W hB hBA hA hR
    have hw : (1 + γ) * B + (1 - γ) * A' = 0 := hweight.symm
    rw [hw, zero_sub] at hc
    apply le_trans _ hc
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simpa only [InRectangle, and_assoc] using hgeom i hi
    · exact fun i _ _ => hμ i
  have hcovermass : (1 : ℝ) ≤ ∑ j : Fin 16, ∑ i ∈ d j, μ i := by
    rw [← hμ1]
    calc
      _ ≤ ∑ i, ∑ j : Fin 16, if i ∈ d j then μ i else 0 := by
        apply sum_le_sum
        intro i hi
        obtain ⟨j, hj⟩ := hcover i
        have hh := single_le_sum (s := univ)
          (f := fun j : Fin 16 => if i ∈ d j then μ i else 0)
          (fun j _ => ite_nonneg (hμ i) (le_refl 0)) (mem_univ j)
        simpa only [if_pos hj] using hh
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        rw [← sum_filter]
        congr 1
        ext i
        simp
  have hbound := sum_le_sum (s := univ) (fun j _ => hcap j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  have hh : (1 : ℝ) ≤ 16 * ε ^ (-h) := by exact hcovermass.trans hbound
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1) hh
  rw [Real.log_one, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hε (-h)).ne',
    Real.log_rpow hε] at hlog
  have heq : Real.log (1 / ε) = -Real.log ε := by simp
  rw [heq]
  linarith only [hlog]

/-- The anchored zero-grid observation has bounded entropy on a zero table. -/
theorem zero_table_coarse_entropy {ε γ h : ℝ} {n m : ℕ}
    {p : Fin n → Fin m → ℝ} {V A : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (hε1 : ε ≤ 1) (H : ZeroTable ε γ h p V A c r z w) (M : ℕ) :
    Obs.ent (lawOf p) (fun ij => vectorPrefix M 0
      (anchoredPoint (fun ij => c ij.2) (fun ij => complexVector (w ij.2)) ij)) ≤
        3 * Real.log 16 := by
  have hp (ij : Fin n × Fin m) : 0 ≤ lawOf p ij := H.1 ij.1 ij.2
  have hp1 : (∑ ij, lawOf p ij) = 1 := by rw [Fintype.sum_prod_type]; exact H.2.1
  have hw (ij : Fin n × Fin m) (hij : 0 < lawOf p ij) : ‖w ij.2‖ ≤ 6 := by
    have hr := (H.2.2.2.1 ij.2).2
    have hrect := (H.2.2.2.2.2.1 ij.1 ij.2 hij).2
    have hn := rectangle_norm_le hr hrect
    have ht := (H.2.2.2.1 ij.2).1
    have hV := (H.2.2.1 ij.1).1
    have hA := (H.2.2.1 ij.1).2
    calc
      _ ≤ ‖A ij.1 + c ij.2 • V ij.1‖ + ‖w ij.2 - (A ij.1 + c ij.2 • V ij.1)‖ :=
        norm_le_norm_add_norm_sub' _ _
      _ = ‖A ij.1 + c ij.2 • V ij.1‖ + ‖A ij.1 + c ij.2 • V ij.1 - w ij.2‖ := by
        rw [norm_sub_rev]
      _ ≤ ‖A ij.1‖ + ‖c ij.2 • V ij.1‖ + 2 * ε := by
        have hh := norm_add_le (A ij.1) (c ij.2 • V ij.1)
        linarith only [hh, hn]
      _ ≤ 6 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have hh := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (V ij.1))
        nlinarith only [hh, hV, hA, hε1]
  have hcoords (ij : Fin n × Fin m) (hij : 0 < lawOf p ij) (j : Fin 3) :
      |anchoredPoint (fun ij => c ij.2) (fun ij => complexVector (w ij.2)) ij j| ≤ 6 := by
    refine Fin.cases ?_ (fun j => ?_) j
    · change |c ij.2| ≤ 6
      have hc := (H.2.2.2.1 ij.2).1
      rw [abs_of_nonneg hc.1]
      linarith only [hc.2]
    · change |complexVector (w ij.2) j| ≤ 6
      fin_cases j
      · exact (Complex.abs_re_le_norm _).trans (hw ij hij)
      · exact (Complex.abs_im_le_norm _).trans (hw ij hij)
  have hh := vectorPrefix_ent_le (lawOf p) hp hp1 M 0 _ 6 (by norm_num) hcoords
  norm_num only [pow_zero, Nat.cast_ofNat, mul_one, one_mul] at hh
  convert hh using 1 <;> norm_num

/-- Rectangle compatibility controls the coordinate error of the anchored centers. -/
theorem zero_table_trajectory_error {ε γ h : ℝ} {n m : ℕ}
    {p : Fin n → Fin m → ℝ} {V A : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (H : ZeroTable ε γ h p V A c r z w) (i : Fin n) (j : Fin m) (hij : 0 < p i j)
    (k : Fin 2) :
    |complexVector (w j) k - (complexVector (A i) k + c j * complexVector (V i) k)| ≤ 2 * ε := by
  have hn := rectangle_norm_le (H.2.2.2.1 j).2 (H.2.2.2.2.2.1 i j hij).2
  have hn' : ‖A i + c j • V i - w j‖ ≤ 2 * ε := by linarith only [hn]
  fin_cases k
  · have hh := (Complex.abs_re_le_norm (A i + c j • V i - w j)).trans hn'
    change |(w j).re - ((A i).re + c j * (V i).re)| ≤ 2 * ε
    rw [abs_sub_comm]
    simpa only [Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul] using hh
  · have hh := (Complex.abs_im_le_norm (A i + c j • V i - w j)).trans hn'
    change |(w j).im - ((A i).im + c j * (V i).im)| ≤ 2 * ε
    rw [abs_sub_comm]
    simpa only [Complex.sub_im, Complex.add_im, Complex.smul_im, smul_eq_mul] using hh

/-- Near saturation supplies the sum of all nested point expansion deficits. -/
theorem zero_table_total_deficit {ε γ h β D : ℝ} {n m M N : ℕ}
    {p : Fin n → Fin m → ℝ} {V A : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (H : ZeroTable ε γ h p V A c r z w)
    (hM : 0 < M) (hscale : 1 ≤ ε * (M : ℝ) ^ N)
    (hsat : (h + β - D) * Real.log (1 / ε) ≤ tabScore p c) :
    let F := fun k ij => vectorPrefix M k
      (anchoredPoint (fun ij => c ij.2) (fun ij => complexVector (w ij.2)) ij)
    (β - D) * Real.log (1 / ε) - 7 * Real.log 16 ≤
      ∑ k ∈ range N,
        (3 * Obs.condEnt (lawOf p) (F (k + 1)) (fun ij => (ij.1, F k ij)) -
          Obs.condEnt (lawOf p) (F (k + 1)) (F k)) := by
  intro F
  have hp (ij : Fin n × Fin m) : 0 ≤ lawOf p ij := H.1 ij.1 ij.2
  have hp1 : (∑ ij, lawOf p ij) = 1 := by rw [Fintype.sum_prod_type]; exact H.2.1
  have ht := obs_deficit_sum (lawOf p) F Prod.fst
    (fun k ω ω' h => vectorPrefix_nested hM (show k ≤ k + 1 by omega) h) N
  have hend := zero_table_terminal_score H hscale
  have hc := zero_table_coarse_entropy hε1 H M
  have hh := Obs.condEnt_le_ent hp hp1 (F 0) Prod.fst
  have hlevel := zero_table_level_lower hε H
  change tabScore p c ≤ 3 * Obs.condEnt (lawOf p) (F N) Prod.fst - Obs.ent (lawOf p) (F N) at hend
  change Obs.ent (lawOf p) (F 0) ≤ 3 * Real.log 16 at hc
  nlinarith only [ht, hend, hc, hh, hlevel, hsat]

end Submission.Obl.br3_isotropic_uniform_rate_gap
