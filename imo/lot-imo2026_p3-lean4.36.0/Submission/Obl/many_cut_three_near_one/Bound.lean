import Mathlib
import ChallengeDeps
import Submission.Obl.geom_core_top
import Submission.Obl.toponly_all_ge
import Submission.Obl.many_cut_three_near_one.Core
set_option linter.unusedVariables false

/-!
# The generalized alternating-sum lower bound

The double induction of the o032 thread (x0075 / x0071), written out.
-/

namespace Submission.Obl.many_cut_three_near_one

open Submission.Obl.geom_core_top
open Submission.Obl.toponly_all_ge (sum_flatten_ofFn geom_sum_two_fin)

noncomputable section

theorem core_bound : ∀ (m : ℕ), 1 ≤ m → ∀ (c : ℝ), 0 < c →
    ∀ (N : ℕ) (B : Fin m → List ℝ),
      (∀ j, B j ≠ []) →
      (∀ (j : Fin m) (x : ℝ), x ∈ B j → 0 < x) →
      (∀ j : Fin m, (B j).sum ≤ (2 : ℝ) ^ (j : ℕ) * c) →
      (List.ofFn B).flatten.length = N → N ≤ 2 * m →
      Fp (2 * m - N) * c - (((2 : ℝ) ^ m - 1) * c - (List.ofFn B).flatten.sum)
        ≤ altSort (List.ofFn B).flatten := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm c hc N
    induction N using Nat.strong_induction_on with
    | ind N ihN =>
      intro B hne hpos hcap hlen hNle
      rcases m with _ | p
      · omega
      rcases p with _ | q
      · -- ================= m = 1 =================
        have hofn1 : List.ofFn B = [B 0] := by
          rw [List.ofFn_succ]; simp
        have hflat1 : (List.ofFn B).flatten = B 0 := by rw [hofn1]; simp
        have hpos0 : ∀ x ∈ B 0, 0 < x := fun x hx => hpos 0 x hx
        have hne0 : B 0 ≠ [] := hne 0
        have hN1 : N = (B 0).length := by rw [← hlen, hflat1]
        have hlenpos : 0 < (B 0).length := List.length_pos_iff.mpr hne0
        have hNle' : N ≤ 2 := by simpa using hNle
        have hcases : N = 1 ∨ N = 2 := by omega
        rcases hcases with hN | hN
        · -- N = 1
          obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by omega : (B 0).length = 1)
          have hsum0 : (B 0).sum = x := by rw [hx]; simp
          have halt : altSort (List.ofFn B).flatten = x := by
            rw [hflat1, hx]; exact altSort_singleton x
          have hexp : 2 * 1 - N = 1 := by omega
          rw [halt, hexp, Fp_one, hflat1, hsum0]
          norm_num
        · -- N = 2
          have halt : 0 ≤ altSort (List.ofFn B).flatten := by
            apply altSort_nonneg
            intro x hx
            rw [hflat1] at hx
            exact le_of_lt (hpos0 x hx)
          have hdelta : 0 ≤ ((2 : ℝ) ^ 1 - 1) * c - (List.ofFn B).flatten.sum := by
            have h := hcap (0 : Fin 1)
            rw [show ((0 : Fin 1) : ℕ) = 0 from rfl, pow_zero, one_mul] at h
            rw [hflat1]
            norm_num
            linarith
          have hexp : 2 * 1 - N = 0 := by omega
          rw [hexp, Fp_zero]
          have hpow : ((2:ℝ) ^ (0 + 1) - 1) = ((2:ℝ) ^ 1 - 1) := by norm_num
          simp only [zero_mul]
          rw [hpow]
          linarith [hdelta, halt]
      · -- ================= m = q + 2 =================
        have hofn : List.ofFn B = B 0 :: List.ofFn (fun i : Fin (q+1) => B i.succ) := by
          rw [List.ofFn_succ]
        have hflat : (List.ofFn B).flatten
            = B 0 ++ (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten := by
          rw [hofn, List.flatten_cons]
        have hsumflat : (List.ofFn B).flatten.sum
            = (B 0).sum + (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten.sum := by
          rw [hflat, List.sum_append]
        have hne0 : B 0 ≠ [] := hne 0
        have hpos0 : ∀ x ∈ B 0, 0 < x := fun x hx => hpos 0 x hx
        have hcap0 : (B 0).sum ≤ c := by
          have h := hcap (0 : Fin (q+2))
          simpa using h
        have hk1 : 1 ≤ (B 0).length := List.length_pos_iff.mpr hne0
        have hsump : 0 < (B 0).sum := sum_pos_of_pos hne0 hpos0
        have hNsplit : N = (B 0).length
            + (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten.length := by
          rw [← hlen, hflat, List.length_append]
        have hposR : ∀ z ∈ (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten, 0 < z := by
          intro z hz
          rw [List.mem_flatten] at hz
          obtain ⟨bs, hbs, hzb⟩ := hz
          rw [List.mem_ofFn] at hbs
          obtain ⟨i, rfl⟩ := hbs
          exact hpos i.succ z hzb
        by_cases hN2 : N = 2 * (q + 2)
        · -- N = 2m: trivial
          have hexp : 2 * (q + 2) - N = 0 := by omega
          have halt : 0 ≤ altSort (List.ofFn B).flatten := by
            apply altSort_nonneg
            intro x hx
            rw [List.mem_flatten] at hx
            obtain ⟨bs, hbs, hxb⟩ := hx
            rw [List.mem_ofFn] at hbs
            obtain ⟨j, rfl⟩ := hbs
            exact le_of_lt (hpos j x hxb)
          have hdelta : 0 ≤ ((2 : ℝ) ^ (q + 2) - 1) * c - (List.ofFn B).flatten.sum := by
            have hsum_eq : (List.ofFn B).flatten.sum
                = Finset.univ.sum (fun j : Fin (q+2) => (B j).sum) := sum_flatten_ofFn B
            have h1 : Finset.univ.sum (fun j : Fin (q+2) => (B j).sum)
                ≤ Finset.univ.sum (fun j : Fin (q+2) => (2:ℝ)^(j:ℕ) * c) :=
              Finset.sum_le_sum (fun j _ => hcap j)
            have h2 : Finset.univ.sum (fun j : Fin (q+2) => (2:ℝ)^(j:ℕ) * c)
                = ((2:ℝ)^(q+2) - 1) * c := by
              rw [← Finset.sum_mul, geom_sum_two_fin]
            linarith
          rw [hexp, Fp_zero]
          simp only [zero_mul]
          linarith [hdelta, halt]
        · -- ================= N ≤ 2m - 1 =================
          set t : ℕ := 2 * (q + 2) - N with ht
          have ht1 : 1 ≤ t := by omega
          have hstep : ∀ (B' : Fin (q+2) → List ℝ),
              (∀ j, B' j ≠ []) →
              (∀ (j : Fin (q+2)) (x : ℝ), x ∈ B' j → 0 < x) →
              (∀ j : Fin (q+2), (B' j).sum ≤ (2:ℝ)^(j:ℕ) * c) →
              (List.ofFn B').flatten.length = N →
              1 ≤ (B' 0).length →
              Fp (t + (B' 0).length - 2) * c
                - (((2:ℝ)^(q+2) - 1) * c - (List.ofFn B').flatten.sum + (B' 0).sum - c) / 2
                ≤ (1/2) * altSort (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten := by
            intro B' hne' hpos' hcap' hlen' hk'
            have hofnB' : List.ofFn B' = B' 0 :: List.ofFn (fun i : Fin (q+1) => B' i.succ) := by
              rw [List.ofFn_succ]
            have hflatB' : (List.ofFn B').flatten
                = B' 0 ++ (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten := by
              rw [hofnB', List.flatten_cons]
            have hsumB' : (List.ofFn B').flatten.sum
                = (B' 0).sum + (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten.sum := by
              rw [hflatB', List.sum_append]
            set R2' : Fin (q+1) → List ℝ
              := fun i => (B' i.succ).map (fun x => x * (1/2)) with hR2'
            have hR2'ne : ∀ i, R2' i ≠ [] := by
              intro i h
              apply hne' i.succ
              have h1 : (R2' i).length = 0 := by rw [h]; simp
              have h2 : (R2' i).length = (B' i.succ).length := by simp [hR2']
              rw [h2] at h1
              exact List.length_eq_zero_iff.mp h1
            have hR2'pos : ∀ i x, x ∈ R2' i → 0 < x := by
              intro i x hx
              rw [hR2'] at hx
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              exact mul_pos (hpos' i.succ y hy) (by norm_num)
            have hR2'cap : ∀ i : Fin (q+1), (R2' i).sum ≤ (2:ℝ)^(i:ℕ) * c := by
              intro i
              have h1 : (R2' i).sum = (B' i.succ).sum * (1/2) := by
                rw [hR2']; exact sum_map_mul (1/2) (B' i.succ)
              have h2 : (B' i.succ).sum ≤ (2:ℝ)^(((i.succ : Fin (q+2)) : ℕ)) * c := hcap' i.succ
              have h3 : ((i.succ : Fin (q+2)) : ℕ) = (i:ℕ) + 1 := rfl
              rw [h3] at h2
              rw [h1]
              have hp : (2:ℝ)^((i:ℕ)+1) = 2 * (2:ℝ)^(i:ℕ) := by rw [pow_succ]; ring
              rw [hp] at h2
              linarith
            have hflatR2' : (List.ofFn R2').flatten
                = ((List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten).map
                    (fun x => x * (1/2)) := by
              have hofnR2' : List.ofFn R2'
                  = (List.ofFn (fun i : Fin (q+1) => B' i.succ)).map
                      (List.map (fun x => x * (1/2))) := by
                rw [List.map_ofFn]; rfl
              rw [hofnR2', flatten_map_map]
            have hR2'len : (List.ofFn R2').flatten.length = N - (B' 0).length := by
              have hlenB' : (List.ofFn B').flatten.length
                  = (B' 0).length
                    + (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten.length := by
                rw [hflatB', List.length_append]
              have hlenR0 : (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten.length
                  = N - (B' 0).length := by omega
              rw [hflatR2', List.length_map]
              exact hlenR0
            have hR2'sum : (List.ofFn R2').flatten.sum
                = (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten.sum * (1/2) := by
              rw [hflatR2']; exact sum_map_mul (1/2) _
            have hR2'alt : altSort (List.ofFn R2').flatten
                = (1/2) * altSort (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten := by
              rw [hflatR2', altSort_map_mul (by norm_num)]
              ring
            have hIHo := ih (q+1) (by omega) (by omega) c hc (N - (B' 0).length) R2'
              hR2'ne hR2'pos hR2'cap hR2'len (by omega)
            have hNB' : N = (B' 0).length
                + (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten.length := by
              rw [← hlen', hflatB', List.length_append]
            have hkey : 2 * (q+1) - (N - (B' 0).length) = t + (B' 0).length - 2 := by omega
            have hdelta' : ((2:ℝ)^(q+1) - 1) * c - (List.ofFn R2').flatten.sum
                = (((2:ℝ)^(q+2) - 1)*c - (List.ofFn B').flatten.sum + (B' 0).sum - c) / 2 := by
              rw [hR2'sum, hsumB']
              have hp : (2:ℝ)^(q+2) = 2 * (2:ℝ)^(q+1) := by rw [pow_succ]; ring
              rw [hp]; ring
            have h := hIHo
            rw [hkey] at h
            rw [hdelta'] at h
            rw [hR2'alt] at h
            linarith
          -- Lipschitz bound for the current configuration
          have halt_ge : altSort (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten - (B 0).sum
              ≤ altSort (List.ofFn B).flatten := by
            rw [hflat, altSort_perm (List.perm_append_comm (l₁ := B 0)
              (l₂ := (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten))]
            exact altSort_append_ge (fun z hz => le_of_lt (hposR z hz))
              (fun z hz => le_of_lt (hpos0 z hz))
          -- arithmetic when bin 0 is a singleton which is a global minimum
          have arithA : ∀ (B' : Fin (q+2) → List ℝ) (s' : ℝ),
              B' 0 = [s'] →
              (List.ofFn B').flatten.length = N →
              s' ≤ c →
              altSort (List.ofFn B').flatten
                = altSort (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten
                  + (-1:ℝ)^((List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten.length) * s' →
              Fp (t - 1) * c
                - (((2:ℝ)^(q+2) - 1)*c - (List.ofFn B').flatten.sum + s' - c) / 2
                ≤ (1/2) * altSort (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten →
              Fp t * c - (((2:ℝ)^(q+2) - 1)*c - (List.ofFn B').flatten.sum)
                ≤ altSort (List.ofFn B').flatten := by
            intro B' s' hB'0 hlen' hsc halt hhalf
            have hofnB' : List.ofFn B' = B' 0 :: List.ofFn (fun i : Fin (q+1) => B' i.succ) := by
              rw [List.ofFn_succ]
            have hB'0len : (B' 0).length = 1 := by rw [hB'0]; simp
            have hlenR : (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten.length = N - 1 := by
              have h1 : (List.ofFn B').flatten.length
                  = (B' 0).length
                    + (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten.length := by
                rw [hofnB', List.flatten_cons, List.length_append]
              omega
            have hpar : (-1:ℝ)^((List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten.length)
                = -(-1:ℝ)^t := by
              apply neg_one_pow_eq_neg_of_add_eq_odd (n := q + 1)
              omega
            have htwo : 2 * Fp (t-1) = Fp t + (-1:ℝ)^t := by
              have h := two_mul_Fp (t - 1)
              rwa [show t - 1 + 1 = t by omega] at h
            have h7 : (0:ℝ) ≤ 1 + (-1:ℝ)^t := by
              rcases Nat.even_or_odd t with he | ho
              · rw [Even.neg_one_pow he]; norm_num
              · rw [Odd.neg_one_pow ho]; norm_num
            have h8 : 0 ≤ (1 + (-1:ℝ)^t) * (c - s') := mul_nonneg h7 (by linarith)
            have hsumB' : (List.ofFn B').flatten.sum
                = s' + (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten.sum := by
              rw [hofnB', List.flatten_cons, List.sum_append, hB'0]; simp
            nlinarith [hhalf, halt, hpar, htwo, h8, hsumB']
          by_cases hk2 : 2 ≤ (B 0).length
          · -- ------------- k ≥ 2 -------------
            have hstepB := hstep B hne hpos hcap hlen hk1
            have hsle : (B 0).sum ≤ c := hcap0
            have hmono : Fp t ≤ Fp (t + (B 0).length - 2) := Fp_le_succ_of_le (by omega)
            have hone : 1 ≤ Fp t := Fp_one_le t ht1
            nlinarith [hstepB, halt_ge, hmono, hone, hsle, hc]
          · -- ------------- k = 1 -------------
            have hk1' : (B 0).length = 1 := by omega
            obtain ⟨s0, hs0⟩ := List.length_eq_one_iff.mp hk1'
            have hs0sum : (B 0).sum = s0 := by rw [hs0]; simp
            have hs0le : s0 ≤ c := by rw [← hs0sum]; exact hcap0
            by_cases hmin : ∀ z ∈ (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten, s0 ≤ z
            · -- case A
              have halt : altSort (List.ofFn B).flatten
                  = altSort (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten
                    + (-1:ℝ)^((List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten.length) * s0 := by
                rw [hflat, hs0]
                rw [altSort_perm (List.perm_append_comm (l₁ := [s0])
                  (l₂ := (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten))]
                exact altSort_append_singleton_min hmin
              have hstepB := hstep B hne hpos hcap hlen hk1
              have hkexp : t + (B 0).length - 2 = t - 1 := by omega
              rw [hkexp] at hstepB
              rw [hs0sum] at hstepB
              exact arithA B s0 hs0 hlen hs0le halt hstepB
            · -- case B
              push_neg at hmin
              obtain ⟨z0, hz0mem, hz0lt⟩ := hmin
              have hRflat_ne : (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten ≠ [] := by
                intro h; rw [h] at hz0mem; simp at hz0mem
              have hRflat_pos : 0 < (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten.length :=
                List.length_pos_iff.mpr hRflat_ne
              set q0 : ℝ := ((List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten).minimum_of_length_pos
                hRflat_pos with hq0
              have hq0mem : q0 ∈ (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten :=
                List.minimum_of_length_pos_mem hRflat_pos
              have hq0le : ∀ z ∈ (List.ofFn (fun i : Fin (q+1) => B i.succ)).flatten, q0 ≤ z :=
                fun z hz => List.minimum_of_length_pos_le_of_mem hz hRflat_pos
              have hq0lt : q0 < s0 := lt_of_le_of_lt (hq0le z0 hz0mem) hz0lt
              rw [List.mem_flatten] at hq0mem
              obtain ⟨Bj, hBjmem, hq0Bj⟩ := hq0mem
              rw [List.mem_ofFn] at hBjmem
              obtain ⟨i, rfl⟩ := hBjmem
              by_cases hsingle : (B i.succ).length = 1
              · -- B1: swap bins 0 and i.succ
                obtain ⟨t0, ht0⟩ := List.length_eq_one_iff.mp hsingle
                have ht0q : t0 = q0 := by
                  have h := hq0Bj
                  rw [ht0] at h
                  have h' : q0 = t0 := by simpa using h
                  exact h'.symm
                have hBi : B i.succ = [q0] := by rw [ht0, ht0q]
                set B' : Fin (q+2) → List ℝ := fun k => B (Equiv.swap 0 i.succ k) with hB'
                have hperm : List.Perm ((List.ofFn B').flatten) ((List.ofFn B).flatten) :=
                  perm_flatten_swap B 0 i.succ
                have hB'0 : B' 0 = [q0] := by
                  rw [hB']
                  show B (Equiv.swap 0 i.succ 0) = [q0]
                  rw [Equiv.swap_apply_left]
                  exact hBi
                have hB'j : B' i.succ = [s0] := by
                  rw [hB']
                  show B (Equiv.swap 0 i.succ i.succ) = [s0]
                  rw [Equiv.swap_apply_right]
                  exact hs0
                have hne' : ∀ k, B' k ≠ [] := by
                  intro k; rw [hB']; exact hne _
                have hpos' : ∀ (k : Fin (q+2)) (x : ℝ), x ∈ B' k → 0 < x := by
                  intro k x hx; rw [hB'] at hx; exact hpos _ x hx
                have hcap' : ∀ k : Fin (q+2), (B' k).sum ≤ (2:ℝ)^(k:ℕ) * c := by
                  intro k
                  by_cases hk0 : k = 0
                  · subst hk0
                    rw [hB'0, List.sum_singleton]
                    simpa using le_trans (le_of_lt hq0lt) hs0le
                  · by_cases hkj : k = i.succ
                    · subst hkj
                      rw [hB'j, List.sum_singleton]
                      have hp : (2:ℝ)^((i.succ : Fin (q+2)):ℕ) = (2:ℝ)^((i:ℕ)+1) := rfl
                      rw [hp, pow_succ]
                      have h1 : (1:ℝ) ≤ (2:ℝ)^(i:ℕ) := one_le_pow₀ (by norm_num)
                      nlinarith [hs0le]
                    · have hB'k : B' k = B k := by
                        rw [hB']
                        show B (Equiv.swap 0 i.succ k) = B k
                        rw [Equiv.swap_apply_of_ne_of_ne hk0 hkj]
                      rw [hB'k]; exact hcap k
                have hlen' : (List.ofFn B').flatten.length = N := by
                  rw [List.Perm.length_eq hperm, hlen]
                have hB'0len : 1 ≤ (B' 0).length := by rw [hB'0]; simp
                have hstepB := hstep B' hne' hpos' hcap' hlen' hB'0len
                have hkexp : t + (B' 0).length - 2 = t - 1 := by rw [hB'0]; simp
                rw [hkexp] at hstepB
                have hflatB' : (List.ofFn B').flatten
                    = B' 0 ++ (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten := by
                  have hofnB' : List.ofFn B'
                      = B' 0 :: List.ofFn (fun i : Fin (q+1) => B' i.succ) := by
                    rw [List.ofFn_succ]
                  rw [hofnB', List.flatten_cons]
                have hmin' : ∀ z ∈ (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten, q0 ≤ z := by
                  intro z hz
                  have hz' : z ∈ (List.ofFn B').flatten := by
                    rw [hflatB']
                    exact List.mem_append_right _ hz
                  rw [List.Perm.mem_iff hperm] at hz'
                  rw [hflat] at hz'
                  rcases List.mem_append.mp hz' with h | h
                  · rw [hs0] at h; simp at h; subst h; exact le_of_lt hq0lt
                  · exact hq0le z h
                have halt : altSort (List.ofFn B').flatten
                    = altSort (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten
                      + (-1:ℝ)^((List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten.length) * q0 := by
                  rw [hflatB', hB'0]
                  rw [altSort_perm (List.perm_append_comm (l₁ := [q0])
                    (l₂ := (List.ofFn (fun i : Fin (q+1) => B' i.succ)).flatten))]
                  exact altSort_append_singleton_min hmin'
                have hsumgoal : (List.ofFn B').flatten.sum = (List.ofFn B).flatten.sum :=
                  List.Perm.sum_eq hperm
                have hB'0sum : (B' 0).sum = q0 := by rw [hB'0]; simp
                rw [hB'0sum] at hstepB
                have hgoalB' : Fp t * c - (((2:ℝ)^(q+2) - 1)*c - (List.ofFn B').flatten.sum)
                    ≤ altSort (List.ofFn B').flatten :=
                  arithA B' q0 hB'0 hlen' (le_trans (le_of_lt hq0lt) hs0le) halt hstepB
                rw [hsumgoal] at hgoalB'
                rwa [altSort_perm hperm] at hgoalB'
              · -- B2: remove q0 from its bin
                obtain ⟨a, b, hRi⟩ := List.mem_iff_append.mp hq0Bj
                have hlenRi : 1 ≤ (B i.succ).length :=
                  List.length_pos_iff.mpr (List.ne_nil_of_mem hq0Bj)
                have hlenRi2 : 2 ≤ (B i.succ).length := by omega
                set B'' : Fin (q+2) → List ℝ := Function.update B i.succ (a ++ b) with hB''
                have hB''i : B'' i.succ = a ++ b := by
                  rw [hB'']; exact Function.update_self _ _ _
                have hB''k : ∀ k, k ≠ i.succ → B'' k = B k := by
                  intro k hk; rw [hB'']; exact Function.update_of_ne hk _ _
                have hne'' : ∀ k, B'' k ≠ [] := by
                  intro k
                  by_cases hk : k = i.succ
                  · subst hk
                    rw [hB''i]
                    intro h
                    have h1 : (a ++ b).length = 0 := by rw [h]; simp
                    have h2 : (B i.succ).length = (a ++ q0 :: b).length := by rw [hRi]
                    rw [List.length_append] at h1
                    rw [List.length_append, List.length_cons] at h2
                    omega
                  · rw [hB''k k hk]; exact hne k
                have hpos'' : ∀ (k : Fin (q+2)) (x : ℝ), x ∈ B'' k → 0 < x := by
                  intro k x hx
                  by_cases hk : k = i.succ
                  · subst hk
                    rw [hB''i] at hx
                    have hxa : x ∈ B i.succ := by
                      rw [hRi]
                      rcases List.mem_append.mp hx with h | h
                      · exact List.mem_append_left _ h
                      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
                    exact hpos i.succ x hxa
                  · rw [hB''k k hk] at hx; exact hpos k x hx
                have hcap'' : ∀ k : Fin (q+2), (B'' k).sum ≤ (2:ℝ)^(k:ℕ) * c := by
                  intro k
                  by_cases hk : k = i.succ
                  · subst hk
                    rw [hB''i]
                    have h1 : (B i.succ).sum = (a ++ q0 :: b).sum := by rw [hRi]
                    have h2 := hcap i.succ
                    rw [List.sum_append, List.sum_cons] at h1
                    rw [List.sum_append]
                    have hq0pos : 0 < q0 := hpos i.succ q0 hq0Bj
                    linarith
                  · rw [hB''k k hk]; exact hcap k
                have hperm'' : List.Perm ((List.ofFn B'').flatten ++ [q0])
                    ((List.ofFn B).flatten) :=
                  perm_flatten_update B i.succ a b q0 hRi
                have hlen'' : (List.ofFn B'').flatten.length = N - 1 := by
                  have h1 := List.Perm.length_eq hperm''
                  rw [List.length_append, List.length_singleton] at h1
                  omega
                have hIH2 := ihN (N - 1) (by omega) B'' hne'' hpos'' hcap'' hlen'' (by omega)
                have hexp : 2 * (q+2) - (N - 1) = t + 1 := by omega
                rw [hexp] at hIH2
                have hq0le'' : ∀ z ∈ (List.ofFn B'').flatten, q0 ≤ z := by
                  intro z hz
                  have hz1 : z ∈ (List.ofFn B'').flatten ++ [q0] := List.mem_append_left _ hz
                  have hz2 : z ∈ (List.ofFn B).flatten := (List.Perm.mem_iff hperm'').mp hz1
                  rw [hflat] at hz2
                  rcases List.mem_append.mp hz2 with h | h
                  · rw [hs0] at h; simp at h; subst h; exact le_of_lt hq0lt
                  · exact hq0le z h
                have halt'' : altSort (List.ofFn B).flatten
                    = altSort (List.ofFn B'').flatten
                      + (-1:ℝ)^((List.ofFn B'').flatten.length) * q0 := by
                  rw [← altSort_perm hperm'']
                  exact altSort_append_singleton_min hq0le''
                have hsum'' : (List.ofFn B'').flatten.sum = (List.ofFn B).flatten.sum - q0 := by
                  have h1 := List.Perm.sum_eq hperm''
                  rw [List.sum_append, List.sum_singleton] at h1
                  linarith
                have hq0c : q0 ≤ c := le_of_lt (lt_of_lt_of_le hq0lt hs0le)
                by_cases hNe : N % 2 = 0
                · -- N even
                  have hsig : (-1:ℝ)^(N-1) = -1 :=
                    Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
                  rw [← hlen''] at hsig
                  have ht2 : 2 ≤ t := by
                    have : t % 2 = 0 := by omega
                    omega
                  have hgap2 : 2 ≤ Fp (t+1) - Fp t := Fp_gap_ge_two t ht2 (by omega)
                  have hgap2c : 2 * c ≤ (Fp (t+1) - Fp t) * c := by
                    have h := mul_le_mul_of_nonneg_right hgap2 (le_of_lt hc)
                    linarith
                  have h2q : 2 * q0 ≤ 2 * c := by linarith
                  nlinarith [hIH2, halt'', hsum'', hsig, hgap2c, h2q]
                · -- N odd
                  have hNo : N % 2 = 1 := by omega
                  have hsig : (-1:ℝ)^(N-1) = 1 :=
                    Even.neg_one_pow (Nat.even_iff.mpr (by omega))
                  rw [← hlen''] at hsig
                  have hgap0 : 0 ≤ Fp (t+1) - Fp t := Fp_gap_nonneg t (by omega)
                  have hgap0c : 0 ≤ (Fp (t+1) - Fp t) * c := mul_nonneg hgap0 (le_of_lt hc)
                  nlinarith [hIH2, halt'', hsum'', hsig, hgap0c]

end

end Submission.Obl.many_cut_three_near_one
