import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.EscapingInverseBranches
import Submission.Obl.attachment_periodic_access_height.CompactImageFixed
import Submission.Obl.attachment_periodic_access_height.MarkedComponent
import Submission.Obl.attachment_periodic_access_height.RepellingStability
import Submission.Obl.attachment_periodic_access_height.RootSeparation

/-!
# Escaping parameters have only repelling cycles

For `c ∉ Mandelbar` let `D = {G_c < 2 G_c(0)}` and let `±g` be the two inverse branches of `f_c` on
`D` (x0239's `exists_critical_inverse`); their images lie in a compact subset of `D`. A periodic
orbit lies in `K_c ⊆ D`, so following it backwards picks a branch `±g` at each step. Composing
`2n` of them gives a holomorphic map `Q : D → D` with relatively compact image, fixing the periodic
point `p` and inverting `f_c^(2n)`. By `CompactImageFixed`, `‖Q'(p)‖ < 1`, hence
`‖(f_c^(2n))'(p)‖ > 1` (`periodic_repelling_of_not_mem`).

Consequently the attracting period-five locus lies in the Mandelbar set
(`attractingFive_subset_mandelbar`). The marked component, being open, lies in its interior and
is disjoint from the closure of the escape locus (`disjoint_component_closure_compl`).
-/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- **Escaping parameters have only repelling cycles.** -/
theorem periodic_repelling_of_not_mem {c : ℂ} (hc : c ∉ Mandelbar) {p : ℂ} {n : ℕ}
    (hn : 0 < n) (hp : (Tantibar c)^[n] p = p) :
    1 < ‖deriv ((Tantibar c)^[2 * n]) p‖ := by
  obtain ⟨g, hgc, hgd, hg⟩ := exists_critical_inverse hc
  set D := criticalSublevel c with hDdef
  have hDo : IsOpen D := isOpen_criticalSublevel c
  obtain ⟨K, hK, hKD, hgK⟩ := critical_inverse_compact_range hc (fun z hz => (hg z hz).1)
  have hg0 : 0 < green c 0 := green_zero_pos hc
  -- the orbit of `p` is periodic, hence bounded, hence in `D`
  set q : ℕ → ℂ := fun j => (Tantibar c)^[j] p with hqdef
  have hqper : ∀ j, q (j + n) = q j := by
    intro j
    simp only [hqdef]
    rw [Function.iterate_add_apply, hp]
  have hqmod : ∀ j, q j = q (j % n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < n
      · rw [Nat.mod_eq_of_lt hj]
      · push Not at hj
        have h1 : j = (j - n) + n := by omega
        rw [h1, hqper, ih (j - n) (by omega), Nat.add_mod_right]
  have hbdd : ∃ M : ℝ, ∀ m : ℕ, ‖(Tantibar c)^[m] p‖ ≤ M := by
    refine ⟨∑ i ∈ Finset.range n, ‖q i‖, fun m => ?_⟩
    have h1 : (Tantibar c)^[m] p = q (m % n) := hqmod m
    rw [h1]
    exact Finset.single_le_sum (f := fun i => ‖q i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt m hn))
  have hgreen_q : ∀ j, green c (q j) = 0 := by
    intro j
    simp only [hqdef]
    rw [green_iterate, (green_eq_zero_iff c p).mpr hbdd, mul_zero]
  have hqD : ∀ j, q j ∈ D := by
    intro j
    show green c (q j) < 2 * green c 0
    rw [hgreen_q j]
    linarith
  have hqsucc : ∀ j, Tantibar c (q j) = q (j + 1) := by
    intro j
    simp only [hqdef]
    rw [Function.iterate_succ_apply']
  -- the sign of the inverse branch along the orbit
  have hsign : ∀ j, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ q j = ε * g (q (j + 1)) := by
    intro j
    rcases ((hg _ (hqD (j + 1))).2.2.2 (q j)).mp (hqsucc j) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_mul]⟩
  choose ε hε hεq using hsign
  -- the branches
  set br : ℕ → ℂ → ℂ := fun j z => ε j * g z with hbrdef
  set Kpm : Set ℂ := K ∪ (fun z => -z) '' K with hKpm
  have hKpmc : IsCompact Kpm := hK.union (hK.image continuous_neg)
  have hKpmD : Kpm ⊆ D := by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact hKD hz
    · have := hKD hw
      show green c (-w) < 2 * green c 0
      rw [green_neg]
      exact this
  have hbrK : ∀ j, ∀ z ∈ D, br j z ∈ Kpm := by
    intro j z hz
    rcases hε j with h | h
    · left
      simp only [hbrdef, h, one_mul]
      exact hgK ⟨z, hz, rfl⟩
    · right
      refine ⟨g z, hgK ⟨z, hz, rfl⟩, ?_⟩
      simp only [hbrdef, h, neg_one_mul]
  have hbrD : ∀ j, ∀ z ∈ D, br j z ∈ D := fun j z hz => hKpmD (hbrK j z hz)
  have hbrinv : ∀ j, ∀ z ∈ D, Tantibar c (br j z) = z := by
    intro j z hz
    rcases hε j with h | h
    · simp only [hbrdef, h, one_mul]
      exact (hg z hz).1
    · simp only [hbrdef, h, neg_one_mul]
      rw [tantibar_neg]
      exact (hg z hz).1
  have hbrd : ∀ j, ∀ z ∈ D, DifferentiableAt ℂ (conj ∘ br j) z := by
    intro j z hz
    have h1 : DifferentiableAt ℂ (fun z => conj (g z)) z := hgd.differentiableAt (hDo.mem_nhds hz)
    have h2 : (conj ∘ br j) = fun w => conj (ε j) * conj (g w) := by
      funext w
      simp only [hbrdef, Function.comp_apply, map_mul]
    rw [h2]
    exact h1.const_mul _
  have hbrq : ∀ j, br j (q (j + 1)) = q j := fun j => (hεq j).symm
  -- compositions of branches
  let Hc : ℕ → ℂ → ℂ := fun m => Nat.rec id (fun k h => h ∘ br k) m
  have hHc0 : Hc 0 = id := rfl
  have hHcs : ∀ m, Hc (m + 1) = Hc m ∘ br m := fun m => rfl
  have hHcD : ∀ m, ∀ z ∈ D, Hc m z ∈ D := by
    intro m
    induction m with
    | zero => intro z hz; simpa [hHc0] using hz
    | succ m ih => intro z hz; rw [hHcs]; exact ih _ (hbrD m z hz)
  have hHcK : ∀ m, 0 < m → ∀ z ∈ D, Hc m z ∈ Kpm := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro z hz
      rw [hHcs]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp only [hHc0, Function.comp_apply, id]
        exact hbrK 0 z hz
      · exact ih h0 _ (hbrD m z hz)
  have hHcq : ∀ m, Hc m (q m) = q 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [hHcs, Function.comp_apply, hbrq, ih]
  have hHcinv : ∀ m, ∀ z ∈ D, (Tantibar c)^[m] (Hc m z) = z := by
    intro m
    induction m with
    | zero => intro z _; rfl
    | succ m ih =>
      intro z hz
      rw [hHcs, Function.comp_apply, Function.iterate_succ_apply',
        ih _ (hbrD m z hz), hbrinv m z hz]
  -- parity of differentiability
  have hHcd : ∀ m, (Even m → ∀ z ∈ D, DifferentiableAt ℂ (Hc m) z) ∧
      (Odd m → ∀ z ∈ D, DifferentiableAt ℂ (conj ∘ Hc m) z) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ z _ => ?_, fun h => absurd h (by decide)⟩
      rw [hHc0]
      exact differentiableAt_id
    | succ m ih =>
      refine ⟨fun hev z hz => ?_, fun hodd z hz => ?_⟩
      · -- `m` odd: `Hc (m+1) = (conj ∘ (conj ∘ Hc m) ∘ conj) ∘ (conj ∘ br m)`
        have hmo : Odd m := by
          rcases Nat.even_or_odd m with h | h
          · exact absurd hev (Nat.not_even_iff_odd.mpr (h.add_one))
          · exact h
        have h1 := ih.2 hmo (br m z) (hbrD m z hz)
        have h2 : DifferentiableAt ℂ (conj ∘ (conj ∘ Hc m) ∘ conj) (conj (br m z)) :=
          h1.conj_conj
        have h3 := hbrd m z hz
        have heq : Hc (m + 1) = (conj ∘ (conj ∘ Hc m) ∘ conj) ∘ (conj ∘ br m) := by
          rw [hHcs]
          funext w
          simp only [Function.comp_apply, conj_conj]
        rw [heq]
        exact h2.comp z h3
      · -- `m` even: `conj ∘ Hc (m+1) = (conj ∘ Hc m ∘ conj) ∘ (conj ∘ br m)`
        have hme : Even m := by
          rcases Nat.even_or_odd m with h | h
          · exact h
          · exact absurd hodd (Nat.not_odd_iff_even.mpr h.add_one)
        have h1 := ih.1 hme (br m z) (hbrD m z hz)
        have h2 : DifferentiableAt ℂ (conj ∘ Hc m ∘ conj) (conj (br m z)) := by
          have := h1.conj_conj
          simpa using this
        have h3 := hbrd m z hz
        have heq : conj ∘ Hc (m + 1) = (conj ∘ Hc m ∘ conj) ∘ (conj ∘ br m) := by
          rw [hHcs]
          funext w
          simp only [Function.comp_apply, conj_conj]
        rw [heq]
        exact h2.comp z h3
  -- the holomorphic inverse `Q = Hc (2n)` of `f^(2n)` fixing `p`
  set Q := Hc (2 * n) with hQ
  have hQd : DifferentiableOn ℂ Q D := fun z hz =>
    ((hHcd (2 * n)).1 (even_two_mul n) z hz).differentiableWithinAt
  have hp0 : q (2 * n) = q 0 := by
    have h1 : q (n + n) = q n := hqper n
    have h2 : q (0 + n) = q 0 := hqper 0
    rw [zero_add] at h2
    rw [show 2 * n = n + n by ring, h1, h2]
  have hQp : Q p = p := by
    have h1 := hHcq (2 * n)
    rw [hp0] at h1
    simpa [hqdef] using h1
  have hpD : p ∈ D := by simpa [hqdef] using hqD 0
  have hlt := norm_deriv_lt_one_of_compact_image hDo (isBounded_criticalSublevel c) hQd hKpmc
    hKpmD (fun z hz => hHcK (2 * n) (by omega) z hz) hpD hQp
  -- chain rule for `f^(2n) ∘ Q = id` near `p`
  have hFd : DifferentiableAt ℂ ((Tantibar c)^[2 * n]) (Q p) :=
    (differentiable_iterate_two_mul c n) _
  have hQdp : DifferentiableAt ℂ Q p := hQd.differentiableAt (hDo.mem_nhds hpD)
  have hcomp : deriv ((Tantibar c)^[2 * n] ∘ Q) p =
      deriv ((Tantibar c)^[2 * n]) (Q p) * deriv Q p := deriv_comp p hFd hQdp
  have hid : deriv ((Tantibar c)^[2 * n] ∘ Q) p = 1 := by
    have hev : (Tantibar c)^[2 * n] ∘ Q =ᶠ[𝓝 p] id := by
      filter_upwards [hDo.mem_nhds hpD] with z hz
      exact hHcinv (2 * n) z hz
    rw [hev.deriv_eq, deriv_id]
  rw [hid, hQp] at hcomp
  have hne : deriv Q p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcomp
    exact one_ne_zero hcomp
  have hnorm : ‖deriv ((Tantibar c)^[2 * n]) p‖ * ‖deriv Q p‖ = 1 := by
    rw [← norm_mul, ← hcomp, norm_one]
  have hpos : 0 < ‖deriv Q p‖ := norm_pos_iff.mpr hne
  by_contra hcon
  push Not at hcon
  nlinarith

/-- The attracting period-five locus lies in the Mandelbar set. -/
theorem attractingFive_subset_mandelbar : AttractingFive ⊆ Mandelbar := by
  rintro c ⟨p, hp, -, hatt⟩
  by_contra hc
  have := periodic_repelling_of_not_mem hc (by norm_num : 0 < 5) hp
  rw [show 2 * 5 = 10 from rfl] at this
  linarith

end Submission.Obl.attachment_periodic_access_height
