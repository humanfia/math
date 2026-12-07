import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Green
import Submission.Obl.basin_graph_saturation_local_equations.Saturation

/-!
# Green comparison on a closed invariant set with two-sided fibre bounds

Let `C ⊆ ℂ × ℂ` be closed and forward invariant under `T = (T̄_c^10, T̄_{c'}^10)`, with uniform
bounds of each coordinate in terms of the other. Then a point of `C` escapes in the first
coordinate exactly when it escapes in the second. Moreover the two Green functions are comparable
on `C` above any bounded set: `A g_c x ≤ g_{c'} y ≤ B g_c x`. The constants come from compactness
of the part of `C` over a fundamental annulus `{M ≤ g_c ≤ 1024 M}`, and from the exact scaling
of both Green functions under `T`.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff escapes_iterate_iff)

/-- Bounded orbits of the tenth iterate are bounded orbits. -/
lemma escapes_iff_ten {c w : ℂ} :
    Escapes c w ↔ ¬ ∃ M : ℝ, ∀ n : ℕ, ‖((Tantibar c)^[10])^[n] w‖ ≤ M := by
  unfold Escapes
  apply not_congr
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun n => by rw [← iterate_mul]; exact hM _⟩
  · rintro ⟨M, hM⟩
    -- each `T̄^j` with `j < 10` is bounded on the closed ball of radius `M`
    have hcomp : ∀ j : ℕ, ∃ K : ℝ, ∀ v : ℂ, ‖v‖ ≤ M → ‖(Tantibar c)^[j] v‖ ≤ K := by
      intro j
      obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
        (continuous_tantibar_iterate c j).continuousOn
      exact ⟨K, fun v hv => hK v (mem_closedBall_zero_iff.mpr hv)⟩
    choose K hK using hcomp
    refine ⟨(Finset.range 10).sup' ⟨0, by simp⟩ K, fun n => ?_⟩
    have hn : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
    have hlt : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
    rw [hn, add_comm, iterate_add_apply, iterate_mul]
    exact (hK _ _ (hM _)).trans (Finset.le_sup' K (Finset.mem_range.mpr hlt))

variable {c c' : ℂ} {b b' : OpenPartialHomeomorph ℂ ℂ}

lemma iterate_prodMap_ten (n : ℕ) (p : ℂ × ℂ) :
    (Prod.map ((Tantibar c)^[10]) ((Tantibar c')^[10]))^[n] p =
      ((Tantibar c)^[10 * n] p.1, (Tantibar c')^[10 * n] p.2) := by
  rw [iterate_prod_map, iterate_mul, iterate_mul]

/-- On a forward invariant closed set with the fibre bound, a non-escaping first coordinate
forces a non-escaping second coordinate. -/
lemma not_escapes_snd_of_mem {C : Set (ℂ × ℂ)}
    (hT : MapsTo (Prod.map ((Tantibar c)^[10]) ((Tantibar c')^[10])) C C)
    (hbound : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ, (x, y) ∈ C → ‖x‖ ≤ r → ‖y‖ ≤ s)
    {x y : ℂ} (hxy : (x, y) ∈ C) (hx : ¬ Escapes c x) : ¬ Escapes c' y := by
  obtain ⟨M0, hM0⟩ : ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] x‖ ≤ M := by
    by_contra h; exact hx h
  obtain ⟨s, hs⟩ := hbound M0
  rw [escapes_iff_ten, not_not]
  refine ⟨s, fun n => ?_⟩
  have hmem := hT.iterate n hxy
  rw [iterate_prodMap_ten] at hmem
  rw [← iterate_mul]
  exact hs _ _ hmem (hM0 _)

/-- Compactness of the part of `C` over a compact base. -/
lemma isCompact_inter_fst_preimage {C : Set (ℂ × ℂ)} (hC : IsClosed C)
    (hbound : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ, (x, y) ∈ C → ‖x‖ ≤ r → ‖y‖ ≤ s)
    {K : Set ℂ} (hK : IsCompact K) : IsCompact (C ∩ Prod.fst ⁻¹' K) :=
  isCompact_slice hC hbound hK

/-- **Green comparison.** Two-sided fibre bounds on a closed forward invariant set make the two
Green functions comparable on it, above every bounded part of the first coordinate. -/
theorem green_comparison_of_fibre_bounds (hb : IsBoettcher c b) (hb' : IsBoettcher c' b')
    {C : Set (ℂ × ℂ)} (hC : IsClosed C)
    (hT : MapsTo (Prod.map ((Tantibar c)^[10]) ((Tantibar c')^[10])) C C)
    (hbound : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ, (x, y) ∈ C → ‖x‖ ≤ r → ‖y‖ ≤ s)
    (hhor : ∀ r : ℝ, ∃ s : ℝ, ∀ x y : ℂ, (x, y) ∈ C → ‖y‖ ≤ r → ‖x‖ ≤ s)
    {M : ℝ} (hM : 0 < M) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ x y : ℂ, (x, y) ∈ C → green c b x ≤ M →
      A * green c b x ≤ green c' b' y ∧ green c' b' y ≤ B * green c b x := by
  -- the fundamental part of `C`
  set Q := C ∩ Prod.fst ⁻¹' {w : ℂ | M ≤ green c b w ∧ green c b w ≤ 1024 * M} with hQ
  have hKc : IsCompact {w : ℂ | M ≤ green c b w ∧ green c b w ≤ 1024 * M} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_const hb.continuous_green).inter
        (isClosed_le hb.continuous_green continuous_const)
    · exact (hb.isBounded_sublevel (1024 * M)).subset fun w hw => hw.2
  have hQc : IsCompact Q := isCompact_inter_fst_preimage hC hbound hKc
  have hcont : ContinuousOn (fun p : ℂ × ℂ => green c' b' p.2) Q :=
    (hb'.continuous_green.comp continuous_snd).continuousOn
  -- positivity of the second Green function on `Q`
  have hposQ : ∀ p ∈ Q, 0 < green c' b' p.2 := by
    rintro ⟨x, y⟩ ⟨hpC, hpK⟩
    have hx : Escapes c x := hb.escapes_iff_green_pos.mpr (lt_of_lt_of_le hM hpK.1)
    by_contra hy
    have hy' : ¬ Escapes c' y := fun h => hy (hb'.green_pos h)
    have hTsym : MapsTo (Prod.map ((Tantibar c')^[10]) ((Tantibar c)^[10]))
        (Prod.swap '' C) (Prod.swap '' C) := by
      rintro _ ⟨⟨u, v⟩, huv, rfl⟩
      exact ⟨_, hT huv, rfl⟩
    have hboundsym : ∀ r : ℝ, ∃ s : ℝ, ∀ u v : ℂ, (u, v) ∈ Prod.swap '' C → ‖u‖ ≤ r → ‖v‖ ≤ s := by
      intro r
      obtain ⟨s, hs⟩ := hhor r
      refine ⟨s, fun u v huv hu => ?_⟩
      obtain ⟨⟨u', v'⟩, h', he⟩ := huv
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hs _ _ h' hu
    exact not_escapes_snd_of_mem hTsym hboundsym ⟨(x, y), hpC, rfl⟩ hy' hx
  -- extremal values on `Q`
  obtain ⟨m, hm, hmQ⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ Q, m ≤ green c' b' p.2 := by
    rcases Q.eq_empty_or_nonempty with hE | hne
    · exact ⟨1, one_pos, fun p hp => by rw [hE] at hp; exact hp.elim⟩
    · obtain ⟨p0, hp0, hmin⟩ := hQc.exists_isMinOn hne hcont
      exact ⟨green c' b' p0.2, hposQ p0 hp0, fun p hp => hmin hp⟩
  obtain ⟨M', hM'pos, hM'Q⟩ : ∃ M' : ℝ, 0 < M' ∧ ∀ p ∈ Q, green c' b' p.2 ≤ M' := by
    obtain ⟨K, hK⟩ := hQc.exists_bound_of_continuousOn hcont
    refine ⟨max K 1, by positivity, fun p hp => ?_⟩
    have := hK p hp
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  refine ⟨m / (1024 * M), M' / M, by positivity, by positivity, fun x y hxy hxM => ?_⟩
  by_cases hx : Escapes c x
  · have hg := hb.green_pos hx (b := b)
    -- choose the level `n` putting the orbit into the fundamental annulus
    have hex : ∃ n : ℕ, M ≤ (2 : ℝ) ^ (10 * n) * green c b x := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / green c b x) (show (1 : ℝ) < 2 ^ 10 by norm_num)
      refine ⟨n, ?_⟩
      rw [pow_mul]
      have := (div_lt_iff₀ hg).mp hn
      linarith
    classical
    set n := Nat.find hex with hn
    have hnM : M ≤ (2 : ℝ) ^ (10 * n) * green c b x := Nat.find_spec hex
    have hnM' : (2 : ℝ) ^ (10 * n) * green c b x ≤ 1024 * M := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0, mul_zero, pow_zero, one_mul]; linarith
      · have hprev := Nat.find_min hex (show n - 1 < n by omega)
        push Not at hprev
        have hsplit : 10 * n = 10 * (n - 1) + 10 := by omega
        rw [hsplit, pow_add]
        have : (2 : ℝ) ^ 10 = 1024 := by norm_num
        rw [this]
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (10 * (n - 1))]
    have hmem := hT.iterate n hxy
    rw [iterate_prodMap_ten] at hmem
    have hgx := hb.green_iterate (10 * n) x
    have hgy := hb'.green_iterate (10 * n) y
    have hQmem : ((Tantibar c)^[10 * n] x, (Tantibar c')^[10 * n] y) ∈ Q :=
      ⟨hmem, by rw [mem_preimage, mem_setOf_eq, hgx]; exact ⟨hnM, hnM'⟩⟩
    have hlow := hmQ _ hQmem
    have hup := hM'Q _ hQmem
    simp only at hlow hup
    rw [hgy] at hlow hup
    have h2pos : (0 : ℝ) < 2 ^ (10 * n) := by positivity
    constructor
    · -- `m ≤ 2^(10n) g' y` and `2^(10n) g x ≤ 1024 M`
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hM]
      nlinarith
  · have hy : ¬ Escapes c' y := not_escapes_snd_of_mem hT hbound hxy hx
    rw [green_of_not_escapes hx, green_of_not_escapes hy, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩

end Submission.Obl.basin_graph_saturation_local_equations
