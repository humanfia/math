import Submission.Obl.k4_critical_derivative_evaluation_lists.AffineEntries
import Submission.Obl.k4_critical_derivative_evaluation_lists.ObserverOutput

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set
open scoped ENNReal Classical

noncomputable section
namespace Data

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

theorem AssignmentLevel.fitted_nonempty (h : cfg.Valid) {k : ℕ} {s : ℝ}
    (lev : cfg.AssignmentLevel k s) (i : Fin (cfg.n k s)) : (cfg.B k s i).Nonempty := by
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hK : 0 < cfg.K k := by linarith [h.subpower.1 k]
  have hH : 0 < cfg.timeLength k s := by unfold timeLength; positivity
  have hν : 0 < cfg.ν k (cfg.A k s i) := by
    apply lt_of_lt_of_le _ (lev.prior_lower i)
    apply ENNReal.ofReal_pos.mpr
    positivity
  have hfloor : 0 < ENNReal.ofReal (cfg.timeLength k s / cfg.K k) * cfg.ν k (cfg.A k s i) :=
    ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (div_pos hH hK), hν⟩
  by_contra hno
  have he : cfg.B k s i = ∅ := Set.not_nonempty_iff_eq_empty.mp hno
  have hh := lev.witness_lower i
  simp only [he, Set.empty_prod, measure_empty] at hh
  exact hfloor.not_ge hh

theorem AssignmentLevel.transverse_width_le (h : cfg.Valid) {k : ℕ} {s : ℝ}
    (lev : cfg.AssignmentLevel k s) :
    cfg.K k * cfg.timeLength k s * cfg.N k ^ (-cfg.ℓ * s) ≤ cfg.K k ^ 2 * cfg.N k ^ (-s) := by
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hK : 0 < cfg.K k := by linarith [h.subpower.1 k]
  have hg : 0 < cfg.N k ^ (-cfg.κ * s) := Real.rpow_pos_of_pos hN _
  have ht := (time_length_comparison hN hK lev.time_lower lev.time_upper).1
  have ht' : cfg.timeLength k s ≤ cfg.K k * cfg.N k ^ (-cfg.κ * s) := by
    have hh := (div_le_iff₀ hK).mp ht
    simpa only [timeLength, mul_comm] using hh
  have hsquare : (cfg.N k ^ (-cfg.κ * s)) ^ 2 = cfg.N k ^ (-s) := by
    rw [pow_two, ← Real.rpow_add hN]
    congr 1
    nlinarith only [congrArg (fun r : ℝ => r * s) h.critical_rate]
  rw [h.horizontal_rate]
  calc
    _ ≤ cfg.K k * (cfg.K k * cfg.N k ^ (-cfg.κ * s)) * cfg.N k ^ (-cfg.κ * s) := by
      gcongr
    _ = cfg.K k ^ 2 * (cfg.N k ^ (-cfg.κ * s)) ^ 2 := by ring
    _ = _ := by rw [hsquare]

/-- Only the actual full-block affine entries and original normalized observer
are used to turn coarse derivative lists into the exact frozen ListAt output. -/
theorem AssignmentLevel.listAt_of_coarse_lists
    (h : cfg.Valid) {k : ℕ} {s η D δv δt J L : ℝ}
    (lev : cfg.AssignmentLevel k s) (hs : 0 ≤ s)
    (σ : Measure (α × ℝ)) (hσ : σ ≤ cfg.ρ k)
    (hmass : ENNReal.ofReal (cfg.N k ^ (-η)) ≤ σ univ)
    (G : Set (α × ℝ)) (hG : ∀ᵐ p ∂σ, p ∈ G)
    (hb : ∀ p ∈ G, ∀ e, |cfg.b k p.1 e| ≤ 4 * cfg.K k ^ 2)
    (ht : ∀ p ∈ G, p.2 ∈ Icc (0 : ℝ) 1)
    (hdef : ∀ p ∈ G, |cfg.b k p.1 4 + cfg.b k p.1 0| ≤ cfg.N k ^ (-s))
    (hD : 0 < D) (hδv : 0 < δv) (hδt : 0 < δt) (hJ : 1 ≤ J)
    (hDa : cfg.N k ^ (-s) ≤ J * D) (hL : 0 ≤ L)
    (hHξa : cfg.timeLength k s * cfg.N k ^ (-(200 * s)) ≤ cfg.N k ^ (-s))
    (hξa : cfg.N k ^ (-(200 * s)) ≤ cfg.N k ^ (-s))
    (hHξt : cfg.timeLength k s * cfg.N k ^ (-(200 * s)) ≤ δt)
    (hξv : cfg.N k ^ (-(200 * s)) ≤ δv)
    (hcount : (32 * (4 * cfg.K k ^ 2) * (8 * cfg.K k ^ 4) * J + 6) ^ 5 * L ≤ cfg.N k ^ η)
    (oldLists : (ℤ × (Fin 2 → ℤ)) → ℤ → ℤ → Finset ℤ)
    (hlist : ∀ g u j, ((oldLists g u j).card : ℝ) ≤ L)
    (hmem : ∀ᵐ p ∂σ, ⌊cfg.b k p.1 5 / cfg.N k ^ (-s)⌋ ∈
      oldLists (coarseGroup D δv (cfg.b k p.1)) ⌊p.2 / δt⌋
        ⌊(cfg.b k p.1 2 + p.2 * cfg.b k p.1 5) / cfg.N k ^ (-s)⌋) :
    cfg.ListAt k s η := by
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hK : 1 ≤ cfg.K k := h.subpower.1 k
  have hK0 : 0 ≤ cfg.K k := by linarith
  have hKobs : 1 ≤ 4 * cfg.K k ^ 2 := by nlinarith
  have hMobs : 1 ≤ 8 * cfg.K k ^ 4 := by
    have hh := pow_le_pow_right₀ hK (show 1 ≤ 4 by norm_num)
    norm_num at hh
    nlinarith
  have hKle : cfg.K k ≤ 4 * cfg.K k ^ 2 := by nlinarith
  have hentries : ∀ i : Fin (cfg.n k s), ∃ A : Fin 4 → ℝ,
      (∀ e : Fin 3, |A e.succ| ≤ 8 * cfg.K k ^ 4) ∧
      ∀ l ∈ cfg.B k s i, ∀ t ∈ I (cfg.T k s) (cfg.j k s i),
        |cfg.b k l 2 + t * cfg.b k l 5 - (A 0 + A 1 * t +
          A 2 * (cfg.b k l 0 + t * cfg.b k l 3) + A 3 * (cfg.b k l 1 + t * cfg.b k l 4))| ≤
          cfg.K k * cfg.N k ^ (-s) := by
    intro i
    obtain ⟨l, hl⟩ := lev.fitted_nonempty h i
    let t₀ := ((cfg.j k s i : ℕ) : ℝ) / (2 : ℝ) ^ cfg.T k s
    have ht₀ : t₀ ∈ I (cfg.T k s) (cfg.j k s i) := by
      refine ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
    obtain ⟨A, _, hA, hfit⟩ := lev.active_affine_entry h hs i l hl t₀ ht₀
    exact ⟨A, hA, hfit⟩
  choose A hA hfit using hentries
  let occurs : Fin (cfg.n k s) → (α × ℝ) → Prop := fun i p =>
    p.1 ∈ cfg.B k s i ∧ p.2 ∈ I (cfg.T k s) (cfg.j k s i)
  let t₀ := fun i : Fin (cfg.n k s) => ((cfg.j k s i : ℕ) : ℝ) / (2 : ℝ) ^ cfg.T k s
  let Z₀ := fun i => cfg.c k s i 0 + t₀ i * cfg.c k s i 1
  obtain ⟨lists, hcard, hsuccess⟩ := horizontal_observer_derivative_lists σ G hG
    (fun p : α × ℝ => cfg.b k p.1) Prod.snd occurs (cfg.c k s) A t₀ Z₀
    D (cfg.N k ^ (-s)) δv δt (cfg.timeLength k s) (cfg.N k ^ (-(200 * s)))
    (4 * cfg.K k ^ 2) (8 * cfg.K k ^ 4) J L hD (Real.rpow_pos_of_pos hN _)
    hδv hδt (by unfold timeLength; positivity) (Real.rpow_pos_of_pos hN _)
    hKobs hMobs hJ hDa hL hHξa hξa hHξt hξv hb
    (fun p hp => by rw [abs_of_nonneg (ht p hp).1]; exact (ht p hp).2) hdef
    (fun i => (lev.coefficient_bound i 3).trans hKle)
    (fun i => (lev.coefficient_bound i 4).trans hKle) hA
    (by
      intro i p hp hocc
      have hh := (lev.geometry i p.1 (lev.fitted_subset i hocc.1) p.2 hocc.2).2.1
      have hwidth := lev.transverse_width_le h
      exact hh.trans (hwidth.trans (by nlinarith [Real.rpow_nonneg hN.le (-s)])))
    (fun i p hp hocc => (hfit i p.1 hocc.1 p.2 hocc.2).trans
      (mul_le_mul_of_nonneg_right hKle (Real.rpow_nonneg hN.le _))) oldLists hlist hmem
  refine ⟨σ, lists, hσ, hmass, fun i q v => (hcard i q v).trans hcount, ?_⟩
  intro i
  filter_upwards [hsuccess i] with p hp hB hI
  exact hp ⟨hB, hI⟩

end Data
end
end Submission.Obl.k4_critical_derivative_evaluation_lists
