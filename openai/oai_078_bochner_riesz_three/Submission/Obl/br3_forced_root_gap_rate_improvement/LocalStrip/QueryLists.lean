-- Adapted from this LOT tree, obligation o150, session x0547, commit 54d5076d91ccd9bd1f7e7f2830e68536f547de98
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cell/LocalLists.lean
-- Shared candidate-query lists, with our literal strip grid and query definitions.
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.Geometry
import Submission.Lib.BR3PacketScore.ListBound
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

noncomputable def transported (S : PacketSystem) (i : Fin S.n) (k : ℤ) : E2 :=
  S.X i + (S.boxCenter k - 1 / 2) • S.V i

/-- The position cells within distance `N` mesh units of a point. -/
noncomputable def nearCells (ρ : ℝ) (x : E2) (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (⌊x 0 / ρ⌋ - N) (⌊x 0 / ρ⌋ + N) ×ˢ Finset.Icc (⌊x 1 / ρ⌋ - N) (⌊x 1 / ρ⌋ + N)

theorem card_nearCells (ρ : ℝ) (x : E2) (N : ℕ) :
    (nearCells ρ x N).card = (2 * N + 1) ^ 2 := by
  unfold nearCells
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
  congr 1 <;> omega

/-- A floor index within `R/ρ + 1` of another floor index. -/
theorem floor_close {ρ R x y : ℝ} (hρ : 0 < ρ) (hxy : |x - y| ≤ R) (N : ℕ)
    (hN : R / ρ + 1 ≤ N) : ⌊y / ρ⌋ ∈ Finset.Icc (⌊x / ρ⌋ - N) (⌊x / ρ⌋ + N) := by
  rw [Finset.mem_Icc]
  have h1 := Int.floor_le (x / ρ)
  have h2 := Int.lt_floor_add_one (x / ρ)
  have h3 := Int.floor_le (y / ρ)
  have h4 := Int.lt_floor_add_one (y / ρ)
  have hd : |x / ρ - y / ρ| ≤ R / ρ := by
    rw [← sub_div, abs_div, abs_of_pos hρ]
    exact div_le_div_of_nonneg_right hxy hρ.le
  rw [abs_le] at hd
  constructor
  · have : ((⌊x / ρ⌋ : ℤ) : ℝ) - N ≤ ((⌊y / ρ⌋ : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  · have : ((⌊y / ρ⌋ : ℤ) : ℝ) ≤ ((⌊x / ρ⌋ : ℤ) : ℝ) + N := by linarith
    exact_mod_cast this

/-- The queries compatible with a candidate atom at a time box. -/
noncomputable def queryList (S : PacketSystem) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (N : ℕ) (k : ℤ) (i : Fin S.n) : Finset Query :=
  (nearCells S.ρ0 (transported S i k) N).image (fun cell => (atomCell S width j off i, k, cell))

theorem card_queryList_le (S : PacketSystem) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (N : ℕ) (k : ℤ) (i : Fin S.n) : (queryList S width j off N k i).card ≤ (2 * N + 1) ^ 2 := by
  unfold queryList
  exact Finset.card_image_le.trans (card_nearCells _ _ _).le

/-- **Query list.** The query of a site is listed by its time box and any of its
candidates. -/
theorem query_mem_queryList (S : PacketSystem) (hρ0 : 0 < S.ρ0) {width Rc : ℝ} (j : Fin 16)
    (off : Fin 4 → ℝ) (F : Finset (Fin S.n)) (O : Fin S.m) (i : Fin S.n)
    (hi : i ∈ candidates S width j off Rc F (query S width j off O)) (N : ℕ)
    (hN : (Rc + S.ρ0) / S.ρ0 + 1 ≤ N) :
    query S width j off O ∈ queryList S width j off N (S.box (S.c O)) i := by
  classical
  unfold candidates at hi
  obtain ⟨-, hcell, hpos⟩ := Finset.mem_filter.mp hi
  unfold queryList
  refine Finset.mem_image.mpr ⟨(query S width j off O).2.2, ?_, ?_⟩
  · unfold nearCells
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · have h0 := hpos 0
      have hc : |(transported S i (S.box (S.c O))) 0 - S.refPos O 0| ≤ Rc + S.ρ0 := by
        have hcc : |S.refPos O 0 - cellCoord S.ρ0 (query S width j off O).2.2 0| ≤ S.ρ0 := by
          simp only [cellCoord, query, if_true]
          have h1 := Int.floor_le (S.refPos O 0 / S.ρ0)
          have h2 := Int.lt_floor_add_one (S.refPos O 0 / S.ρ0)
          have e : S.ρ0 * (S.refPos O 0 / S.ρ0) = S.refPos O 0 := by field_simp
          rw [abs_le]; constructor <;> nlinarith
        simp only [query] at h0
        have := abs_sub_le ((transported S i (S.box (S.c O))) 0)
          (cellCoord S.ρ0 (query S width j off O).2.2 0) (S.refPos O 0)
        unfold transported at this ⊢
        simp only [query] at this hcc
        rw [abs_sub_comm (cellCoord _ _ _) (S.refPos O 0)] at this
        linarith
      have := floor_close hρ0 hc N (by linarith)
      simpa [query] using this
    · have h0 := hpos 1
      have hc : |(transported S i (S.box (S.c O))) 1 - S.refPos O 1| ≤ Rc + S.ρ0 := by
        have hcc : |S.refPos O 1 - cellCoord S.ρ0 (query S width j off O).2.2 1| ≤ S.ρ0 := by
          simp only [cellCoord, query]
          simp only [show (1 : Fin 2) ≠ 0 from by decide, if_false]
          have h1 := Int.floor_le (S.refPos O 1 / S.ρ0)
          have h2 := Int.lt_floor_add_one (S.refPos O 1 / S.ρ0)
          have e : S.ρ0 * (S.refPos O 1 / S.ρ0) = S.refPos O 1 := by field_simp
          rw [abs_le]; constructor <;> nlinarith
        simp only [query] at h0
        have := abs_sub_le ((transported S i (S.box (S.c O))) 1)
          (cellCoord S.ρ0 (query S width j off O).2.2 1) (S.refPos O 1)
        unfold transported at this ⊢
        simp only [query] at this hcc
        rw [abs_sub_comm (cellCoord _ _ _) (S.refPos O 1)] at this
        linarith
      have := floor_close hρ0 hc N (by linarith)
      simpa [query] using this
  · simp only [query] at hcell ⊢
    rw [hcell]

/-- The actual current candidate and time box determine the query with
only the displayed finite tail-distance cost, on the FULL sample law. -/
theorem encoded_query_entropy {S : PacketSystem} {Ω C : Type*}
    [Fintype Ω] [Fintype C] [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass C]
    (hρ : 0 < S.ρ0) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (M : FiniteMenu (query S width j off))
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (site : Ω → Fin S.m) (atom : Ω → Fin S.n) (clock : Ω → C) (box : C → ℤ)
    (hclock : ∀ ω, 0 < p ω → box (clock ω) = S.box (S.c (site ω)))
    (F : Finset (Fin S.n)) {Rc : ℝ}
    (hcand : ∀ ω, 0 < p ω → atom ω ∈ candidates S width j off Rc F
      (query S width j off (site ω)))
    (N : ℕ) (hN : (Rc + S.ρ0) / S.ρ0 + 1 ≤ N) :
    conditional (tableMeasure p) (fun ω => M.index (site ω)) (fun ω => (clock ω, atom ω)) ≤
      2 * Real.log (2 * N + 1 : ℕ) := by
  letI : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hprob
  obtain ⟨ω₀, _, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => hp ω)).mp
    (show (0 : ℝ) < ∑ ω, p ω by rw [hprob]; norm_num)
  letI : Nonempty (Fin M.count) := ⟨M.index (site ω₀)⟩
  let list : C × Fin S.n → Finset (Fin M.count) := fun x =>
    Finset.univ.filter (fun z => M.decode z ∈ queryList S width j off N (box x.1) x.2)
  have hcard (x : C × Fin S.n) : (list x).card ≤ (2 * N + 1) ^ 2 := by
    calc
      _ = ((list x).image M.decode).card :=
        (Finset.card_image_iff.mpr M.decode_injective.injOn).symm
      _ ≤ (queryList S width j off N (box x.1) x.2).card :=
        Finset.card_le_card (by
          intro q hq
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
          exact (Finset.mem_filter.mp hz).2)
      _ ≤ _ := card_queryList_le S width j off N (box x.1) x.2
  have hmem (ω : Ω) (hω : 0 < p ω) : M.index (site ω) ∈ list (clock ω, atom ω) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [M.decode_index, hclock ω hω]
    exact query_mem_queryList S hρ j off F (site ω) (atom ω) (hcand ω hω) N hN
  have hh := conditional_le_log_of_ae_lists (tableMeasure p)
    (fun ω => M.index (site ω)) (fun ω => (clock ω, atom ω)) list
    (pow_pos (by omega : 0 < 2 * N + 1) 2) ?_ hcard
  · simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hh
  · filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
    exact hmem ω hω

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
