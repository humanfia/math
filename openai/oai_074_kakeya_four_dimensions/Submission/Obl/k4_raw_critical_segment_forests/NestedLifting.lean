import Submission.Obl.k4_raw_critical_segment_forests.RemainderLift
import Submission.Obl.k4_scalar_terminal_chart_packet_extraction.Asymptotic

/-!
# Nested normalization from normalization through given parents

`NestedNormalization` follows from `ParentRemainderConstruction` and the accepted
terminal lifting of o183 (`Remainder.liftAtlas_trueAt`, its slack bounds and the
nesting lemmas in `ParentRemainder.lean`).  The remainder's parent atlases are
sub-atlases of the given parents, so the nesting passes to the given parents.
-/

namespace Submission.Obl.k4_raw_critical_segment_forests

open MeasureTheory Filter
open Submission.Obl.k4_finite_width_output_exclusion

/-- A given o153 known parent is an o183 known parent, with time exponent `M`, width
exponent `0` and doubled slack exponent. -/
theorem knownParentAt_of_knownParent {G : Data} (hG : Valid G) {M D : ℕ} {r ε κ : ℝ}
    {k : ℕ} {a : Atlas G k} (hε : 0 ≤ ε) (ha : KnownParent G M D r ε κ a) :
    KnownParentAt (toL G) M D r (M : ℝ) 0 (2 * ε) (atlasToL a κ) a.lst := by
  obtain ⟨hκ1, hK, hκε, hT, ⟨hC, hsep, hcharts, hmass⟩, hlst⟩ := ha
  have hN1 : 1 ≤ G.N k := hG.scale_ge_one k
  have hNpos : 0 < G.N k := hG.scale_pos k
  have hκ0 : 0 ≤ κ := le_trans zero_le_one hκ1
  have hpow2 : G.N k ^ ε ≤ G.N k ^ (2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  refine ⟨hκ1, hK, hκε.trans hpow2, ?_, ?_, hC, hsep, hlst, hcharts, hmass⟩
  · change (2 : ℝ) ^ a.T ≤ G.N k ^ ((M : ℝ) + 2 * ε)
    apply hT.trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  · intro b
    change |Matrix.det (a.Q b)| * (4 : ℝ) ^ a.T ≤ G.N k ^ (-0 + 2 * ε)
    have hb := det_time_bound hκ0 (hcharts b)
    apply hb.trans
    have hsq : κ ^ 2 ≤ (G.N k ^ ε) ^ 2 := pow_le_pow_left₀ hκ0 hκε 2
    apply hsq.trans (le_of_eq _)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1
    push_cast
    ring

/-- **Nested normalization** from normalization through given parents. -/
theorem nestedNormalization_of_parentRemainder (hPR : ParentRemainderConstruction) :
    NestedNormalization := by
  intro G hG r hr hrL M D φ ε κ par hφ hε hεlim hpar
  let p : LData := toL G
  let parL : (n : ℕ) → LAtlas p (φ n) := fun n => atlasToL (par n) (κ n)
  have hknown : ∀ n, KnownParentAt p M D r (M : ℝ) 0 (2 * ε n) (parL n) (par n).lst :=
    fun n => knownParentAt_of_knownParent hG (hε n).le (hpar n)
  have hε2 : Tendsto (fun n => 2 * ε n) atTop (nhds 0) := by
    simpa using hεlim.const_mul 2
  obtain ⟨q', rem, ψ, hψ, hsub⟩ := hPR p hG r (M : ℝ) 0 hr hrL M D φ (fun n => 2 * ε n)
    parL (fun n => (par n).lst) hφ (fun n => by have := hε n; positivity) hε2 hknown
  choose e he using hsub
  have hk : ∀ n, rem.φ n = φ (ψ n) := fun n => (he n).1
  refine ⟨ofL q', ψ, rem.valid, rem.length, rem.density_cap, rem.angular_rate,
    rem.angular_range, hψ, fun n => (rem.same_base n).trans (by rw [hk n]; rfl), ?_⟩
  exact atlasLift_of_sub_remainder hG hr hrL rem (fun n => ⟨e n, he n⟩)

end Submission.Obl.k4_raw_critical_segment_forests
