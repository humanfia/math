-- Adapted from this LOT tree, o070/x0183 at fb27250, CrossingCutoff.lean.
-- Adapted from this LOT tree, o060/9d078db at 9d078db, CrossingCutoff.lean.
-- Adapted from this LOT tree, o060/x0156 at e7784ef, CrossingCutoff.lean.
import Submission.Lib.CoulombTrialData

/-! # Choosing one cutoff for all bounded crossing levels and sample pairs -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.CoulombTrialData
open Set Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

theorem forced_mono {ρ : ℝ → ℝ} {δ δ' l l' v v' : ℝ} (hd : δ ≤ δ') (hl : l ≤ l') (hv : v' ≤ v)
    (C : ForcedCrossing g h ρ δ l v) : ForcedCrossing g h ρ δ' l' v' := by
  obtain ⟨B,Φ,A,hB,hΦ,mag,spin,first,last,der⟩ := C
  exact ⟨B,Φ,A,hB,hΦ,fun t x j => (mag t x j).trans hd,spin,fun t ht => (first t ht).trans hl,
    fun t ht => hv.trans (last t ht),der⟩

/-- Sequential comparison with the exact limiting levels supplies the frozen
positive allowance simultaneously at all bounded levels on finitely many ramps. -/
theorem forced_cutoff {Q : Type*} [Finite Q] (ρ : Q → Q → ℝ → ℝ) (B : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (cross : ℕ → Q → Q → ℝ → ℝ → Prop)
    (limits : ∀ p q (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (l' v' : ℕ → ℝ) (l v : ℝ),
      (∀ n, |l' n| ≤ B ∧ |v' n| ≤ B ∧ cross (k n) p q (l' n) (v' n)) →
      Tendsto l' atTop (𝓝 l) → Tendsto v' atTop (𝓝 v) → ForcedCrossing g h (ρ p q) δ l v) :
    ∀ᶠ n : ℕ in atTop, ∀ p q l v, |l| ≤ B → |v| ≤ B → cross n p q l v →
      ForcedCrossing g h (ρ p q) δ (l+δ) (v-δ) := by
  classical
  apply eventually_all.mpr
  intro p
  apply eventually_all.mpr
  intro q
  by_contra fail
  have bad (n : ℕ) : ∃ k ≥ n, ∃ l v, |l| ≤ B ∧ |v| ≤ B ∧ cross k p q l v ∧
      ¬ForcedCrossing g h (ρ p q) δ (l+δ) (v-δ) := by
    by_contra! good
    apply fail
    filter_upwards [eventually_ge_atTop n] with k hk l v hl hv hc
    exact good k hk l v hl hv hc
  choose k hk lo hi hlo hhi hc bad using bad
  let x := fun n => (lo n,hi n)
  have inc (n : ℕ) : x n ∈ Icc (-B) B ×ˢ Icc (-B) B := ⟨abs_le.mp (hlo n),abs_le.mp (hhi n)⟩
  obtain ⟨w,_,φ,hφ,hw⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq inc
  have ll : Tendsto (lo ∘ φ) atTop (𝓝 w.1) := (continuous_fst.tendsto w).comp hw
  have vv : Tendsto (hi ∘ φ) atTop (𝓝 w.2) := (continuous_snd.tendsto w).comp hw
  have grow : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have witness := limits p q (k ∘ φ) (grow.comp hφ.tendsto_atTop) (lo ∘ φ) (hi ∘ φ) w.1 w.2
    (fun n => ⟨hlo _,hhi _,hc _⟩) ll vv
  have low := (tendsto_const_nhds (x := w.1-δ)).eventually_lt ll (by linarith)
  have high := vv.eventually_lt (tendsto_const_nhds (x := w.2+δ)) (by linarith)
  obtain ⟨n,hn,hn'⟩ := (low.and high).exists
  exact bad (φ n) (forced_mono g h le_rfl (by change w.1-δ < lo (φ n) at hn; linarith)
    (by change hi (φ n) < w.2+δ at hn'; linarith) witness)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings
