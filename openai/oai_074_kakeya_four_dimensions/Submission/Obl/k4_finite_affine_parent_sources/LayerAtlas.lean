-- Adapted from o232 (k4_finite_positive_prepared_models), session branches merged: x0891 1eea2098, x0807 96b53fe0, x0812 ed32fd12, x0923 e804508c; namespace and module path renamed to k4_finite_affine_parent_sources.
import Submission.Obl.k4_finite_affine_parent_sources.PathMass
import Submission.Obl.k4_raw_critical_segment_forests.Saturation
import Submission.Obl.k4_raw_critical_segment_forests.PriorInverse
import Submission.Obl.k4_true_forest_own_depth_preparation.ForestEnumeration

namespace Submission.Obl.k4_finite_affine_parent_sources

open MeasureTheory Set
open scoped Classical

noncomputable section

private lemma restrictedList_mem {C C' : ℕ} (emb : Fin C' ↪ Fin C)
    (s : Finset (Fin C)) (b : Fin C') (hb : emb b ∈ s) :
    b ∈ Submission.Obl.k4_true_forest_own_depth_preparation.restrictedList emb s := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩

abbrev PathData.LevelLabel {W : ℕ} (p : PathData W) (i : ℕ) := {b : Fin p.C // p.lev b = i}

def PathData.levelCount {W : ℕ} (p : PathData W) (i : ℕ) : ℕ := Fintype.card (p.LevelLabel i)

def PathData.levelEquiv {W : ℕ} (p : PathData W) (i : ℕ) :
    Fin (p.levelCount i) ≃ p.LevelLabel i := (Fintype.equivFin (p.LevelLabel i)).symm

def PathData.levelLabel {W : ℕ} (p : PathData W) (i : ℕ) : Fin (p.levelCount i) ↪ Fin p.C :=
  (p.levelEquiv i).toEmbedding.trans (Function.Embedding.subtype _)

lemma PathData.levelLabel_level {W : ℕ} (p : PathData W) (i : ℕ) (b : Fin (p.levelCount i)) :
    p.lev (p.levelLabel i b) = i := (p.levelEquiv i b).property

/-- Regard one actual path level as the accepted prepared-parent atlas.
This is a relabeling only; the full assignments, counted sets and tests
remain those of the supplied path. -/
def PathData.levelAtlas (G : Submission.Obl.k4_finite_width_output_exclusion.Data)
    (k : ℕ) (p : PathData (G.W k)) (i : ℕ)
    (hbin : ∀ b, p.lev b = i → p.bin b < 2 ^ p.T i) :
    Submission.Obl.k4_finite_width_output_exclusion.Atlas G k where
  T := p.T i
  C := p.levelCount i
  γ := fun b => p.world (p.levelLabel i b)
  j := fun b => ⟨p.bin (p.levelLabel i b), hbin _ (p.levelLabel_level i b)⟩
  c := fun b => p.center (p.levelLabel i b)
  u := fun b => p.velocity (p.levelLabel i b)
  Q := fun b => p.frame (p.levelLabel i b)
  R := fun b => p.test (p.levelLabel i b)
  A := fun b => p.assigned (p.levelLabel i b)
  F := fun b => p.counted (p.levelLabel i b)
  lst := fun w o => Submission.Obl.k4_true_forest_own_depth_preparation.restrictedList
    (p.levelLabel i) (p.lists i w o)

section

variable (G : Submission.Obl.k4_finite_width_output_exclusion.Data)
    (hG : Submission.Obl.k4_finite_width_output_exclusion.Valid G)
    {k m Mp Dp : ℕ} {p : PathData (G.W k)} {ℓ κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid ℓ (G.N k) G.L (G.ω k) (G.ν k) (G.E k) (G.B k) G.f
      κ₁ m s δ₀ Mp Dp σ)

include hG hp

/-- The all-label source floor and true chart data of a supplied level
satisfy the accepted PreparedParent interface after harmless slack and
format enlargement. -/
theorem PathData.Valid.levelAtlas_prepared
    (i : ℕ) (hi : i < m) (M : ℕ) (hM : Mp ≤ M)
    (κ ε : ℝ) (hκ : p.κ ≤ κ) (hK : G.K k ≤ κ) (hε : κ ≤ G.N k ^ ε)
    (hTime : (2 : ℝ) ^ p.T i ≤ G.N k ^ M) :
    let hbin := fun b hb => by simpa only [hb] using hp.label_bin b
    Submission.Obl.k4_raw_critical_segment_forests.PreparedParent G M Dp (p.r i) ε κ
      (p.levelAtlas G k i hbin) := by
  dsimp only
  let hbin : ∀ b, p.lev b = i → p.bin b < 2 ^ p.T i :=
    fun b hb => by simpa only [hb] using hp.label_bin b
  let a := p.levelAtlas G k i hbin
  change Submission.Obl.k4_raw_critical_segment_forests.PreparedParent G M Dp (p.r i) ε κ a
  have hκpos : 0 < p.κ := lt_of_lt_of_le zero_lt_one hp.one_le_slack
  have hκone : 1 ≤ κ := hp.one_le_slack.trans hκ
  have hN : 1 ≤ G.N k := by have h := hG.1 k; linarith
  obtain ⟨M₀, D₀, hfmt⟩ := hG.2.2.2.2.2.2.2.2.1
  have hB (w : Fin (G.W k)) : 0 < G.B k w := ((hfmt k).2.2.2.1 w).2.1
  have hmass : (∑ b : Fin a.C, ENNReal.ofReal (G.ω k (a.γ b)) *
      Submission.Obl.k4_finite_width_output_exclusion.priorMass G k (a.γ b) (a.F b)) =
      ∑ b, if p.lev b = i then ENNReal.ofReal (G.ω k (p.world b)) *
        (G.ν k (p.world b)).prod volume (p.counted b) else 0 := by
    let f : Fin p.C → ENNReal := fun b => ENNReal.ofReal (G.ω k (p.world b)) *
      (G.ν k (p.world b)).prod volume (p.counted b)
    have hs : (∑ b, if p.lev b = i then f b else 0) = ∑ b : p.LevelLabel i, f b.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    rw [hs]
    exact (p.levelEquiv i).sum_comp (fun b : p.LevelLabel i => f b.val)
  refine ⟨hκone, hK, hε, hTime, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have hcard : a.C ≤ p.C := by
        exact (Fintype.card_subtype_le (fun b : Fin p.C => p.lev b = i)).trans_eq (Fintype.card_fin p.C)
      have hcardR : (a.C : ℝ) ≤ p.C := by exact_mod_cast hcard
      exact hcardR.trans ((hp.count_le).trans (pow_le_pow_right₀ hN hM))
    · intro b b' hne hw hj
      apply hp.assignment_disjoint _ _
        (fun h => hne ((p.levelLabel i).injective h))
        ((p.levelLabel_level i b).trans (p.levelLabel_level i b').symm) hw
      exact congrArg Fin.val hj
    · intro b
      let old := p.levelLabel i b
      have hold : p.lev old = i := p.levelLabel_level i b
      have hc := hp.chart old
      rw [hold] at hc
      apply Submission.Lib.K4XInterface.gchart_mono hc hN hM le_rfl hκpos hκ (hB _).le
      intro _
      have hs := hp.saturation old
      rw [hold] at hs
      refine ⟨?_, ?_, ?_⟩
      · apply (ENNReal.ofReal_le_ofReal ?_).trans hs.1
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hκ (by positivity)
      · apply hs.2.trans
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hκ (by positivity)) (abs_nonneg _)
      · intro z hz
        change b ∈ Submission.Obl.k4_true_forest_own_depth_preparation.restrictedList
          (p.levelLabel i) (p.lists i (p.world old)
            (Submission.Lib.K4XInterface.gobs (G.B k (p.world old))
              (Submission.Lib.K4XInterface.gδ (G.N k) (p.r i)) z))
        apply restrictedList_mem
        simpa only [hold] using hp.known old z hz
    · rw [hmass]
      exact (ENNReal.ofReal_le_ofReal (inv_anti₀ hκpos hκ)).trans
        (hp.level_bounds i hi).2.2.2.2.2
  · intro w o
    have hcardR : ((a.lst w o).card : ℝ) ≤ (p.lists i w o).card := by
      exact_mod_cast Submission.Obl.k4_true_forest_own_depth_preparation.restrictedList_card
        (p.levelLabel i) (p.lists i w o)
    exact hcardR.trans ((hp.list_bound i w o).trans hκ)

/-- Every original path label has positive full prior and two-sided
calibration at its own depth. This is exactly the accepted saturation
theorem, applied after the level relabeling above. -/
theorem PathData.Valid.full_prior_saturation
    (b : Fin p.C) (M : ℕ) (hM : Mp ≤ M)
    (κ ε : ℝ) (hκ : p.κ ≤ κ) (hK : G.K k ≤ κ) (hε : κ ≤ G.N k ^ ε)
    (hTime : (2 : ℝ) ^ p.T (p.lev b) ≤ G.N k ^ M) :
    0 < (G.ν k (p.world b) (p.assigned b)).toReal ∧
      G.N k ^ (-G.f (p.r (p.lev b))) * |(p.frame b).det| / κ ≤
        (G.ν k (p.world b) (p.assigned b)).toReal ∧
      (G.ν k (p.world b) (p.assigned b)).toReal ≤
        κ * G.N k ^ (-G.f (p.r (p.lev b))) * |(p.frame b).det| := by
  let i := p.lev b
  let hbin : ∀ c, p.lev c = i → p.bin c < 2 ^ p.T i :=
    fun c hc => by simpa only [hc] using hp.label_bin c
  have ha := PathData.Valid.levelAtlas_prepared G hG hp i (hp.label_level b)
    M hM κ ε hκ hK hε hTime
  let b' : Fin (p.levelCount i) := (p.levelEquiv i).symm ⟨b, rfl⟩
  have hb : p.levelLabel i b' = b := by
    exact congrArg Subtype.val ((p.levelEquiv i).apply_symm_apply ⟨b, rfl⟩)
  have h := Submission.Obl.k4_raw_critical_segment_forests.PreparedParent.prior_saturation
    hG ha b'
  simpa only [PathData.levelAtlas, hb] using h

/-- The accepted fixed polynomial inverse-prior budget is available for
each original path label, independently of all later restrictions. -/
theorem PathData.Valid.full_prior_inverse
    (b : Fin p.C) (M : ℕ) (hM : Mp ≤ M)
    (κ ε : ℝ) (hκ : p.κ ≤ κ) (hK : G.K k ≤ κ) (hε : κ ≤ G.N k ^ ε)
    (hεone : ε ≤ 1) (hTime : (2 : ℝ) ^ p.T (p.lev b) ≤ G.N k ^ M) :
    (G.ν k (p.world b) (p.assigned b)).toReal⁻¹ ≤
      G.N k ^ (2 * M + ⌈max (G.f (p.r (p.lev b))) 0⌉₊ + 1) := by
  let i := p.lev b
  have ha := PathData.Valid.levelAtlas_prepared G hG hp i (hp.label_level b)
    M hM κ ε hκ hK hε hTime
  let b' : Fin (p.levelCount i) := (p.levelEquiv i).symm ⟨b, rfl⟩
  have hb : p.levelLabel i b' = b := by
    exact congrArg Subtype.val ((p.levelEquiv i).apply_symm_apply ⟨b, rfl⟩)
  have h := Submission.Obl.k4_raw_critical_segment_forests.PreparedParent.prior_inverse
    hG ha hεone b'
  simpa only [PathData.levelAtlas, hb] using h

end

end

end Submission.Obl.k4_finite_affine_parent_sources
