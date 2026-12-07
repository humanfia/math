-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/Secants.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas
import ChallengeDeps

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion

private abbrev Lift := R3 × ℝ

/-- Secants between points of two affine lines lie in a subspace of
dimension at most three, including when either line is constant. -/
private theorem secant_space (A B : ℝ →ᵃ[ℝ] Lift) :
    ∃ W : Submodule ℝ Lift, W ≠ ⊤ ∧ ∀ x y : ℝ, A x - B y ∈ W := by
  let d : Fin 3 → Lift := ![A.linear 1, B.linear 1, A 0 - B 0]
  let W := Submodule.span ℝ (range d)
  have mem (i : Fin 3) : d i ∈ W := Submodule.subset_span (mem_range_self i)
  refine ⟨W, fun h => ?_, fun x y => ?_⟩
  · have hh := finrank_le_of_span_eq_top (v := d) h
    norm_num [Lift, Module.finrank_prod, LeanEval.KnotTheory.R3, finrank_euclideanSpace_fin] at hh
  · have eval (M : ℝ →ᵃ[ℝ] Lift) (t : ℝ) : M t = t • M.linear 1 + M 0 := by
      simpa only [vadd_eq_add, add_zero, ← map_smul, smul_eq_mul, mul_one] using
        M.map_vadd (0 : ℝ) t
    rw [eval A x, eval B y, show x • A.linear 1 + A 0 - (y • B.linear 1 + B 0) =
      (x • A.linear 1 - y • B.linear 1) + (A 0 - B 0) by abel]
    exact W.add_mem (W.sub_mem (W.smul_mem x (mem 0)) (W.smul_mem y (mem 1))) (mem 2)

/-- Directions with last coordinate one that lie in a proper linear subspace
form a nowhere dense affine set of possible tilts. -/
private theorem dense_directions (W : Submodule ℝ Lift) (hW : W ≠ ⊤) :
    IsOpen {v : R3 | (v,(1:ℝ)) ∉ W} ∧ Dense {v : R3 | (v,(1:ℝ)) ∉ W} := by
  let j := (AffineMap.id ℝ R3).prod (AffineMap.const ℝ R3 (1:ℝ))
  let S := (W : AffineSubspace ℝ Lift).comap j
  have hc := S.isClosed_of_finiteDimensional
  have hn : S ≠ ⊤ := by
    intro he
    have all (v : R3) : (v,(1:ℝ)) ∈ W := by
      change v ∈ S
      rw [he]
      trivial
    apply hW
    apply top_unique
    rintro ⟨v,s⟩ _
    have base := W.sub_mem (all v) (all 0)
    have vert := W.smul_mem s (all 0)
    have hh := W.add_mem base vert
    change (v - 0 + s • 0, (1:ℝ) - 1 + s * 1) ∈ W at hh
    simpa using hh
  refine ⟨hc.isOpen_compl, (isClosed_isNowhereDense_iff_compl.mp ⟨hc,?_⟩).2⟩
  apply hc.isNowhereDense_iff.mpr
  apply not_nonempty_iff_eq_empty.mp
  intro hi
  exact hn (S.affineSpan_coe.symm.trans (S.convex.interior_nonempty_iff_affineSpan_eq_top.mp hi))

/-- Adding an arbitrarily small vector multiple of a scalar polygonal function
separates every pair on which that function has different values. -/
theorem generic_tilt {g : ℝ → R3} {w : ℝ → ℝ} (hg : Formulas g) (hw : Formulas w)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : R3, ‖v‖ < δ ∧ ∀ s t, g s - w s • v = g t - w t • v → w s = w t := by
  classical
  obtain ⟨F,hF⟩ := hg.pair hw
  choose W hp hm using secant_space
  let O (p : F × F) := {v : R3 | (v,(1:ℝ)) ∉ W p.1.val p.2.val}
  have good (p : F × F) : IsOpen (O p) ∧ Dense (O p) := dense_directions _ (hp p.1.val p.2.val)
  obtain ⟨v,hv,hvδ⟩ := (dense_iInter_of_isOpen (fun p => (good p).1)
    (fun p => (good p).2)).exists_mem_open (isOpen_ball (x := (0:R3)) (ε := δ)) (nonempty_ball.mpr hδ)
  refine ⟨v, by simpa using hvδ, fun s t he => ?_⟩
  by_contra ne
  obtain ⟨A,hA,eA⟩ := hF s
  obtain ⟨B,hB,eB⟩ := hF t
  have diff : g s - g t = (w s - w t) • v := by
    rw [sub_smul]
    linear_combination (norm := module) he
  have hs : A s - B t = (w s - w t) • (v,(1:ℝ)) := by
    rw [← eA, ← eB]; exact Prod.ext diff (by simp)
  have hmem := (Submodule.smul_mem_iff (W A B) (sub_ne_zero.mpr ne)).mp (hs ▸ hm A B s t)
  exact (mem_iInter.mp hv (⟨A,hA⟩,⟨B,hB⟩)) hmem

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
