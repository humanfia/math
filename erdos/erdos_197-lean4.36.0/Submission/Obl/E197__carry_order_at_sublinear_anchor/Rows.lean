import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.AnchorComparison

namespace Submission.Obl.E197__carry_order_at_sublinear_anchor

open MeasureTheory Filter Set Function
open Submission.Lib.RankedDilation
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- Reflect a sampled site in the progression whose first value is the anchor. -/
def rowReflection (N : ℝ) (ω : Phase) (a : ℕ) (z : ℝ × Phase) : ℝ × Phase :=
  (2*z.1 - (a : ℝ)/N, (2 : ℕ) • z.2 - a • ω)

theorem continuous_rowReflection (N : ℝ) (ω : Phase) (a : ℕ) :
    Continuous (rowReflection N ω a) :=
  ((continuous_const.mul continuous_fst).sub continuous_const).prodMk
    (((continuous_nsmul 2).comp continuous_snd).sub continuous_const)

/-- If the two sampled ranks lie in these windows, the midpoint rank lies
strictly between the anchor and the target. -/
def orderedWindows (r : ℝ) (l q : Label) : Prop :=
  (r < l.rankLower ∧ (l.rankUpper : ℝ) ≤ q.rankLower) ∨
    ((l.rankUpper : ℝ) < r ∧ (q.rankUpper : ℝ) ≤ l.rankLower)

private theorem excludes_target {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    {N : ℝ} (hN : 0 < N) (ω : Phase) {c : Bool} {l q : Label}
    (hl : l.colour = c) (hq : q.colour = c) {a : ℕ}
    (hord : orderedWindows (rankAt (e c) N a) l q)
    (u v : Bool × ℕ) (hAP : e c a + e v.1 v.2 = e u.1 u.2 + e u.1 u.2)
    (hu : rankedPoint e N (fun n ↦ n • ω) u ∈ l.window) :
    rankedPoint e N (fun n ↦ n • ω) v ∉ q.window := by
  intro hv
  rcases u with ⟨b,j⟩
  rcases v with ⟨d,k⟩
  change _ ∧ _ ∧ b = l.colour ∧ rankAt (e b) N j ∈ Ioo _ _ at hu
  change _ ∧ _ ∧ d = q.colour ∧ rankAt (e d) N k ∈ Ioo _ _ at hv
  obtain ⟨-, -, hb, hj⟩ := hu
  obtain ⟨-, -, hd, hk⟩ := hv
  rw [hl] at hb
  rw [hq] at hd
  subst b
  subst d
  have hr := monotone_rankAt (e c) hN.le
  rcases hord with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have haj := hr.reflect_lt (h₁.trans hj.1)
    have hjk := hr.reflect_lt ((hj.2.trans_le h₂).trans hk.1)
    exact he.2 c ⟨a,j,k,haj,hjk, fun h ↦ (haj.trans hjk).ne (he.1.1 c h), hAP⟩
  · have hja := hr.reflect_lt (hj.2.trans h₁)
    have hkj := hr.reflect_lt ((hk.2.trans_le h₂).trans hj.1)
    exact he.2 c ⟨k,j,a,hkj,hja, fun h ↦ (hkj.trans hja).ne (he.1.1 c h),
      (Nat.add_comm _ _).trans hAP⟩

private theorem mass_of_rows {e : Bool → ℕ → ℕ} (hp : IsEnumerationPartition e)
    {N : ℝ} (hN : 0 < N) (ω : Phase) {S : Set Entry} (hS : MeasurableSet S) :
    (rankedFiniteMeasure hp hN (fun n ↦ n • ω) : Measure Entry) S =
    ∑' u : ↥{u : Bool × ℕ | rankedPoint e N (fun n ↦ n • ω) u ∈ S},
      ENNReal.ofReal (enumerationWeight N (e u.val.1 u.val.2)) := by
  classical
  rw [rankedFiniteMeasure_eq_sum, Measure.sum_apply _ hS,
    tsum_subtype (s := {u : Bool × ℕ | rankedPoint e N (fun n ↦ n • ω) u ∈ S})
      (f := fun u : Bool × ℕ ↦ ENNReal.ofReal (enumerationWeight N (e u.1 u.2)))]
  apply tsum_congr
  intro u
  by_cases h : rankedPoint e N (fun n ↦ n • ω) u ∈ S <;>
    simp [smul_apply, Measure.dirac_apply' _ hS, h]

/-- Reflection is injective on the source entries in a positive band. Its
image avoids the target window, and the exponential weights on each matched
pair have bounded ratio on that band. -/
theorem reflected_row_le {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    {N : ℝ} (hN : 0 < N) (ω : Phase) {c : Bool} {l q : Label}
    (hl : l.colour = c) (hq : q.colour = c) (a : ℕ)
    (hsmall : (e c a : ℝ) / N ≤ l.realLower)
    (hord : orderedWindows (rankAt (e c) N a) l q) :
    let row : Measure Entry := rankedFiniteMeasure he.1 hN (fun n ↦ n • ω)
    Measure.map (rowReflection N ω (e c a) ∘ Prod.fst) (row.restrict l.window) ≤
      ENNReal.ofReal (Real.exp l.realUpper) • Measure.map Prod.fst (row.restrict q.windowᶜ) := by
  classical
  dsimp only
  let pt := rankedPoint e N (fun n ↦ n • ω)
  let n (u : Bool × ℕ) := e u.1 u.2
  let A := e c a
  let f := rowReflection N ω A
  have hf : Measurable f := (continuous_rowReflection ..).measurable
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [Measure.map_apply (hf.comp measurable_fst) hB, Measure.restrict_apply
      ((hf.comp measurable_fst) hB), smul_apply, Measure.map_apply measurable_fst hB,
      Measure.restrict_apply (measurable_fst hB),
      mass_of_rows (e := e) he.1 hN ω (((hf.comp measurable_fst) hB).inter (measurableSet_window l)),
      mass_of_rows (e := e) he.1 hN ω ((measurable_fst hB).inter (measurableSet_window q).compl)]
  let S := {u : Bool × ℕ | f (pt u).1 ∈ B ∧ pt u ∈ l.window}
  let D := {u : Bool × ℕ | (pt u).1 ∈ B ∧ pt u ∉ q.window}
  have source_gt (u : S) : A < n u := by
    have hx := u.property.2.2.1.1
    change (l.realLower : ℝ) < (n u : ℝ)/N at hx
    exact_mod_cast (div_lt_div_iff_of_pos_right hN).mp (hsmall.trans_lt hx)
  let hp : IsEnumerationPartition e := he.1
  let target (u : S) := hp.equiv.symm (2*n u - A - 1)
  have hAP (u : S) : A + n (target u) = n u + n u := by
    have h := hp.equiv_add_one (target u)
    change hp.equiv (hp.equiv.symm _) + 1 = n (target u) at h
    rw [Equiv.apply_symm_apply] at h
    have := source_gt u
    omega
  have hpt (u : S) : (pt (target u)).1 = f (pt u).1 := by
    have hr : (A : ℝ) + n (target u) = (n u : ℝ) + n u := by exact_mod_cast hAP u
    have hg := congrArg (fun t : ℕ ↦ t • ω) (hAP u)
    simp only [add_nsmul] at hg
    change ((n (target u) : ℝ)/N, n (target u) • ω) =
      (2 * ((n u : ℝ)/N) - (A : ℝ)/N, 2 • (n u • ω) - A • ω)
    exact Prod.ext (by rw [← mul_div_assoc, ← sub_div]; exact congrArg (· / N) (by linarith : (n (target u) : ℝ) = 2 * n u - A))
      (by rw [two_nsmul, eq_sub_iff_add_eq, add_comm]; exact hg)
  let matchEntry (u : S) : D := ⟨target u, (hpt u).symm ▸ u.property.1,
    excludes_target he hN ω hl hq hord _ _ (hAP u) u.property.2⟩
  have hinj : Injective matchEntry := by
    intro u v heq
    have heq' := congrArg (fun p : D ↦ n p) heq
    change n (target u) = n (target v) at heq'
    apply Subtype.ext
    apply hp.injective
    change n u = n v
    have := hAP u
    have := hAP v
    omega
  let K := ENNReal.ofReal (Real.exp l.realUpper)
  change (∑' u : S, ENNReal.ofReal (enumerationWeight N (n u))) ≤
    K * ∑' v : D, ENNReal.ofReal (enumerationWeight N (n v))
  rw [← ENNReal.tsum_mul_left]
  refine (tsum_le_tsum (fun u : S ↦ ?_)).trans
    (tsum_comp_le_tsum_of_injective hinj (fun v : D ↦ K * ENNReal.ofReal (enumerationWeight N (n v))))
  change ENNReal.ofReal (Real.exp (-(n u : ℝ)/N)/N) ≤
    ENNReal.ofReal (Real.exp l.realUpper) * ENNReal.ofReal (Real.exp (-(n (target u) : ℝ)/N)/N)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_div_assoc, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ hN.le
  apply Real.exp_le_exp.mpr
  have hup := u.property.2.2.1.2
  change (n u : ℝ) / N < l.realUpper at hup
  have hr : (A : ℝ) + n (target u) = (n u : ℝ) + n u := by exact_mod_cast hAP u
  have hA : 0 ≤ (A : ℝ) := Nat.cast_nonneg _
  rw [neg_div, neg_div]
  have hle : (n (target u) : ℝ)/N ≤ (n u : ℝ)/N + (n u : ℝ)/N := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  linarith

end
end Submission.Obl.E197__carry_order_at_sublinear_anchor
