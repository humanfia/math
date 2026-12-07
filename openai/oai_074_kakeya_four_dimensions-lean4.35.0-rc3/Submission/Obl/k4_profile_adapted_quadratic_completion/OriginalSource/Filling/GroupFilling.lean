/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Filling/GroupFilling.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Filling/GroupFilling.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/GroupFilling.lean. Existing attributions are retained below.
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling.Broad.BaseVelocityBreadth
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Interface

/-!
# Base filling of one intercept group

A group of incidences whose trajectories each spend time at least `r` in it (long-time
incidences: every slice is empty or of length `≥ r`) has the product time ceiling `1 / r`
(`longTime_ceiling`). With affine base trajectories `a l + t (1, V l)` and velocity-strip caps
(every strip of width `δ` carries at most half of each occupied lattice cell), x0706's adapted
MK3 filling (`Broad.original_affine_base_filling_of_velocity_strips`) bounds the number of
occupied cells from below, independently of the group's mass (`group_filling`).
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Classical

theorem marg_lintegral_prod_restrict {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    (G : Set (X × ℝ)) (hG : MeasurableSet G) (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ l, f l ∂(((ν.prod volume).restrict G).map Prod.fst) =
      ∫⁻ l, f l * volume (Prod.mk l ⁻¹' G) ∂ν := by
  rw [lintegral_map hf measurable_fst, ← lintegral_indicator hG]
  have hmeas : Measurable (G.indicator (fun a : X × ℝ => f a.1)) :=
    (hf.comp measurable_fst).indicator hG
  rw [lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_congr fun l => ?_
  have : (fun t : ℝ => G.indicator (fun a : X × ℝ => f a.1) (l, t)) =
      (Prod.mk l ⁻¹' G).indicator (fun _ => f l) := by
    funext t
    simp only [Set.indicator, mem_preimage]
    try rfl
  rw [this, lintegral_indicator_const (measurable_prodMk_left hG), mul_comm]

theorem longTime_ceiling {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    (G : Set (X × ℝ)) (hG : MeasurableSet G) {r : ℝ≥0} (hr : 0 < r)
    (hslice : ∀ l, Prod.mk l ⁻¹' G = ∅ ∨ (r : ℝ≥0∞) ≤ volume (Prod.mk l ⁻¹' G)) :
    (ν.prod volume).restrict G ≤ r⁻¹ • (((ν.prod volume).restrict G).map Prod.fst).prod volume := by
  refine Measure.le_iff.mpr fun E hE => ?_
  rw [Measure.restrict_apply hE, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.prod_apply (hE.inter hG), Measure.prod_apply hE,
    marg_lintegral_prod_restrict ν G hG _ (measurable_measure_prodMk_left hE)]
  have hmul : Measurable (fun l : X => volume (Prod.mk l ⁻¹' E) * volume (Prod.mk l ⁻¹' G)) :=
    (measurable_measure_prodMk_left hE).mul (measurable_measure_prodMk_left hG)
  rw [← lintegral_const_mul _ hmul]
  refine lintegral_mono fun l => ?_
  rcases hslice l with h0 | hlong
  · have : Prod.mk l ⁻¹' (E ∩ G) = ∅ := by
      rw [preimage_inter, h0, inter_empty]
    rw [this, measure_empty]; exact zero_le
  · calc volume (Prod.mk l ⁻¹' (E ∩ G)) ≤ volume (Prod.mk l ⁻¹' E) :=
          measure_mono (by rw [preimage_inter]; exact inter_subset_left)
      _ = 1 * volume (Prod.mk l ⁻¹' E) := (one_mul _).symm
      _ ≤ ((r : ℝ≥0∞)⁻¹ * volume (Prod.mk l ⁻¹' G)) * volume (Prod.mk l ⁻¹' E) := by
          gcongr
          rw [← ENNReal.inv_mul_cancel (by exact_mod_cast hr.ne') ENNReal.coe_ne_top]
          exact mul_le_mul' le_rfl hlong
      _ = _ := by rw [ENNReal.coe_inv hr.ne']; ring

/-- The lattice code of an affine base trajectory point. -/
def affineCode (a : Trajectory → Base) (V : Trajectory → EuclideanSpace ℝ (Fin 2)) (mesh : ℝ) (p : Incidence) :
    Fin 3 → ℤ :=
  fun j => ⌊(a p.1 + p.2 • WithLp.toLp 2 ![1, V p.1 0, V p.1 1]) j / mesh⌋

lemma measurable_affineCode {a : Trajectory → Base} {V : Trajectory → EuclideanSpace ℝ (Fin 2)}
    (ha : Measurable a) (hV : Measurable V) (mesh : ℝ) : Measurable (affineCode a V mesh) := by
  have hd : Measurable fun l : Trajectory => (WithLp.toLp 2 ![1, V l 0, V l 1] : Base) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
    apply measurable_pi_iff.mpr
    intro j
    fin_cases j <;> fun_prop
  have hpt : Measurable fun p : Incidence => a p.1 + p.2 • (WithLp.toLp 2 ![1, V p.1 0, V p.1 1] : Base) :=
    (ha.comp measurable_fst).add (measurable_snd.smul (hd.comp measurable_fst))
  refine measurable_pi_iff.mpr fun j => ?_
  have hj : Measurable fun p : Incidence =>
      (a p.1 + p.2 • (WithLp.toLp 2 ![1, V p.1 0, V p.1 1] : Base)) j / mesh := by
    have := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable.comp hpt
    exact this.div_const mesh
  exact Int.measurable_floor.comp hj

/-- **Base filling of one group.** -/
theorem group_filling {C : ℝ} (hC : 0 ≤ C)
    (hMK : Submission.Lib.K4ContinuousKakeya.FiniteMK 3 C)
    (ν : Measure Trajectory) [IsFiniteMeasure ν] (G : Set Incidence) (hG : MeasurableSet G)
    {r : ℝ≥0} (hr : 0 < r)
    (hslice : ∀ l, Prod.mk l ⁻¹' G = ∅ ∨ (r : ℝ≥0∞) ≤ volume (Prod.mk l ⁻¹' G))
    (hfinG : (ν.prod volume) G ≠ ∞) (hpos : 0 < (ν.prod volume).real G)
    (a : Trajectory → Base) (ha : Measurable a) (hatime : ∀ l, a l 0 = 0) {Ba : ℝ}
    (hBa : ∀ l, ‖a l‖ ≤ Ba)
    (V : Trajectory → EuclideanSpace ℝ (Fin 2)) (hV : Measurable V) {B : ℝ} (hB : 1 ≤ B)
    (hspeed : ∀ l, ‖V l‖ ≤ B) (mesh : ℝ≥0) (hmesh : 0 < mesh)
    (Sb : Finset (Fin 3 → ℤ)) (hcells : ∀ p ∈ G, affineCode a V mesh p ∈ Sb)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hstrip : ∀ k ∈ Sb, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ c : ℝ,
      (ν.prod volume) (G ∩ affineCode a V mesh ⁻¹' {k} ∩
        (fun p : Incidence => V p.1) ⁻¹' Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤
      (ν.prod volume) (G ∩ affineCode a V mesh ⁻¹' {k}) / 2) :
    (δ / (120 * B ^ 2)) ^ 3 / 2 ≤
      (Sb.card : ℝ) * (8 * C * (4 : ℝ) ^ 3) ^ 2 * (((r⁻¹ : ℝ≥0) : ℝ) * (mesh : ℝ)) ^ 3 := by
  set m := Sb.card with hm
  let labels : Fin m → Fin 3 → ℤ := fun i => (Sb.equivFin.symm i : Fin 3 → ℤ)
  have hlabels : Function.Injective labels := by
    intro i i' h
    exact Sb.equivFin.symm.injective (Subtype.ext h)
  let S : Fin m → Set Incidence := fun i => G ∩ affineCode a V mesh ⁻¹' {labels i}
  have hcode_m := measurable_affineCode ha hV (mesh : ℝ)
  have hS : ∀ i, MeasurableSet (S i) := fun i => hG.inter (hcode_m (measurableSet_singleton _))
  have hdisj : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hp hp'
    apply hij
    apply hlabels
    exact (hp.2 : affineCode a V mesh p = labels i).symm.trans hp'.2
  set inc := (ν.prod volume).restrict G with hinc
  have : IsFiniteMeasure inc := by
    rw [hinc]; exact isFiniteMeasure_restrict.mpr hfinG
  have hcover : inc (⋃ i, S i)ᶜ = 0 := by
    rw [hinc, Measure.restrict_apply' hG]
    apply measure_mono_null _ measure_empty
    intro p hp
    obtain ⟨hpc, hpG⟩ := hp
    exfalso
    apply hpc
    have hk := hcells p hpG
    refine mem_iUnion.mpr ⟨Sb.equivFin ⟨_, hk⟩, hpG, ?_⟩
    show affineCode a V mesh p = labels (Sb.equivFin ⟨_, hk⟩)
    simp [labels]
  have hceil := longTime_ceiling ν G hG hr hslice
  have hpositive : 0 < inc.real univ := by
    rw [hinc, measureReal_restrict_apply_univ]; exact hpos
  have hstrip' : ∀ i, ∀ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 → ∀ c : ℝ,
      (inc.restrict (S i)) ((fun p => V p.1) ⁻¹'
        Submission.Lib.K4VelocityStrips.affineStrip n c δ) ≤ (inc.restrict (S i)) univ / 2 := by
    intro i n hn c
    have hsub : S i ⊆ G := inter_subset_left
    have hres : inc.restrict (S i) = (ν.prod volume).restrict (S i) := by
      rw [hinc, Measure.restrict_restrict (hS i), inter_eq_left.mpr hsub]
    have hstripm : MeasurableSet ((fun p : Incidence => V p.1) ⁻¹'
        Submission.Lib.K4VelocityStrips.affineStrip n c δ) := by
      apply (hV.comp measurable_fst)
      exact measurableSet_le (by fun_prop) measurable_const
    rw [hres, Measure.restrict_apply hstripm, Measure.restrict_apply_univ, inter_comm]
    exact hstrip (labels i) (Sb.equivFin.symm i).2 n hn c
  exact Broad.original_affine_base_filling_of_velocity_strips inc S hS hdisj hcover r⁻¹ mesh
    (inv_pos.mpr hr) hmesh hceil a ha hatime hBa V hV labels hlabels
    (fun i p hp j => congrFun (hp.2 : affineCode a V mesh p = labels i) j) hC hMK hδ hδ1 hB
    hspeed hpositive hstrip'

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling
