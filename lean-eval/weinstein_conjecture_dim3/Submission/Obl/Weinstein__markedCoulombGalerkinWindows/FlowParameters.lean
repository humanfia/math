-- Adapted from this LOT tree, o070/x0171 at deb4397, FlowParameters.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, FlowParameters.lean.
-- Adapted from this LOT tree, o060/x0156 at e2872a0, FlowParameters.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RegularizedFlow

/-! # Dependence of a complete evolution on its two times and driving parameters -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RegularizedFlow

open Set Filter Metric
open scoped Topology NNReal

variable {P V : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform comparison along just the reference trajectory is enough to control
a family at the other end of the unit interval. -/
private theorem endpoint_continuous {f : P → ℝ → V → V} {v : P → ℝ → V}
    (cf : Continuous (fun z : (P × ℝ) × V => f z.1.1 z.1.2 z.2))
    (der : ∀ p t, HasDerivAt (v p) (f p t (v p t)) t)
    (c₀ : Continuous (fun p => v p 0))
    (lip : ∀ p : P, ∃ K : ℝ≥0, ∀ᶠ q in 𝓝 p, ∀ t, LipschitzWith K (f q t)) :
    Continuous (fun p => v p 1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨K,hK⟩ := lip p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have cg : Continuous (fun d : ℝ => gronwallBound d K d 1) := by
    unfold gronwallBound
    split <;> fun_prop
  have small : ∀ᶠ d in 𝓝 (0:ℝ), gronwallBound d K d 1 < ε :=
    cg.continuousAt.eventually_lt continuousAt_const (by simpa only [gronwallBound_ε0_δ0] using hε)
  have both : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ gronwallBound d K d 1 < ε :=
    Filter.Eventually.and self_mem_nhdsWithin (small.filter_mono nhdsWithin_le_nhds)
  obtain ⟨d,hd,hg⟩ := both.exists
  have cv : Continuous (v p) := continuous_iff_continuousAt.mpr fun t => (der p t).continuousAt
  let err (z : P × ℝ) := dist (f p z.2 (v p z.2)) (f z.1 z.2 (v p z.2))
  have ce : Continuous err := (cf.comp (f := fun z : P × ℝ => ((p,z.2),v p z.2))
    ((continuous_const.prodMk continuous_snd).prodMk (cv.comp continuous_snd))).dist
    (cf.comp (continuous_id.prodMk (cv.comp continuous_snd)))
  have sub : ({p} : Set P) ×ˢ Icc (0:ℝ) 1 ⊆ {z | err z < d} := by
    rintro ⟨q,t⟩ ⟨rfl,ht⟩
    simpa only [mem_ofPred_eq,err,dist_self] using hd
  obtain ⟨U,T,hU,_,pu,it,good⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_lt ce continuous_const) sub
  have init := (Metric.tendsto_nhds.mp (c₀.tendsto p) d hd)
  filter_upwards [hU.mem_nhds (pu (mem_singleton p)),init,hK] with q hq hinit hl
  have cq := continuous_iff_continuousAt.mpr fun t => (der q t).continuousAt
  have comp := dist_le_of_approx_trajectories_ODE hl cq.continuousOn
    (fun t _ => (der q t).hasDerivWithinAt) (εf := 0) (fun t _ => (dist_self _).le)
    cv.continuousOn (fun t _ => (der p t).hasDerivWithinAt)
    (εg := d) (fun t ht => (good (show (q,t) ∈ U ×ˢ T from ⟨hq,it (Ico_subset_Icc_self ht)⟩)).le)
    hinit.le 1 (right_mem_Icc.mpr zero_le_one)
  exact (by simpa only [zero_add,sub_zero] using comp : dist (v q 1) (v p 1) ≤
    gronwallBound d K d 1).trans_lt hg

/-- Joint continuity includes the starting time and external driving data.
The parameter space need only be topological and its dependence continuous. -/
theorem continuous_evolution {f : P → ℝ → V → V} (u : ∀ p, Evolution (f p))
    (cf : Continuous (fun z : (P × ℝ) × V => f z.1.1 z.1.2 z.2))
    (K : ℝ≥0) (lip : ∀ p t, LipschitzWith K (f p t)) :
    Continuous (fun z : (P × (ℝ × ℝ)) × V => (u z.1.1).path z.1.2.1 z.2 z.1.2.2) := by
  let Z := (P × (ℝ × ℝ)) × V
  let len (z : Z) := z.1.2.2-z.1.2.1
  let τ (z : Z) (t : ℝ) := z.1.2.1+len z*t
  let v (z : Z) (t : ℝ) := (u z.1.1).path z.1.2.1 z.2 (τ z t)
  let F (z : Z) (t : ℝ) (x : V) := len z • f z.1.1 (τ z t) x
  have cl : Continuous len := continuous_fst.snd.snd.sub continuous_fst.snd.fst
  have cτ : Continuous (fun q : Z × ℝ => τ q.1 q.2) :=
    continuous_fst.fst.snd.fst.add ((cl.comp continuous_fst).mul continuous_snd)
  have cF : Continuous (fun q : (Z × ℝ) × V => F q.1.1 q.1.2 q.2) :=
    (cl.comp continuous_fst.fst).smul (cf.comp
      ((continuous_fst.fst.fst.fst.prodMk (cτ.comp continuous_fst)).prodMk continuous_snd))
  have der (z : Z) (t : ℝ) : HasDerivAt (v z) (F z t (v z t)) t := by
    have dt : HasDerivAt (τ z) (len z) t := by
      simpa only [τ,id_eq,mul_one] using (((hasDerivAt_id t).const_mul (len z)).const_add z.1.2.1)
    exact ((u z.1.1).derivative z.1.2.1 z.2 (τ z t)).scomp t dt
  have init : (fun z => v z 0) = (fun z : Z => z.2) := by
    funext z
    simp only [v,τ,mul_zero,add_zero,Evolution.start]
  have hl (z : Z) : ∃ C : ℝ≥0, ∀ᶠ w in 𝓝 z, ∀ t, LipschitzWith C (F w t) := by
    refine ⟨(‖len z‖₊+1)*K,?_⟩
    have h := (cl.norm.tendsto z).eventually_lt_const (lt_add_one ‖len z‖)
    filter_upwards [h] with w hw t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [show dist (F w t x) (F w t y) = ‖len w‖ * dist (f w.1.1 (τ w t) x) (f w.1.1 (τ w t) y) by
      simp only [F,dist_eq_norm,← smul_sub,norm_smul]]
    push_cast
    exact (mul_le_mul_of_nonneg_left ((lip _ _).dist_le_mul x y) (norm_nonneg _)).trans (by
      rw [← mul_assoc]
      gcongr)
  have hc := endpoint_continuous cF der (by rw [init]; exact continuous_snd) hl
  simpa only [v,τ,len,mul_one,add_sub_cancel] using hc

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RegularizedFlow
