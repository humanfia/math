import Submission.Lib.OrdinaryProjectionModel
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
import Submission.Lib.RankedDilation
import Submission.Lib.WideBandCells
import Submission.Lib.OrdinaryRankSections

namespace Submission.Obl.E197__ordinary_weight_add_le_of_global_rank_lt

open Filter MeasureTheory ProbabilityTheory Set Submission.Lib.RankedDilation
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
open Submission.Lib.OrdinaryProjectionModel Submission.Lib.RankInheritance
open scoped ENNReal Topology
noncomputable section

/-- Ordinary frequencies are constant in the realization index. Thus a sequence
of fixed-colour anchors tending to a shift can use any sufficiently late scales. -/
private theorem ordinary_anchor_samples {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Realizes e) (c : Bool) {s : Phase} (hs : s ∈ shiftGroup (ordinaryModel m)) :
    let M := ordinaryModel m
    ∃ k j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun n ↦ e c (k n) • M.frequency (j n)) atTop (𝓝 s) ∧
      Tendsto (fun n ↦ (((Finset.range (k n + 1)).sup (e c) : ℕ) : ℝ) / M.scale (j n)) atTop (𝓝 0) := by
  let M := ordinaryModel m
  have hcover (n : ℕ) (hn : 0 < n) : ∃ c, n ∈ range (e c) := by
    have h : n ∈ range (e false) ∪ range (e true) := he.1.2.2.symm ▸ hn
    exact h.elim (fun h ↦ ⟨false,h⟩) (fun h ↦ ⟨true,h⟩)
  have hcl := closure_range_nsmul_enumeration_tail_eq_of_not_hasMonotoneThreeTermAP
    M.shift hcover c (he.2 (!c)) 0
  have ht : s ∈ closure (range (fun k ↦ e c k • M.shift)) := by
    change s ∈ closure (range (fun n : ℤ ↦ n • M.shift)) at hs
    simpa [← hcl] using hs
  obtain ⟨v,hv,htend⟩ := mem_closure_iff_seq_limit.mp ht
  choose k hk using hv
  obtain ⟨hscl,hscl',_,_,_,_,_,hf,hord,_⟩ := hm
  have hsame (j : ℕ) : M.frequency j = M.shift := by
    funext d
    change m.frequency j (m.ordinaryCoordinate d) = m.shift (m.ordinaryCoordinate d)
    exact (hord j d).trans (tendsto_nhds_unique (tendsto_pi_nhds.mp hf (m.ordinaryCoordinate d))
      (tendsto_const_nhds.congr (fun j ↦ (hord j d).symm))).symm
  let b (n : ℕ) : ℝ := ((Finset.range (k n+1)).sup (e c) : ℕ)
  have late (n : ℕ) : ∀ᶠ j in atTop, b n / m.scale j < 1/((n:ℝ)+1) := by
    have ht : Tendsto (fun j ↦ b n / m.scale j) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_const_nhds (x := b n)).mul
        (tendsto_inv_atTop_zero.comp hscl')
    exact ht.eventually_lt_const (by positivity)
  choose j hj hbound using fun n ↦ ((eventually_ge_atTop n).and (late n)).exists
  refine ⟨k,j,tendsto_atTop_mono hj tendsto_id,?_,?_⟩
  · exact htend.congr fun n ↦ (hk n).symm.trans (congrArg (fun z : Phase ↦ e c (k n) • z) (hsame (j n)).symm)
  · exact squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (hscl _).le)
      (fun n ↦ (hbound n).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- The fixed-anchor comparison for marked windows applies to the ordinary
projection alone, whose character roots are known even after forgetting the other coordinates. -/
theorem compare_ordinary_windows {e : Bool → ℕ → ℕ} {m : Model}
    (he : AvoidingPartition e) (hm : m.Realizes e) (c : Bool)
    {s : Phase} (hs : s ∈ shiftGroup (ordinaryModel m)) :
    let M := ordinaryModel m
    let base := (expMeasure 1).prod M.haar
    QuasiMeasurePreserving (anchorAffine s) base base ∧
      ∀ l l' : Label, l.colour = c → l'.colour = c → 0 < l.realLower →
        (l.rankUpper : ℝ) ≤ l'.rankLower → ∀ᵐ u ∂base,
        l.density M u + l'.density M (anchorAffine s u) ≤ 1 := by
  let M := ordinaryModel m
  have hM := realizes_ordinaryModel hm
  have hp : IsEnumerationPartition e := he.1
  have hrows := rows_tendsto hp hM
  obtain ⟨hf,_,hclosed,_,hmass,hgroup,hhaar,_,hord,_,hbase,hrank,_⟩ := hM
  let : IsProbabilityMeasure M.haar := ⟨hmass⟩
  have hpush := map_weighted_base_eq_withDensity_anchorParity (model := M) (fun _ ↦ hp)
    hf (frequency_ordinaryCoordinate_one hord) hmass hhaar hrows hbase
    (shiftGroup_le (realizes_ordinaryModel hm) hs)
  refine ⟨quasiMeasurePreserving_anchorAffine hpush,?_⟩
  obtain ⟨k,j,hj,hk,hprefix⟩ := ordinary_anchor_samples he hm c hs
  let N := {M with scale := M.scale ∘ j, frequency := M.frequency ∘ j}
  have hfront (l : Label) : (M.law : Measure Entry) (frontier l.window) = 0 := by
    obtain ⟨mass,_,h⟩ := hrank l.colour
    exact measure_frontier_set_eq_zero_of_marginals hbase l h
  intro l l' hc hc' hpos hlt
  apply ae_density_add_le_one_at_anchor hmass hclosed hgroup
    (fun γ n hn ↦ character_roots_on_ordinary_projection hm γ n hn) hbase s l l' hpush
  exact map_labelMarginal_withDensity_add_le_at_anchor (model := N) (fun _ ↦ hp)
    (fun n ↦ hf (j n)) (fun _ ↦ he.2 c) (fun n ↦ frequency_ordinaryCoordinate_one hord (j n))
    (hrows.comp hj) hc hc' hlt hpos (hfront _) (hfront _) k hk hprefix

private local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
private local instance (P : Law) (c : Bool) (I : Set ℝ) : IsFiniteMeasure (bandRanks P c I) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

private theorem weight_comparison_at_ordinary_shift {e : Bool → ℕ → ℕ} {m : Model}
    (he : AvoidingPartition e) (hm : m.Realizes e) (c : Bool)
    {h : Phase} (hh : h ∈ shiftGroup (ordinaryModel m)) :
    let M := ordinaryModel m
    let G := common M.law M.haar c (Ioi 0)
    let R := bandRankField M.law c (Ioi 0)
    ∀ᵐ u ∂(expMeasure 1).prod M.haar, let t := (2:ℕ) • u.2 - h
      u.2 ∈ G → t ∈ G → R u.2 < R t →
        weight M.law M.haar c u + weight M.law M.haar c (2*u.1,t) ≤ 1 := by
  let M := ordinaryModel m
  let G := common M.law M.haar c (Ioi 0)
  let R := bandRankField M.law c (Ioi 0)
  let : IsProbabilityMeasure M.haar := ⟨(realizes_ordinaryModel hm).2.2.2.2.1⟩
  have hG : MeasurableSet G := measurableSet_common
  have hR : Measurable R := measurable_bandRankField
  have hbase := (realizes_ordinaryModel hm).2.2.2.2.2.2.2.2.2.2.1
  have graph : ∀ᵐ u ∂(M.law : Measure Entry), u.2.1 = c → u.1.2 ∈ G → u.2.2 = R u.1.2 := by
    have ht : MeasurableSet {v : Phase × ℝ | v.1 ∈ G → v.2 = R v.1} :=
      (measurable_fst hG).imp (measurableSet_eq_fun measurable_snd (hR.comp measurable_fst))
    have hb := (ae_band_iff (P := M.law) (c := c) ht (measurableSet_Ioi (a := (0:ℝ)))).mpr
      (Eventually.of_forall fun s ↦ by
        by_cases hs : s ∈ G
        · exact (ae_eq_bandRankField hs.2).mono fun _ hv _ ↦ hv
        · exact .of_forall fun _ h ↦ (hs h).elim)
    filter_upwards [hb, old_real_pos hbase] with u hgraph hx hc
    exact hgraph ⟨hx,hc⟩
  obtain ⟨haff,hanchor⟩ := compare_ordinary_windows he hm c hh
  let base := (expMeasure 1).prod M.haar
  have hwin : ∀ᵐ u ∂base, ∀ lo hi a b d : ℚ, 0 < lo →
      u.1 ∈ Ioo (lo:ℝ) hi → 2*u.1 ∈ Ioo (lo:ℝ) hi →
      u.2 ∈ G → (anchorAffine h u).2 ∈ G →
      R u.2 ∈ Ioo (a:ℝ) b → R (anchorAffine h u).2 ∈ Ioo (b:ℝ) d →
      weight M.law M.haar c u + weight M.law M.haar c (anchorAffine h u) ≤ 1 := by
    simp only [ae_all_iff]
    intro lo hi a b d hlo
    let l : Label := ⟨c,lo,hi,a,b⟩
    let l' : Label := ⟨c,lo,hi,b,d⟩
    have hpos : (0:ℝ) < (lo:ℝ) := by exact_mod_cast hlo
    filter_upwards [hanchor l l' rfl rfl hlo le_rfl,
      density_on_rank_graph (m := M) hG hR graph l rfl,
      haff.ae (density_on_rank_graph (m := M) hG hR graph l' rfl)]
      with u hu hl hl' h₁ h₂ hs ht ha hb
    rwa [hl (hpos.trans h₁.1) h₁ hs ha,hl' (hpos.trans h₂.1) h₂ ht hb] at hu
  have hx0 : ∀ᵐ x ∂expMeasure 1, 0 < x := by
    rw [expMeasure_eq_withDensity]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  change ∀ᵐ u ∂base, u.2 ∈ G → (anchorAffine h u).2 ∈ G → R u.2 < R (anchorAffine h u).2 →
    weight M.law M.haar c u + weight M.law M.haar c (anchorAffine h u) ≤ 1
  filter_upwards [hwin, Measure.quasiMeasurePreserving_fst.ae hx0] with u hu hx hG₁ hG₂ hlt
  obtain ⟨lo,hlo,hlo'⟩ := exists_rat_btwn hx
  obtain ⟨hi,hhi⟩ := exists_rat_gt (2*u.1)
  obtain ⟨a,ha⟩ := exists_rat_lt (R u.2)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn hlt
  obtain ⟨d,hd⟩ := exists_rat_gt (R (anchorAffine h u).2)
  exact hu lo hi a b d (by exact_mod_cast hlo) ⟨hlo',by linarith⟩ ⟨by linarith,hhi⟩
    hG₁ hG₂ ⟨ha,hb⟩ ⟨hb',hd⟩

/-- Randomizing the shift in the ordinary group makes the target an independent
Haar residue. The increasing-rank comparison therefore holds for almost every pair. -/
theorem ordinary_ordered_weights {e : Bool → ℕ → ℕ} {m : Model}
    (he : AvoidingPartition e) (hm : m.Realizes e) (c : Bool) :
    Submission.Lib.OrdinaryRankSections.OrderedWeights
      (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c := by
  let M := ordinaryModel m
  let H := M.haar
  let G := common M.law H c (Ioi 0)
  let R := bandRankField M.law c (Ioi 0)
  let W := weight M.law H c
  let p (s t : Phase) (x : ℝ) := s ∈ G → t ∈ G → R s < R t → W (x,s) + W (2*x,t) ≤ 1
  have hM := realizes_ordinaryModel hm
  let : IsProbabilityMeasure H := ⟨hM.2.2.2.2.1⟩
  have hG : MeasurableSet G := measurableSet_common
  have hR : Measurable R := measurable_bandRankField
  have hW : Measurable W := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hmeas {A : Type} [MeasurableSpace A] {s t : A → Phase} {x : A → ℝ}
      (hs : Measurable s) (ht : Measurable t) (hx : Measurable x) :
      MeasurableSet {v | p (s v) (t v) (x v)} := (hs hG).imp ((ht hG).imp
        ((measurableSet_lt (hR.comp hs) (hR.comp ht)).imp (measurableSet_le
          ((hW.comp (hx.prodMk hs)).add (hW.comp ((hx.const_mul 2).prodMk ht))) measurable_const)))
  have hmemb : ∀ᵐ h ∂H, h ∈ shiftGroup M := (ordinary_in_shift_image hM).mono fun z hh ↦ by
    obtain ⟨p,hp,hp'⟩ := hh
    change p = z at hp'
    exact hp' ▸ hp
  let base := (expMeasure 1).prod H
  have hcomp : ∀ᵐ h ∂H, ∀ᵐ u ∂base, p u.2 ((2:ℕ) • u.2 + h) u.1 := hmemb.mono fun h hh ↦ by
    simpa only [sub_neg_eq_add] using
      weight_comparison_at_ordinary_shift he hm c ((shiftGroup M).neg_mem hh)
  have hswap : ∀ᵐ u ∂base, ∀ᵐ h ∂H, p u.2 ((2:ℕ) • u.2 + h) u.1 :=
    (Measure.ae_ae_comm (p := fun h (u : ℝ × Phase) ↦ p u.2 ((2:ℕ) • u.2+h) u.1)
      (hmeas measurable_snd.snd
        (((continuous_nsmul (M := Phase) 2).measurable.comp measurable_snd.snd).add measurable_fst)
        measurable_snd.fst)).mp hcomp
  have hforall : ∀ᵐ u ∂base, ∀ᵐ t ∂H, p u.2 t u.1 := by
    filter_upwards [hswap, Measure.quasiMeasurePreserving_snd.ae hM.2.2.2.2.2.1] with u hu hg
    have hg' := hM.2.2.2.2.2.2.1 _ (M.group.nsmul_mem hg 2)
    change ∀ᵐ t ∂M.haar, p u.2 t u.1
    rw [← hg']
    exact (ae_map_iff (measurable_const_add _).aemeasurable (hmeas measurable_const measurable_id measurable_const)).mpr hu
  have hf := Measure.ae_ae_of_ae_prod (p := fun v : Phase × ℝ ↦ ∀ᵐ t ∂H, p v.1 t v.2)
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hforall)
  filter_upwards [hf] with s hs
  have ht := (Measure.ae_ae_comm (p := fun (x : ℝ) (t : Phase) ↦ p s t x)
    (hmeas measurable_const measurable_snd measurable_fst)).mp hs
  exact ht.mono fun t h h₁ h₂ hlt ↦ h.mono fun x hx ↦ hx h₁ h₂ hlt

end
end Submission.Obl.E197__ordinary_weight_add_le_of_global_rank_lt


open Submission.Lib.RankedDilation

theorem Submission.E197.ordinary_weight_add_le_of_global_rank_lt :
    ∀ (e : Bool → ℕ → ℕ) (d : Model), AvoidingPartition e → d.Full e →
      (∃ δ : ℝ, 0 < δ ∧ Submission.Lib.WideBandCells.AnchorDensity e δ) →
      ∀ c : Bool, Submission.Lib.OrdinaryRankSections.OrderedWeights
        (projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c := by
  intro e d he hd _ c
  exact Submission.Obl.E197__ordinary_weight_add_le_of_global_rank_lt.ordinary_ordered_weights he hd.1 c
