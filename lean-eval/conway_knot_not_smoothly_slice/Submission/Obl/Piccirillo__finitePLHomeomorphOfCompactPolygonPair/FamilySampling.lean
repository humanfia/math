import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SamplingGrid
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolygonMotion

open LeanEval.KnotTheory Function Set Metric Filter
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A continuous family of periodic embeddings in which a fixed projection is
strictly increasing near each given time and parameter. -/
structure ProjectedFamily (F : unitInterval → ℝ → R3) : Prop where
  continuous : Continuous (uncurry F)
  periodic : ∀ t, Periodic (F t) period
  simple : ∀ t, InjOn (F t) (Ico 0 period)
  projected : ∀ t s, ∃ (L : R3 →L[ℝ] ℝ) (r : ℝ), 0 < r ∧
    ∀ᶠ u in 𝓝 t, StrictMonoOn (L ∘ F u) (ball s r)

private theorem uniform_projections {F : unitInterval → ℝ → R3} (hF : ProjectedFamily F) :
    ∃ δ > 0, ∀ t s, s ∈ Icc 0 (2*period) → ∃ L : R3 →L[ℝ] ℝ,
      StrictMonoOn (L ∘ F t) (ball s δ) := by
  choose L r hr he using hF.projected
  let U (p : unitInterval × ℝ) := interior {u | StrictMonoOn (L p.1 p.2 ∘ F u) (ball p.2 (r p.1 p.2))}
    ×ˢ ball p.2 (r p.1 p.2)
  have hop (p) : IsOpen (U p) := isOpen_interior.prod isOpen_ball
  have hself (p : unitInterval × ℝ) : p ∈ U p :=
    ⟨mem_interior_iff_mem_nhds.mpr (he p.1 p.2),mem_ball_self (hr ..)⟩
  obtain ⟨δ,hδ,hc⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ.prod (isCompact_Icc (a := 0) (b := 2*period))) hop
    (fun p _ => mem_iUnion.mpr ⟨p,hself p⟩)
  refine ⟨δ,hδ,fun t s hs => ?_⟩
  obtain ⟨p,hp⟩ := hc (t,s) ⟨mem_univ _,hs⟩
  have hnear {y : ℝ} (hy : y ∈ ball s δ) : (t,y) ∈ U p :=
    hp (by simpa only [mem_ball,Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using hy)
  exact ⟨L p.1 p.2, (interior_subset (hnear (mem_ball_self hδ)).1).mono (fun _ h => (hnear h).2)⟩

private theorem uniform_nonlocal_separation {F : unitInterval → ℝ → R3}
    (hF : ProjectedFamily F) {δ : ℝ} (hδ : 0 < δ) (hp : δ ≤ period/4) :
    ∃ ε > 0, ∀ t s, s ∈ Icc 0 period → ∀ u ∈ Icc δ (period-δ),
      3 * ε ≤ dist (F t s) (F t (s+u)) := by
  let D := (univ : Set unitInterval) ×ˢ (Icc 0 period ×ˢ Icc δ (period-δ))
  have hD : IsCompact D := isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  let d (p : unitInterval × ℝ × ℝ) := dist (F p.1 p.2.1) (F p.1 (p.2.1+p.2.2))
  have cd : Continuous d := hF.continuous.comp (f := fun p : unitInterval × ℝ × ℝ => (p.1,p.2.1))
      (by fun_prop) |>.dist (hF.continuous.comp (f := fun p : unitInterval × ℝ × ℝ =>
        (p.1,p.2.1+p.2.2)) (by fun_prop))
  have h0 : ((0,0,δ) : unitInterval × ℝ × ℝ) ∈ D :=
    ⟨mem_univ _, ⟨le_rfl,period_pos.le⟩, le_rfl,by linarith [period_pos]⟩
  obtain ⟨p,hm,hmin⟩ := hD.exists_isMinOn ⟨_,h0⟩ cd.continuousOn
  have hpos : 0 < d p := by
    apply dist_pos.mpr
    intro he
    have eq := injOn_shift period_pos (hF.periodic p.1) (hF.simple p.1) p.2.1
      (x₁ := p.2.1) (x₂ := p.2.1+p.2.2) ⟨le_rfl,by linarith [period_pos]⟩
      ⟨by linarith [hm.2.2.1],by linarith [hm.2.2.2]⟩ he
    linarith [hm.2.2.1]
  refine ⟨d p / 3,by positivity,fun t s hs u hu => ?_⟩
  have h := hmin (a := (t,s,u)) ⟨mem_univ _,hs,hu⟩
  dsimp [d] at h ⊢
  linarith

/-- Every sufficiently fine equally spaced inscribed polygon is simple at all
times. The mesh size is common to the entire family. -/
theorem simple_samples_of_projected_family {F : unitInterval → ℝ → R3} (hF : ProjectedFamily F) :
    ∃ R > 0, ∀ (n : ℕ) (hn : 3 ≤ n), meshStep n < R →
      ∀ t, (sampledPolygon n hn (F t)).IsSimple := by
  obtain ⟨ρ,hρ,hdir⟩ := uniform_projections hF
  let δ := min (ρ/3) (period/4)
  have hδ : 0 < δ := lt_min (by positivity) (div_pos period_pos (by norm_num))
  have hδρ : δ ≤ ρ/3 := min_le_left ..
  have hδp : δ ≤ period/4 := min_le_right ..
  obtain ⟨ε,hε,hsep⟩ := uniform_nonlocal_separation hF hδ hδp
  let B := (univ : Set unitInterval) ×ˢ Icc (-1:ℝ) (period+1)
  have hB : IsCompact B := isCompact_univ.prod isCompact_Icc
  obtain ⟨b,hb,huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hB.uniformContinuousOn_of_continuous hF.continuous.continuousOn) ε hε
  refine ⟨min δ (min b 1),lt_min hδ (lt_min hb zero_lt_one),?_⟩
  intro n hn hnR t
  let d := meshStep n
  have hd : 0 < d := meshStep_pos (by omega)
  have hds : d < δ := hnR.trans_le (min_le_left ..)
  have hdb : d < b := hnR.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hd1 : d < 1 := hnR.trans_le ((min_le_right ..).trans (min_le_right ..))
  let g := parameter (sampledPolygon n hn (F t))
  have he : g = gridInterpolation d (F t) := sampled_parameter hn (hF.periodic t)
  have hgper : Periodic g period := parameter_periodic _
  have hclose {s : ℝ} (hs : s ∈ Icc 0 period) : dist (g s) (F t s) ≤ ε := by
    rw [he]
    apply gridInterpolation_close hd
    intro u hu
    have hbnd := abs_le.mp (show |u-s| ≤ d from mem_closedBall.mp hu)
    have huB : (t,u) ∈ B := ⟨mem_univ _,by linarith [hs.1,hbnd.1],by linarith [hs.2,hbnd.2]⟩
    have hsB : (t,s) ∈ B := ⟨mem_univ _,by linarith [hs.1],by linarith [hs.2]⟩
    apply (huc (t,u) huB (t,s) hsB ?_).le
    simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using (mem_closedBall.mp hu).trans_lt hdb
  have hlocal (s : ℝ) (hs : s ∈ Icc 0 (2*period)) : InjOn g (ball s δ) := by
    obtain ⟨L,hL⟩ := hdir t s hs
    have hsub : ball s (δ+d) ⊆ ball s ρ := ball_subset_ball (by linarith)
    have hmono := strict_projected_grid hd L (hL.mono hsub)
    intro u hu v hv heq
    apply hmono.injOn hu hv
    rw [he] at heq
    exact congrArg L heq
  apply simple_of_parameter_injOn
  intro s hs u hu heq
  change g s = g u at heq
  wlog hsu : s ≤ u generalizing s u
  · exact (this hu hs heq.symm (le_of_not_ge hsu)).symm
  by_cases hshort : u-s < δ
  · apply hlocal s ⟨hs.1,by linarith [hs.2,period_pos]⟩ (mem_ball_self hδ) _ heq
    simpa only [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hsu)] using hshort
  by_cases hwrap : period-δ < u-s
  · have hb₁ : s+period ∈ Icc 0 (2*period) := ⟨by linarith [hs.1,period_pos],by linarith [hs.2]⟩
    have hb₂ : u ∈ ball (s+period) δ := by
      rw [mem_ball, Real.dist_eq, abs_of_nonpos] <;> linarith [hs.1,hu.2]
    have eq := hlocal _ hb₁ (mem_ball_self hδ) hb₂ ((hgper s).trans heq)
    linarith [hs.1,hu.2]
  have hbound := hsep t s (Ico_subset_Icc_self hs) (u-s) ⟨le_of_not_gt hshort,le_of_not_gt hwrap⟩
  rw [add_sub_cancel] at hbound
  have hle := dist_triangle (F t s) (g s) (F t u)
  rw [dist_comm (F t s) (g s)] at hle
  have h₂ := hclose (Ico_subset_Icc_self hu)
  rw [← heq] at h₂
  linarith [hclose (Ico_subset_Icc_self hs)]

theorem finitePL_between_samples {F : unitInterval → ℝ → R3}
    (hF : ProjectedFamily F) (n : ℕ) (hn : 3 ≤ n)
    (hs : ∀ t, (sampledPolygon n hn (F t)).IsSimple) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧
      g '' (sampledPolygon n hn (F 0)).image = (sampledPolygon n hn (F 1)).image := by
  let V (t : unitInterval) := sampledPolygon n hn (F t)
  apply finitePL_of_vertexStep (P := V 0) (Q := V 1)
  refine ⟨hs 0,hs 1,Or.inr ⟨V,rfl,rfl, fun t => ⟨hs t,by simp [V]⟩,?_⟩⟩
  intro i
  have hi : i.val < n := by simpa only [V,sampled_length] using i.2
  have eq (t : unitInterval) : (V t).vertices.getD i.val 0 = F t (meshPoint (meshStep n) i.val) := by
    dsimp only [V,sampledPolygon]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi),List.getElem_ofFn]
  exact (hF.continuous.comp (f := fun t : unitInterval => (t,meshPoint (meshStep n) i.val))
    (by fun_prop)).congr (fun t => (eq t).symm)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
