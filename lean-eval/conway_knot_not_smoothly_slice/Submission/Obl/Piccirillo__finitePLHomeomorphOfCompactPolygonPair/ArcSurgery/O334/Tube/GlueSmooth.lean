
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Immersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.NormalCrossingChart
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Arc
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Calculus
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Chain
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Chart
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.GlueDef
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Tube.Transition

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueSmooth_flagAdapted_smul, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueSmooth.lean:27-32, lib 73afa41051ce.
/-- A positive multiple of an adapted map is adapted. -/
private theorem glueSmooth_flagAdapted_smul {M : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ}
    (h : FlagAdapted M) {r : ℝ} (hr : 0 < r) : FlagAdapted (r • M) := by
  have := flagAdapted_sum ({()} : Finset Unit) (fun _ => r) (fun _ => M) (fun _ _ => hr.le)
    (fun _ _ _ => h) ⟨(), Finset.mem_singleton_self _, hr⟩
  rwa [Finset.sum_singleton] at this

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.glueSmooth_exists_equiv, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueSmooth.lean:34-39, lib 73afa41051ce.
/-- An injective linear map `E → ℝ³` is an isomorphism. -/
private theorem glueSmooth_exists_equiv (A : E →L[ℝ] ℝ × ℝ × ℝ) (hA : Function.Injective A) :
    ∃ A' : E ≃L[ℝ] ℝ × ℝ × ℝ, (A' : E →L[ℝ] ℝ × ℝ × ℝ) = A := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    simp [Module.finrank_prod]
  exact ⟨(A.toLinearMap.linearEquivOfInjective hA hd).toContinuousLinearEquiv, rfl⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}
namespace ChainData
variable (c : ChainData q ρ d ad Gα Gβ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.glueSmooth_mem_source, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueSmooth.lean:45-48, lib 73afa41051ce.
private theorem glueSmooth_mem_source {k : ℕ} {y : Y} (hy : y ∈ (c.D k).O) :
    q y ∈ (c.D k).Φ.source := by
  rw [(c.D k).source_eq]
  exact mem_image_of_mem q hy

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.glueSmooth_contDiffOn_chartMap, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueSmooth.lean:50-54, lib 73afa41051ce.
/-- The reparametrized chart maps are smooth on their chart domains. -/
private theorem glueSmooth_contDiffOn_chartMap (k : ℕ) :
    ContDiffOn ℝ ∞ (c.chartMap k) (c.D k).Φ.source := by
  have h := (c.D k).smooth
  exact ((c.G_smooth k).comp_contDiffOn h.fst).prodMk h.snd

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.glueSmooth_transition, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueSmooth.lean:56-74, lib 73afa41051ce.
/-- The transitions from an active chart to the active charts have adapted derivatives. -/
private theorem glueSmooth_transition (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) (s : unitInterval) {k₀ k : ℕ}
    (hk₀ : k₀ ∈ c.active s) (hk : k ∈ c.active s) :
    ∃ M, HasFDerivAt (fun x => (c.D k).Φ ((c.D k₀).Φ.symm x)) M ((c.D k₀).Φ (q (ad.γ s))) ∧
      FlagAdapted M := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [c.active_zero, Finset.mem_singleton] at hk₀ hk
    subst hk₀ hk
    exact ⟨_, (c.D 0).self_transition ((c.D 0).coord_mem_target c.start_mem), flagAdapted_id⟩
  by_cases hs1 : s = 1
  · subst hs1
    rw [c.active_one, Finset.mem_singleton] at hk₀ hk
    subst hk₀ hk
    exact ⟨_, (c.D c.n).self_transition ((c.D c.n).coord_mem_target c.finish_mem),
      flagAdapted_id⟩
  exact TubeChart.transition_flagAdapted hq hd hG hs0 hs1 (c.mem_active.1 hk₀).2
    (c.mem_active.1 hk).2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.glueSmooth_chartMap_deriv, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueSmooth.lean:76-85, lib 73afa41051ce.
/-- Reparametrizing the first coordinate keeps the transition derivative adapted. -/
private theorem glueSmooth_chartMap_deriv {k k₀ : ℕ} {x₀ : ℝ × ℝ × ℝ}
    {Mk : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ}
    (hT : HasFDerivAt (fun x => (c.D k).Φ ((c.D k₀).Φ.symm x)) Mk x₀) (hMk : FlagAdapted Mk) :
    ∃ L, HasFDerivAt (fun x => c.chartMap k ((c.D k₀).Φ.symm x)) L x₀ ∧ FlagAdapted L := by
  have hGd : HasDerivAt (c.G k) (deriv (c.G k) ((c.D k).Φ ((c.D k₀).Φ.symm x₀)).1)
      ((c.D k).Φ ((c.D k₀).Φ.symm x₀)).1 :=
    ((c.G_smooth k).differentiable (by simp) _).hasDerivAt
  exact ⟨_, (hGd.comp_hasFDerivAt x₀ hT.fst).prodMk hT.snd,
    hMk.scale_fst (c.G_deriv_pos k _)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.glueSmooth_deriv, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueSmooth.lean:87-184, lib 73afa41051ce.
/-- The derivative of the local weighted average at `q (γ s)` is injective. -/
private theorem glueSmooth_deriv (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) (s : unitInterval) :
    ∃ M : E →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (fun x => (∑ k ∈ c.active s, c.χ k x)⁻¹ •
      ∑ k ∈ c.active s, c.χ k x • c.chartMap k x) M (q (ad.γ s)) ∧ Function.Injective M := by
  obtain ⟨k₀, hk₀, hpos₀⟩ := c.exists_pos s
  have hχψ : ∀ k ∈ c.active s, c.χ k (q (ad.γ s)) = c.ψ k (ad.γ s) := fun k hk =>
    (c.ψ_eq k _ (c.mem_active.1 hk).2).symm
  have hW : 0 < ∑ k ∈ c.active s, c.χ k (q (ad.γ s)) := by
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun k _ => c.χ_nonneg k (q (ad.γ s))) hk₀)
    rw [hχψ k₀ hk₀]
    exact hpos₀
  have hP : ∀ k ∈ c.active s, c.χ k (q (ad.γ s)) ≠ 0 →
      c.chartMap k (q (ad.γ s)) = c.F (ad.γ s) := by
    intro k hk hne
    have hpos : 0 < c.ψ k (ad.γ s) := by
      rw [← hχψ k hk]
      exact lt_of_le_of_ne (c.χ_nonneg k _) (Ne.symm hne)
    rw [c.F_γ hG s (c.mem_active.1 hk).1 hpos]
    exact Prod.ext rfl (TubeChart.coord_γ hG (c.mem_active.1 hk).2)
  have hχd : ∀ k (x : E), HasFDerivAt (c.χ k) (fderiv ℝ (c.χ k) x) x := fun k x =>
    ((c.χ_smooth k).differentiable (by simp) x).hasFDerivAt
  have hcmd : ∀ k ∈ c.active s,
      HasFDerivAt (c.chartMap k) (fderiv ℝ (c.chartMap k) (q (ad.γ s))) (q (ad.γ s)) := by
    intro k hk
    have hsrc := c.glueSmooth_mem_source (c.mem_active.1 hk).2
    exact (((c.glueSmooth_contDiffOn_chartMap k).contDiffAt
      ((c.D k).Φ.open_source.mem_nhds hsrc)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨M, hM⟩ : ∃ M, HasFDerivAt (fun x => (∑ k ∈ c.active s, c.χ k x)⁻¹ •
      ∑ k ∈ c.active s, c.χ k x • c.chartMap k x) M (q (ad.γ s)) :=
    ⟨_, hasFDerivAt_weighted_average (c.active s) (fun k _ => hχd k _) hcmd
      (fun k _ y => c.χ_nonneg k y) hP hW.ne'⟩
  refine ⟨M, hM, ?_⟩
  -- read everything in the chart `D k₀`
  have hs₀ : ad.γ s ∈ (c.D k₀).O := (c.mem_active.1 hk₀).2
  have hsrc₀ := c.glueSmooth_mem_source hs₀
  have htgt₀ : (c.D k₀).Φ (q (ad.γ s)) ∈ (c.D k₀).Φ.target := (c.D k₀).Φ.map_source hsrc₀
  have hΨ : (c.D k₀).Φ.symm ((c.D k₀).Φ (q (ad.γ s))) = q (ad.γ s) :=
    (c.D k₀).Φ.left_inv hsrc₀
  obtain ⟨B, hB⟩ : ∃ B, HasFDerivAt (c.D k₀).Φ.symm B ((c.D k₀).Φ (q (ad.γ s))) :=
    ⟨_, (((c.D k₀).smooth_symm.contDiffAt ((c.D k₀).Φ.open_target.mem_nhds htgt₀)).differentiableAt
      (by simp)).hasFDerivAt⟩
  obtain ⟨B', hB'⟩ : ∃ B', HasFDerivAt (c.D k₀).Φ B' (q (ad.γ s)) :=
    ⟨_, (((c.D k₀).smooth.contDiffAt ((c.D k₀).Φ.open_source.mem_nhds hsrc₀)).differentiableAt
      (by simp)).hasFDerivAt⟩
  have hBB' : ∀ v, B (B' v) = v := by
    have h1 : HasFDerivAt ((c.D k₀).Φ.symm ∘ (c.D k₀).Φ) (B.comp B') (q (ad.γ s)) :=
      hB.comp (q (ad.γ s)) hB'
    have h2 : HasFDerivAt ((c.D k₀).Φ.symm ∘ (c.D k₀).Φ) (ContinuousLinearMap.id ℝ E)
        (q (ad.γ s)) := by
      refine (hasFDerivAt_id (q (ad.γ s))).congr_of_eventuallyEq ?_
      filter_upwards [(c.D k₀).Φ.open_source.mem_nhds hsrc₀] with x hx
      exact (c.D k₀).Φ.left_inv hx
    intro v
    exact DFunLike.congr_fun (h1.unique h2) v
  -- the derivatives of the reparametrized charts in the coordinates of `D k₀`
  have hL : ∀ k ∈ c.active s, ∃ L, HasFDerivAt (fun x => c.chartMap k ((c.D k₀).Φ.symm x)) L
      ((c.D k₀).Φ (q (ad.γ s))) ∧ FlagAdapted L := by
    intro k hk
    obtain ⟨Mk, hT, hMk⟩ := c.glueSmooth_transition hq hd hG s hk₀ hk
    exact c.glueSmooth_chartMap_deriv hT hMk
  choose! L hLd hLa using hL
  have hw' : ∀ k ∈ c.active s, HasFDerivAt (fun x => c.χ k ((c.D k₀).Φ.symm x))
      ((fderiv ℝ (c.χ k) ((c.D k₀).Φ.symm ((c.D k₀).Φ (q (ad.γ s))))).comp B)
      ((c.D k₀).Φ (q (ad.γ s))) := fun k _ => (hχd k _).comp _ hB
  have hP' : ∀ k ∈ c.active s, c.χ k ((c.D k₀).Φ.symm ((c.D k₀).Φ (q (ad.γ s)))) ≠ 0 →
      c.chartMap k ((c.D k₀).Φ.symm ((c.D k₀).Φ (q (ad.γ s)))) = c.F (ad.γ s) := by
    rw [hΨ]
    exact hP
  have hW' : (∑ k ∈ c.active s, c.χ k ((c.D k₀).Φ.symm ((c.D k₀).Φ (q (ad.γ s))))) ≠ 0 := by
    rw [hΨ]
    exact hW.ne'
  have hM₀ := hasFDerivAt_weighted_average (c.active s) hw' hLd
    (fun k _ y => c.χ_nonneg k _) hP' hW'
  have hM' : HasFDerivAt (fun x => (∑ k ∈ c.active s, c.χ k x)⁻¹ •
      ∑ k ∈ c.active s, c.χ k x • c.chartMap k x) M
      ((c.D k₀).Φ.symm ((c.D k₀).Φ (q (ad.γ s)))) := by
    rw [hΨ]
    exact hM
  have hcomp := hM'.comp ((c.D k₀).Φ (q (ad.γ s))) hB
  have heq := hcomp.unique hM₀
  have hflag : FlagAdapted (M.comp B) := by
    rw [heq]
    refine glueSmooth_flagAdapted_smul (flagAdapted_sum (c.active s) _ L
      (fun k _ => c.χ_nonneg k _) (fun k hk _ => hLa k hk) ⟨k₀, hk₀, ?_⟩) (inv_pos.2 ?_)
    · rw [hΨ, hχψ k₀ hk₀]
      exact hpos₀
    · rw [hΨ]
      exact hW
  intro v w hvw
  have h1 : (M.comp B) (B' v) = (M.comp B) (B' w) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hBB', hBB']
    exact hvw
  have h2 := hflag.injective h1
  calc v = B (B' v) := (hBB' v).symm
    _ = B (B' w) := by rw [h2]
    _ = w := hBB' w

end ChainData
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology Filter
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {ad : ArcData d} {Gα Gβ : Set Disk}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.ChainData.exists_smoothChartOn, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Tube/GlueSmooth.lean:188-221, lib 73afa41051ce.
/-- **The glued function is a smooth chart near every point of the arc.** -/
theorem ChainData.exists_smoothChartOn (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d)
    (hG : ArcNbhds ad Gα Gβ) (c : ChainData q ρ d ad Gα Gβ) (s : unitInterval) :
    ∃ O : Set Y, IsOpen O ∧ ad.γ s ∈ O ∧ SmoothChartOn q c.F O := by
  obtain ⟨N, hN, hNopen, hsN⟩ := mem_nhds_iff.1 (c.eventually_F_eq hq.continuous s)
  have hN' : ∀ y ∈ N, (∀ k ∈ c.active s, y ∈ (c.D k).O) ∧
      0 < ∑ k ∈ c.active s, c.χ k (q y) ∧
      c.F y = (∑ k ∈ c.active s, c.χ k (q y))⁻¹ •
        ∑ k ∈ c.active s, c.χ k (q y) • c.chartMap k (q y) := fun y hy => hN hy
  obtain ⟨k₀, hk₀, -⟩ := c.exists_pos s
  have hWopen : IsOpen (q '' N) := hq.isOpenMap N hNopen
  have hden : ContDiffOn ℝ ∞ (fun x => (∑ k ∈ c.active s, c.χ k x)⁻¹) (q '' N) := by
    refine ContDiffOn.inv (ContDiffOn.sum (s := c.active s) (f := c.χ) (t := q '' N)
      (fun k _ => (c.χ_smooth k).contDiffOn)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hN' y hy).2.1.ne'
  have hnum : ContDiffOn ℝ ∞ (fun x => ∑ k ∈ c.active s, c.χ k x • c.chartMap k x)
      (q '' N) := by
    refine ContDiffOn.sum fun k hk => (c.χ_smooth k).contDiffOn.smul ?_
    refine (c.glueSmooth_contDiffOn_chartMap k).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact c.glueSmooth_mem_source ((hN' y hy).1 k hk)
  have hsmooth : ContDiffOn ℝ ∞ (fun x => (∑ k ∈ c.active s, c.χ k x)⁻¹ •
      ∑ k ∈ c.active s, c.χ k x • c.chartMap k x) (q '' N) := hden.smul hnum
  obtain ⟨M, hM, hMinj⟩ := c.glueSmooth_deriv hq hd hG s
  obtain ⟨M', rfl⟩ := glueSmooth_exists_equiv M hMinj
  obtain ⟨θ, hxθ, hθW, hθf, hθs, hθs'⟩ :=
    exists_smooth_chart_of_contDiffOn hWopen hsmooth (mem_image_of_mem q hsN) hM
  refine ⟨N ∩ q ⁻¹' θ.source, hNopen.inter (θ.open_source.preimage hq.continuous),
    ⟨hsN, hxθ⟩, (c.D k₀).injOn_q.mono fun y hy => (hN' y hy.1).1 k₀ hk₀, θ, ?_, ?_, hθs, hθs'⟩
  · rw [image_inter_preimage]
    exact (inter_eq_right.2 hθW).symm
  · intro y hy
    rw [hθf]
    exact ((hN' y hy.1).2.2).symm

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end
end

end
