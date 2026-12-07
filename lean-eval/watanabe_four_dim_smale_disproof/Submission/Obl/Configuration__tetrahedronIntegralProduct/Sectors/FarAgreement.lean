import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FarOpen

/-! # Identification of the regularized end form on its open domain -/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.DiskGraphCalculus Submission.Lib.CubicalGraphStokes Submission.Lib.SectorCutoffIntegration
open CylinderSector Set Filter Topology
open scoped ContDiff

noncomputable section
variable {p q : SmoothLoop} (H : SmoothFamily p q) {u : Propagator p} {v : Propagator q}

def exteriorVector (z : ℝ × PairChart) := exteriorDifference (H.slice z.1) z.2

theorem smooth_exteriorVector : ContDiff ℝ ∞ (exteriorVector H) := by
  unfold exteriorVector exteriorDifference
  dsimp only
  have hm (k : (ℝ × PairChart) → E) (hk : ContDiff ℝ ∞ k) :
      ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ (H.slice z.1).motion (z.2.1.2,k z)) :=
    H.smooth_motion.comp (contDiff_fst.prodMk ((by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ z.2.1.2)).prodMk hk))
  have ha := hm (fun z ↦ z.2.2.1) (by fun_prop)
  have hb := hm (fun z ↦ z.2.2.2) (by fun_prop)
  fun_prop

def ExteriorBeyond (w : Extension H u v) (R : ℝ) : Prop :=
  ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    R < max ‖z.2.2.1‖ ‖z.2.2.2‖ → pairForm w.form z = pull (exteriorVector H) DiskAngular.normalizedAngular z

namespace FarSector
variable (c : FarSector)

def rawPair (i j : Fin 4) (y : Coord 19) : ℝ × PairChart :=
  (c.sector.time y,c.sector.base y,c.raw i y,c.raw j y)

theorem smoothAt_rawPair (i j : Fin 4) {D : ℝ} {x : Coord 19} (hx : x ∈ sectorBox D) :
    ContDiffAt ℝ ∞ (c.rawPair i j) x :=
  c.sector.smooth_time.contDiffAt.prodMk (c.sector.smooth_base.contDiffAt.prodMk
    ((c.smoothAt_raw i hx).prodMk (c.smoothAt_raw j hx)))

private theorem crossDirection_large {k : Fin 4} (hk : k ≠ c.far) {R D : ℝ} {x : Coord 19}
    (hx : x ∈ c.chartOpen H R D) : 1/2 < ‖c.crossDirection H k x‖ := by
  have h := (hx.2.2 k hk).2
  have hr := c.invLength_pos (c.valid_box hx.1) (c.positive_box hx.1)
  rw [c.norm_raw_far hx.1,inv_eq_one_div,lt_div_iff₀ hr] at h
  have hb := norm_sub_norm_le (c.direction x) (c.invLength x • c.transformed H k x)
  rw [norm_direction _ (c.valid_box hx.1),norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hb
  change 1/2 < ‖c.direction x - c.invLength x • c.transformed H k x‖
  linarith only [hb,show 2 * (c.invLength x * ‖c.transformed H k x‖) < 1 by linarith]

theorem cross_eq_rawPair (w : Extension H u v) {R D : ℝ} (hR : 1 < R) (hext : ExteriorBeyond H w R)
    {k : Fin 4} (hk : k ≠ c.far) {x : Coord 19} (hx : x ∈ c.chartOpen H R D) :
    c.crossForm H k x = pull (c.rawPair k c.far) (pairForm w.form) x := by
  have hv := c.valid_box hx.1
  have hr := c.positive_box hx.1
  have hc := c.crossDirection_large H hk hx
  have hn : c.crossDirection H k x ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hc)
  let F := c.rawPair k c.far
  have hF := (c.smoothAt_rawPair k c.far hx.1).differentiableAt (by simp)
  have he := hext (F x) hv.1 hv.2.1 ((c.raw_injective H hx).ne hk) (lt_max_of_lt_right hx.2.1)
  have hraw : exteriorVector H ∘ F =ᶠ[𝓝 x] fun y ↦ (c.invLength y)⁻¹ • c.direction y - c.transformed H k y := by
    filter_upwards [(c.isOpen_chartOpen H R D).mem_nhds hx] with y hy
    have hmotion : (H.slice (c.sector.time y)).motion ((c.sector.base y).2,c.raw c.far y) = c.raw c.far y := by
      obtain ⟨r,hr',hh⟩ := (H.slice (c.sector.time y)).collar
      exact (hh _ (c.valid_box hy.1).2.1 _ (hr'.trans (hR.trans hy.2.1))).1
    change c.raw c.far y + _ • ((H.slice _).motion (_,c.raw c.far y) - c.raw c.far y) -
        (c.raw k y + _ • ((H.slice _).motion (_,c.raw k y) - c.raw k y)) = _
    dsimp only [F,rawPair] at *
    rw [hmotion,sub_self,smul_zero,add_zero]
    simp only [raw,c.farPoint_eq _ (c.positive_box hy.1),c.nearPoint_eq hk,transformed,interpolatedVertex]
  calc
    c.crossForm H k x = infinityEdge c.invLength c.direction (c.transformed H k) x :=
      congrArg (fun A ↦ A.compContinuousLinearMap (fderiv ℝ (c.crossDirection H k) x))
        (cutoffAngular_eq hc.le)
    _ = pull (fun y ↦ (c.invLength y)⁻¹ • c.direction y - c.transformed H k y) DiskAngular.normalizedAngular x :=
      infinityEdge_eq_longChord ((c.smoothAt_invLength hv).differentiableAt (by simp))
        ((c.smoothAt_direction hv).differentiableAt (by simp))
        ((c.smooth_transformed H k).differentiable (by simp) _) (c.invLength_pos hv hr) hn
    _ = pull (exteriorVector H ∘ F) DiskAngular.normalizedAngular x := pull_congr_nhds _ hraw.symm
    _ = pull F (pull (exteriorVector H) DiskAngular.normalizedAngular) x :=
      (pull_comp_at _ hF ((smooth_exteriorVector H).differentiable (by simp) _)).symm
    _ = pull F (pairForm w.form) x :=
      congrArg (fun A ↦ A.compContinuousLinearMap (fderiv ℝ F x)) he.symm

private theorem rawPair_swap (w : Extension H u v) {i j : Fin 4} (hne : i ≠ j)
    {R D : ℝ} {x : Coord 19} (hx : x ∈ c.chartOpen H R D) :
    pull (c.rawPair i j) (pairForm w.form) x = pull (c.rawPair j i) (pairForm w.form) x := by
  let f := c.rawPair i j
  let swap (z : ℝ × PairChart) := (z.1,z.2.1,z.2.2.swap)
  have hs : DifferentiableAt ℝ swap (f x) := by dsimp [swap,Prod.swap]; fun_prop
  have hv := c.valid_box hx.1
  have he := w.symmetric (f x) hv.1 hv.2.1 ((c.raw_injective H hx).ne hne)
  change (pairForm w.form (f x)).compContinuousLinearMap (fderiv ℝ f x) = _
  rw [← he]
  exact pull_comp_at _ ((c.smoothAt_rawPair i j hx.1).differentiableAt (by simp)) hs

theorem endEdge_eq_rawPair (w : Extension H u v) {R D : ℝ} (hR : 1 < R) (hext : ExteriorBeyond H w R)
    (e : Fin 6) {x : Coord 19} (hx : x ∈ c.chartOpen H R D) :
    c.endEdge H w.form e x = pull (c.rawPair (firstVertex e) (lastVertex e)) (pairForm w.form) x := by
  unfold endEdge
  split_ifs with h₁ h₂
  · have hn := h₁ ▸ (endpoints_distinct e).symm
    rw [h₁,c.cross_eq_rawPair H w hR hext hn hx,c.rawPair_swap H w hn hx]
  · rw [h₂,c.cross_eq_rawPair H w hR hext h₁ hx]
  · have hf : c.rawPair (firstVertex e) (lastVertex e) = c.sector.pair (firstVertex e) (lastVertex e) := by
      funext y
      simp only [rawPair,raw,c.nearPoint_eq h₁,c.nearPoint_eq h₂,CylinderSector.pair]
    rw [hf]
    exact c.sector.edge_eq_pair _ _ (c.valid_box hx.1)
      (c.sector.points_separated (endpoints_distinct e) (c.valid_box hx.1) (c.positive_box hx.1))

theorem edge_decode (e : Fin 6) : cylinderEdge e ∘ c.decode = c.rawPair (firstVertex e) (lastVertex e) := by
  funext x
  simp only [Function.comp_apply,cylinderEdge,time_decode,edgeProjection,rawPair,raw,c.base_decode]
  rfl

private theorem endGraph_edges (A : ThreeForm (ℝ × PolarChart)) (x : Coord 19) :
    c.endGraph H A x = numberedEdgeWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)
      (fun e ↦ c.endEdge H A e x) :=
  congrArg (reindexSlots (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18))
    (show c.endWedge H A x = DiskGraphForms.edgeWedge (fun e ↦ c.endEdge H A e x) from rfl)

theorem endGraph_eq_pull (w : Extension H u v) {R D : ℝ} (hR : 1 < R) (hext : ExteriorBeyond H w R)
    {x : Coord 19} (hx : x ∈ c.chartOpen H R D) :
    c.endGraph H w.form x = pullForm c.decode (cylinderGraphForm w.form cylinderEdge) x := by
  let L := fderiv ℝ c.decode x
  let F (e : Fin 6) := pull (cylinderEdge e) (pairForm w.form) (c.decode x)
  have he (e) : c.endEdge H w.form e x = (F e).compContinuousLinearMap L := by
    rw [c.endEdge_eq_rawPair H w hR hext e hx,← c.edge_decode]
    exact (pull_comp_at _ ((c.smoothAt_decode (c.valid_box hx.1) (c.positive_box hx.1)).differentiableAt (by simp))
      ((smooth_cylinderEdge e).differentiable (by simp) _)).symm
  exact (c.endGraph_edges H w.form x).trans
    ((CylinderSector.reindexed_pull_of_eq (fun e ↦ c.endEdge H w.form e x) F L he).trans
      (CylinderSector.cylinderPull_edges w.form cylinderEdge c.decode x).symm)

end FarSector
end
end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
