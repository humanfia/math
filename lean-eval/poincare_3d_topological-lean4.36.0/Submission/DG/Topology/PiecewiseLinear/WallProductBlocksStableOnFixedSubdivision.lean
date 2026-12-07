-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/StableCrossingBlocksOfWallProductBlocks.lean, DifferentialGeometry/Topology/PiecewiseLinear/WallProductBlockTypedTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionBlocks.lean, DifferentialGeometry/Topology/PiecewiseLinear/WallProductBlockPerturbation.lean, DifferentialGeometry/Topology/PiecewiseLinear/WallProductBlocksStableOnFixedSubdivision.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.WallChartTransition
import Submission.DG.Topology.PiecewiseLinear.SheetBlockAssembly
import Submission.DG.Topology.PiecewiseLinear.GluedCellGlobalInvariants
import Submission.DG.Topology.PiecewiseLinear.WallSystemCellTopology
import Submission.DG.Topology.PiecewiseLinear.ProtectedSubdivisionStarInj
import Submission.DG.Topology.PiecewiseLinear.WallSystemBlocks
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.SingularSetOfCrossing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/StableCrossingBlocksOfWallProductBlocks.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem AffineMap.eq_add_smul_of_eqOn_plane (H : ℝ × ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ × ℝ)
    {w₀ : ℝ × ℝ × ℝ} (hw₀ : w₀.2.2 = 0) {δ : ℝ} (hδ : 0 < δ)
    (hfix : ∀ w ∈ ball w₀ δ, w.2.2 = 0 → H w = w) (w : ℝ × ℝ × ℝ) :
    H w = w + w.2.2 • (H.linear (0, 0, 1) - (0, 0, 1)) := by
  have hH0 : H w₀ = w₀ := hfix w₀ (mem_ball_self hδ) hw₀
  have hsmall : ∀ v : ℝ × ℝ × ℝ, v.2.2 = 0 → ‖v‖ < δ → H.linear v = v := by
    intro v hv hvn
    have hm : v + w₀ ∈ ball w₀ δ := by rwa [mem_ball, dist_eq_norm, add_sub_cancel_right]
    have h1 := hfix (v + w₀) hm (by simp [hv, hw₀])
    have h2 : H (v + w₀) = H.linear v + H w₀ := H.map_vadd w₀ v
    rw [h2, hH0] at h1
    exact add_right_cancel h1
  have hplane : ∀ v : ℝ × ℝ × ℝ, v.2.2 = 0 → H.linear v = v := by
    intro v hv
    rcases eq_or_ne v 0 with h0 | h0
    · rw [h0, map_zero]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr h0
      have hs : 0 < δ / (2 * ‖v‖) := by positivity
      have hsv : ‖(δ / (2 * ‖v‖)) • v‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        have : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp
        linarith
      have h1 := hsmall ((δ / (2 * ‖v‖)) • v) (by simp [hv]) hsv
      rw [map_smul] at h1
      exact smul_right_injective _ hs.ne' h1
  have hz : (w - w₀ - w.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ)).2.2 = 0 := by simp [hw₀]
  have hHw : H w = H.linear (w - w₀) + w₀ := by
    have h1 := H.map_vadd w₀ (w - w₀)
    rw [vadd_eq_add, vadd_eq_add, sub_add_cancel, hH0] at h1
    exact h1
  have hdec : w - w₀ = (w - w₀ - w.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ)) +
      w.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by abel
  rw [hHw, hdec, map_add, map_smul, hplane _ hz, smul_sub]
  abel

theorem AffineMap.eq_mul_of_eq_zero_on_plane (G : ℝ × ℝ × ℝ →ᵃ[ℝ] ℝ)
    {w₀ : ℝ × ℝ × ℝ} (hw₀ : w₀.2.2 = 0) {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ w ∈ ball w₀ δ, w.2.2 = 0 → G w = 0) (w : ℝ × ℝ × ℝ) :
    G w = G.linear (0, 0, 1) * w.2.2 := by
  have hG0 : G w₀ = 0 := hzero w₀ (mem_ball_self hδ) hw₀
  have hsmall : ∀ v : ℝ × ℝ × ℝ, v.2.2 = 0 → ‖v‖ < δ → G.linear v = 0 := by
    intro v hv hvn
    have hm : v + w₀ ∈ ball w₀ δ := by rwa [mem_ball, dist_eq_norm, add_sub_cancel_right]
    have h1 := hzero (v + w₀) hm (by simp [hv, hw₀])
    have h2 : G (v + w₀) = G.linear v + G w₀ := G.map_vadd w₀ v
    rw [h2, hG0, add_zero] at h1
    exact h1
  have hplane : ∀ v : ℝ × ℝ × ℝ, v.2.2 = 0 → G.linear v = 0 := by
    intro v hv
    rcases eq_or_ne v 0 with h0 | h0
    · rw [h0, map_zero]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr h0
      have hs : 0 < δ / (2 * ‖v‖) := by positivity
      have hsv : ‖(δ / (2 * ‖v‖)) • v‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        have : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp
        linarith
      have h1 := hsmall ((δ / (2 * ‖v‖)) • v) (by simp [hv]) hsv
      rw [map_smul, smul_eq_mul] at h1
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hs.ne'
      · exact h2
  have hz : (w - w₀ - w.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ)).2.2 = 0 := by simp [hw₀]
  have hGw : G w = G.linear (w - w₀) := by
    have h1 := G.map_vadd w₀ (w - w₀)
    rw [vadd_eq_add, vadd_eq_add, sub_add_cancel, hG0, add_zero] at h1
    exact h1
  have hdec : w - w₀ = (w - w₀ - w.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ)) +
      w.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by abel
  rw [hGw, hdec, map_add, map_smul, hplane _ hz, zero_add, smul_eq_mul, mul_comm]

theorem neg_add_eq_kink_zero (w₀ w : ℝ × ℝ × ℝ) :
    -w₀ + w = (w.1 + kinkOffset (-w₀.1) 0 w₀.2.2 w.2.2, w.2.1 + kinkOffset (-w₀.2.1) 0 w₀.2.2 w.2.2,
      kinkHeight w₀.2.2 0 w.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.fst_neg, kinkOffset, zero_mul, add_zero]
    ring
  · simp only [Prod.snd_add, Prod.snd_neg, Prod.fst_add, Prod.fst_neg, kinkOffset, zero_mul,
      add_zero]
    ring
  · simp only [Prod.snd_add, Prod.snd_neg, kinkHeight, zero_mul, add_zero]
    ring

theorem neg_add_eq_kink_of_nonpos {w₀ q : ℝ × ℝ × ℝ} (v : ℝ × ℝ × ℝ) (hw₀ : w₀.2.2 = 0)
    (hq : q.2.2 ≤ 0) :
    -w₀ + q = (q.1 + kinkOffset (-w₀.1) v.1 w₀.2.2 q.2.2,
      q.2.1 + kinkOffset (-w₀.2.1) v.2.1 w₀.2.2 q.2.2, kinkHeight w₀.2.2 v.2.2 q.2.2) := by
  have hm : max (q.2.2 - w₀.2.2) 0 = 0 := by
    rw [hw₀, sub_zero]
    exact max_eq_right hq
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.fst_neg, kinkOffset, hm, mul_zero, add_zero]
    ring
  · simp only [Prod.snd_add, Prod.snd_neg, Prod.fst_add, Prod.fst_neg, kinkOffset, hm, mul_zero,
      add_zero]
    ring
  · simp only [Prod.snd_add, Prod.snd_neg, kinkHeight, hm, mul_zero, add_zero]
    ring

theorem neg_add_add_smul_eq_kink {w₀ q : ℝ × ℝ × ℝ} (v : ℝ × ℝ × ℝ) (hw₀ : w₀.2.2 = 0)
    (hq : 0 ≤ q.2.2) :
    -w₀ + (q + q.2.2 • v) = (q.1 + kinkOffset (-w₀.1) v.1 w₀.2.2 q.2.2,
      q.2.1 + kinkOffset (-w₀.2.1) v.2.1 w₀.2.2 q.2.2, kinkHeight w₀.2.2 v.2.2 q.2.2) := by
  have hm : max (q.2.2 - w₀.2.2) 0 = q.2.2 := by
    rw [hw₀, sub_zero]
    exact max_eq_left hq
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.fst_neg, Prod.smul_fst, smul_eq_mul, kinkOffset, hm]
    ring
  · simp only [Prod.snd_add, Prod.snd_neg, Prod.fst_add, Prod.fst_neg, Prod.smul_snd,
      Prod.smul_fst, smul_eq_mul, kinkOffset, hm]
    ring
  · simp only [Prod.snd_add, Prod.snd_neg, Prod.smul_snd, smul_eq_mul, kinkHeight, hw₀,
      sub_zero, max_eq_left hq]
    ring

theorem neg_add_scale_eq_kink {w₀ q : ℝ × ℝ × ℝ} (μ : ℝ) (hw₀ : w₀.2.2 = 0)
    (hq : 0 ≤ q.2.2) :
    -(w₀.1, w₀.2.1, (0 : ℝ)) + (q.1, q.2.1, μ * q.2.2) =
      (q.1 + kinkOffset (-w₀.1) 0 w₀.2.2 q.2.2, q.2.1 + kinkOffset (-w₀.2.1) 0 w₀.2.2 q.2.2,
        kinkHeight w₀.2.2 (μ - 1) q.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.fst_neg, kinkOffset, zero_mul, add_zero]
    ring
  · simp only [Prod.snd_add, Prod.snd_neg, Prod.fst_add, Prod.fst_neg, kinkOffset, zero_mul,
      add_zero]
    ring
  · simp only [Prod.snd_add, Prod.snd_neg, kinkHeight, hw₀, sub_zero, max_eq_left hq,
      neg_zero, zero_add]
    ring

section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

theorem WallProductBlock.exists_isStableCrossingBlock_at [T2Space M]
    {f : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb Eb' : ι → Set M} {BdM C N : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ} {y : M}
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ec ℓ Eb Eb') {j i₀ : ι}
    (h : WallProductBlock f S (ec j) (ℓ j) BdM C Q ρ A r tlo SA SB a b La Lb η)
    (hE : chartBlock (ec j) A r tlo ⊆ Eb j) (hyd : y ∈ doublePointSet f S)
    (hy : y ∈ innerChartBlock (ec j) A r tlo) (hy' : y ∈ Eb i₀) (hN : IsOpen N)
    (hyN : y ∈ N) :
    ∃ (A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r' tlo' : ℝ)
      (SA' SB' : Set (EuclideanSpace ℝ (Fin 2))) (a' b' : ℝ × ℝ → ℝ),
      IsStableCrossingBlock f S (ec i₀) (ℓ i₀) BdM A' r' tlo' SA' SB' a' b' La Lb η ∧
        A' (ec i₀ y) = 0 ∧ chartBlock (ec i₀) A' r' tlo' ⊆ N := by
  classical
  obtain ⟨hstab, -, htype⟩ := h
  obtain ⟨hr, -, -, -, -, -, -, hside0, -⟩ := id hstab
  set w₀ := A (ec j y) with hw₀
  have htlo : tlo = -r ∨ tlo = 0 := hside0.imp (fun h => h.1) (fun h => h.1)
  have htle : tlo ≤ 0 := by
    rcases htlo with h | h
    · linarith
    · exact h.le
  have hyB : y ∈ chartBlock (ec j) A r tlo := chartBlock_mono_of_half (ec j) A hr.le htle hy
  have hyj : y ∈ (ec j).source := hyB.1
  have hyi₀ : y ∈ (ec i₀).source := hsys.layerSource i₀ (hsys.layerSubset i₀ hy')
  have hyEj : y ∈ Eb j := hE hyB
  have hw₀in : w₀ ∈ blockBox (r / 2) (tlo / 2) := hy.2
  have hw₀1 : |w₀.1| ≤ r / 2 := hw₀in.1
  have hw₀2 : |w₀.2.1| ≤ r / 2 := hw₀in.2.1
  have hw₀3 : tlo / 2 ≤ w₀.2.2 := hw₀in.2.2.1
  have hw₀4 : w₀.2.2 ≤ r / 2 := hw₀in.2.2.2
  have hcoord : ContinuousOn (fun z => A (ec j z)) (ec j).source :=
    A.toAffineMap.continuous_of_finiteDimensional.comp_continuousOn (ec j).continuousOn
  let OV : Set (ℝ × ℝ × ℝ) → Set M := fun V =>
    (ec j).source ∩ (fun z => A (ec j z)) ⁻¹' V ∩ (ec i₀).source ∩ N
  have hOVo : ∀ V, IsOpen V → IsOpen (OV V) := fun V hV =>
    ((hcoord.isOpen_inter_preimage (ec j).open_source hV).inter (ec i₀).open_source).inter hN
  have hOVsrc : ∀ V, OV V ⊆ (ec j).source ∩ (ec i₀).source :=
    fun V z hz => ⟨hz.1.1.1, hz.1.2⟩
  have hOVN : ∀ V, OV V ⊆ N := fun V z hz => hz.2
  let Bx : Set (ℝ × ℝ × ℝ) := {w | |w.1| < r ∧ |w.2.1| < r ∧ |w.2.2| < r}
  have hBxo : IsOpen Bx :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp continuous_snd.fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd.snd) continuous_const))
  have hw₀Bx : w₀ ∈ Bx := by
    have h3 : |w₀.2.2| ≤ r / 2 := by
      rw [abs_le]
      constructor
      · rcases htlo with ht | ht
        · rw [ht] at hw₀3
          linarith
        · rw [ht] at hw₀3
          linarith
      · exact hw₀4
    exact ⟨by linarith, by linarith, by linarith⟩
  have hinB : ∀ z ∈ OV Bx, (tlo = 0 → 0 ≤ (A (ec j z)).2.2) → z ∈ chartBlock (ec j) A r tlo := by
    intro z hz hprem
    obtain ⟨⟨⟨hzs, h1, h2, h3⟩, -⟩, -⟩ := hz
    refine ⟨hzs, ?_⟩
    change |(A (ec j z)).1| ≤ r ∧ |(A (ec j z)).2.1| ≤ r ∧ tlo ≤ (A (ec j z)).2.2 ∧
      (A (ec j z)).2.2 ≤ r
    rw [abs_lt] at h3
    refine ⟨h1.le, h2.le, ?_, h3.2.le⟩
    rcases htlo with ht | ht
    · rw [ht]
      exact h3.1.le
    · rw [ht]
      exact hprem ht
  have hcellSC : ∀ c ∈ wallSystemCells Q, y ∈ wallSystemCell ρ c →
      ∀ V : Set (ℝ × ℝ × ℝ), IsOpen V → w₀ ∈ V → V ⊆ Bx →
      (∀ z ∈ OV V, (tlo = 0 → 0 ≤ (A (ec j z)).2.2) → z ∈ wallSystemCell ρ c) →
      (∀ z ∈ OV V, tlo = 0 → w₀.2.2 ≠ 0 → 0 < (A (ec j z)).2.2) → (tlo = 0 → w₀.2.2 ≠ 0) →
      ∃ (A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r' tlo' : ℝ)
        (SA' SB' : Set (EuclideanSpace ℝ (Fin 2))) (a' b' : ℝ × ℝ → ℝ),
        IsStableCrossingBlock f S (ec i₀) (ℓ i₀) BdM A' r' tlo' SA' SB' a' b' La Lb η ∧
          A' (ec i₀ y) = 0 ∧ chartBlock (ec i₀) A' r' tlo' ⊆ N := by
    intro c hc hyc V hV hw₀V hVBx hcellV hposV hnb
    have hcj : wallSystemCell ρ c ⊆ Eb' j := hsys.starLayer j c hc ⟨y, hyc, hyEj⟩
    have hci : wallSystemCell ρ c ⊆ Eb' i₀ := hsys.starLayer i₀ c hc ⟨y, hyc, hy'⟩
    obtain ⟨T, hT⟩ := hsys.exists_transition hc hcj hci
    let A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ :=
      T.symm.trans (A.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ × ℝ) (-w₀)))
    have hA'app : ∀ x, A' x = -w₀ + A (T.symm x) := fun x => rfl
    have hyO : y ∈ OV V := ⟨⟨⟨hyj, hw₀V⟩, hyi₀⟩, hyN⟩
    have hA'y : A' (ec i₀ y) = 0 := by
      rw [hA'app, hT y hyc, T.symm_apply_apply, neg_add_cancel]
    obtain ⟨r', tlo', a', b', -, hblk, hsubO⟩ :=
      IsStableCrossingBlock.exists_kink_recentre (α₁ := 0) (β₁ := 0) (κ := 0) (ℓ' := ℓ i₀)
        (A' := A') hstab (hsys.chartBd j) hyd hy (by norm_num) (hOVo V hV) hyO (hOVsrc V)
        hposV hA'y
        (fun z hz hprem => by
          rw [hA'app, hT z (hcellV z hz hprem), T.symm_apply_apply]
          exact neg_add_eq_kink_zero w₀ _)
        (fun ht hw0 => absurd hw0 (hnb ht))
    exact ⟨A', r', tlo', _, _, a', b', hblk, hA'y, hsubO.trans (hOVN V)⟩
  have hOVmono : ∀ V, V ⊆ Bx → OV V ⊆ OV Bx :=
    fun V hV z hz => ⟨⟨⟨hz.1.1.1, hV hz.1.1.2⟩, hz.1.2⟩, hz.2⟩
  have hU₀ : ∀ V, IsOpen V → IsOpen ((fun z => A (ec j z)) '' OV V) := by
    intro V hV
    have h1 : IsOpen ((ec j) '' OV V) :=
      (ec j).isOpen_image_of_subset_source (hOVo V hV) (fun z hz => (hOVsrc V hz).1)
    have heq : (fun z => A (ec j z)) '' OV V = A.symm ⁻¹' ((ec j) '' OV V) := by
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (A.symm_apply_apply _).symm⟩
      · rintro ⟨z, hz, hzq⟩
        exact ⟨z, hz, by simp only [hzq, A.apply_symm_apply]⟩
    rw [heq]
    exact h1.preimage A.symm.toAffineMap.continuous_of_finiteDimensional
  have hyO : y ∈ OV Bx := ⟨⟨⟨hyj, hw₀Bx⟩, hyi₀⟩, hyN⟩
  rcases htype with ⟨c, hc, htl, hcell⟩ |
      ⟨w, hw, cm, hcm, cp, hcp, htl, -, hwm, hwp, hcov, -, -, -, hzero, hsm, hsp⟩ |
      ⟨c, hc, w, -, htl, -, hheight, hCc, -, -, -⟩
  · have ht0 : tlo ≠ 0 := by
      rw [htl]
      exact (neg_neg_of_pos hr).ne
    exact hcellSC c hc (openSimplex_subset_convexHull c (hcell hyB)) Bx hBxo hw₀Bx subset_rfl
      (fun z hz hprem => openSimplex_subset_convexHull c (hcell (hinB z hz hprem)))
      (fun z _ ht => absurd ht ht0) (fun ht => absurd ht ht0)
  · have ht0 : tlo ≠ 0 := by
      rw [htl]
      exact (neg_neg_of_pos hr).ne
    have hOB : ∀ z ∈ OV Bx, z ∈ chartBlock (ec j) A r tlo :=
      fun z hz => hinB z hz (fun ht => absurd ht ht0)
    have hOm : ∀ z ∈ OV Bx, (A (ec j z)).2.2 ≤ 0 → z ∈ wallSystemCell ρ cm := by
      intro z hz ht
      rcases hcov (hOB z hz) with h1 | h1
      · exact h1
      · have h2 := hsp z ⟨hOB z hz, h1⟩
        have h3 : (A (ec j z)).2.2 = 0 := le_antisymm ht h2
        exact convexHull_mono (Finset.coe_subset.mpr hwm) ((hzero z (hOB z hz)).2 h3)
    have hOp : ∀ z ∈ OV Bx, 0 ≤ (A (ec j z)).2.2 → z ∈ wallSystemCell ρ cp := by
      intro z hz ht
      rcases hcov (hOB z hz) with h1 | h1
      · have h2 := hsm z ⟨hOB z hz, h1⟩
        have h3 : (A (ec j z)).2.2 = 0 := le_antisymm h2 ht
        exact convexHull_mono (Finset.coe_subset.mpr hwp) ((hzero z (hOB z hz)).2 h3)
      · exact h1
    rcases lt_trichotomy w₀.2.2 0 with hw0 | hw0 | hw0
    · have hVo : IsOpen (Bx ∩ {q : ℝ × ℝ × ℝ | q.2.2 < 0}) :=
        hBxo.inter (isOpen_lt continuous_snd.snd continuous_const)
      exact hcellSC cm hcm (hOm y hyO hw0.le) _ hVo ⟨hw₀Bx, hw0⟩ inter_subset_left
        (fun z hz _ => hOm z (hOVmono _ inter_subset_left hz) hz.1.1.2.2.le)
        (fun z _ ht => absurd ht ht0) (fun ht => absurd ht ht0)
    · have hyw : y ∈ wallSystemCell ρ w := (hzero y hyB).2 hw0
      have hycm : y ∈ wallSystemCell ρ cm := convexHull_mono (Finset.coe_subset.mpr hwm) hyw
      have hycp : y ∈ wallSystemCell ρ cp := convexHull_mono (Finset.coe_subset.mpr hwp) hyw
      obtain ⟨Tm, hTm⟩ := hsys.exists_transition hcm (hsys.starLayer j cm hcm ⟨y, hycm, hyEj⟩)
        (hsys.starLayer i₀ cm hcm ⟨y, hycm, hy'⟩)
      obtain ⟨Tp, hTp⟩ := hsys.exists_transition hcp (hsys.starLayer j cp hcp ⟨y, hycp, hyEj⟩)
        (hsys.starLayer i₀ cp hcp ⟨y, hycp, hy'⟩)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU₀ Bx hBxo) w₀ ⟨y, hyO, rfl⟩
      let H : ℝ × ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ × ℝ :=
        (A.symm.trans (Tp.trans (Tm.symm.trans A))).toAffineMap
      have hHapp : ∀ q, H q = A (Tm.symm (Tp (A.symm q))) := fun q => rfl
      have hHz : ∀ z ∈ OV Bx, 0 ≤ (A (ec j z)).2.2 →
          H (A (ec j z)) = A (Tm.symm (ec i₀ z)) := by
        intro z hz ht
        rw [hHapp, A.symm_apply_apply, ← hTp z (hOp z hz ht)]
      have hfix : ∀ q ∈ ball w₀ δ, q.2.2 = 0 → H q = q := by
        intro q hq hq0
        obtain ⟨z, hz, rfl⟩ := hball hq
        beta_reduce at hq0 ⊢
        rw [hHz z hz hq0.symm.le, hTm z (hOm z hz hq0.le), Tm.symm_apply_apply]
      have hform := AffineMap.eq_add_smul_of_eqOn_plane H hw0 hδ hfix
      set v₃ : ℝ × ℝ × ℝ := H.linear (0, 0, 1) - (0, 0, 1) with hv₃
      have hκ : -1 < v₃.2.2 := by
        by_contra hle
        rw [not_lt] at hle
        have hn : 0 < ‖H.linear (0, 0, 1)‖ + 1 := by positivity
        set δ' : ℝ := δ / (2 * (‖H.linear (0, 0, 1)‖ + 1)) with hδ'
        have hδ'pos : 0 < δ' := by positivity
        have hδ'n : δ' * (‖H.linear (0, 0, 1)‖ + 1) = δ / 2 := by
          rw [hδ']
          field_simp
        have he₃ : ‖((0, 0, 1) : ℝ × ℝ × ℝ)‖ = 1 := by simp
        have hq₁ : w₀ + δ' • ((0, 0, 1) : ℝ × ℝ × ℝ) ∈ ball w₀ δ := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hδ'pos.le, he₃, mul_one]
          nlinarith [norm_nonneg (H.linear (0, 0, 1))]
        obtain ⟨z₁, hz₁, hq₁'⟩ := hball hq₁
        beta_reduce at hq₁'
        have ht₁ : (A (ec j z₁)).2.2 = δ' := by
          rw [hq₁']
          simp [hw0]
        have hHq₁ : H (A (ec j z₁)) = w₀ + δ' • H.linear (0, 0, 1) := by
          rw [hform, ht₁, hq₁', hv₃, smul_sub]
          abel
        have hq₂ : H (A (ec j z₁)) ∈ ball w₀ δ := by
          rw [hHq₁, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hδ'pos.le]
          nlinarith [norm_nonneg (H.linear (0, 0, 1))]
        obtain ⟨z₂, hz₂, hq₂'⟩ := hball hq₂
        beta_reduce at hq₂'
        have ht₂ : (A (ec j z₂)).2.2 = δ' * (1 + v₃.2.2) := by
          rw [hq₂', hform, ht₁]
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq₁']
          simp [hw0]
          ring
        have ht₂le : (A (ec j z₂)).2.2 ≤ 0 := by
          rw [ht₂]
          nlinarith
        have h1 : A (ec j z₂) = A (Tm.symm (ec i₀ z₁)) := by
          rw [hq₂', hHz z₁ hz₁ (by rw [ht₁]; exact hδ'pos.le)]
        have h2 : ec j z₂ = Tm.symm (ec i₀ z₁) := A.injective h1
        have h3 : ec i₀ z₂ = ec i₀ z₁ := by
          rw [hTm z₂ (hOm z₂ hz₂ ht₂le), h2, Tm.apply_symm_apply]
        have h4 : z₂ = z₁ := (ec i₀).injOn (hOVsrc Bx hz₂).2 (hOVsrc Bx hz₁).2 h3
        rw [h4, ht₁] at ht₂
        have : δ' * v₃.2.2 = 0 := by linarith
        rcases mul_eq_zero.mp this with h5 | h5
        · linarith
        · linarith
      let A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ :=
        Tm.symm.trans (A.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ × ℝ) (-w₀)))
      have hA'app : ∀ x, A' x = -w₀ + A (Tm.symm x) := fun x => rfl
      have hA'y : A' (ec i₀ y) = 0 := by
        rw [hA'app, hTm y hycm, Tm.symm_apply_apply, neg_add_cancel]
      obtain ⟨r', tlo', a', b', -, hblk, hsubO⟩ :=
        IsStableCrossingBlock.exists_kink_recentre (α₁ := v₃.1) (β₁ := v₃.2.1) (κ := v₃.2.2)
          (ℓ' := ℓ i₀) (A' := A') hstab (hsys.chartBd j) hyd hy hκ (hOVo Bx hBxo) hyO
          (hOVsrc Bx) (fun z _ ht => absurd ht ht0) hA'y
          (fun z hz _ => by
            rw [hA'app]
            rcases le_total (A (ec j z)).2.2 0 with ht | ht
            · rw [hTm z (hOm z hz ht), Tm.symm_apply_apply]
              exact neg_add_eq_kink_of_nonpos v₃ hw0 ht
            · rw [← hHz z hz ht, hform]
              exact neg_add_add_smul_eq_kink v₃ hw0 ht)
          (fun ht => absurd ht ht0)
      exact ⟨A', r', tlo', _, _, a', b', hblk, hA'y, hsubO.trans (hOVN Bx)⟩
    · have hVo : IsOpen (Bx ∩ {q : ℝ × ℝ × ℝ | 0 < q.2.2}) :=
        hBxo.inter (isOpen_lt continuous_const continuous_snd.snd)
      exact hcellSC cp hcp (hOp y hyO hw0.le) _ hVo ⟨hw₀Bx, hw0⟩ inter_subset_left
        (fun z hz _ => hOp z (hOVmono _ inter_subset_left hz) hz.1.1.2.2.le)
        (fun z _ ht => absurd ht ht0) (fun ht => absurd ht ht0)
  · have hw0nn : 0 ≤ w₀.2.2 := by
      rw [htl] at hw₀3
      linarith
    have hCiff : ∀ z ∈ (ec j).source, z ∈ C ↔ 0 ≤ (A (ec j z)).2.2 := by
      intro z hz
      rw [hheight]
      exact hsys.chartC j z hz
    have hBdiff : ∀ z ∈ (ec j).source, z ∈ BdM ↔ (A (ec j z)).2.2 = 0 := by
      intro z hz
      rw [hheight]
      exact hsys.chartBd j z hz
    rcases hw0nn.lt_or_eq with hw0 | hw0
    · have hVo : IsOpen (Bx ∩ {q : ℝ × ℝ × ℝ | 0 < q.2.2}) :=
        hBxo.inter (isOpen_lt continuous_const continuous_snd.snd)
      have hVc : ∀ z ∈ OV (Bx ∩ {q : ℝ × ℝ × ℝ | 0 < q.2.2}), z ∈ wallSystemCell ρ c := by
        intro z hz
        have hz' := hOVmono _ inter_subset_left hz
        have ht : 0 < (A (ec j z)).2.2 := hz.1.1.2.2
        exact hCc ⟨hinB z hz' (fun _ => ht.le), (hCiff z hz.1.1.1).2 ht.le⟩
      exact hcellSC c hc (hVc y ⟨⟨⟨hyj, hw₀Bx, hw0⟩, hyi₀⟩, hyN⟩) _ hVo ⟨hw₀Bx, hw0⟩
        inter_subset_left (fun z hz _ => hVc z hz) (fun z hz _ _ => hz.1.1.2.2)
        (fun _ => hw0.ne')
    · have hw0' : w₀.2.2 = 0 := hw0.symm
      have hOt : ∀ z ∈ OV Bx, 0 ≤ (A (ec j z)).2.2 → z ∈ wallSystemCell ρ c ∧ z ∈ C := by
        intro z hz ht
        have hzC : z ∈ C := (hCiff z hz.1.1.1).2 ht
        exact ⟨hCc ⟨hinB z hz (fun _ => ht), hzC⟩, hzC⟩
      have hyc : y ∈ wallSystemCell ρ c := (hOt y hyO hw0'.symm.le).1
      obtain ⟨T, hT⟩ := hsys.exists_transition hc (hsys.starLayer j c hc ⟨y, hyc, hyEj⟩)
        (hsys.starLayer i₀ c hc ⟨y, hyc, hy'⟩)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU₀ Bx hBxo) w₀ ⟨y, hyO, rfl⟩
      let G : ℝ × ℝ × ℝ →ᵃ[ℝ] ℝ :=
        (ℓ i₀).toAffineMap.comp (T.toAffineMap.comp A.symm.toAffineMap)
      have hGapp : ∀ q, G q = ℓ i₀ (T (A.symm q)) := fun q => rfl
      have hGz : ∀ z ∈ OV Bx, 0 ≤ (A (ec j z)).2.2 → G (A (ec j z)) = ℓ i₀ (ec i₀ z) := by
        intro z hz ht
        rw [hGapp, A.symm_apply_apply, ← hT z (hOt z hz ht).1]
      have hzero : ∀ q ∈ ball w₀ δ, q.2.2 = 0 → G q = 0 := by
        intro q hq hq0
        obtain ⟨z, hz, rfl⟩ := hball hq
        beta_reduce at hq0 ⊢
        rw [hGz z hz hq0.symm.le]
        exact (hsys.chartBd i₀ z (hOVsrc Bx hz).2).1 ((hBdiff z hz.1.1.1).2 hq0)
      have hGform := AffineMap.eq_mul_of_eq_zero_on_plane G hw0' hδ hzero
      set μ : ℝ := G.linear (0, 0, 1) with hμ
      have hμpos : 0 < μ := by
        have he₃ : ‖((0, 0, 1) : ℝ × ℝ × ℝ)‖ = 1 := by simp
        have hq₁ : w₀ + (δ / 2) • ((0, 0, 1) : ℝ × ℝ × ℝ) ∈ ball w₀ δ := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity), he₃, mul_one]
          linarith
        obtain ⟨z₁, hz₁, hq₁'⟩ := hball hq₁
        beta_reduce at hq₁'
        have ht₁ : (A (ec j z₁)).2.2 = δ / 2 := by
          rw [hq₁']
          simp [hw0']
        have hz₁C : z₁ ∈ C := (hOt z₁ hz₁ (by rw [ht₁]; positivity)).2
        have hz₁B : z₁ ∉ BdM := by
          rw [hBdiff z₁ hz₁.1.1.1, ht₁]
          positivity
        have hsrc₁ := (hOVsrc Bx hz₁).2
        have h1 : 0 ≤ ℓ i₀ (ec i₀ z₁) := (hsys.chartC i₀ z₁ hsrc₁).1 hz₁C
        have h2 : ℓ i₀ (ec i₀ z₁) ≠ 0 := fun h0 => hz₁B ((hsys.chartBd i₀ z₁ hsrc₁).2 h0)
        have h3 : ℓ i₀ (ec i₀ z₁) = μ * (δ / 2) := by
          rw [← hGz z₁ hz₁ (by rw [ht₁]; positivity), hGform, ht₁]
        have h4 : 0 < μ * (δ / 2) := by
          rw [← h3]
          exact lt_of_le_of_ne h1 (Ne.symm h2)
        exact pos_of_mul_pos_left h4 (by positivity)
      have hheight' : ∀ x, ℓ i₀ x = μ * (A (T.symm x)).2.2 := by
        intro x
        have h1 := hGform (A (T.symm x))
        rw [hGapp, A.symm_apply_apply, T.apply_symm_apply] at h1
        exact h1
      let D : ℝ × ℝ × ℝ ≃ᵃ[ℝ] ℝ × ℝ × ℝ :=
        ((LinearEquiv.refl ℝ ℝ).prodCongr ((LinearEquiv.refl ℝ ℝ).prodCongr
          (LinearEquiv.smulOfNeZero ℝ ℝ μ hμpos.ne'))).toAffineEquiv.trans
          (AffineEquiv.constVAdd ℝ (ℝ × ℝ × ℝ) (-(w₀.1, w₀.2.1, (0 : ℝ))))
      have hDapp : ∀ q : ℝ × ℝ × ℝ,
          D q = -(w₀.1, w₀.2.1, (0 : ℝ)) + (q.1, q.2.1, μ * q.2.2) := fun q => rfl
      let A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ := T.symm.trans (A.trans D)
      have hA'app : ∀ x, A' x = D (A (T.symm x)) := fun x => rfl
      have hA'h : ∀ x, (A' x).2.2 = ℓ i₀ x := by
        intro x
        rw [hA'app, hDapp, hheight' x]
        simp
      have hA'y : A' (ec i₀ y) = 0 := by
        rw [hA'app, hT y hyc, T.symm_apply_apply, hDapp]
        rw [← hw₀, hw0']
        simp
      have hμ1 : -1 < μ - 1 := by linarith
      obtain ⟨r', tlo', a', b', -, hblk, hsubO⟩ :=
        IsStableCrossingBlock.exists_kink_recentre (α₁ := 0) (β₁ := 0) (κ := μ - 1)
          (ℓ' := ℓ i₀) (A' := A') hstab (hsys.chartBd j) hyd hy hμ1 (hOVo Bx hBxo) hyO
          (hOVsrc Bx) (fun z _ _ h0 => absurd hw0' h0) hA'y
          (fun z hz hprem => by
            have ht := hprem htl
            rw [hA'app, hT z (hOt z hz ht).1, T.symm_apply_apply, hDapp]
            exact neg_add_scale_eq_kink μ hw0' ht)
          (fun _ _ => ⟨hA'h, fun z hz => by
            rw [hA'h, ← hCiff z hz.1.1.1]
            exact hsys.chartC i₀ z (hOVsrc Bx hz).2⟩)
      exact ⟨A', r', tlo', _, _, a', b', hblk, hA'y, hsubO.trans (hOVN Bx)⟩

theorem hasStableCrossingBlocks_of_wallProductBlocks [T2Space M]
    {f : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb Eb' : ι → Set M}
    {BdM C Z Z' : Set M} {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea}
    {Cf Bf : Set (Finset Ea)} {η κ : ℝ}
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ec ℓ Eb Eb')
    (h : HasWallProductBlocks f S ec ℓ Eb BdM C Q ρ Z η)
    (hScpt : IsCompact S) (hcont : ContinuousOn f S) (hmapC : MapsTo f S C)
    (hκ : 0 < κ) (hinj : UniformInjectivityScale S f κ)
    (i₀ : ι) (hZ'cpt : IsCompact Z') (hZ'Z : Z' ⊆ Z) (hZ'E : Z' ⊆ interior (Eb i₀)) :
    HasStableCrossingBlocks f S (ec i₀) (ℓ i₀) BdM Z' η := by
  obtain ⟨hη, N, m, j, A, r, tlo, SA, SB, a, b, La, Lb, -, hZN, hcov, hE, hblk⟩ := h
  have hloc : IsLocallyInjective (S.domRestrict f) := by
    intro x
    refine ⟨ball x (κ / 2), isOpen_ball, mem_ball_self (half_pos hκ), ?_⟩
    intro x₁ hx₁ x₂ hx₂ heq
    apply Subtype.ext
    refine hinj x₁ x₁.2 x₂ x₂.2 ?_ heq
    have h1 : dist x₁ x₂ < κ := by
      calc dist x₁ x₂ ≤ dist x₁ x + dist x x₂ := dist_triangle _ _ _
        _ < κ / 2 + κ / 2 := by
          rw [dist_comm x x₂]
          exact add_lt_add (mem_ball.mp hx₁) (mem_ball.mp hx₂)
        _ = κ := by ring
    exact h1
  have hK : IsCompact (doublePointSet f S ∩ Z') :=
    (isCompact_doublePointSet_of_isLocallyInjective hScpt hcont hloc).inter_right
      hZ'cpt.isClosed
  have key : ∀ y : ↥(doublePointSet f S ∩ Z'),
      ∃ (A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r' tlo' : ℝ)
        (SA' SB' : Set (EuclideanSpace ℝ (Fin 2))) (a' b' : ℝ × ℝ → ℝ) (La' Lb' : ℝ),
        IsStableCrossingBlock f S (ec i₀) (ℓ i₀) BdM A' r' tlo' SA' SB' a' b' La' Lb' η ∧
          (y : M) ∈ (ec i₀).source ∩ (fun z => A' (ec i₀ z)) ⁻¹'
            {w | |w.1| < r' / 2 ∧ |w.2.1| < r' / 2 ∧ |w.2.2| < r' / 2} := by
    rintro ⟨y, hyd, hyZ'⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov ⟨hyd, hZN (hZ'Z hyZ')⟩)
    have hy' : y ∈ Eb i₀ := interior_subset (hZ'E hyZ')
    obtain ⟨A', r', tlo', SA', SB', a', b', hblk', hA'y, -⟩ :=
      WallProductBlock.exists_isStableCrossingBlock_at hsys (hblk k) (hE k) hyd hk hy'
        isOpen_univ (mem_univ y)
    have hr' : 0 < r' := hblk'.1
    refine ⟨A', r', tlo', SA', SB', a', b', La k, Lb k, hblk', ?_, ?_⟩
    · exact hsys.layerSource i₀ (hsys.layerSubset i₀ hy')
    · change |(A' (ec i₀ y)).1| < r' / 2 ∧ |(A' (ec i₀ y)).2.1| < r' / 2 ∧
        |(A' (ec i₀ y)).2.2| < r' / 2
      rw [hA'y]
      simp only [Prod.fst_zero, Prod.snd_zero, abs_zero]
      exact ⟨half_pos hr', half_pos hr', half_pos hr'⟩
  choose A' r' tlo' SA' SB' a' b' La' Lb' hblk' hmem using key
  let W : ↥(doublePointSet f S ∩ Z') → Set M := fun y => (ec i₀).source ∩
    (fun z => A' y (ec i₀ z)) ⁻¹' {w | |w.1| < r' y / 2 ∧ |w.2.1| < r' y / 2 ∧ |w.2.2| < r' y / 2}
  have hWo : ∀ y, IsOpen (W y) := by
    intro y
    have hc : ContinuousOn (fun z => A' y (ec i₀ z)) (ec i₀).source :=
      (A' y).toAffineMap.continuous_of_finiteDimensional.comp_continuousOn (ec i₀).continuousOn
    exact hc.isOpen_inter_preimage (ec i₀).open_source
      ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_abs.comp continuous_snd.fst) continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd.snd) continuous_const)))
  have hWin : ∀ y, ∀ z ∈ doublePointSet f S ∩ W y,
      z ∈ innerChartBlock (ec i₀) (A' y) (r' y) (tlo' y) := by
    rintro y z ⟨hzd, hzs, hz1, hz2, hz3⟩
    beta_reduce at hz1 hz2 hz3
    obtain ⟨hr, -, -, -, -, -, -, hside, -⟩ := id (hblk' y)
    refine ⟨hzs, ?_⟩
    change |(A' y (ec i₀ z)).1| ≤ r' y / 2 ∧ |(A' y (ec i₀ z)).2.1| ≤ r' y / 2 ∧
      tlo' y / 2 ≤ (A' y (ec i₀ z)).2.2 ∧ (A' y (ec i₀ z)).2.2 ≤ r' y / 2
    rw [abs_lt] at hz3
    refine ⟨hz1.le, hz2.le, ?_, hz3.2.le⟩
    rcases hside with ⟨ht, -⟩ | ⟨ht, hheight, -⟩
    · rw [ht]
      linarith [hz3.1]
    · rw [ht, zero_div, hheight]
      obtain ⟨x, hx, -, -, -, hfx, -⟩ := hzd
      have hzC : z ∈ C := hfx ▸ hmapC hx
      exact (hsys.chartC i₀ z hzs).1 hzC
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hWo fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hmem _⟩
  let p : Fin t.card → ↥(doublePointSet f S ∩ Z') := fun i => (t.equivFin.symm i : ↥t)
  refine ⟨hη, t.card, fun i => A' (p i), fun i => r' (p i), fun i => tlo' (p i),
    fun i => SA' (p i), fun i => SB' (p i), fun i => a' (p i), fun i => b' (p i),
    fun i => La' (p i), fun i => Lb' (p i), ?_, fun i => hblk' (p i)⟩
  intro z hz
  obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.mp (ht hz)
  refine mem_iUnion.mpr ⟨t.equivFin ⟨y, hyt⟩, ?_⟩
  have hp : p (t.equivFin ⟨y, hyt⟩) = y := by
    exact congrArg Subtype.val (t.equivFin.symm_apply_apply ⟨y, hyt⟩)
  change z ∈ innerChartBlock (ec i₀) (A' (p (t.equivFin ⟨y, hyt⟩)))
    (r' (p (t.equivFin ⟨y, hyt⟩))) (tlo' (p (t.equivFin ⟨y, hyt⟩)))
  rw [hp]
  exact hWin y z ⟨hz.1, hzy⟩

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/StableCrossingBlocksOfWallProductBlocks.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/WallProductBlockTypedTransport.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem lineMap_mem_openSimplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Finset E} {p b : E} (hp : p ∈ convexHull ℝ (c : Set E)) (hb : b ∈ openSimplex c)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) : AffineMap.lineMap p b s ∈ openSimplex c := by
  obtain ⟨wp, hwp0, hwp1, hwpp⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hp
  obtain ⟨wb, hwb0, hwb1, hwbb⟩ := hb
  refine ⟨fun v => (1 - s) * wp v + s * wb v, fun v hv => ?_, ?_, ?_⟩
  · have h1 := hwp0 v hv
    have h2 := hwb0 v hv
    have h3 : 0 ≤ 1 - s := by linarith
    positivity
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwp1, hwb1]
    ring
  · rw [AffineMap.lineMap_apply_module]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hwpp, hwbb]

section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem exists_mem_wallSystemCellInt_of_mem_nhds [CompactSpace M]
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} (hcont : Continuous ρ)
    (hinj : Function.Injective ρ) (hrange : Set.range ρ = Q.space) {c : Finset Ea}
    (hc : c ∈ wallSystemCells Q) {y : M} (hy : y ∈ wallSystemCell ρ c) {U : Set M}
    (hU : U ∈ 𝓝 y) : (U ∩ wallSystemCellInt ρ c).Nonempty := by
  have hemb := hcont.isClosedEmbedding hinj
  have hmap : ρ '' U ∈ 𝓝[Set.range ρ] (ρ y) := by
    rw [← hemb.isInducing.map_nhds_eq]
    exact Filter.image_mem_map hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmap
  have hne : c.Nonempty := Finset.card_pos.mp (by rw [hc.2]; norm_num)
  set b : Ea := c.centroid ℝ id
  have hb : b ∈ openSimplex c := centroid_mem_openSimplex hne
  set s : ℝ := min 1 (ε / (2 * (‖b - ρ y‖ + 1))) with hsdef
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hq : AffineMap.lineMap (ρ y) b s ∈ openSimplex c := lineMap_mem_openSimplex hy hb hs0 hs1
  have hdist : dist (AffineMap.lineMap (ρ y) b s) (ρ y) < ε := by
    rw [dist_lineMap_left, Real.norm_of_nonneg hs0.le]
    have h1 : s ≤ ε / (2 * (‖b - ρ y‖ + 1)) := min_le_right _ _
    have h2 : dist (ρ y) b = ‖b - ρ y‖ := by rw [dist_eq_norm, norm_sub_rev]
    rw [h2]
    have h3 : s * ‖b - ρ y‖ ≤ ε / (2 * (‖b - ρ y‖ + 1)) * ‖b - ρ y‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h4 : ε / (2 * (‖b - ρ y‖ + 1)) * ‖b - ρ y‖ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (b - ρ y)]
    linarith
  have hrng : AffineMap.lineMap (ρ y) b s ∈ Set.range ρ := by
    rw [hrange]
    exact Q.convexHull_subset_space hc.1 (openSimplex_subset_convexHull c hq)
  obtain ⟨z, hzU, hzq⟩ := hball ⟨mem_ball.mpr hdist, hrng⟩
  refine ⟨z, hzU, ?_⟩
  change ρ z ∈ openSimplex c
  rw [hzq]
  exact hq

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem IsStableCrossingBlock.tlo_eq_neg_of_center_notMem {f : EuclideanSpace ℝ (Fin 2) → M}
    {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hBd : ∀ z ∈ ec.source, z ∈ BdM ↔ ℓ (ec z) = 0) {y : M} (hys : y ∈ ec.source)
    (hA0 : A (ec y) = 0) (hyB : y ∉ BdM) : tlo = -r := by
  obtain ⟨-, -, -, -, -, -, -, hside, -⟩ := h
  rcases hside with ⟨ht, -⟩ | ⟨-, hz, -⟩
  · exact ht
  · exfalso
    apply hyB
    rw [hBd y hys, ← hz, hA0]
    rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem IsStableCrossingBlock.tlo_eq_zero_of_center_mem {f : EuclideanSpace ℝ (Fin 2) → M}
    {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η) {y : M}
    (hys : y ∈ ec.source) (hA0 : A (ec y) = 0) (hyB : y ∈ BdM) :
    tlo = 0 ∧ ∀ z, (A z).2.2 = ℓ z := by
  obtain ⟨hr, -, -, -, -, -, -, hside, -⟩ := h
  rcases hside with ⟨ht, hdis⟩ | ⟨ht, hz, -⟩
  · exfalso
    refine Set.disjoint_left.mp hdis ⟨hys, ?_⟩ hyB
    rw [mem_preimage, mem_preimage, hA0]
    change |(0 : ℝ)| ≤ r ∧ |(0 : ℝ)| ≤ r ∧ tlo ≤ 0 ∧ (0 : ℝ) ≤ r
    rw [abs_zero, ht]
    exact ⟨hr.le, hr.le, by linarith, hr.le⟩
  · exact ⟨ht, hz⟩

theorem WallProductBlock.exists_wallProductBlock_at_wall [CompactSpace M] [T2Space M]
    {f : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb Eb' : ι → Set M} {BdM C N : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ} {y : M}
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ec ℓ Eb Eb') {j i₀ : ι}
    (hstab : IsStableCrossingBlock f S (ec j) (ℓ j) BdM A r tlo SA SB a b La Lb η)
    (hskel : Disjoint (chartBlock (ec j) A r tlo) (wallSystemSkeleton Q ρ))
    {w cm cp : Finset Ea} (hw : w ∈ wallSystemWalls Q) (hcm : cm ∈ wallSystemCells Q)
    (hcp : cp ∈ wallSystemCells Q) (htl : tlo = -r) (hne : cm ≠ cp) (hwm : w ⊆ cm)
    (hwp : w ⊆ cp)
    (hcov : chartBlock (ec j) A r tlo ⊆ wallSystemCell ρ cm ∪ wallSystemCell ρ cp)
    (hwalls : ∀ w' ∈ wallSystemWalls Q,
      chartBlock (ec j) A r tlo ∩ wallSystemCell ρ w' ⊆ wallSystemCell ρ w)
    (hzero : ∀ x ∈ chartBlock (ec j) A r tlo, x ∈ wallSystemCell ρ w ↔ (A (ec j x)).2.2 = 0)
    (hsm : ∀ x ∈ chartBlock (ec j) A r tlo ∩ wallSystemCell ρ cm, (A (ec j x)).2.2 ≤ 0)
    (hsp : ∀ x ∈ chartBlock (ec j) A r tlo ∩ wallSystemCell ρ cp, 0 ≤ (A (ec j x)).2.2)
    (hE : chartBlock (ec j) A r tlo ⊆ Eb j) (hyd : y ∈ doublePointSet f S)
    (hy : y ∈ innerChartBlock (ec j) A r tlo) (hy' : y ∈ Eb i₀) (hN : IsOpen N)
    (hyN : y ∈ N) (hw0 : (A (ec j y)).2.2 = 0) :
    ∃ (A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r' tlo' : ℝ)
      (SA' SB' : Set (EuclideanSpace ℝ (Fin 2))) (a' b' : ℝ × ℝ → ℝ),
      WallProductBlock f S (ec i₀) (ℓ i₀) BdM C Q ρ A' r' tlo' SA' SB' a' b' La Lb η ∧
        A' (ec i₀ y) = 0 ∧ chartBlock (ec i₀) A' r' tlo' ⊆ N := by
  classical
  obtain ⟨hr, -, -, -, -, -, -, hside0, -⟩ := id hstab
  set w₀ := A (ec j y) with hw₀
  have htle : tlo ≤ 0 := by
    rw [htl]
    linarith
  have ht0 : tlo ≠ 0 := by
    rw [htl]
    exact (neg_neg_of_pos hr).ne
  have hyB : y ∈ chartBlock (ec j) A r tlo := chartBlock_mono_of_half (ec j) A hr.le htle hy
  have hyj : y ∈ (ec j).source := hyB.1
  have hyi₀ : y ∈ (ec i₀).source := hsys.layerSource i₀ (hsys.layerSubset i₀ hy')
  have hyEj : y ∈ Eb j := hE hyB
  have hw₀in : w₀ ∈ blockBox (r / 2) (tlo / 2) := hy.2
  have hw₀1 : |w₀.1| ≤ r / 2 := hw₀in.1
  have hw₀2 : |w₀.2.1| ≤ r / 2 := hw₀in.2.1
  have hcoord : ContinuousOn (fun z => A (ec j z)) (ec j).source :=
    A.toAffineMap.continuous_of_finiteDimensional.comp_continuousOn (ec j).continuousOn
  let OV : Set (ℝ × ℝ × ℝ) → Set M := fun V =>
    (ec j).source ∩ (fun z => A (ec j z)) ⁻¹' V ∩ (ec i₀).source ∩ N
  have hOVo : ∀ V, IsOpen V → IsOpen (OV V) := fun V hV =>
    ((hcoord.isOpen_inter_preimage (ec j).open_source hV).inter (ec i₀).open_source).inter hN
  have hOVsrc : ∀ V, OV V ⊆ (ec j).source ∩ (ec i₀).source :=
    fun V z hz => ⟨hz.1.1.1, hz.1.2⟩
  have hOVN : ∀ V, OV V ⊆ N := fun V z hz => hz.2
  let Bx : Set (ℝ × ℝ × ℝ) := {w | |w.1| < r ∧ |w.2.1| < r ∧ |w.2.2| < r}
  have hBxo : IsOpen Bx :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp continuous_snd.fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd.snd) continuous_const))
  have hw₀Bx : w₀ ∈ Bx := by
    have h3 : |w₀.2.2| < r := by
      rw [hw0, abs_zero]
      exact hr
    exact ⟨by linarith, by linarith, h3⟩
  have hinB : ∀ z ∈ OV Bx, z ∈ chartBlock (ec j) A r tlo := by
    intro z hz
    obtain ⟨⟨⟨hzs, h1, h2, h3⟩, -⟩, -⟩ := hz
    refine ⟨hzs, ?_⟩
    change |(A (ec j z)).1| ≤ r ∧ |(A (ec j z)).2.1| ≤ r ∧ tlo ≤ (A (ec j z)).2.2 ∧
      (A (ec j z)).2.2 ≤ r
    rw [abs_lt] at h3
    refine ⟨h1.le, h2.le, ?_, h3.2.le⟩
    rw [htl]
    exact h3.1.le
  have hU₀ : IsOpen ((fun z => A (ec j z)) '' OV Bx) := by
    have h1 : IsOpen ((ec j) '' OV Bx) :=
      (ec j).isOpen_image_of_subset_source (hOVo Bx hBxo) (fun z hz => (hOVsrc Bx hz).1)
    have heq : (fun z => A (ec j z)) '' OV Bx = A.symm ⁻¹' ((ec j) '' OV Bx) := by
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (A.symm_apply_apply _).symm⟩
      · rintro ⟨z, hz, hzq⟩
        exact ⟨z, hz, by simp only [hzq, A.apply_symm_apply]⟩
    rw [heq]
    exact h1.preimage A.symm.toAffineMap.continuous_of_finiteDimensional
  have hyO : y ∈ OV Bx := ⟨⟨⟨hyj, hw₀Bx⟩, hyi₀⟩, hyN⟩
  have hOm : ∀ z ∈ OV Bx, (A (ec j z)).2.2 ≤ 0 → z ∈ wallSystemCell ρ cm := by
    intro z hz ht
    rcases hcov (hinB z hz) with h1 | h1
    · exact h1
    · have h2 := hsp z ⟨hinB z hz, h1⟩
      have h3 : (A (ec j z)).2.2 = 0 := le_antisymm ht h2
      exact convexHull_mono (Finset.coe_subset.mpr hwm) ((hzero z (hinB z hz)).2 h3)
  have hOp : ∀ z ∈ OV Bx, 0 ≤ (A (ec j z)).2.2 → z ∈ wallSystemCell ρ cp := by
    intro z hz ht
    rcases hcov (hinB z hz) with h1 | h1
    · have h2 := hsm z ⟨hinB z hz, h1⟩
      have h3 : (A (ec j z)).2.2 = 0 := le_antisymm h2 ht
      exact convexHull_mono (Finset.coe_subset.mpr hwp) ((hzero z (hinB z hz)).2 h3)
    · exact h1
  have hyw : y ∈ wallSystemCell ρ w := (hzero y hyB).2 hw0
  have hycm : y ∈ wallSystemCell ρ cm := convexHull_mono (Finset.coe_subset.mpr hwm) hyw
  have hycp : y ∈ wallSystemCell ρ cp := convexHull_mono (Finset.coe_subset.mpr hwp) hyw
  obtain ⟨Tm, hTm⟩ := hsys.exists_transition hcm (hsys.starLayer j cm hcm ⟨y, hycm, hyEj⟩)
    (hsys.starLayer i₀ cm hcm ⟨y, hycm, hy'⟩)
  obtain ⟨Tp, hTp⟩ := hsys.exists_transition hcp (hsys.starLayer j cp hcp ⟨y, hycp, hyEj⟩)
    (hsys.starLayer i₀ cp hcp ⟨y, hycp, hy'⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU₀ w₀ ⟨y, hyO, rfl⟩
  let H : ℝ × ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ × ℝ :=
    (A.symm.trans (Tp.trans (Tm.symm.trans A))).toAffineMap
  have hHapp : ∀ q, H q = A (Tm.symm (Tp (A.symm q))) := fun q => rfl
  have hHz : ∀ z ∈ OV Bx, 0 ≤ (A (ec j z)).2.2 →
      H (A (ec j z)) = A (Tm.symm (ec i₀ z)) := by
    intro z hz ht
    rw [hHapp, A.symm_apply_apply, ← hTp z (hOp z hz ht)]
  have hfix : ∀ q ∈ ball w₀ δ, q.2.2 = 0 → H q = q := by
    intro q hq hq0
    obtain ⟨z, hz, rfl⟩ := hball hq
    beta_reduce at hq0 ⊢
    rw [hHz z hz hq0.symm.le, hTm z (hOm z hz hq0.le), Tm.symm_apply_apply]
  have hform := AffineMap.eq_add_smul_of_eqOn_plane H hw0 hδ hfix
  set v₃ : ℝ × ℝ × ℝ := H.linear (0, 0, 1) - (0, 0, 1) with hv₃
  have hκ : -1 < v₃.2.2 := by
    by_contra hle
    rw [not_lt] at hle
    have hn : 0 < ‖H.linear (0, 0, 1)‖ + 1 := by positivity
    set δ' : ℝ := δ / (2 * (‖H.linear (0, 0, 1)‖ + 1)) with hδ'
    have hδ'pos : 0 < δ' := by positivity
    have hδ'n : δ' * (‖H.linear (0, 0, 1)‖ + 1) = δ / 2 := by
      rw [hδ']
      field_simp
    have he₃ : ‖((0, 0, 1) : ℝ × ℝ × ℝ)‖ = 1 := by simp
    have hq₁ : w₀ + δ' • ((0, 0, 1) : ℝ × ℝ × ℝ) ∈ ball w₀ δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ'pos.le, he₃, mul_one]
      nlinarith [norm_nonneg (H.linear (0, 0, 1))]
    obtain ⟨z₁, hz₁, hq₁'⟩ := hball hq₁
    beta_reduce at hq₁'
    have ht₁ : (A (ec j z₁)).2.2 = δ' := by
      rw [hq₁']
      simp [hw0]
    have hHq₁ : H (A (ec j z₁)) = w₀ + δ' • H.linear (0, 0, 1) := by
      rw [hform, ht₁, hq₁', hv₃, smul_sub]
      abel
    have hq₂ : H (A (ec j z₁)) ∈ ball w₀ δ := by
      rw [hHq₁, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ'pos.le]
      nlinarith [norm_nonneg (H.linear (0, 0, 1))]
    obtain ⟨z₂, hz₂, hq₂'⟩ := hball hq₂
    beta_reduce at hq₂'
    have ht₂ : (A (ec j z₂)).2.2 = δ' * (1 + v₃.2.2) := by
      rw [hq₂', hform, ht₁]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq₁']
      simp [hw0]
      ring
    have ht₂le : (A (ec j z₂)).2.2 ≤ 0 := by
      rw [ht₂]
      nlinarith
    have h1 : A (ec j z₂) = A (Tm.symm (ec i₀ z₁)) := by
      rw [hq₂', hHz z₁ hz₁ (by rw [ht₁]; exact hδ'pos.le)]
    have h2 : ec j z₂ = Tm.symm (ec i₀ z₁) := A.injective h1
    have h3 : ec i₀ z₂ = ec i₀ z₁ := by
      rw [hTm z₂ (hOm z₂ hz₂ ht₂le), h2, Tm.apply_symm_apply]
    have h4 : z₂ = z₁ := (ec i₀).injOn (hOVsrc Bx hz₂).2 (hOVsrc Bx hz₁).2 h3
    rw [h4, ht₁] at ht₂
    have : δ' * v₃.2.2 = 0 := by linarith
    rcases mul_eq_zero.mp this with h5 | h5
    · linarith
    · linarith
  let A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ :=
    Tm.symm.trans (A.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ × ℝ) (-w₀)))
  have hA'app : ∀ x, A' x = -w₀ + A (Tm.symm x) := fun x => rfl
  have hA'y : A' (ec i₀ y) = 0 := by
    rw [hA'app, hTm y hycm, Tm.symm_apply_apply, neg_add_cancel]
  have hrelF : ∀ z ∈ OV Bx, A' (ec i₀ z) =
      ((A (ec j z)).1 + kinkOffset (-w₀.1) v₃.1 w₀.2.2 (A (ec j z)).2.2,
        (A (ec j z)).2.1 + kinkOffset (-w₀.2.1) v₃.2.1 w₀.2.2 (A (ec j z)).2.2,
        kinkHeight w₀.2.2 v₃.2.2 (A (ec j z)).2.2) := by
    intro z hz
    rw [hA'app]
    rcases le_total (A (ec j z)).2.2 0 with ht | ht
    · rw [hTm z (hOm z hz ht), Tm.symm_apply_apply]
      exact neg_add_eq_kink_of_nonpos v₃ hw0 ht
    · rw [← hHz z hz ht, hform]
      exact neg_add_add_smul_eq_kink v₃ hw0 ht
  obtain ⟨r', tlo', a', b', hr', hblk, hsubO⟩ :=
    IsStableCrossingBlock.exists_kink_recentre (α₁ := v₃.1) (β₁ := v₃.2.1) (κ := v₃.2.2)
      (ℓ' := ℓ i₀) (A' := A') hstab (hsys.chartBd j) hyd hy hκ (hOVo Bx hBxo) hyO
      (hOVsrc Bx) (fun z _ ht => absurd ht ht0) hA'y (fun z hz _ => hrelF z hz)
      (fun ht => absurd ht ht0)
  have hyBd : y ∉ BdM := by
    rcases hside0 with ⟨-, hdis⟩ | ⟨ht, -⟩
    · exact fun hyBd => Set.disjoint_left.mp hdis hyB hyBd
    · exact absurd ht ht0
  have htlo' : tlo' = -r' := hblk.tlo_eq_neg_of_center_notMem (hsys.chartBd i₀) hyi₀ hA'y hyBd
  have hsub' : chartBlock (ec i₀) A' r' tlo' ⊆ chartBlock (ec j) A r tlo := fun z hz =>
    hinB z (hsubO hz)
  have hA'c : ContinuousOn (fun z => A' (ec i₀ z)) (ec i₀).source :=
    A'.toAffineMap.continuous_of_finiteDimensional.comp_continuousOn (ec i₀).continuousOn
  have hUo : IsOpen ((ec i₀).source ∩ (fun z => A' (ec i₀ z)) ⁻¹' ball 0 r') :=
    hA'c.isOpen_inter_preimage (ec i₀).open_source isOpen_ball
  have hyU : y ∈ (ec i₀).source ∩ (fun z => A' (ec i₀ z)) ⁻¹' ball 0 r' := by
    refine ⟨hyi₀, ?_⟩
    change A' (ec i₀ y) ∈ ball 0 r'
    rw [hA'y]
    exact mem_ball_self hr'
  have hUsub : (ec i₀).source ∩ (fun z => A' (ec i₀ z)) ⁻¹' ball 0 r' ⊆
      chartBlock (ec i₀) A' r' tlo' := by
    rintro z ⟨hzs, hzb⟩
    have hn : ‖A' (ec i₀ z)‖ < r' := mem_ball_zero_iff.mp hzb
    have h1 := (norm_fst_le (A' (ec i₀ z))).trans_lt hn
    have h2 := ((norm_fst_le (A' (ec i₀ z)).2).trans (norm_snd_le (A' (ec i₀ z)))).trans_lt hn
    have h3 := ((norm_snd_le (A' (ec i₀ z)).2).trans (norm_snd_le (A' (ec i₀ z)))).trans_lt hn
    rw [Real.norm_eq_abs] at h1 h2 h3
    refine ⟨hzs, ?_⟩
    change |(A' (ec i₀ z)).1| ≤ r' ∧ |(A' (ec i₀ z)).2.1| ≤ r' ∧ tlo' ≤ (A' (ec i₀ z)).2.2 ∧
      (A' (ec i₀ z)).2.2 ≤ r'
    rw [htlo']
    exact ⟨h1.le, h2.le, by linarith [(abs_lt.mp h3).1], (abs_lt.mp h3).2.le⟩
  have hmeet : ∀ c ∈ wallSystemCells Q, y ∈ wallSystemCell ρ c →
      (chartBlock (ec i₀) A' r' tlo' ∩ wallSystemCellInt ρ c).Nonempty := by
    intro c hc hyc
    obtain ⟨z, hzU, hzc⟩ := exists_mem_wallSystemCellInt_of_mem_nhds hsys.continuous
      hsys.injective hsys.rangeEq hc hyc (hUo.mem_nhds hyU)
    exact ⟨z, hUsub hzU, hzc⟩
  have hkink : ∀ z ∈ chartBlock (ec i₀) A' r' tlo',
      (A' (ec i₀ z)).2.2 = kinkHeight w₀.2.2 v₃.2.2 (A (ec j z)).2.2 := by
    intro z hz
    rw [hrelF z (hsubO hz)]
  refine ⟨A', r', tlo', _, _, a', b', ⟨hblk, hskel.mono_left hsub', Or.inr (Or.inl
    ⟨w, hw, cm, hcm, cp, hcp, htlo', hne, hwm, hwp, hsub'.trans hcov, hmeet cm hcm hycm,
      hmeet cp hcp hycp, fun w' hw' => (inter_subset_inter_left _ hsub').trans (hwalls w' hw'),
      ?_, ?_, ?_⟩)⟩, hA'y, hsubO.trans (hOVN Bx)⟩
  · intro x hx
    rw [hzero x (hsub' hx), hkink x hx, hw0, kinkHeight_eq_zero_iff hκ]
  · rintro x ⟨hx, hxm⟩
    have h1 := hsm x ⟨hsub' hx, hxm⟩
    rw [hkink x hx, hw0]
    by_contra hpos
    rw [not_le] at hpos
    have h2 := (kinkHeight_nonneg_iff hκ _).mp hpos.le
    have h3 : (A (ec j x)).2.2 = 0 := le_antisymm h1 h2
    rw [h3, kinkHeight_self] at hpos
    exact lt_irrefl 0 hpos
  · rintro x ⟨hx, hxp⟩
    rw [hkink x hx, hw0]
    exact (kinkHeight_nonneg_iff hκ _).mpr (hsp x ⟨hsub' hx, hxp⟩)

theorem WallProductBlock.exists_wallProductBlock_at [CompactSpace M] [T2Space M]
    {f : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb Eb' : ι → Set M} {BdM C N : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ} {y : M}
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ec ℓ Eb Eb') {j i₀ : ι}
    (h : WallProductBlock f S (ec j) (ℓ j) BdM C Q ρ A r tlo SA SB a b La Lb η)
    (hE : chartBlock (ec j) A r tlo ⊆ Eb j) (hyd : y ∈ doublePointSet f S)
    (hy : y ∈ innerChartBlock (ec j) A r tlo) (hy' : y ∈ Eb i₀) (hN : IsOpen N)
    (hyN : y ∈ N) :
    ∃ (A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r' tlo' : ℝ)
      (SA' SB' : Set (EuclideanSpace ℝ (Fin 2))) (a' b' : ℝ × ℝ → ℝ),
      WallProductBlock f S (ec i₀) (ℓ i₀) BdM C Q ρ A' r' tlo' SA' SB' a' b' La Lb η ∧
        A' (ec i₀ y) = 0 ∧ chartBlock (ec i₀) A' r' tlo' ⊆ N := by
  classical
  obtain ⟨hstab, hskel, htype⟩ := h
  obtain ⟨hr, -, -, -, -, -, -, hside0, -⟩ := id hstab
  have htle : tlo ≤ 0 := by
    rcases hside0 with ⟨ht, -⟩ | ⟨ht, -⟩
    · rw [ht]
      linarith
    · exact ht.le
  have hyB : y ∈ chartBlock (ec j) A r tlo := chartBlock_mono_of_half (ec j) A hr.le htle hy
  have hyj : y ∈ (ec j).source := hyB.1
  have hyi₀ : y ∈ (ec i₀).source := hsys.layerSource i₀ (hsys.layerSubset i₀ hy')
  have hnotBd : tlo = -r → y ∉ BdM := by
    intro ht hyBd
    rcases hside0 with ⟨-, hdis⟩ | ⟨ht', -⟩
    · exact Set.disjoint_left.mp hdis hyB hyBd
    · rw [ht] at ht'
      linarith
  have hcellCase : ∀ c ∈ wallSystemCells Q, y ∈ wallSystemCellInt ρ c → y ∉ BdM →
      ∃ (A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r' tlo' : ℝ)
        (SA' SB' : Set (EuclideanSpace ℝ (Fin 2))) (a' b' : ℝ × ℝ → ℝ),
        WallProductBlock f S (ec i₀) (ℓ i₀) BdM C Q ρ A' r' tlo' SA' SB' a' b' La Lb η ∧
          A' (ec i₀ y) = 0 ∧ chartBlock (ec i₀) A' r' tlo' ⊆ N := by
    intro c hc hyc hyBd
    have hco : IsOpen (wallSystemCellInt ρ c) := isOpen_wallSystemCellInt hsys.finiteFaces
      hsys.continuous hsys.rangeEq hsys.dimLe hc
    obtain ⟨A', r', tlo', SA', SB', a', b', hblk, hA'y, hsubN⟩ :=
      WallProductBlock.exists_isStableCrossingBlock_at hsys ⟨hstab, hskel, htype⟩ hE hyd hy hy'
        (hN.inter hco) ⟨hyN, hyc⟩
    have htlo' := hblk.tlo_eq_neg_of_center_notMem (hsys.chartBd i₀) hyi₀ hA'y hyBd
    exact ⟨A', r', tlo', SA', SB', a', b', ⟨hblk,
      (disjoint_wallSystemCellInt_wallSystemSkeleton hc).mono_left
        (hsubN.trans inter_subset_right),
      Or.inl ⟨c, hc, htlo', hsubN.trans inter_subset_right⟩⟩, hA'y, hsubN.trans inter_subset_left⟩
  have hint : ∀ c ∈ wallSystemCells Q, y ∈ wallSystemCell ρ c →
      (∀ w' ∈ wallSystemWalls Q, y ∉ wallSystemCell ρ w') → y ∈ wallSystemCellInt ρ c := by
    intro c hc hyc hyw
    by_contra hyi
    obtain ⟨w', hw', hyw'⟩ := mem_iUnion₂.mp (wallSystemCell_sdiff_subset_iUnion_wall hc ⟨hyc, hyi⟩)
    exact hyw w' hw' hyw'
  rcases htype with ⟨c, hc, htl, hcell⟩ |
      ⟨w, hw, cm, hcm, cp, hcp, htl, hne, hwm, hwp, hcov, -, -, hwalls, hzero, hsm, hsp⟩ |
      ⟨c, hc, w, hw, htl, hwc, hheight, hCc, hnc, hBdw, hwalls⟩
  · exact hcellCase c hc (hcell hyB) (hnotBd htl)
  · rcases lt_trichotomy (A (ec j y)).2.2 0 with hw0 | hw0 | hw0
    · have hym : y ∈ wallSystemCell ρ cm := by
        rcases hcov hyB with h1 | h1
        · exact h1
        · exact absurd (hsp y ⟨hyB, h1⟩) (not_le.mpr hw0)
      refine hcellCase cm hcm (hint cm hcm hym fun w' hw' hyw' => ?_) (hnotBd htl)
      exact hw0.ne ((hzero y hyB).1 (hwalls w' hw' ⟨hyB, hyw'⟩))
    · exact WallProductBlock.exists_wallProductBlock_at_wall hsys hstab hskel hw hcm hcp htl hne
        hwm hwp hcov hwalls hzero hsm hsp hE hyd hy hy' hN hyN hw0
    · have hyp : y ∈ wallSystemCell ρ cp := by
        rcases hcov hyB with h1 | h1
        · exact absurd (hsm y ⟨hyB, h1⟩) (not_le.mpr hw0)
        · exact h1
      refine hcellCase cp hcp (hint cp hcp hyp fun w' hw' hyw' => ?_) (hnotBd htl)
      exact hw0.ne' ((hzero y hyB).1 (hwalls w' hw' ⟨hyB, hyw'⟩))
  · have ht0 : 0 ≤ (A (ec j y)).2.2 := by
      have h1 : tlo ≤ (A (ec j y)).2.2 := hyB.2.2.2.1
      rwa [htl] at h1
    have hCiff : ∀ z ∈ (ec j).source, z ∈ C ↔ 0 ≤ (A (ec j z)).2.2 := by
      intro z hz
      rw [hheight]
      exact hsys.chartC j z hz
    have hBdiff : ∀ z ∈ (ec j).source, z ∈ BdM ↔ (A (ec j z)).2.2 = 0 := by
      intro z hz
      rw [hheight]
      exact hsys.chartBd j z hz
    have hcoord : ContinuousOn (fun z => A (ec j z)) (ec j).source :=
      A.toAffineMap.continuous_of_finiteDimensional.comp_continuousOn (ec j).continuousOn
    rcases ht0.lt_or_eq with hw0 | hw0
    · have hyBd : y ∉ BdM := fun h => hw0.ne' ((hBdiff y hyj).1 h)
      have hyc : y ∈ wallSystemCell ρ c := hCc ⟨hyB, (hCiff y hyj).2 hw0.le⟩
      let N₂ : Set M := (ec j).source ∩ (fun z => A (ec j z)) ⁻¹'
        {q : ℝ × ℝ × ℝ | |q.1| < r ∧ |q.2.1| < r ∧ 0 < q.2.2 ∧ q.2.2 < r}
      have hN₂o : IsOpen N₂ := hcoord.isOpen_inter_preimage (ec j).open_source
        ((isOpen_lt (continuous_abs.comp continuous_fst) (continuous_const (y := r))).inter
          ((isOpen_lt (continuous_abs.comp continuous_snd.fst) (continuous_const (y := r))).inter
            ((isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd.snd).inter
              (isOpen_lt continuous_snd.snd (continuous_const (y := r))))))
      have hyN₂ : y ∈ N₂ := by
        have hb := hy.2
        obtain ⟨h1, h2, -, h4⟩ := hb
        exact ⟨hyj, by linarith, by linarith, hw0, by linarith⟩
      have hN₂c : ∀ z ∈ N₂, z ∈ wallSystemCell ρ c := by
        rintro z ⟨hzs, h1, h2, h3, h4⟩
        refine hCc ⟨⟨hzs, ?_⟩, (hCiff z hzs).2 h3.le⟩
        change |(A (ec j z)).1| ≤ r ∧ |(A (ec j z)).2.1| ≤ r ∧ tlo ≤ (A (ec j z)).2.2 ∧
          (A (ec j z)).2.2 ≤ r
        rw [htl]
        exact ⟨h1.le, h2.le, h3.le, h4.le⟩
      have hnotw : y ∉ wallSystemCell ρ w := by
        intro hyw
        obtain ⟨cm, hcm, cp, hcp, hne, hwm, hwp, -⟩ := hsys.wallSides w hw
        have hside : ∀ c' ∈ wallSystemCells Q, w ⊆ c' → c' = c := by
          intro c' hc' hwc'
          have hyc' : y ∈ wallSystemCell ρ c' :=
            convexHull_mono (Finset.coe_subset.mpr hwc') hyw
          obtain ⟨z, hzN, hzi⟩ := exists_mem_wallSystemCellInt_of_mem_nhds hsys.continuous
            hsys.injective hsys.rangeEq hc' hyc' (hN₂o.mem_nhds hyN₂)
          by_contra hne'
          exact Set.disjoint_left.mp (disjoint_wallSystemCellInt_wallSystemCell hc' hc hne')
            hzi (hN₂c z hzN)
        exact hne ((hside cm hcm hwm).trans (hside cp hcp hwp).symm)
      refine hcellCase c hc (hint c hc hyc fun w' hw' hyw' => ?_) hyBd
      exact hnotw (hwalls w' hw' ⟨hyB, hyw'⟩)
    · have hyBd : y ∈ BdM := (hBdiff y hyj).2 hw0.symm
      let Bx : Set (ℝ × ℝ × ℝ) := {q | |q.1| < r ∧ |q.2.1| < r ∧ |q.2.2| < r}
      let N₁ : Set M := (ec j).source ∩ (fun z => A (ec j z)) ⁻¹' Bx
      have hN₁o : IsOpen N₁ := hcoord.isOpen_inter_preimage (ec j).open_source
        ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          ((isOpen_lt (continuous_abs.comp continuous_snd.fst) continuous_const).inter
            (isOpen_lt (continuous_abs.comp continuous_snd.snd) continuous_const)))
      have hyN₁ : y ∈ N₁ := by
        obtain ⟨h1, h2, -, h4⟩ := hy.2
        refine ⟨hyj, by linarith, by linarith, ?_⟩
        change |(A (ec j y)).2.2| < r
        rw [← hw0, abs_zero]
        exact hr
      obtain ⟨A', r', tlo', SA', SB', a', b', hblk, hA'y, hsubN⟩ :=
        WallProductBlock.exists_isStableCrossingBlock_at hsys
          ⟨hstab, hskel, Or.inr (Or.inr ⟨c, hc, w, hw, htl, hwc, hheight, hCc, hnc, hBdw,
            hwalls⟩)⟩ hE hyd hy hy' (hN.inter hN₁o) ⟨hyN, hyN₁⟩
      obtain ⟨htlo', hA'ℓ⟩ := hblk.tlo_eq_zero_of_center_mem hyi₀ hA'y hyBd
      have hr' : 0 < r' := hblk.1
      have hsub' : chartBlock (ec i₀) A' r' tlo' ⊆ chartBlock (ec j) A r tlo := by
        intro z hz
        obtain ⟨hzs, hzb⟩ := hz
        obtain ⟨-, hzN₁⟩ := hsubN ⟨hzs, hzb⟩
        obtain ⟨hzj, h1, h2, h3⟩ := hzN₁
        have ht' : 0 ≤ (A' (ec i₀ z)).2.2 := by
          have := hzb.2.2.1
          rwa [htlo'] at this
        rw [hA'ℓ] at ht'
        have hzC : z ∈ C := (hsys.chartC i₀ z hzs).2 ht'
        have ht : 0 ≤ (A (ec j z)).2.2 := (hCiff z hzj).1 hzC
        refine ⟨hzj, ?_⟩
        change |(A (ec j z)).1| ≤ r ∧ |(A (ec j z)).2.1| ≤ r ∧ tlo ≤ (A (ec j z)).2.2 ∧
          (A (ec j z)).2.2 ≤ r
        rw [htl]
        exact ⟨h1.le, h2.le, ht, (abs_lt.mp h3).2.le⟩
      have hcC : wallSystemCell ρ c ⊆ C := by
        obtain ⟨z₀, hz₀B, hz₀i⟩ := hnc
        have hz₀C : z₀ ∈ C := by
          refine (hCiff z₀ hz₀B.1).2 ?_
          have := hz₀B.2.2.2.1
          rwa [htl] at this
        rw [hsys.eqC] at hz₀C ⊢
        obtain ⟨c', hc', hz₀c'⟩ := mem_iUnion₂.mp hz₀C
        have hcc' : c = c' := by
          by_contra hne'
          exact Set.disjoint_left.mp (disjoint_wallSystemCellInt_wallSystemCell hc
            (hsys.facesC hc') hne') hz₀i hz₀c'
        intro x hx
        exact mem_iUnion₂.mpr ⟨c', hc', hcc' ▸ hx⟩
      have hyc : y ∈ wallSystemCell ρ c :=
        convexHull_mono (Finset.coe_subset.mpr hwc) (hBdw ⟨hyB, hyBd⟩)
      have hA'c : ContinuousOn (fun z => A' (ec i₀ z)) (ec i₀).source :=
        A'.toAffineMap.continuous_of_finiteDimensional.comp_continuousOn (ec i₀).continuousOn
      have hUo : IsOpen ((ec i₀).source ∩ (fun z => A' (ec i₀ z)) ⁻¹' ball 0 r') :=
        hA'c.isOpen_inter_preimage (ec i₀).open_source isOpen_ball
      have hyU : y ∈ (ec i₀).source ∩ (fun z => A' (ec i₀ z)) ⁻¹' ball 0 r' := by
        refine ⟨hyi₀, ?_⟩
        change A' (ec i₀ y) ∈ ball 0 r'
        rw [hA'y]
        exact mem_ball_self hr'
      obtain ⟨z, ⟨hzs, hzb⟩, hzi⟩ := exists_mem_wallSystemCellInt_of_mem_nhds hsys.continuous
        hsys.injective hsys.rangeEq hc hyc (hUo.mem_nhds hyU)
      have hmeet : (chartBlock (ec i₀) A' r' tlo' ∩ wallSystemCellInt ρ c).Nonempty := by
        refine ⟨z, ⟨hzs, ?_⟩, hzi⟩
        have hn : ‖A' (ec i₀ z)‖ < r' := mem_ball_zero_iff.mp hzb
        have h1 := (norm_fst_le (A' (ec i₀ z))).trans_lt hn
        have h2 := ((norm_fst_le (A' (ec i₀ z)).2).trans (norm_snd_le (A' (ec i₀ z)))).trans_lt hn
        have h3 := ((norm_snd_le (A' (ec i₀ z)).2).trans (norm_snd_le (A' (ec i₀ z)))).trans_lt hn
        rw [Real.norm_eq_abs] at h1 h2 h3
        have hzC : z ∈ C := hcC (wallSystemCellInt_subset_wallSystemCell ρ c hzi)
        have ht' : 0 ≤ (A' (ec i₀ z)).2.2 := by
          rw [hA'ℓ]
          exact (hsys.chartC i₀ z hzs).1 hzC
        change |(A' (ec i₀ z)).1| ≤ r' ∧ |(A' (ec i₀ z)).2.1| ≤ r' ∧
          tlo' ≤ (A' (ec i₀ z)).2.2 ∧ (A' (ec i₀ z)).2.2 ≤ r'
        rw [htlo']
        exact ⟨h1.le, h2.le, ht', (abs_lt.mp h3).2.le⟩
      exact ⟨A', r', tlo', SA', SB', a', b', ⟨hblk, hskel.mono_left hsub', Or.inr (Or.inr
        ⟨c, hc, w, hw, htlo', hwc, hA'ℓ, (inter_subset_inter_left _ hsub').trans hCc, hmeet,
          (inter_subset_inter_left _ hsub').trans hBdw,
          fun w' hw' => (inter_subset_inter_left _ hsub').trans (hwalls w' hw')⟩)⟩, hA'y,
        hsubN.trans inter_subset_left⟩

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/WallProductBlockTypedTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionBlocks.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem exists_pos_doublePointSet_inter_subset {X : Type*} [MetricSpace X]
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S) {f : EuclideanSpace ℝ (Fin 2) → X}
    (hf : ContinuousOn f S) {κ : ℝ} (hκ : 0 < κ) {Q O : Set X} (hQ : IsClosed Q) (hO : IsOpen O)
    (hfQ : doublePointSet f S ∩ Q ⊆ O) :
    ∃ m : ℝ, 0 < m ∧ ∀ g : EuclideanSpace ℝ (Fin 2) → X, (∀ x ∈ S, dist (g x) (f x) < m) →
      UniformInjectivityScale S g κ → doublePointSet g S ∩ Q ⊆ O := by
  by_cases hQO : (Q \ O).Nonempty
  swap
  · refine ⟨1, one_pos, fun g _ _ y hy => ?_⟩
    by_contra hyO
    exact hQO ⟨y, hy.2, hyO⟩
  set P₀ : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (S ×ˢ S) ∩ {p | κ ≤ dist p.1 p.2}
  have hP₀c : IsCompact P₀ :=
    (hS.prod hS).inter_right (isClosed_le continuous_const continuous_dist)
  have hQOc : IsClosed (Q \ O) := hQ.sdiff hO
  have hF1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      f p.1) P₀ := hf.comp continuous_fst.continuousOn fun p hp => hp.1.1
  have hF2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      f p.2) P₀ := hf.comp continuous_snd.continuousOn fun p hp => hp.1.2
  have hF : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      dist (f p.1) (f p.2) + infDist (f p.1) (Q \ O)) P₀ :=
    (continuous_dist.comp_continuousOn (hF1.prodMk hF2)).add
      ((continuous_infDist_pt (Q \ O)).comp_continuousOn hF1)
  have hpos : ∀ p ∈ P₀, 0 < dist (f p.1) (f p.2) + infDist (f p.1) (Q \ O) := by
    intro p hp
    by_contra hle
    have h1 : 0 ≤ dist (f p.1) (f p.2) := dist_nonneg
    have h2 : 0 ≤ infDist (f p.1) (Q \ O) := infDist_nonneg
    have hd : dist (f p.1) (f p.2) = 0 := by linarith
    have hi : infDist (f p.1) (Q \ O) = 0 := by linarith
    have hmem : f p.1 ∈ Q \ O := by
      rw [← hQOc.closure_eq, mem_closure_iff_infDist_zero hQO]
      exact hi
    have hne : p.1 ≠ p.2 := by
      intro heq
      have h3 : κ ≤ dist p.1 p.2 := hp.2
      rw [heq, dist_self] at h3
      linarith
    exact hmem.2 (hfQ ⟨⟨p.1, hp.1.1, p.2, hp.1.2, hne, rfl, (dist_eq_zero.mp hd).symm⟩, hmem.1⟩)
  by_cases hne : P₀.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := hP₀c.exists_isMinOn hne hF
    set m₁ := dist (f p₀.1) (f p₀.2) + infDist (f p₀.1) (Q \ O)
    have hm₁ : 0 < m₁ := hpos p₀ hp₀
    refine ⟨m₁ / 3, by positivity, fun g hg huis y hy => ?_⟩
    by_contra hyO
    obtain ⟨⟨x, hx, x', hx', hxx', hgx, hgx'⟩, hyQ⟩ := hy
    have hd : κ ≤ dist x x' := by
      by_contra hlt
      exact hxx' (huis x hx x' hx' (not_le.mp hlt) (hgx.trans hgx'.symm))
    have hpP : (x, x') ∈ P₀ := ⟨⟨hx, hx'⟩, hd⟩
    have h1 : m₁ ≤ dist (f x) (f x') + infDist (f x) (Q \ O) := isMinOn_iff.mp hmin (x, x') hpP
    have h2 : infDist (f x) (Q \ O) ≤ dist (f x) y := infDist_le_dist_of_mem ⟨hyQ, hyO⟩
    have h3 : dist (f x) (f x') ≤ dist (f x) y + dist y (f x') := dist_triangle _ _ _
    have h4 := hg x hx
    have h5 := hg x' hx'
    rw [hgx, dist_comm] at h4
    rw [hgx', dist_comm] at h5
    rw [dist_comm y] at h3
    linarith
  · refine ⟨1, one_pos, fun g _ huis y hy => ?_⟩
    by_contra hyO
    obtain ⟨⟨x, hx, x', hx', hxx', hgx, hgx'⟩, -⟩ := hy
    have hd : κ ≤ dist x x' := by
      by_contra hlt
      exact hxx' (huis x hx x' hx' (not_le.mp hlt) (hgx.trans hgx'.symm))
    exact hne ⟨(x, x'), ⟨hx, hx'⟩, hd⟩

theorem IsPLHomeomorphOn.exists_pos_mem_of_dist_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : E → ℝ × ℝ} {T : Set E} (hpl : IsPLHomeomorphOn p T (p '' T))
    {x₀ : E} (hx₀ : x₀ ∈ T) {G : Set E} (hG : IsOpen G) (hx₀G : x₀ ∈ G) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ T, dist (p x) (p x₀) < ρ → x ∈ G := by
  have hψ₀ : Function.invFunOn p T (p x₀) = x₀ := hpl.bijOn.invOn_invFunOn.1 hx₀
  have hψc : ContinuousWithinAt (Function.invFunOn p T) (p '' T) (p x₀) :=
    hpl.isPiecewiseAffineOn_invFunOn.continuousOn _ (mem_image_of_mem p hx₀)
  have hpre : Function.invFunOn p T ⁻¹' G ∈ 𝓝[p '' T] (p x₀) :=
    hψc.preimage_mem_nhdsWithin (by rw [hψ₀]; exact hG.mem_nhds hx₀G)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  refine ⟨ρ, hρ, fun x hx hd => ?_⟩
  have h1 : Function.invFunOn p T (p x) ∈ G := hball ⟨mem_ball.mpr hd, mem_image_of_mem p hx⟩
  rwa [hpl.bijOn.invOn_invFunOn.1 hx] at h1

section Ambient

variable {M : Type u} [TopologicalSpace M]

theorem IsStableCrossingBlock.exists_recentre_localized [T2Space M]
    {f : EuclideanSpace ℝ (Fin 2) → M} {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hBd : ∀ z ∈ ec.source, z ∈ BdM ↔ ℓ (ec z) = 0) {y₀ : M}
    (hy₀ : y₀ ∈ doublePointSet f S) (hy₀in : y₀ ∈ innerChartBlock ec A r tlo)
    {Ω Kc : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hKc : IsClosed Kc)
    (hKcΩ : Kc ⊆ Ω) :
    ∃ (A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r₁ tlo₁ : ℝ) (a₁ b₁ : ℝ × ℝ → ℝ),
      0 < r₁ ∧ A' (ec y₀) = 0 ∧
      IsStableCrossingBlock f S ec ℓ BdM A' r₁ tlo₁ (SA ∩ f ⁻¹' chartBlock ec A' r₁ tlo₁)
        (SB ∩ f ⁻¹' chartBlock ec A' r₁ tlo₁) a₁ b₁ La Lb η ∧
      ((∀ x ∈ SA ∩ f ⁻¹' chartBlock ec A' r₁ tlo₁, x ∈ Ω) ∨
        ∀ x ∈ SA ∩ f ⁻¹' chartBlock ec A' r₁ tlo₁, x ∉ Kc) ∧
      ((∀ x ∈ SB ∩ f ⁻¹' chartBlock ec A' r₁ tlo₁, x ∈ Ω) ∨
        ∀ x ∈ SB ∩ f ⁻¹' chartBlock ec A' r₁ tlo₁, x ∉ Kc) := by
  obtain ⟨hr, -, -, -, -, -, -, hside, -, -, -, -, hplA, hplB, -, -, -, -, -, -⟩ := id h
  have htlo : tlo = -r ∨ tlo = 0 := hside.imp (fun h => h.1) (fun h => h.1)
  have htle : tlo ≤ 0 := by rcases htlo with ht | ht <;> linarith
  have hy₀B : y₀ ∈ chartBlock ec A r tlo := chartBlock_mono_of_half ec A hr.le htle hy₀in
  have hy₀s : y₀ ∈ ec.source := hy₀B.1
  obtain ⟨⟨xA, hxA, hfxA⟩, ⟨xB, hxB, hfxB⟩⟩ :=
    sheets_nonempty_of_isStableCrossingBlock h hy₀ hy₀B
  have hfxA' : f xA = y₀ := hfxA
  have hfxB' : f xB = y₀ := hfxB
  have hGsel : ∀ x₀ : EuclideanSpace ℝ (Fin 2), ∃ G : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen G ∧ x₀ ∈ G ∧ (G ⊆ Ω ∨ Disjoint G Kc) := by
    intro x₀
    by_cases hx₀ : x₀ ∈ Ω
    · exact ⟨Ω, hΩ, hx₀, Or.inl subset_rfl⟩
    · exact ⟨Kcᶜ, hKc.isOpen_compl, fun h => hx₀ (hKcΩ h), Or.inr disjoint_compl_left⟩
  obtain ⟨GA, hGAo, hxGA, hGA⟩ := hGsel xA
  obtain ⟨GB, hGBo, hxGB, hGB⟩ := hGsel xB
  obtain ⟨ρA, hρA, hρA'⟩ := hplA.exists_pos_mem_of_dist_lt hxA hGAo hxGA
  obtain ⟨ρB, hρB, hρB'⟩ := hplB.exists_pos_mem_of_dist_lt hxB hGBo hxGB
  have ht₀0 : tlo = 0 → 0 ≤ (A (ec y₀)).2.2 := by
    intro h0
    have h1 : tlo / 2 ≤ (A (ec y₀)).2.2 := hy₀in.2.2.2.1
    rw [h0, zero_div] at h1
    exact h1
  set ρ₃ : ℝ := if (A (ec y₀)).2.2 = 0 then 1 else |(A (ec y₀)).2.2| with hρ₃
  have hρ₃pos : 0 < ρ₃ := by
    rw [hρ₃]
    split_ifs with h0
    · exact one_pos
    · exact abs_pos.mpr h0
  set ρ : ℝ := min (min ρA ρB) ρ₃
  have hρpos : 0 < ρ := lt_min (lt_min hρA hρB) hρ₃pos
  have hAc : Continuous A := A.toAffineMap.continuous_of_finiteDimensional
  set O : Set M := ec.source ∩ ⇑ec ⁻¹' (⇑A ⁻¹' ball (A (ec y₀)) ρ)
  have hOo : IsOpen O := ec.isOpen_inter_preimage (isOpen_ball.preimage hAc)
  have hy₀O : y₀ ∈ O := ⟨hy₀s, Set.mem_preimage.mpr (Set.mem_preimage.mpr (mem_ball_self hρpos))⟩
  set A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ :=
    A.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ × ℝ) (-(A (ec y₀)))) with hA'def
  have hA'app : ∀ z, A' z = A z - A (ec y₀) := by
    intro z
    rw [hA'def, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
      neg_add_eq_sub]
  have hOpos : ∀ z ∈ O, tlo = 0 → (A (ec y₀)).2.2 ≠ 0 → 0 < (A (ec z)).2.2 := by
    intro z hz h0 hne
    have hd : dist (A (ec z)) (A (ec y₀)) < ρ := hz.2
    have h1 : |(A (ec z)).2.2 - (A (ec y₀)).2.2| < |(A (ec y₀)).2.2| := by
      have h2 : dist (A (ec z)).2.2 (A (ec y₀)).2.2 ≤ dist (A (ec z)) (A (ec y₀)) := by
        rw [Prod.dist_eq (x := A (ec z)), Prod.dist_eq (x := (A (ec z)).2)]
        exact (le_max_right _ _).trans (le_max_right _ _)
      rw [Real.dist_eq] at h2
      have h3 : ρ ≤ |(A (ec y₀)).2.2| := by
        have h5 : ρ₃ = |(A (ec y₀)).2.2| := by rw [hρ₃, ite_eq_right hne]
        rw [← h5]
        exact min_le_right _ _
      linarith
    have h4 : 0 < (A (ec y₀)).2.2 := lt_of_le_of_ne (ht₀0 h0) (Ne.symm hne)
    rw [abs_of_pos h4] at h1
    have := (abs_lt.mp h1).1
    linarith
  obtain ⟨r₁, tlo₁, a₁, b₁, hr₁, hB₁, hsubO⟩ :=
    IsStableCrossingBlock.exists_kink_recentre (ec' := ec) (ℓ' := ℓ) (A' := A') (α₁ := 0)
      (β₁ := 0) (κ := 0) h hBd hy₀ hy₀in (by norm_num) hOo hy₀O (fun z hz => ⟨hz.1, hz.1⟩)
      hOpos (by rw [hA'app, sub_self]) (fun z _ _ => by
        rw [hA'app]
        simp only [kinkOffset, kinkHeight, zero_mul, add_zero]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring)
      (fun h0 ht0 => by
        have hAℓ : ∀ z, (A z).2.2 = ℓ z := by
          rcases hside with ⟨ht', -⟩ | ⟨-, hz, -⟩
          · exfalso
            linarith
          · exact hz
        refine ⟨fun z => ?_, fun z _ => ?_⟩
        · rw [hA'app, Prod.snd_sub, Prod.snd_sub, ht0, sub_zero, hAℓ]
        · rw [hA'app, Prod.snd_sub, Prod.snd_sub, ht0, sub_zero])
  have hloc : ∀ x, f x ∈ chartBlock ec A' r₁ tlo₁ → dist (A (ec (f x))) (A (ec y₀)) < ρ :=
    fun x hx => (hsubO hx).2
  have hdistA : ∀ x, dist (A (ec (f x))) (A (ec y₀)) < ρ →
      dist (blockSheetProjA ec A f x) (blockSheetProjA ec A f xA) < ρA := by
    intro x hx
    have h1 : dist (blockSheetProjA ec A f x) (blockSheetProjA ec A f xA) ≤
        dist (A (ec (f x))) (A (ec y₀)) := by
      change dist ((A (ec (f x))).2.1, (A (ec (f x))).2.2)
        ((A (ec (f xA))).2.1, (A (ec (f xA))).2.2) ≤ _
      rw [hfxA', Prod.mk.eta, Prod.mk.eta, Prod.dist_eq (x := A (ec (f x)))]
      exact le_max_right _ _
    exact h1.trans_lt (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hdistB : ∀ x, dist (A (ec (f x))) (A (ec y₀)) < ρ →
      dist (blockSheetProjB ec A f x) (blockSheetProjB ec A f xB) < ρB := by
    intro x hx
    have h1 : dist (blockSheetProjB ec A f x) (blockSheetProjB ec A f xB) ≤
        dist (A (ec (f x))) (A (ec y₀)) := by
      change dist ((A (ec (f x))).1, (A (ec (f x))).2.2)
        ((A (ec (f xB))).1, (A (ec (f xB))).2.2) ≤ _
      rw [hfxB', Prod.dist_eq, Prod.dist_eq (x := A (ec (f x))),
        Prod.dist_eq (x := (A (ec (f x))).2)]
      exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
    exact h1.trans_lt (hx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨A', r₁, tlo₁, a₁, b₁, hr₁, by rw [hA'app, sub_self], hB₁, ?_, ?_⟩
  · rcases hGA with hGA | hGA
    · exact Or.inl fun x hx => hGA (hρA' x hx.1 (hdistA x (hloc x hx.2)))
    · exact Or.inr fun x hx hxK =>
        Set.disjoint_left.mp hGA (hρA' x hx.1 (hdistA x (hloc x hx.2))) hxK
  · rcases hGB with hGB | hGB
    · exact Or.inl fun x hx => hGB (hρB' x hx.1 (hdistB x (hloc x hx.2)))
    · exact Or.inr fun x hx hxK =>
        Set.disjoint_left.mp hGB (hρB' x hx.1 (hdistB x (hloc x hx.2))) hxK

theorem IsStableCrossingBlock.exists_regional_perturbation [T2Space M]
    {f : EuclideanSpace ℝ (Fin 2) → M} {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hBd : ∀ z ∈ ec.source, z ∈ BdM ↔ ℓ (ec z) = 0) {y₀ : M}
    (hy₀ : y₀ ∈ doublePointSet f S) (hy₀in : y₀ ∈ innerChartBlock ec A r tlo)
    {Ω Kc : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hKc : IsClosed Kc)
    (hKcΩ : Kc ⊆ Ω) :
    ∃ (A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r' tlo' : ℝ) (O : Set M), IsOpen O ∧
      y₀ ∈ O ∧ O ⊆ ec.source ∧ (∀ z ∈ O, 0 ≤ ℓ (ec z) → z ∈ innerChartBlock ec A' r' tlo') ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ lam₀ : ℝ, 0 < lam₀ ∧
        ∀ (g : EuclideanSpace ℝ (Fin 2) → M)
          (δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (lam : NNReal),
          (lam : ℝ) ≤ lam₀ → IsPiecewiseAffineOn δ univ → LipschitzWith lam δ →
          (∀ x ∈ S, g x ∈ ec.source → f x ∈ ec.source ∧ ‖ec (g x) - ec (f x)‖ ≤ ε₀) →
          (∀ x ∈ S, f x ∈ ec.source → 0 ≤ ℓ (ec (f x))) →
          (∀ x ∈ S, x ∈ Ω → g x ∈ ec.source ∧ ec (g x) = ec (f x) + δ x) →
          (∀ x ∈ S, x ∉ Kc → g x = f x) →
          (∀ x ∈ S, g x ∈ ec.source →
            0 ≤ ℓ (ec (g x)) ∧ (x ∈ frontier S ↔ ℓ (ec (g x)) = 0)) →
          ∃ (SA' SB' : Set (EuclideanSpace ℝ (Fin 2))) (a' b' : ℝ × ℝ → ℝ) (La' Lb' : ℝ),
            IsStableCrossingBlock g S ec ℓ BdM A' r' tlo' SA' SB' a' b' La' Lb' (η / 2) := by
  obtain ⟨hr, -, -, -, -, -, -, hside, hpre, -, -, -, -, -, -, -, -, -, -, -⟩ := id h
  have htlo : tlo = -r ∨ tlo = 0 := hside.imp (fun h => h.1) (fun h => h.1)
  have htle : tlo ≤ 0 := by rcases htlo with ht | ht <;> linarith
  have hy₀s : y₀ ∈ ec.source := (chartBlock_mono_of_half ec A hr.le htle hy₀in).1
  obtain ⟨A', r₁, tlo₁, a₁, b₁, hr₁, hA'0, hB₁, hlocA, hlocB⟩ :=
    h.exists_recentre_localized hBd hy₀ hy₀in hΩ hKc hKcΩ
  obtain ⟨r', hr', -, hinner, ε₀, hε₀, lam₀, hlam₀, hmain⟩ :=
    hB₁.exists_perturbation hy₀ hy₀s hA'0
  have hAℓ : tlo₁ = 0 → ∀ z, (A' z).2.2 = ℓ z := by
    intro h0
    obtain ⟨hr₁', -, -, -, -, -, -, hside₁, -⟩ := hB₁
    rcases hside₁ with ⟨ht, -⟩ | ⟨-, hz, -⟩
    · exfalso
      linarith
    · exact hz
  have hA'c : Continuous A' := A'.toAffineMap.continuous_of_finiteDimensional
  have hSAS : ∀ x ∈ SA, x ∈ S := fun x hx => by
    have h1 : x ∈ S ∩ f ⁻¹' chartBlock ec A r tlo := by
      rw [hpre]
      exact Or.inl hx
    exact h1.1
  have hSBS : ∀ x ∈ SB, x ∈ S := fun x hx => by
    have h1 : x ∈ S ∩ f ⁻¹' chartBlock ec A r tlo := by
      rw [hpre]
      exact Or.inr hx
    exact h1.1
  refine ⟨A', r', tlo₁ * (r' / r₁), ec.source ∩ ⇑ec ⁻¹' (⇑A' ⁻¹' ball 0 (r' / 2)),
    ec.isOpen_inter_preimage (isOpen_ball.preimage hA'c), ⟨hy₀s, ?_⟩, inter_subset_left, ?_,
    ε₀, hε₀, lam₀, hlam₀, ?_⟩
  · change A' (ec y₀) ∈ ball 0 (r' / 2)
    rw [hA'0]
    exact mem_ball_self (half_pos hr')
  · intro z hz hz0
    refine hinner z hz.1 (mem_ball_zero_iff.mp hz.2) fun h0 => ?_
    rw [hAℓ h0]
    exact hz0
  intro g δ lam hlam hδ hδL hclose hfC hgΩ hgK hg4
  have hsel : ∀ T₁ : Set (EuclideanSpace ℝ (Fin 2)),
      ((∀ x ∈ T₁, x ∈ Ω) ∨ ∀ x ∈ T₁, x ∉ Kc) → (∀ x ∈ T₁, x ∈ S ∧ f x ∈ ec.source) →
      ∃ δ₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
        IsPiecewiseAffineOn δ₁ univ ∧ LipschitzWith lam δ₁ ∧
          ∀ x ∈ T₁, g x ∈ ec.source ∧ ec (g x) = ec (f x) + δ₁ x := by
    intro T₁ hT₁ hT₁S
    rcases hT₁ with hΩ₁ | hK₁
    · exact ⟨δ, hδ, hδL, fun x hx => hgΩ x (hT₁S x hx).1 (hΩ₁ x hx)⟩
    · refine ⟨fun _ => 0, isPiecewiseAffineOn_of_affine
        (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 3)))
        isOpen_univ, (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 3))).weaken zero_le,
        fun x hx => ?_⟩
      rw [hgK x (hT₁S x hx).1 (hK₁ x hx), add_zero]
      exact ⟨(hT₁S x hx).2, rfl⟩
  obtain ⟨δA, hδA, hδAL, hGA⟩ := hsel _ hlocA fun x hx => ⟨hSAS x hx.1, hx.2.1⟩
  obtain ⟨δB, hδB, hδBL, hGB⟩ := hsel _ hlocB fun x hx => ⟨hSBS x hx.1, hx.2.1⟩
  obtain ⟨a', b', La', Lb', hblk⟩ := hmain g δA δB lam hlam hδA hδAL hδB hδBL
    (fun x hx hxN => hclose x hx hxN.1) (fun _ => hfC) hGA hGB
    (fun _ x hx => by
      rcases hx with hx | hx
      · exact hg4 x (hSAS x hx.1) (hGA x hx).1
      · exact hg4 x (hSBS x hx.1) (hGB x hx).1)
  exact ⟨_, _, a', b', La', Lb', hblk⟩

end Ambient

theorem Finset.exists_pos_forall_le_of_pos {ι : Type*} (t : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ t, 0 < f i) : ∃ e : ℝ, 0 < e ∧ ∀ i ∈ t, e ≤ f i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert j t hj ih =>
    obtain ⟨e, he, hle⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨min e (f j), lt_min he (hf j (Finset.mem_insert_self j t)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle i hi)

section Ambient

variable {M : Type u} [TopologicalSpace M]

theorem hasStableCrossingBlocks_of_finset {ι : Type*} {g : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM Q : Set M} {η : ℝ} (hη : 0 < η)
    (t : Finset ι) (A : ι → (EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ)) (r tlo : ι → ℝ)
    (SA SB : ι → Set (EuclideanSpace ℝ (Fin 2))) (a b : ι → ℝ × ℝ → ℝ) (La Lb : ι → ℝ)
    (hcov : doublePointSet g S ∩ Q ⊆ ⋃ i ∈ t, innerChartBlock ec (A i) (r i) (tlo i))
    (hblk : ∀ i ∈ t, IsStableCrossingBlock g S ec ℓ BdM (A i) (r i) (tlo i) (SA i) (SB i)
      (a i) (b i) (La i) (Lb i) η) :
    HasStableCrossingBlocks g S ec ℓ BdM Q η := by
  let e := t.equivFin
  let p : Fin t.card → ι := fun k => (e.symm k : ι)
  refine ⟨hη, t.card, fun k => A (p k), fun k => r (p k), fun k => tlo (p k),
    fun k => SA (p k), fun k => SB (p k), fun k => a (p k), fun k => b (p k),
    fun k => La (p k), fun k => Lb (p k), ?_, fun k => hblk (p k) (e.symm k).2⟩
  intro y hy
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hcov hy)
  refine mem_iUnion.mpr ⟨e ⟨i, hi⟩, ?_⟩
  have hpi : p (e ⟨i, hi⟩) = i := by simp [p]
  change y ∈ innerChartBlock ec (A (p (e ⟨i, hi⟩))) (r (p (e ⟨i, hi⟩))) (tlo (p (e ⟨i, hi⟩)))
  rw [hpi]
  exact hyi

end Ambient

open Classical in
theorem exists_vertex_displacement_lipschitz
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) (hRfin : R.faces.Finite) :
    ∃ (Vs : Finset (EuclideanSpace ℝ (Fin 2))) (Λ : ℝ), 0 ≤ Λ ∧ R.vertices ⊆ ↑Vs ∧
      ∀ (φ φ₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (τ : ℝ),
        (∀ v ∈ R.vertices, dist (φ v) (φ₀ v) < τ) →
        ∃ (δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (lam : NNReal),
          IsPiecewiseAffineOn δ univ ∧ LipschitzWith lam δ ∧ (lam : ℝ) ≤ Λ * τ ∧
            ∀ x ∈ R.space, δ x = simplicialMap R φ x - simplicialMap R φ₀ x := by
  have : Finite R.faces := hRfin.to_subtype
  have hvfin : R.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite R.faces)
  set Vs := hvfin.toFinset with hVs
  have hVsub : R.vertices ⊆ ↑Vs := by
    intro v hv
    rw [hVs, Set.Finite.coe_toFinset]
    exact hv
  choose bf kf hbpl hblip hbeq _ _ using fun v : EuclideanSpace ℝ (Fin 2) =>
    exists_piecewiseAffine_lipschitz_vertex_function R v isOpen_univ (subset_univ _)
  refine ⟨Vs, ∑ v ∈ Vs, (kf v : ℝ), Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _, hVsub,
    fun φ φ₀ τ hφ => ?_⟩
  set c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun v => φ v - φ₀ v
  refine ⟨fun x => ∑ v ∈ Vs, bf v x • c v, ∑ v ∈ Vs, kf v * ‖c v‖₊, ?_, ?_, ?_, ?_⟩
  · refine IsPiecewiseAffineOn.sum Vs isOpen_univ fun v _ => ?_
    exact (hbpl v).affine_comp (LinearMap.smulRight LinearMap.id (c v)).toAffineMap
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc ‖∑ v ∈ Vs, (bf v x • c v - bf v y • c v)‖
        ≤ ∑ v ∈ Vs, ‖bf v x • c v - bf v y • c v‖ := norm_sum_le _ _
      _ = ∑ v ∈ Vs, |bf v x - bf v y| * ‖c v‖ := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ v ∈ Vs, (kf v * dist x y) * ‖c v‖ := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 := (hblip v).dist_le_mul x y
          rw [Real.dist_eq] at h1
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ((∑ v ∈ Vs, kf v * ‖c v‖₊ : NNReal) : ℝ) * dist x y := by
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          ring
  · push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v hv => ?_
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    have hvR : v ∈ R.vertices := by
      rw [hVs, Set.Finite.mem_toFinset] at hv
      exact hv
    have := hφ v hvR
    rw [dist_eq_norm] at this
    exact this.le
  · intro x hx
    change ∑ v ∈ Vs, bf v x • c v = simplicialMap R φ x - simplicialMap R φ₀ x
    rw [sum_vertex_functions_smul_eq_simplicialMap R Vs hVsub bf (fun v _ => hbeq v) c hx]
    exact simplicialMap_sub R φ φ₀ hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionBlocks.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/WallProductBlockPerturbation.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Ambient

variable {M : Type u} [TopologicalSpace M]

theorem IsStableCrossingBlock.of_le_margin {f : EuclideanSpace ℝ (Fin 2) → M}
    {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η η' : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hη' : 0 < η') (hle : η' ≤ η) :
    IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η' :=
  ⟨h.1, hη', h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (by linarith), h.2.2.2.2.2⟩

theorem IsStableCrossingBlock.congr_of_eq {f g : EuclideanSpace ℝ (Fin 2) → M}
    {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hfg : ∀ x ∈ S, g x ∈ chartBlock ec A r tlo ∨ f x ∈ chartBlock ec A r tlo → g x = f x) :
    IsStableCrossingBlock g S ec ℓ BdM A r tlo SA SB a b La Lb η := by
  obtain ⟨hr, hη, hLa, hLb, hm, hcpt, hcl, hside, hpre, hdis, hgA, hgB, hplA, hplB, hnA, hnB,
    hLipa, hLipb, hpa, hpb⟩ := h
  have hpre' : S ∩ g ⁻¹' chartBlock ec A r tlo = S ∩ f ⁻¹' chartBlock ec A r tlo := by
    ext x
    constructor
    · rintro ⟨hx, hgx⟩
      refine ⟨hx, ?_⟩
      change f x ∈ chartBlock ec A r tlo
      rw [← hfg x hx (Or.inl hgx)]
      exact hgx
    · rintro ⟨hx, hfx⟩
      refine ⟨hx, ?_⟩
      change g x ∈ chartBlock ec A r tlo
      rw [hfg x hx (Or.inr hfx)]
      exact hfx
  have heq : ∀ x ∈ SA ∪ SB, g x = f x := by
    intro x hx
    rw [← hpre] at hx
    exact hfg x hx.1 (Or.inr hx.2)
  have heqA : EqOn (blockSheetProjA ec A g) (blockSheetProjA ec A f) SA := fun x hx => by
    simp only [blockSheetProjA, heq x (Or.inl hx)]
  have heqB : EqOn (blockSheetProjB ec A g) (blockSheetProjB ec A f) SB := fun x hx => by
    simp only [blockSheetProjB, heq x (Or.inr hx)]
  refine ⟨hr, hη, hLa, hLb, hm, hcpt, hcl, ?_, hpre'.trans hpre, hdis, ?_, ?_, ?_, ?_, ?_, ?_,
    hLipa, hLipb, hpa, hpb⟩
  · rcases hside with h1 | ⟨h0, hz, hfr⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h0, hz, fun x hx => ?_⟩
      rw [heq x hx]
      exact hfr x hx
  · intro x hx
    rw [heq x (Or.inl hx)]
    exact hgA x hx
  · intro x hx
    rw [heq x (Or.inr hx)]
    exact hgB x hx
  · rw [heqA.image_eq]
    exact hplA.congr heqA
  · rw [heqB.image_eq]
    exact hplB.congr heqB
  · intro x hx hin
    rw [heq x (Or.inl hx)] at hin
    rw [heqA.image_eq, heqA hx]
    exact hnA x hx hin
  · intro x hx hin
    rw [heq x (Or.inr hx)] at hin
    rw [heqB.image_eq, heqB hx]
    exact hnB x hx hin

theorem mem_chartBlock_of_norm_lt {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {s t : ℝ} {z : M} (hz : z ∈ ec.source)
    (hzn : ‖A (ec z)‖ < s) (ht : t = -s ∨ t = 0) (ht0 : t = 0 → 0 ≤ (A (ec z)).2.2) :
    z ∈ chartBlock ec A s t := by
  have h1 : |(A (ec z)).1| < s := by
    have := norm_fst_le (A (ec z))
    rw [Real.norm_eq_abs] at this
    linarith
  have h2 : ‖(A (ec z)).2‖ ≤ ‖A (ec z)‖ := norm_snd_le _
  have h21 : |(A (ec z)).2.1| < s := by
    have := norm_fst_le (A (ec z)).2
    rw [Real.norm_eq_abs] at this
    linarith
  have h22 : |(A (ec z)).2.2| < s := by
    have := norm_snd_le (A (ec z)).2
    rw [Real.norm_eq_abs] at this
    linarith
  refine ⟨hz, ?_⟩
  change |(A (ec z)).1| ≤ s ∧ |(A (ec z)).2.1| ≤ s ∧ t ≤ (A (ec z)).2.2 ∧ (A (ec z)).2.2 ≤ s
  refine ⟨h1.le, h21.le, ?_, (le_abs_self _).trans h22.le⟩
  rcases ht with ht | ht
  · rw [ht]
    have := neg_abs_le ((A (ec z)).2.2)
    linarith
  · exact ht ▸ ht0 ht

theorem IsStableCrossingBlock.exists_isOpen_mem_chartBlock {f : EuclideanSpace ℝ (Fin 2) → M}
    {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hBd : ∀ z ∈ ec.source, z ∈ BdM ↔ ℓ (ec z) = 0) {y : M}
    (hy : y ∈ innerChartBlock ec A r tlo) :
    ∃ N₀ : Set M, IsOpen N₀ ∧ y ∈ N₀ ∧
      ∀ z ∈ N₀, (y ∈ BdM → 0 ≤ ℓ (ec z)) → z ∈ chartBlock ec A r tlo := by
  obtain ⟨hr, -, -, -, -, -, -, hside, -⟩ := h
  have htle : tlo ≤ 0 := by
    rcases hside with ⟨ht, -⟩ | ⟨ht, -⟩
    · linarith
    · exact ht.le
  have hyB : y ∈ chartBlock ec A r tlo := chartBlock_mono_of_half ec A hr.le htle hy
  have hAc : Continuous A := A.toAffineMap.continuous_of_finiteDimensional
  obtain ⟨hys, hy1, hy2, hy3, hy4⟩ := hy
  have ho1 : IsOpen {p : ℝ × ℝ × ℝ | |p.1| < r} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have ho2 : IsOpen {p : ℝ × ℝ × ℝ | |p.2.1| < r} :=
    isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_const
  have ho3 : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 < r} :=
    isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
  have ho4 : IsOpen {p : ℝ × ℝ × ℝ | tlo < p.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  by_cases hyBd : y ∈ BdM
  · have hside0 : tlo = 0 ∧ ∀ z, (A z).2.2 = ℓ z := by
      rcases hside with ⟨-, hdis⟩ | ⟨ht, hz, -⟩
      · exact absurd hyBd (Set.disjoint_left.mp hdis hyB)
      · exact ⟨ht, hz⟩
    refine ⟨ec.source ∩ ⇑ec ⁻¹' (⇑A ⁻¹' ({p : ℝ × ℝ × ℝ | |p.1| < r} ∩
      ({p : ℝ × ℝ × ℝ | |p.2.1| < r} ∩ {p : ℝ × ℝ × ℝ | p.2.2 < r}))),
      ec.isOpen_inter_preimage ((ho1.inter (ho2.inter ho3)).preimage hAc), ⟨hys, ?_⟩, ?_⟩
    · change |(A (ec y)).1| < r ∧ |(A (ec y)).2.1| < r ∧ (A (ec y)).2.2 < r
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro z ⟨hz, hz1, hz2, hz3⟩ hz0
      refine ⟨hz, ?_⟩
      change |(A (ec z)).1| ≤ r ∧ |(A (ec z)).2.1| ≤ r ∧ tlo ≤ (A (ec z)).2.2 ∧
        (A (ec z)).2.2 ≤ r
      refine ⟨le_of_lt hz1, le_of_lt hz2, ?_, le_of_lt hz3⟩
      rw [hside0.1, hside0.2]
      exact hz0 hyBd
  · refine ⟨ec.source ∩ ⇑ec ⁻¹' (⇑A ⁻¹' ({p : ℝ × ℝ × ℝ | |p.1| < r} ∩
      ({p : ℝ × ℝ × ℝ | |p.2.1| < r} ∩ ({p : ℝ × ℝ × ℝ | tlo < p.2.2} ∩
        {p : ℝ × ℝ × ℝ | p.2.2 < r})))),
      ec.isOpen_inter_preimage ((ho1.inter (ho2.inter (ho4.inter ho3))).preimage hAc),
      ⟨hys, ?_⟩, ?_⟩
    · change |(A (ec y)).1| < r ∧ |(A (ec y)).2.1| < r ∧ tlo < (A (ec y)).2.2 ∧
        (A (ec y)).2.2 < r
      refine ⟨by linarith, by linarith, ?_, by linarith⟩
      rcases hside with ⟨ht, -⟩ | ⟨ht, hz, -⟩
      · rw [ht] at hy3 ⊢
        linarith
      · rw [ht, zero_div] at hy3
        rw [ht]
        have hne : (A (ec y)).2.2 ≠ 0 := by
          rw [hz]
          exact fun h0 => hyBd ((hBd y hys).mpr h0)
        exact lt_of_le_of_ne hy3 (Ne.symm hne)
    · rintro z ⟨hz, hz1, hz2, hz3, hz4⟩ -
      refine ⟨hz, ?_⟩
      change |(A (ec z)).1| ≤ r ∧ |(A (ec z)).2.1| ≤ r ∧ tlo ≤ (A (ec z)).2.2 ∧
        (A (ec z)).2.2 ≤ r
      exact ⟨le_of_lt hz1, le_of_lt hz2, le_of_lt hz3, le_of_lt hz4⟩

theorem IsStableCrossingBlock.chartBlock_subset_of_subset_ball
    {f : EuclideanSpace ℝ (Fin 2) → M} {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hBd : ∀ z ∈ ec.source, z ∈ BdM ↔ ℓ (ec z) = 0) {r' tlo' : ℝ} (hr' : 0 < r')
    (hside' : (tlo' = -r' ∧ Disjoint (chartBlock ec A r' tlo') BdM) ∨
      (tlo' = 0 ∧ ∀ z, (A z).2.2 = ℓ z))
    {y : M} (hys : y ∈ ec.source) (hA0 : A (ec y) = 0)
    (hball : chartBlock ec A r' tlo' ⊆ ec.source ∩ ⇑ec ⁻¹' (⇑A ⁻¹' ball 0 r)) :
    (tlo = -r → tlo' = -r') ∧ (tlo = 0 → tlo' = 0) ∧
      chartBlock ec A r' tlo' ⊆ chartBlock ec A r tlo := by
  obtain ⟨hr, -, -, -, -, -, -, hside, -⟩ := h
  have htle' : tlo' ≤ 0 := by
    rcases hside' with ⟨ht, -⟩ | ⟨ht, -⟩
    · linarith
    · exact ht.le
  have htle : tlo ≤ 0 := by
    rcases hside with ⟨ht, -⟩ | ⟨ht, -⟩
    · linarith
    · exact ht.le
  have hcen : ∀ s t : ℝ, 0 < s → t ≤ 0 → y ∈ chartBlock ec A s t := by
    intro s t hs ht
    refine ⟨hys, ?_⟩
    change |(A (ec y)).1| ≤ s ∧ |(A (ec y)).2.1| ≤ s ∧ t ≤ (A (ec y)).2.2 ∧ (A (ec y)).2.2 ≤ s
    rw [hA0]
    change |(0 : ℝ)| ≤ s ∧ |(0 : ℝ)| ≤ s ∧ t ≤ 0 ∧ (0 : ℝ) ≤ s
    rw [abs_zero]
    exact ⟨hs.le, hs.le, ht, hs.le⟩
  have hyBd : y ∈ BdM ↔ ℓ (ec y) = 0 := hBd y hys
  have hcomp : ∀ z ∈ chartBlock ec A r' tlo', |(A (ec z)).1| ≤ r ∧ |(A (ec z)).2.1| ≤ r ∧
      -r ≤ (A (ec z)).2.2 ∧ (A (ec z)).2.2 ≤ r := by
    intro z hz
    have hn : ‖A (ec z)‖ < r := mem_ball_zero_iff.mp (hball hz).2
    have h1 := norm_fst_le (A (ec z))
    have h2 := norm_snd_le (A (ec z))
    have h21 := norm_fst_le (A (ec z)).2
    have h22 := norm_snd_le (A (ec z)).2
    rw [Real.norm_eq_abs] at h1 h21 h22
    have := neg_abs_le ((A (ec z)).2.2)
    have := le_abs_self ((A (ec z)).2.2)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases hside with ⟨ht, hdis⟩ | ⟨ht, hz⟩
  · have hynB : y ∉ BdM := fun hB => Set.disjoint_left.mp hdis (hcen r tlo hr htle) hB
    have ht' : tlo' = -r' := by
      rcases hside' with ⟨ht', -⟩ | ⟨-, hz'⟩
      · exact ht'
      · exfalso
        apply hynB
        rw [hyBd, ← hz', hA0]
        rfl
    refine ⟨fun _ => ht', fun h0 => absurd (ht.symm.trans h0) (by linarith), ?_⟩
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hcomp z hz
    refine ⟨(hball hz).1, ?_⟩
    change |(A (ec z)).1| ≤ r ∧ |(A (ec z)).2.1| ≤ r ∧ tlo ≤ (A (ec z)).2.2 ∧ (A (ec z)).2.2 ≤ r
    rw [ht]
    exact ⟨h1, h2, h3, h4⟩
  · have hyB : y ∈ BdM := by
      rw [hyBd, ← hz.1, hA0]
      rfl
    have ht' : tlo' = 0 := by
      rcases hside' with ⟨-, hdis'⟩ | ⟨ht', -⟩
      · exact absurd hyB (Set.disjoint_left.mp hdis' (hcen r' tlo' hr' htle'))
      · exact ht'
    refine ⟨fun h0 => absurd (ht.symm.trans h0) (by linarith), fun _ => ht', ?_⟩
    intro z hzB
    obtain ⟨h1, h2, -, h4⟩ := hcomp z hzB
    refine ⟨(hball hzB).1, ?_⟩
    change |(A (ec z)).1| ≤ r ∧ |(A (ec z)).2.1| ≤ r ∧ tlo ≤ (A (ec z)).2.2 ∧ (A (ec z)).2.2 ≤ r
    have h3 : tlo' ≤ (A (ec z)).2.2 := hzB.2.2.2.1
    rw [ht, ← ht']
    exact ⟨h1, h2, h3, h4⟩

theorem IsStableCrossingBlock.exists_recentre_localized_subset [T2Space M]
    {f : EuclideanSpace ℝ (Fin 2) → M} {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hBd : ∀ z ∈ ec.source, z ∈ BdM ↔ ℓ (ec z) = 0) {y₀ : M}
    (hy₀ : y₀ ∈ doublePointSet f S) (hy₀in : y₀ ∈ innerChartBlock ec A r tlo)
    {Ω Kc : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hKc : IsClosed Kc)
    (hKcΩ : Kc ⊆ Ω) {O₀ : Set M} (hO₀ : IsOpen O₀) (hy₀O₀ : y₀ ∈ O₀) :
    ∃ (A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r₁ tlo₁ : ℝ) (a₁ b₁ : ℝ × ℝ → ℝ),
      0 < r₁ ∧ (∀ z, A' z = A z - A (ec y₀)) ∧ chartBlock ec A' r₁ tlo₁ ⊆ O₀ ∧
      IsStableCrossingBlock f S ec ℓ BdM A' r₁ tlo₁ (SA ∩ f ⁻¹' chartBlock ec A' r₁ tlo₁)
        (SB ∩ f ⁻¹' chartBlock ec A' r₁ tlo₁) a₁ b₁ La Lb η ∧
      ((∀ x ∈ SA ∩ f ⁻¹' chartBlock ec A' r₁ tlo₁, x ∈ Ω) ∨
        ∀ x ∈ SA ∩ f ⁻¹' chartBlock ec A' r₁ tlo₁, x ∉ Kc) ∧
      ((∀ x ∈ SB ∩ f ⁻¹' chartBlock ec A' r₁ tlo₁, x ∈ Ω) ∨
        ∀ x ∈ SB ∩ f ⁻¹' chartBlock ec A' r₁ tlo₁, x ∉ Kc) := by
  obtain ⟨hr, -, -, -, -, -, -, hside, -, -, -, -, hplA, hplB, -, -, -, -, -, -⟩ := id h
  have htlo : tlo = -r ∨ tlo = 0 := hside.imp (fun h => h.1) (fun h => h.1)
  have htle : tlo ≤ 0 := by rcases htlo with ht | ht <;> linarith
  have hy₀B : y₀ ∈ chartBlock ec A r tlo := chartBlock_mono_of_half ec A hr.le htle hy₀in
  have hy₀s : y₀ ∈ ec.source := hy₀B.1
  obtain ⟨⟨xA, hxA, hfxA⟩, ⟨xB, hxB, hfxB⟩⟩ :=
    sheets_nonempty_of_isStableCrossingBlock h hy₀ hy₀B
  have hfxA' : f xA = y₀ := hfxA
  have hfxB' : f xB = y₀ := hfxB
  have hGsel : ∀ x₀ : EuclideanSpace ℝ (Fin 2), ∃ G : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen G ∧ x₀ ∈ G ∧ (G ⊆ Ω ∨ Disjoint G Kc) := by
    intro x₀
    by_cases hx₀ : x₀ ∈ Ω
    · exact ⟨Ω, hΩ, hx₀, Or.inl subset_rfl⟩
    · exact ⟨Kcᶜ, hKc.isOpen_compl, fun h => hx₀ (hKcΩ h), Or.inr disjoint_compl_left⟩
  obtain ⟨GA, hGAo, hxGA, hGA⟩ := hGsel xA
  obtain ⟨GB, hGBo, hxGB, hGB⟩ := hGsel xB
  obtain ⟨ρA, hρA, hρA'⟩ := hplA.exists_pos_mem_of_dist_lt hxA hGAo hxGA
  obtain ⟨ρB, hρB, hρB'⟩ := hplB.exists_pos_mem_of_dist_lt hxB hGBo hxGB
  have ht₀0 : tlo = 0 → 0 ≤ (A (ec y₀)).2.2 := by
    intro h0
    have h1 : tlo / 2 ≤ (A (ec y₀)).2.2 := hy₀in.2.2.2.1
    rw [h0, zero_div] at h1
    exact h1
  set ρ₃ : ℝ := if (A (ec y₀)).2.2 = 0 then 1 else |(A (ec y₀)).2.2| with hρ₃
  have hρ₃pos : 0 < ρ₃ := by
    rw [hρ₃]
    split_ifs with h0
    · exact one_pos
    · exact abs_pos.mpr h0
  set ρ : ℝ := min (min ρA ρB) ρ₃
  have hρpos : 0 < ρ := lt_min (lt_min hρA hρB) hρ₃pos
  have hAc : Continuous A := A.toAffineMap.continuous_of_finiteDimensional
  set O : Set M := ec.source ∩ ⇑ec ⁻¹' (⇑A ⁻¹' ball (A (ec y₀)) ρ) ∩ O₀
  have hOo : IsOpen O := (ec.isOpen_inter_preimage (isOpen_ball.preimage hAc)).inter hO₀
  have hy₀O : y₀ ∈ O :=
    ⟨⟨hy₀s, Set.mem_preimage.mpr (Set.mem_preimage.mpr (mem_ball_self hρpos))⟩, hy₀O₀⟩
  set A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ :=
    A.trans (AffineEquiv.constVAdd ℝ (ℝ × ℝ × ℝ) (-(A (ec y₀)))) with hA'def
  have hA'app : ∀ z, A' z = A z - A (ec y₀) := by
    intro z
    rw [hA'def, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
      neg_add_eq_sub]
  have hOpos : ∀ z ∈ O, tlo = 0 → (A (ec y₀)).2.2 ≠ 0 → 0 < (A (ec z)).2.2 := by
    intro z hz h0 hne
    have hd : dist (A (ec z)) (A (ec y₀)) < ρ := hz.1.2
    have h1 : |(A (ec z)).2.2 - (A (ec y₀)).2.2| < |(A (ec y₀)).2.2| := by
      have h2 : dist (A (ec z)).2.2 (A (ec y₀)).2.2 ≤ dist (A (ec z)) (A (ec y₀)) := by
        rw [Prod.dist_eq (x := A (ec z)), Prod.dist_eq (x := (A (ec z)).2)]
        exact (le_max_right _ _).trans (le_max_right _ _)
      rw [Real.dist_eq] at h2
      have h3 : ρ ≤ |(A (ec y₀)).2.2| := by
        have h5 : ρ₃ = |(A (ec y₀)).2.2| := by rw [hρ₃, ite_eq_right hne]
        rw [← h5]
        exact min_le_right _ _
      linarith
    have h4 : 0 < (A (ec y₀)).2.2 := lt_of_le_of_ne (ht₀0 h0) (Ne.symm hne)
    rw [abs_of_pos h4] at h1
    have := (abs_lt.mp h1).1
    linarith
  obtain ⟨r₁, tlo₁, a₁, b₁, hr₁, hB₁, hsubO⟩ :=
    IsStableCrossingBlock.exists_kink_recentre (ec' := ec) (ℓ' := ℓ) (A' := A') (α₁ := 0)
      (β₁ := 0) (κ := 0) h hBd hy₀ hy₀in (by norm_num) hOo hy₀O (fun z hz => ⟨hz.1.1, hz.1.1⟩)
      hOpos (by rw [hA'app, sub_self]) (fun z _ _ => by
        rw [hA'app]
        simp only [kinkOffset, kinkHeight, zero_mul, add_zero]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring)
      (fun h0 ht0 => by
        have hAℓ : ∀ z, (A z).2.2 = ℓ z := by
          rcases hside with ⟨ht', -⟩ | ⟨-, hz, -⟩
          · exfalso
            linarith
          · exact hz
        refine ⟨fun z => ?_, fun z _ => ?_⟩
        · rw [hA'app, Prod.snd_sub, Prod.snd_sub, ht0, sub_zero, hAℓ]
        · rw [hA'app, Prod.snd_sub, Prod.snd_sub, ht0, sub_zero])
  have hloc : ∀ x, f x ∈ chartBlock ec A' r₁ tlo₁ → dist (A (ec (f x))) (A (ec y₀)) < ρ :=
    fun x hx => (hsubO hx).1.2
  have hdistA : ∀ x, dist (A (ec (f x))) (A (ec y₀)) < ρ →
      dist (blockSheetProjA ec A f x) (blockSheetProjA ec A f xA) < ρA := by
    intro x hx
    have h1 : dist (blockSheetProjA ec A f x) (blockSheetProjA ec A f xA) ≤
        dist (A (ec (f x))) (A (ec y₀)) := by
      change dist ((A (ec (f x))).2.1, (A (ec (f x))).2.2)
        ((A (ec (f xA))).2.1, (A (ec (f xA))).2.2) ≤ _
      rw [hfxA', Prod.mk.eta, Prod.mk.eta, Prod.dist_eq (x := A (ec (f x)))]
      exact le_max_right _ _
    exact h1.trans_lt (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hdistB : ∀ x, dist (A (ec (f x))) (A (ec y₀)) < ρ →
      dist (blockSheetProjB ec A f x) (blockSheetProjB ec A f xB) < ρB := by
    intro x hx
    have h1 : dist (blockSheetProjB ec A f x) (blockSheetProjB ec A f xB) ≤
        dist (A (ec (f x))) (A (ec y₀)) := by
      change dist ((A (ec (f x))).1, (A (ec (f x))).2.2)
        ((A (ec (f xB))).1, (A (ec (f xB))).2.2) ≤ _
      rw [hfxB', Prod.dist_eq, Prod.dist_eq (x := A (ec (f x))),
        Prod.dist_eq (x := (A (ec (f x))).2)]
      exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
    exact h1.trans_lt (hx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨A', r₁, tlo₁, a₁, b₁, hr₁, hA'app, fun z hz => (hsubO hz).2, hB₁, ?_, ?_⟩
  · rcases hGA with hGA | hGA
    · exact Or.inl fun x hx => hGA (hρA' x hx.1 (hdistA x (hloc x hx.2)))
    · exact Or.inr fun x hx hxK =>
        Set.disjoint_left.mp hGA (hρA' x hx.1 (hdistA x (hloc x hx.2))) hxK
  · rcases hGB with hGB | hGB
    · exact Or.inl fun x hx => hGB (hρB' x hx.1 (hdistB x (hloc x hx.2)))
    · exact Or.inr fun x hx hxK =>
        Set.disjoint_left.mp hGB (hρB' x hx.1 (hdistB x (hloc x hx.2))) hxK

theorem IsStableCrossingBlock.exists_regional_perturbation_subset [T2Space M]
    {f : EuclideanSpace ℝ (Fin 2) → M} {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hBd : ∀ z ∈ ec.source, z ∈ BdM ↔ ℓ (ec z) = 0) {y₀ : M}
    (hy₀ : y₀ ∈ doublePointSet f S) (hy₀in : y₀ ∈ innerChartBlock ec A r tlo)
    {Ω Kc : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hKc : IsClosed Kc)
    (hKcΩ : Kc ⊆ Ω) {O₀ : Set M} (hO₀ : IsOpen O₀) (hy₀O₀ : y₀ ∈ O₀) :
    ∃ (A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r' tlo' : ℝ) (O : Set M),
      (∀ z, A' z = A z - A (ec y₀)) ∧ 0 < r' ∧ chartBlock ec A' r' tlo' ⊆ O₀ ∧
      ((tlo' = -r' ∧ Disjoint (chartBlock ec A' r' tlo') BdM) ∨
        (tlo' = 0 ∧ ∀ z, (A' z).2.2 = ℓ z)) ∧ IsOpen O ∧
      y₀ ∈ O ∧ O ⊆ ec.source ∧ (∀ z ∈ O, 0 ≤ ℓ (ec z) → z ∈ innerChartBlock ec A' r' tlo') ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ lam₀ : ℝ, 0 < lam₀ ∧
        ∀ (g : EuclideanSpace ℝ (Fin 2) → M)
          (δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (lam : NNReal),
          (lam : ℝ) ≤ lam₀ → IsPiecewiseAffineOn δ univ → LipschitzWith lam δ →
          (∀ x ∈ S, g x ∈ ec.source → f x ∈ ec.source ∧ ‖ec (g x) - ec (f x)‖ ≤ ε₀) →
          (∀ x ∈ S, f x ∈ ec.source → 0 ≤ ℓ (ec (f x))) →
          (∀ x ∈ S, x ∈ Ω → g x ∈ ec.source ∧ ec (g x) = ec (f x) + δ x) →
          (∀ x ∈ S, x ∉ Kc → g x = f x) →
          (∀ x ∈ S, g x ∈ ec.source →
            0 ≤ ℓ (ec (g x)) ∧ (x ∈ frontier S ↔ ℓ (ec (g x)) = 0)) →
          ∃ (SA' SB' : Set (EuclideanSpace ℝ (Fin 2))) (a' b' : ℝ × ℝ → ℝ) (La' Lb' : ℝ),
            IsStableCrossingBlock g S ec ℓ BdM A' r' tlo' SA' SB' a' b' La' Lb' (η / 2) := by
  obtain ⟨hr, -, -, -, -, -, -, hside, hpre, -, -, -, -, -, -, -, -, -, -, -⟩ := id h
  have htlo : tlo = -r ∨ tlo = 0 := hside.imp (fun h => h.1) (fun h => h.1)
  have htle : tlo ≤ 0 := by rcases htlo with ht | ht <;> linarith
  have hy₀s : y₀ ∈ ec.source := (chartBlock_mono_of_half ec A hr.le htle hy₀in).1
  obtain ⟨A', r₁, tlo₁, a₁, b₁, hr₁, hA'app, hsub₁, hB₁, hlocA, hlocB⟩ :=
    h.exists_recentre_localized_subset hBd hy₀ hy₀in hΩ hKc hKcΩ hO₀ hy₀O₀
  have hA'0 : A' (ec y₀) = 0 := by rw [hA'app, sub_self]
  obtain ⟨r', hr', hr'le, hinner, ε₀, hε₀, lam₀, hlam₀, hmain⟩ :=
    hB₁.exists_perturbation hy₀ hy₀s hA'0
  have hAℓ : tlo₁ = 0 → ∀ z, (A' z).2.2 = ℓ z := by
    intro h0
    obtain ⟨hr₁', -, -, -, -, -, -, hside₁, -⟩ := hB₁
    rcases hside₁ with ⟨ht, -⟩ | ⟨-, hz, -⟩
    · exfalso
      linarith
    · exact hz
  have hside₁ : (tlo₁ = -r₁ ∧ Disjoint (chartBlock ec A' r₁ tlo₁) BdM) ∨ tlo₁ = 0 := by
    obtain ⟨-, -, -, -, -, -, -, hs, -⟩ := hB₁
    exact hs.imp id fun h => h.1
  have he : r₁ * (r' / r₁) = r' := by field_simp
  have hle : tlo₁ ≤ tlo₁ * (r' / r₁) := by
    rcases hside₁ with ⟨ht, -⟩ | ht
    · rw [ht, neg_mul, he]
      linarith
    · rw [ht, zero_mul]
  have hbox : chartBlock ec A' r' (tlo₁ * (r' / r₁)) ⊆ chartBlock ec A' r₁ tlo₁ :=
    fun z hz => ⟨hz.1, blockBox_mono hr'le hle hz.2⟩
  have hside' : (tlo₁ * (r' / r₁) = -r' ∧
      Disjoint (chartBlock ec A' r' (tlo₁ * (r' / r₁))) BdM) ∨
      (tlo₁ * (r' / r₁) = 0 ∧ ∀ z, (A' z).2.2 = ℓ z) := by
    rcases hside₁ with ⟨ht, hdis⟩ | ht
    · exact Or.inl ⟨by rw [ht, neg_mul, he], hdis.mono_left hbox⟩
    · exact Or.inr ⟨by rw [ht, zero_mul], hAℓ ht⟩
  have hA'c : Continuous A' := A'.toAffineMap.continuous_of_finiteDimensional
  have hSAS : ∀ x ∈ SA, x ∈ S := fun x hx => by
    have h1 : x ∈ S ∩ f ⁻¹' chartBlock ec A r tlo := by
      rw [hpre]
      exact Or.inl hx
    exact h1.1
  have hSBS : ∀ x ∈ SB, x ∈ S := fun x hx => by
    have h1 : x ∈ S ∩ f ⁻¹' chartBlock ec A r tlo := by
      rw [hpre]
      exact Or.inr hx
    exact h1.1
  refine ⟨A', r', tlo₁ * (r' / r₁), ec.source ∩ ⇑ec ⁻¹' (⇑A' ⁻¹' ball 0 (r' / 2)), hA'app, hr',
    hbox.trans hsub₁, hside', ec.isOpen_inter_preimage (isOpen_ball.preimage hA'c), ⟨hy₀s, ?_⟩,
    inter_subset_left, ?_,
    ε₀, hε₀, lam₀, hlam₀, ?_⟩
  · change A' (ec y₀) ∈ ball 0 (r' / 2)
    rw [hA'0]
    exact mem_ball_self (half_pos hr')
  · intro z hz hz0
    refine hinner z hz.1 (mem_ball_zero_iff.mp hz.2) fun h0 => ?_
    rw [hAℓ h0]
    exact hz0
  intro g δ lam hlam hδ hδL hclose hfC hgΩ hgK hg4
  have hsel : ∀ T₁ : Set (EuclideanSpace ℝ (Fin 2)),
      ((∀ x ∈ T₁, x ∈ Ω) ∨ ∀ x ∈ T₁, x ∉ Kc) → (∀ x ∈ T₁, x ∈ S ∧ f x ∈ ec.source) →
      ∃ δ₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
        IsPiecewiseAffineOn δ₁ univ ∧ LipschitzWith lam δ₁ ∧
          ∀ x ∈ T₁, g x ∈ ec.source ∧ ec (g x) = ec (f x) + δ₁ x := by
    intro T₁ hT₁ hT₁S
    rcases hT₁ with hΩ₁ | hK₁
    · exact ⟨δ, hδ, hδL, fun x hx => hgΩ x (hT₁S x hx).1 (hΩ₁ x hx)⟩
    · refine ⟨fun _ => 0, isPiecewiseAffineOn_of_affine
        (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 3)))
        isOpen_univ, (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 3))).weaken zero_le,
        fun x hx => ?_⟩
      rw [hgK x (hT₁S x hx).1 (hK₁ x hx), add_zero]
      exact ⟨(hT₁S x hx).2, rfl⟩
  obtain ⟨δA, hδA, hδAL, hGA⟩ := hsel _ hlocA fun x hx => ⟨hSAS x hx.1, hx.2.1⟩
  obtain ⟨δB, hδB, hδBL, hGB⟩ := hsel _ hlocB fun x hx => ⟨hSBS x hx.1, hx.2.1⟩
  obtain ⟨a', b', La', Lb', hblk⟩ := hmain g δA δB lam hlam hδA hδAL hδB hδBL
    (fun x hx hxN => hclose x hx hxN.1) (fun _ => hfC) hGA hGB
    (fun _ x hx => by
      rcases hx with hx | hx
      · exact hg4 x (hSAS x hx.1) (hGA x hx).1
      · exact hg4 x (hSBS x hx.1) (hGB x hx).1)
  exact ⟨_, _, a', b', La', Lb', hblk⟩

end Ambient

section ChartedAmbient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

theorem WallProductBlock.of_subset_ball [CompactSpace M] {f g : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb Eb' : ι → Set M} {BdM C : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)}
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ec ℓ Eb Eb') {i : ι}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo r' tlo' : ℝ}
    {SA SB SA' SB' : Set (EuclideanSpace ℝ (Fin 2))} {a b a' b' : ℝ × ℝ → ℝ}
    {La Lb η La' Lb' η' : ℝ} {y : M}
    (h : WallProductBlock f S (ec i) (ℓ i) BdM C Q ρ A r tlo SA SB a b La Lb η)
    (h' : IsStableCrossingBlock g S (ec i) (ℓ i) BdM A r' tlo' SA' SB' a' b' La' Lb' η')
    (hys : y ∈ (ec i).source) (hA0 : A (ec i y) = 0) (hyC : y ∈ C)
    (hball : chartBlock (ec i) A r' tlo' ⊆ (ec i).source ∩ ⇑(ec i) ⁻¹' (⇑A ⁻¹' ball 0 r)) :
    WallProductBlock g S (ec i) (ℓ i) BdM C Q ρ A r' tlo' SA' SB' a' b' La' Lb' η' := by
  classical
  obtain ⟨hstab, hskel, htype⟩ := h
  obtain ⟨hr', -, -, -, -, -, -, hside', -⟩ := id h'
  have hside'' : (tlo' = -r' ∧ Disjoint (chartBlock (ec i) A r' tlo') BdM) ∨
      (tlo' = 0 ∧ ∀ z, (A z).2.2 = ℓ i z) := hside'.imp id fun h => ⟨h.1, h.2.1⟩
  obtain ⟨hfull, hhalf, hsub⟩ :=
    hstab.chartBlock_subset_of_subset_ball (hsys.chartBd i) hr' hside'' hys hA0 hball
  have htl2 : tlo' = -r' ∨ tlo' = 0 := hside''.imp (fun h => h.1) fun h => h.1
  have hAc : Continuous A := A.toAffineMap.continuous_of_finiteDimensional
  set U : Set M := (ec i).source ∩ ⇑(ec i) ⁻¹' (⇑A ⁻¹' ball 0 r') with hUdef
  have hyU : y ∈ U := by
    refine ⟨hys, ?_⟩
    change A (ec i y) ∈ ball 0 r'
    rw [hA0]
    exact mem_ball_self hr'
  have hU : U ∈ 𝓝 y := ((ec i).isOpen_inter_preimage (isOpen_ball.preimage hAc)).mem_nhds hyU
  have hUsub : ∀ z ∈ U, (tlo' = 0 → 0 ≤ (A (ec i z)).2.2) → z ∈ chartBlock (ec i) A r' tlo' :=
    fun z hz hz0 => mem_chartBlock_of_norm_lt hz.1 (mem_ball_zero_iff.mp hz.2) htl2 hz0
  have hyB' : y ∈ chartBlock (ec i) A r' tlo' := hUsub y hyU fun _ => by
    rw [hA0]
    exact le_rfl
  refine ⟨h', hskel.mono_left hsub, ?_⟩
  rcases htype with ⟨c, hc, htl, hcsub⟩ | ⟨w, hw, cm, hcm, cp, hcp, htl, hne, hwm, hwp, hcov,
      -, -, hwalls, hzero, hsm, hsp⟩ | ⟨c, hc, w, hw, htl, hwc, hAℓ, hCsub, hne, hBdsub, hwalls⟩
  · exact Or.inl ⟨c, hc, hfull htl, hsub.trans hcsub⟩
  · have htl' := hfull htl
    have hyw : y ∈ wallSystemCell ρ w := (hzero y (hsub hyB')).mpr (by rw [hA0]; rfl)
    have hUB : U ⊆ chartBlock (ec i) A r' tlo' := fun z hz => hUsub z hz fun h0 => by
      exfalso
      rw [htl'] at h0
      linarith
    have hmeet : ∀ c ∈ wallSystemCells Q, w ⊆ c →
        (chartBlock (ec i) A r' tlo' ∩ wallSystemCellInt ρ c).Nonempty := by
      intro c hc hwc
      obtain ⟨z, hzU, hz⟩ := exists_mem_wallSystemCellInt_of_mem_nhds hsys.continuous
        hsys.injective hsys.rangeEq hc (convexHull_mono (Finset.coe_subset.2 hwc) hyw) hU
      exact ⟨z, hUB hzU, hz⟩
    exact Or.inr (Or.inl ⟨w, hw, cm, hcm, cp, hcp, htl', hne, hwm, hwp, hsub.trans hcov,
      hmeet cm hcm hwm, hmeet cp hcp hwp,
      fun w' hw' => (inter_subset_inter_left _ hsub).trans (hwalls w' hw'),
      fun x hx => hzero x (hsub hx), fun x hx => hsm x ⟨hsub hx.1, hx.2⟩,
      fun x hx => hsp x ⟨hsub hx.1, hx.2⟩⟩)
  · have htl' := hhalf htl
    have hcCf : c ∈ Cf := by
      obtain ⟨z₀, hz₀B, hz₀c⟩ := hne
      have hz₀C : z₀ ∈ C := by
        rw [hsys.chartC i z₀ hz₀B.1, ← hAℓ]
        have h3 : tlo ≤ (A (ec i z₀)).2.2 := hz₀B.2.2.2.1
        rw [htl] at h3
        exact h3
      rw [hsys.eqC] at hz₀C
      obtain ⟨c', hc', hz₀c'⟩ := mem_iUnion₂.mp hz₀C
      by_cases hcc : c = c'
      · rw [hcc]
        exact hc'
      · exact absurd hz₀c' (Set.disjoint_left.mp
          (disjoint_wallSystemCellInt_wallSystemCell hc (hsys.facesC hc') hcc) hz₀c)
    have hcC : wallSystemCell ρ c ⊆ C := by
      rw [hsys.eqC]
      exact subset_biUnion_of_mem (u := fun c => wallSystemCell ρ c) hcCf
    have hyc : y ∈ wallSystemCell ρ c := hCsub ⟨hsub hyB', hyC⟩
    have hne' : (chartBlock (ec i) A r' tlo' ∩ wallSystemCellInt ρ c).Nonempty := by
      obtain ⟨z, hzU, hz⟩ := exists_mem_wallSystemCellInt_of_mem_nhds hsys.continuous
        hsys.injective hsys.rangeEq hc hyc hU
      refine ⟨z, hUsub z hzU fun _ => ?_, hz⟩
      rw [hAℓ]
      exact (hsys.chartC i z hzU.1).mp (hcC (wallSystemCellInt_subset_wallSystemCell ρ c hz))
    exact Or.inr (Or.inr ⟨c, hc, w, hw, htl', hwc, hAℓ,
      (inter_subset_inter_left _ hsub).trans hCsub, hne',
      (inter_subset_inter_left _ hsub).trans hBdsub,
      fun w' hw' => (inter_subset_inter_left _ hsub).trans (hwalls w' hw')⟩)

end ChartedAmbient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/WallProductBlockPerturbation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/WallProductBlocksStableOnFixedSubdivision.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

theorem WallProductBlock.exists_persistent_wallProductBlock [CompactSpace M] [T2Space M]
    {f : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb Eb' : ι → Set M} {BdM C Kt : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ} {y : M}
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ec ℓ Eb Eb') {j i₀ : ι}
    (h : WallProductBlock f S (ec j) (ℓ j) BdM C Q ρ A r tlo SA SB a b La Lb η)
    (hE : chartBlock (ec j) A r tlo ⊆ Eb j) (hyd : y ∈ doublePointSet f S)
    (hy : y ∈ innerChartBlock (ec j) A r tlo) (hfC : MapsTo f S C)
    (hKt : IsClosed Kt) (hKtE : Kt ⊆ interior (Eb i₀))
    {Ω Kc : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hKc : IsClosed Kc)
    (hKcΩ : Kc ⊆ Ω) :
    ∃ (k : ι) (A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r' tlo' : ℝ) (O : Set M),
      IsOpen O ∧ y ∈ O ∧ O ⊆ (ec k).source ∧
      (∀ z ∈ O, 0 ≤ ℓ k (ec k z) → z ∈ innerChartBlock (ec k) A' r' tlo') ∧
      chartBlock (ec k) A' r' tlo' ⊆ Eb k ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ lam₀ : ℝ, 0 < lam₀ ∧
        ∀ (g : EuclideanSpace ℝ (Fin 2) → M)
          (δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (lam : NNReal),
          (lam : ℝ) ≤ lam₀ → IsPiecewiseAffineOn δ univ → LipschitzWith lam δ →
          (∀ x ∈ S, g x ∉ Kt ∨ f x ∉ Kt → g x = f x) →
          (∀ x ∈ S, g x ∈ (ec i₀).source →
            f x ∈ (ec i₀).source ∧ ‖ec i₀ (g x) - ec i₀ (f x)‖ ≤ ε₀) →
          (∀ x ∈ S, x ∈ Ω → g x ∈ (ec i₀).source ∧ ec i₀ (g x) = ec i₀ (f x) + δ x) →
          (∀ x ∈ S, x ∉ Kc → g x = f x) →
          (∀ x ∈ S, g x ∈ (ec i₀).source →
            0 ≤ ℓ i₀ (ec i₀ (g x)) ∧ (x ∈ frontier S ↔ ℓ i₀ (ec i₀ (g x)) = 0)) →
          ∃ (SA' SB' : Set (EuclideanSpace ℝ (Fin 2))) (a' b' : ℝ × ℝ → ℝ) (La' Lb' : ℝ),
            WallProductBlock g S (ec k) (ℓ k) BdM C Q ρ A' r' tlo' SA' SB' a' b' La' Lb'
              (η / 2) := by
  classical
  obtain ⟨hstab, -, -⟩ := id h
  obtain ⟨hr, hη, -, -, -, -, -, hside, -⟩ := id hstab
  have htle : tlo ≤ 0 := by
    rcases hside with ⟨ht, -⟩ | ⟨ht, -⟩
    · linarith
    · exact ht.le
  have hyB : y ∈ chartBlock (ec j) A r tlo := chartBlock_mono_of_half (ec j) A hr.le htle hy
  have hyC : y ∈ C := by
    obtain ⟨x, hx, -, -, -, hxy, -⟩ := hyd
    rw [← hxy]
    exact hfC hx
  by_cases hyK : y ∈ Kt
  · have hyE : y ∈ Eb i₀ := interior_subset (hKtE hyK)
    obtain ⟨AT, rT, tloT, SAT, SBT, aT, bT, hT, hAT0, hTN⟩ :=
      h.exists_wallProductBlock_at hsys hE hyd hy hyE isOpen_interior (hKtE hyK)
    have hys : y ∈ (ec i₀).source := hsys.layerSource i₀ (hsys.layerSubset i₀ hyE)
    obtain ⟨hTs, -, -⟩ := id hT
    obtain ⟨hrT, -, -, -, -, -, -, hsideT, -⟩ := id hTs
    have htT : tloT / 2 = -(rT / 2) ∨ tloT / 2 = 0 := by
      rcases hsideT with ⟨ht, -⟩ | ⟨ht, -⟩
      · left
        rw [ht, neg_div]
      · right
        rw [ht, zero_div]
    have hyinT : y ∈ innerChartBlock (ec i₀) AT rT tloT :=
      mem_chartBlock_of_norm_lt hys (by rw [hAT0, norm_zero]; exact half_pos hrT) htT
        fun _ => by rw [hAT0]; exact le_rfl
    have hAc : Continuous AT := AT.toAffineMap.continuous_of_finiteDimensional
    have hO₀ : IsOpen ((ec i₀).source ∩ ⇑(ec i₀) ⁻¹' (⇑AT ⁻¹' ball 0 rT)) :=
      (ec i₀).isOpen_inter_preimage (isOpen_ball.preimage hAc)
    have hyO₀ : y ∈ (ec i₀).source ∩ ⇑(ec i₀) ⁻¹' (⇑AT ⁻¹' ball 0 rT) := by
      refine ⟨hys, ?_⟩
      change AT (ec i₀ y) ∈ ball 0 rT
      rw [hAT0]
      exact mem_ball_self hrT
    obtain ⟨A', r', tlo', O, hA'app, hr', hsub', hside', hOo, hyO, hOs, hOin, ε₀, hε₀, lam₀,
      hlam₀, hmain⟩ :=
      hTs.exists_regional_perturbation_subset (hsys.chartBd i₀) hyd hyinT hΩ hKc hKcΩ hO₀ hyO₀
    have hA'eq : A' = AT := AffineEquiv.ext fun z => by rw [hA'app, hAT0, sub_zero]
    rw [hA'eq] at hsub' hside' hOin hmain
    obtain ⟨-, -, hsubT⟩ :=
      hTs.chartBlock_subset_of_subset_ball (hsys.chartBd i₀) hr' hside' hys hAT0 hsub'
    refine ⟨i₀, AT, r', tlo', O, hOo, hyO, hOs, hOin, hsubT.trans (hTN.trans interior_subset),
      ε₀, hε₀, lam₀, hlam₀, ?_⟩
    intro g δ lam hlam hδ hδL _ hclose hgΩ hgK hg4
    obtain ⟨SA', SB', a', b', La', Lb', hblk⟩ := hmain g δ lam hlam hδ hδL hclose
      (fun x hx hs => (hsys.chartC i₀ (f x) hs).mp (hfC hx)) hgΩ hgK hg4
    exact ⟨SA', SB', a', b', La', Lb', hT.of_subset_ball hsys hblk hys hAT0 hyC hsub'⟩
  · obtain ⟨N₀, hN₀o, hyN₀, hN₀B⟩ := hstab.exists_isOpen_mem_chartBlock (hsys.chartBd j) hy
    obtain ⟨AT, rT, tloT, SAT, SBT, aT, bT, hT, hAT0, hTN⟩ :=
      h.exists_wallProductBlock_at hsys hE hyd hy (hE hyB) (hKt.isOpen_compl.inter hN₀o)
        ⟨hyK, hyN₀⟩
    have hys : y ∈ (ec j).source := hyB.1
    obtain ⟨hTs, -, -⟩ := id hT
    obtain ⟨hrT, -, -, -, -, -, -, hsideT, -⟩ := id hTs
    have htT : tloT / 2 = -(rT / 2) ∨ tloT / 2 = 0 := by
      rcases hsideT with ⟨ht, -⟩ | ⟨ht, -⟩
      · left
        rw [ht, neg_div]
      · right
        rw [ht, zero_div]
    have hsubT : chartBlock (ec j) AT rT tloT ⊆ chartBlock (ec j) A r tlo := by
      intro z hz
      refine hN₀B z (hTN hz).2 fun hyBd => ?_
      obtain ⟨ht0, hAℓ⟩ := hTs.tlo_eq_zero_of_center_mem hys hAT0 hyBd
      rw [← hAℓ]
      have h3 : tloT ≤ (AT (ec j z)).2.2 := hz.2.2.2.1
      rw [ht0] at h3
      exact h3
    have hAc : Continuous AT := AT.toAffineMap.continuous_of_finiteDimensional
    refine ⟨j, AT, rT, tloT, (ec j).source ∩ ⇑(ec j) ⁻¹' (⇑AT ⁻¹' ball 0 (rT / 2)),
      (ec j).isOpen_inter_preimage (isOpen_ball.preimage hAc), ⟨hys, ?_⟩, inter_subset_left, ?_,
      hsubT.trans hE, 1, one_pos, 1, one_pos, ?_⟩
    · change AT (ec j y) ∈ ball 0 (rT / 2)
      rw [hAT0]
      exact mem_ball_self (half_pos hrT)
    · intro z hz hz0
      refine mem_chartBlock_of_norm_lt hz.1 (mem_ball_zero_iff.mp hz.2) htT
        fun h0 => ?_
      rcases hsideT with ⟨ht, -⟩ | ⟨-, hAℓ, -⟩
      · exfalso
        rw [ht] at h0
        linarith
      · rw [hAℓ]
        exact hz0
    · intro g _ _ _ _ _ hKeq _ _ _ _
      refine ⟨SAT, SBT, aT, bT, La, Lb, ?_, hT.2⟩
      refine (hTs.congr_of_eq fun x hx hx' => hKeq x hx ?_).of_le_margin (half_pos hη)
        (by linarith)
      rcases hx' with hx' | hx'
      · exact Or.inl (hTN hx').1
      · exact Or.inr (hTN hx').1

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem hasWallProductBlocks_of_finset {κ : Type*} {g : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb : ι → Set M} {BdM C Z N : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {η : ℝ} (hη : 0 < η)
    (hN : IsOpen N) (hZN : Z ⊆ N) (t : Finset κ) (k : κ → ι)
    (A : κ → (EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ)) (r tlo : κ → ℝ)
    (SA SB : κ → Set (EuclideanSpace ℝ (Fin 2))) (a b : κ → ℝ × ℝ → ℝ) (La Lb : κ → ℝ)
    (hcov : doublePointSet g S ∩ N ⊆ ⋃ p ∈ t, innerChartBlock (ec (k p)) (A p) (r p) (tlo p))
    (hE : ∀ p ∈ t, chartBlock (ec (k p)) (A p) (r p) (tlo p) ⊆ Eb (k p))
    (hblk : ∀ p ∈ t, WallProductBlock g S (ec (k p)) (ℓ (k p)) BdM C Q ρ (A p) (r p) (tlo p)
      (SA p) (SB p) (a p) (b p) (La p) (Lb p) η) :
    HasWallProductBlocks g S ec ℓ Eb BdM C Q ρ Z η := by
  let e := t.equivFin
  let p : Fin t.card → κ := fun i => (e.symm i : κ)
  refine ⟨hη, N, t.card, fun i => k (p i), fun i => A (p i), fun i => r (p i),
    fun i => tlo (p i), fun i => SA (p i), fun i => SB (p i), fun i => a (p i),
    fun i => b (p i), fun i => La (p i), fun i => Lb (p i), hN, hZN, ?_,
    fun i => hE (p i) (e.symm i).2, fun i => hblk (p i) (e.symm i).2⟩
  intro y hy
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp (hcov hy)
  refine mem_iUnion.mpr ⟨e ⟨q, hq⟩, ?_⟩
  have hpq : p (e ⟨q, hq⟩) = q := by simp [p]
  change y ∈ innerChartBlock (ec (k (p (e ⟨q, hq⟩)))) (A (p (e ⟨q, hq⟩)))
    (r (p (e ⟨q, hq⟩))) (tlo (p (e ⟨q, hq⟩)))
  rw [hpq]
  exact hyq

end Ambient

section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

theorem AdmissibleVertexMap.normal_simplicialMap_clauses {D : SingularTwoCell M}
    {BdM C V : Set M} (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C) {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} (hVs : V ⊆ ec.source)
    (hCchart : ∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x))
    (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)
    {Rc Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    (hsub : IsSubdivision R Rc)
    (hlinear : ∀ s ∈ R.faces, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      EqOn (fun x => ec (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (hadm : AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ) :
    (∀ x ∈ Rc.space, 0 ≤ ℓ (simplicialMap R φ x)) ∧
      ∀ x ∈ Rc.space, ℓ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space := by
  obtain ⟨-, hBvL, -, -, hBv0, hBvpos⟩ := hadm
  have hRsp : R.space = Rc.space := hsub.space_eq
  have hvR : ∀ v ∈ R.vertices, v ∈ Rc.space := fun v hv =>
    hRsp ▸ R.convexHull_subset_space hv (subset_convexHull ℝ _ (Finset.mem_singleton_self v))
  have hsrc : ∀ x ∈ Rc.space, D x ∈ ec.source := fun x hx => hVs (hRV hx)
  have hlin' : ∀ x ∈ Rc.space, simplicialMap R (fun v => ec (D v)) x = ec (D x) := fun x hx =>
    simplicialMap_eq_of_affine_faces R hlinear (hRsp ▸ hx)
  have hℓD : ∀ x ∈ Rc.space, (ℓ (ec (D x)) = 0 ↔ x ∈ Lc.space) := by
    intro x hx
    rw [← hBdchart (D x) (hsrc x hx), hLspace]
    constructor
    · intro hB
      have hmem : x ∈ D.domain ∩ ⇑D ⁻¹' BdM := ⟨hRdom hx, hB⟩
      rw [hproper] at hmem
      exact ⟨hx, hmem⟩
    · rintro ⟨-, hfr⟩
      have hmem : x ∈ D.domain ∩ ⇑D ⁻¹' BdM := by rw [hproper]; exact hfr
      exact hmem.2
  have hℓD0 : ∀ x ∈ Rc.space, 0 ≤ ℓ (ec (D x)) := fun x hx =>
    (hCchart (D x) (hsrc x hx)).mp (hmapC (hRdom hx))
  have hℓφ0 : ∀ v ∈ R.vertices, 0 ≤ ℓ (φ v) := by
    intro v hv
    by_cases hB : v ∈ Bv
    · exact (hBv0 v hv hB).ge
    · exact (hBvpos v hv hB).le
  have hℓeq : ∀ v ∈ R.vertices, (ℓ (φ v) = 0 ↔ ℓ (ec (D v)) = 0) := by
    intro v hv
    rw [hℓD v (hvR v hv), ← hBvL v hv]
    constructor
    · intro h0
      by_contra hB
      exact (hBvpos v hv hB).ne' h0
    · exact hBv0 v hv
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [linearMap_simplicialMap R φ ℓ x]
    exact simplicialMap_nonneg_of_nonneg_vertices R _ hℓφ0 (hRsp ▸ hx)
  · rw [linearMap_simplicialMap R φ ℓ x, simplicialMap_eq_zero_iff_of_eq_zero_on_vertices R
      (ℓ ∘ φ) (fun v => ℓ (ec (D v))) hℓφ0 (fun v hv => hℓD0 v (hvR v hv)) hℓeq (hRsp ▸ hx)]
    have e : simplicialMap R (fun v => ℓ (ec (D v))) x = ℓ (ec (D x)) := by
      have h1 := linearMap_simplicialMap R (fun v => ec (D v)) ℓ x
      rw [hlin' x hx] at h1
      exact h1.symm
    rw [e]
    exact hℓD x hx

open Classical in
theorem wallProductBlocks_stable_on_fixedSubdivision [CompactSpace M] (D : SingularTwoCell M)
    {BdM C Z W V Kt : Set M} {ι : Type}
    (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)}
    {η κ δ ε τ₀ : ℝ} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    (hfiber : ∀ y, (D.domain ∩ ⇑D ⁻¹' {y}).encard ≤ 2)
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C) (hZclosed : IsClosed Z)
    (hVopen : IsOpen V) (hVec : closure V ⊆ (ecf i₀).source) (hWV : closure W ⊆ V)
    (hVE : closure V ⊆ interior (Eb i₀))
    (Rc Lc Ac R T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω Nb : Set (EuclideanSpace ℝ (Fin 2))}
    (hRfin : Rc.faces.Finite) (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    (hΩ : IsOpen Ω) (hΩcover : D.domain ∩ ⇑D ⁻¹' closure W ⊆ Ω)
    (hΩR : D.domain ∩ Ω ⊆ Rc.space) (hNb : IsOpen Nb) (hNbfr : Rc.space \ Ω ⊆ Nb)
    (hNbA : Rc.space ∩ Nb ⊆ Ac.space)
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite)
    (hκ : 0 < κ) (hδ : 0 < δ) (hε : 0 < ε) (hτ₀ : 0 < τ₀)
    (hlinear : ∀ s ∈ R.faces,
      ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
        EqOn (fun x => ecf i₀ (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    (hcert : ∀ g : EuclideanSpace ℝ (Fin 2) → M, (∀ x ∈ D.domain, dist (g x) (D x) < δ) →
      StarInj T g → UniformInjectivityScale D.domain g κ ∧
        ∀ y, (D.domain ∩ g ⁻¹' {y}).encard ≤ 2)
    (hconv : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ecf i₀ (D x)) < ε → z ∈ ⇑(ecf i₀) '' V ∧ dist ((ecf i₀).symm z) (D x) < δ)
    (hactive : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ecf i₀ (D x)) < ε → (ecf i₀).symm z ∈ closure W → x ∈ Rc.space \ Ac.space)
    (hKcpt : IsCompact Kt) (hKV : Kt ⊆ V) (hDKt : ⇑D '' Rc.space ⊆ interior Kt)
    (hwp : HasWallProductBlocks (⇑D) D.domain ecf ℓf Eb BdM C Q ρ Z η) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ₀ ∧
      ∀ (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
        AdmissibleVertexMap D (ecf i₀) (ℓf i₀) Lc Ac R Bv φ τ →
        IsPiecewiseAffineOn (simplicialMap R φ) Rc.space →
        (∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ecf i₀ (D x)) < ε) →
        EqOn (simplicialMap R φ) (fun x => ecf i₀ (D x)) Ac.space →
        (∀ σ ∈ R.faces, (∃ v ∈ σ, v ∈ Ac.space) →
          Disjoint (simplicialMap R φ '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))))
            (⇑(ecf i₀) '' closure W)) →
        MapsTo (simplicialMap R φ) Rc.space (⇑(ecf i₀) '' V) →
        regionGluedMap D (ecf i₀) R φ Rc '' Rc.space ⊆ Kt →
        StarInj T (regionGluedMap D (ecf i₀) R φ Rc) →
        HasWallProductBlocks (regionGluedMap D (ecf i₀) R φ Rc) D.domain ecf ℓf Eb BdM C
          Q ρ Z (η / 2) := by
  classical
  let _ := hfiber
  let _ := hWV
  let _ := hRfin
  let _ := hΩcover
  let _ := hε
  let _ := hactive
  let _ := hVopen
  obtain ⟨hη, N, m, j, A, r, tlo, SA, SB, a, b, La, Lb, hNo, hZN, hcov, hEb, hblk⟩ := hwp
  obtain ⟨N', hN'o, hZN', hclN'⟩ := normal_exists_closure_subset hZclosed hNo hZN
  have : Finite R.faces := hRsfin.to_subtype
  have hRsp : R.space = Rc.space := hsub.space_eq
  have hRcomp : IsCompact Rc.space := hRsp ▸ (isPolyhedron_space R).isCompact
  have hKcΩ : closure (Rc.space \ Ac.space) ⊆ Ω :=
    closure_sdiff_subset_of_frontier_cover hRcomp.isClosed hNb hNbfr hNbA
  have hS : IsCompact D.domain := D.isPLBall_domain.isPolyhedron.isCompact
  have hVs : V ⊆ (ecf i₀).source := subset_closure.trans hVec
  have hsrc : ∀ x ∈ Rc.space, D x ∈ (ecf i₀).source := fun x hx => hVs (hRV hx)
  have hlin' : ∀ x ∈ Rc.space, simplicialMap R (fun v => ecf i₀ (D v)) x = ecf i₀ (D x) :=
    fun x hx => simplicialMap_eq_of_affine_faces R hlinear (hRsp ▸ hx)
  have hKtE : Kt ⊆ interior (Eb i₀) := hKV.trans (subset_closure.trans hVE)
  have hK₀ : IsCompact (doublePointSet (⇑D) D.domain ∩ closure N') :=
    (D.isCompact_doublePointSet hloc).inter_right isClosed_closure
  have hmem : ∀ y ∈ doublePointSet (⇑D) D.domain ∩ closure N',
      ∃ i, y ∈ innerChartBlock (ecf (j i)) (A i) (r i) (tlo i) :=
    fun y hy => mem_iUnion.mp (hcov ⟨hy.1, hclN' hy.2⟩)
  choose k A' r' tlo' O hOo hyO hOs hOin hOE ε₀ hε₀ lam₀ hlam₀ hmain using
    fun (y : M) (hy : y ∈ doublePointSet (⇑D) D.domain ∩ closure N') =>
      (hblk (Classical.choose (hmem y hy))).exists_persistent_wallProductBlock hsys
        (hEb _) hy.1 (Classical.choose_spec (hmem y hy)) hmapC hKcpt.isClosed hKtE hΩ
        isClosed_closure hKcΩ
  obtain ⟨t, ht⟩ := hK₀.elim_finite_subcover
    (fun p : ↥(doublePointSet (⇑D) D.domain ∩ closure N') => O p p.2)
    (fun p => hOo p p.2) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hyO y hy⟩)
  have hOu : IsOpen (⋃ p ∈ t, O p p.2) := isOpen_biUnion fun p _ => hOo p p.2
  obtain ⟨m₀, hm₀, hΦ⟩ :=
    exists_pos_doublePointSet_inter_subset hS D.continuousOn hκ isClosed_closure hOu ht
  obtain ⟨e₁, he₁, he₁le⟩ :=
    Finset.exists_pos_forall_le_of_pos t (fun p => ε₀ p p.2) fun p _ => hε₀ p p.2
  obtain ⟨e₂, he₂, he₂le⟩ :=
    Finset.exists_pos_forall_le_of_pos t (fun p => lam₀ p p.2) fun p _ => hlam₀ p p.2
  obtain ⟨Vs, Λ, hΛ, -, hdisp⟩ := exists_vertex_displacement_lipschitz R hRsfin
  have hK₁ : IsCompact (⇑(ecf i₀) '' (⇑D '' Rc.space)) :=
    (hRcomp.image_of_continuousOn (D.continuousOn.mono hRdom)).image_of_continuousOn
      ((ecf i₀).continuousOn.mono fun _ ⟨x, hx, hxy⟩ => hxy ▸ hsrc x hx)
  have hK₁t : ⇑(ecf i₀) '' (⇑D '' Rc.space) ⊆ (ecf i₀).target := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (ecf i₀).map_source (hsrc x hx)
  obtain ⟨τ₁, hτ₁, hτ₁'⟩ := OpenPartialHomeomorph.exists_pos_dist_symm_lt (ecf i₀) hK₁ hK₁t hm₀
  have hΛ1 : 0 < Λ + 1 := by linarith
  refine ⟨min (min τ₀ e₁) (min (e₂ / (Λ + 1)) τ₁),
    lt_min (lt_min hτ₀ he₁) (lt_min (div_pos he₂ hΛ1) hτ₁),
    (min_le_left _ _).trans (min_le_left _ _),
    fun Bv φ hadm _ hdistε hEqA _ hmaps hKimg hstar => ?_⟩
  set τ := min (min τ₀ e₁) (min (e₂ / (Λ + 1)) τ₁) with hτdef
  have hτe₁ : τ ≤ e₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hτe₂ : τ ≤ e₂ / (Λ + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hττ₁ : τ ≤ τ₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hclose : ∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ecf i₀ (D x)) < τ := by
    intro x hx
    rw [← hlin' x hx]
    exact dist_simplicialMap_lt_of_dist_vertices_lt R hadm.2.2.1 (hRsp ▸ hx)
  have hgRc : ∀ x ∈ Rc.space, regionGluedMap D (ecf i₀) R φ Rc x ∈ V ∧
      ecf i₀ (regionGluedMap D (ecf i₀) R φ Rc x) = simplicialMap R φ x := fun x hx =>
    regionGluedMap_chart_of_mem D (ecf i₀) hVs R Rc φ hmaps hx
  have hgout : ∀ x ∉ Rc.space, regionGluedMap D (ecf i₀) R φ Rc x = D x := fun x hx =>
    regionGluedMap_of_notMem D (ecf i₀) R Rc φ hx
  have hgδ : ∀ x ∈ D.domain, dist (regionGluedMap D (ecf i₀) R φ Rc x) (D x) < δ := by
    intro x _
    by_cases hxR : x ∈ Rc.space
    · rw [regionGluedMap_of_mem D (ecf i₀) R φ hxR]
      exact (hconv x hxR _ (hdistε x hxR)).2
    · rw [hgout x hxR, dist_self]
      exact hδ
  have huis := (hcert _ hgδ hstar).1
  have hgm : ∀ x ∈ D.domain, dist (regionGluedMap D (ecf i₀) R φ Rc x) (D x) < m₀ := by
    intro x _
    by_cases hxR : x ∈ Rc.space
    · have hk : ecf i₀ (D x) ∈ ⇑(ecf i₀) '' (⇑D '' Rc.space) :=
        mem_image_of_mem _ (mem_image_of_mem D hxR)
      have h1 := (hτ₁' _ hk _ ((hclose x hxR).trans_le hττ₁)).2
      rw [regionGluedMap_of_mem D (ecf i₀) R φ hxR]
      rwa [(ecf i₀).left_inv (hsrc x hxR)] at h1
    · rw [hgout x hxR, dist_self]
      exact hm₀
  have hDP := hΦ _ hgm huis
  obtain ⟨δφ, lam, hδpl, hδL, hlamΛ, hδeq⟩ := hdisp φ (fun v => ecf i₀ (D v)) τ hadm.2.2.1
  have hΛτ : Λ * τ ≤ e₂ := by
    have h2 : Λ * τ ≤ Λ * (e₂ / (Λ + 1)) := mul_le_mul_of_nonneg_left hτe₂ hΛ
    have h3 : Λ * (e₂ / (Λ + 1)) ≤ e₂ := by
      rw [mul_div_assoc', div_le_iff₀ hΛ1]
      nlinarith
    linarith
  have hlam : ∀ p ∈ t, (lam : ℝ) ≤ lam₀ p p.2 := fun p hp =>
    hlamΛ.trans (hΛτ.trans (he₂le p hp))
  have hgK : ∀ x ∈ D.domain, x ∉ closure (Rc.space \ Ac.space) →
      regionGluedMap D (ecf i₀) R φ Rc x = D x := by
    intro x _ hxK
    by_cases hxR : x ∈ Rc.space
    · have hxA : x ∈ Ac.space := by
        by_contra hxA
        exact hxK (subset_closure ⟨hxR, hxA⟩)
      have h1 : simplicialMap R φ x = ecf i₀ (D x) := hEqA hxA
      rw [regionGluedMap_of_mem D (ecf i₀) R φ hxR, h1, (ecf i₀).left_inv (hsrc x hxR)]
    · exact hgout x hxR
  have hgΩ : ∀ x ∈ D.domain, x ∈ Ω → regionGluedMap D (ecf i₀) R φ Rc x ∈ (ecf i₀).source ∧
      ecf i₀ (regionGluedMap D (ecf i₀) R φ Rc x) = ecf i₀ (D x) + δφ x := by
    intro x hxD hxΩ
    have hxR : x ∈ Rc.space := hΩR ⟨hxD, hxΩ⟩
    obtain ⟨hgV, hgeq⟩ := hgRc x hxR
    refine ⟨hVs hgV, ?_⟩
    rw [hgeq, hδeq x (hRsp ▸ hxR), hlin' x hxR, add_sub_cancel]
  have hG1 : ∀ x ∈ D.domain, regionGluedMap D (ecf i₀) R φ Rc x ∈ (ecf i₀).source →
      D x ∈ (ecf i₀).source ∧
        ‖ecf i₀ (regionGluedMap D (ecf i₀) R φ Rc x) - ecf i₀ (D x)‖ ≤ e₁ := by
    intro x _ hgs
    by_cases hxR : x ∈ Rc.space
    · refine ⟨hsrc x hxR, ?_⟩
      rw [(hgRc x hxR).2, ← dist_eq_norm]
      exact (hclose x hxR).le.trans hτe₁
    · rw [hgout x hxR] at hgs ⊢
      refine ⟨hgs, ?_⟩
      rw [sub_self, norm_zero]
      exact he₁.le
  obtain ⟨hℓ0, hℓL⟩ := hadm.normal_simplicialMap_clauses hproper hmapC hVs (hsys.chartC i₀)
    (hsys.chartBd i₀) hsub hlinear hRdom hRV hLspace
  have hg4 : ∀ x ∈ D.domain, regionGluedMap D (ecf i₀) R φ Rc x ∈ (ecf i₀).source →
      0 ≤ ℓf i₀ (ecf i₀ (regionGluedMap D (ecf i₀) R φ Rc x)) ∧
        (x ∈ frontier D.domain ↔ ℓf i₀ (ecf i₀ (regionGluedMap D (ecf i₀) R φ Rc x)) = 0) := by
    intro x hxD hgs
    by_cases hxR : x ∈ Rc.space
    · rw [(hgRc x hxR).2]
      refine ⟨hℓ0 x hxR, ?_⟩
      rw [hℓL x hxR, hLspace]
      exact ⟨fun h => ⟨hxR, h⟩, fun h => h.2⟩
    · rw [hgout x hxR] at hgs ⊢
      refine ⟨(hsys.chartC i₀ _ hgs).mp (hmapC hxD), ?_⟩
      rw [← hsys.chartBd i₀ _ hgs]
      constructor
      · intro hfr
        have hmem : x ∈ D.domain ∩ ⇑D ⁻¹' BdM := by
          rw [hproper]
          exact hfr
        exact hmem.2
      · intro hB
        have hmem : x ∈ D.domain ∩ ⇑D ⁻¹' BdM := ⟨hxD, hB⟩
        rw [hproper] at hmem
        exact hmem
  have hgKt : ∀ x ∈ D.domain, regionGluedMap D (ecf i₀) R φ Rc x ∉ Kt ∨ D x ∉ Kt →
      regionGluedMap D (ecf i₀) R φ Rc x = D x := by
    intro x _ hx
    by_cases hxR : x ∈ Rc.space
    · exfalso
      rcases hx with hx | hx
      · exact hx (hKimg (mem_image_of_mem _ hxR))
      · exact hx (interior_subset (hDKt (mem_image_of_mem D hxR)))
    · exact hgout x hxR
  have hgC : ∀ x ∈ D.domain, regionGluedMap D (ecf i₀) R φ Rc x ∈ C := by
    intro x hx
    by_cases hxR : x ∈ Rc.space
    · have hgs : regionGluedMap D (ecf i₀) R φ Rc x ∈ (ecf i₀).source := hVs (hgRc x hxR).1
      exact (hsys.chartC i₀ _ hgs).mpr (hg4 x hx hgs).1
    · rw [hgout x hxR]
      exact hmapC hx
  have hblocks : ∀ p ∈ t, ∃ (SA' SB' : Set (EuclideanSpace ℝ (Fin 2))) (a' b' : ℝ × ℝ → ℝ)
      (La' Lb' : ℝ), WallProductBlock (regionGluedMap D (ecf i₀) R φ Rc) D.domain
        (ecf (k p p.2)) (ℓf (k p p.2)) BdM C Q ρ (A' p p.2) (r' p p.2) (tlo' p p.2) SA' SB' a' b'
        La' Lb' (η / 2) := fun p hp =>
    hmain p p.2 _ δφ lam (hlam p hp) hδpl hδL hgKt
      (fun x hx hgs => ⟨(hG1 x hx hgs).1, (hG1 x hx hgs).2.trans (he₁le p hp)⟩) hgΩ hgK hg4
  choose! SA' SB' a' b' La' Lb' hblk' using hblocks
  refine hasWallProductBlocks_of_finset (half_pos hη) hN'o hZN' t (fun p => k p p.2)
    (fun p => A' p p.2) (fun p => r' p p.2) (fun p => tlo' p p.2) SA' SB' a' b' La' Lb' ?_
    (fun p _ => hOE p p.2) hblk'
  intro y hy
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (hDP ⟨hy.1, subset_closure hy.2⟩)
  refine mem_iUnion₂.mpr ⟨p, hp, hOin p p.2 y hyp ?_⟩
  obtain ⟨⟨x, hx, -, -, -, hgx, -⟩, -⟩ := hy
  have hys : y ∈ (ecf (k p p.2)).source := hOs p p.2 hyp
  rw [← hgx] at hys ⊢
  exact (hsys.chartC _ _ hys).mp (hgC x hx)

end MetricAmbient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/WallProductBlocksStableOnFixedSubdivision.lean ======
