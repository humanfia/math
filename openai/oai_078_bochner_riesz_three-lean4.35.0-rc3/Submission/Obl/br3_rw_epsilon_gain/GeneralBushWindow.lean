-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushWindow.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushPinMoments
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushTubeCount

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high

/-! Window tube counts from actual assigned-pin moments. -/

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.tubes_lower, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:214-260, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Lower count of the occupied tubes at a palette index** (`occupied_tubes_ge`): every pin
meets at least `r^(ε-s) / (98 K avg)` tubes (`pinTubes_ge_of_caps`, arcs at most `K avg`), so
`(r^(ε-s) / (98 K avg))² ≤ Cp · #tubes`. -/
theorem Config.tubes_lower_of_moment (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    {j : ℕ} (hj : j ≤ n) (hrw : 2 * r ≤ palScale r n j) (hw2 : 26 * palScale r n j ≤ 1 / 2)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) (Cp : ℝ)
    (hsecond : (∑ t ∈ S.image (fun q => tb j (cls q)),
      (((S.filter (fun q => tb j (cls q) = t)).image Prod.fst).card : ℝ) ^ 2) ≤
        Cp * ((S.image Prod.fst).card : ℝ) ^ 2) :
    (r ^ (ε - s) / (2 * (49 * (r ^ (-ε) * arcAvg (palScale r n j) S p₀)))) ^ 2 ≤
      Cp *
        (S.image (fun q => tb j (cls q))).card := by
  classical
  have hr := hC.fail.r_pos
  have hw : 0 < palScale r n j := by linarith
  obtain ⟨htbJ₁, htbJ₀, hJ₀4, hJ₁n, hJ₁sep, htbgeo⟩ := hC.tube_facts hj
  set M := r ^ (-ε) * arcAvg (palScale r n j) S p₀ with hM
  have hM0 : 0 ≤ M := by
    rw [hM]; unfold arcAvg
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (by positivity)
  have hgeo : ∀ q ∈ S, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r) := fun q hq =>
    (hC.label_facts hq).2.2.2.2.2.2
  have htb : ∀ q ∈ S, |inner ℝ ((cls q).1 - (tb j (cls q)).1) (tb j (cls q)).2| <
      9 * palScale r n j ∧ (dist (cls q).2 (tb j (cls q)).2 < palScale r n j ∨
        dist (cls q).2 (-(tb j (cls q)).2) < palScale r n j) := fun q hq =>
    htbgeo _ (hC.label_facts hq).2.2.2.1
  have harc : ∀ p ∈ S.image Prod.fst, ∀ e ∈ bushOf S p,
      ((arcNormals (palScale r n j) S p e).card : ℝ) ≤ M := by
    intro p _ e he
    have hpe : (p, e) ∈ S := by rw [← mem_bushOf]; exact he
    exact (hC.arc_avg_bounds hj hp₀ (p, e) hpe).1
  have hBpin : ∀ p ∈ S.image Prod.fst,
      r ^ (ε - s) / (2 * (49 * M)) ≤ ((pinTubes S cls (tb j) p).card : ℝ) := by
    intro p hp
    have h1 := pinTubes_ge_of_caps hr.le (by linarith) hw hM0 p hgeo htb (harc p hp)
    have h2 := hC.failS.D_card p hp
    by_cases hMpos : 0 < M
    · rw [div_le_iff₀ (by positivity)]
      linarith
    · have hM0' : M = 0 := le_antisymm (not_lt.mp hMpos) hM0
      rw [hM0', mul_zero, mul_zero, div_zero]
      exact Nat.cast_nonneg _
  have hB0 : 0 ≤ r ^ (ε - s) / (2 * (49 * M)) := by
    have : 0 ≤ r ^ (ε - s) := Real.rpow_nonneg hr.le _
    positivity
  apply bipartite_moment_count (S.image Prod.fst) (S.image (fun q => tb j (cls q)))
    (fun t => (S.filter (fun q => tb j (cls q) = t)).image Prod.fst)
    hC.failS.P_ne hB0 (fun _ _ => Finset.image_subset_image (Finset.filter_subset _ _))
    (fun p hp => ?_) hsecond
  simpa only [pinTubes_eq_degree] using hBpin p hp

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.tubes_upper, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowCounts.lean:146-212, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Upper count of the occupied tubes at a palette index** (`coarse_lines_count`): with the
two-ends radius `c` of `line_frostman` (`r^(-κ) c^(1-s) ≤ 1/2`), the occupied `palScale j`-tubes
satisfy `#tubes · (avg / (K² arcTubeConst))² ≤ quadConst · #lines`, where `avg` is the
average number of normals of a reference pin per occupied arc. -/
theorem Config.tubes_upper (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {j : ℕ} (hj : j ≤ n)
    (hrρ : 10 * r ≤ palScale r n j) (hρ2 : 142 * palScale r n j ≤ 1 / 2)
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {c : ℝ} (hrc : r ≤ c)
    (hcfar : r ^ (-κ) * c ^ (θ - s) ≤ 1 / 2) :
    ((S.image (fun q => tb j (cls q))).card : ℝ) *
        (arcAvg (palScale r n j) S p₀ / ((r ^ (-ε)) ^ 2 * arcTubeConst)) ^ 2 ≤
      quadConst r s ε (r ^ (-ε)) c * (S.image cls).card := by
  classical
  have hr := hC.fail.r_pos
  have hK : 0 < r ^ (-ε) := Real.rpow_pos_of_pos hr _
  have hc : 0 < c := lt_of_lt_of_le hr hrc
  obtain ⟨htbJ₁, htbJ₀, hJ₀4, hJ₁n, hJ₁sep, htbgeo⟩ := hC.tube_facts hj
  have hS : ∀ q ∈ S, q.1 ∈ S.image Prod.fst ∧ ‖q.2‖ = 1 := fun q hq =>
    ⟨Finset.mem_image_of_mem _ hq, (hC.label_facts hq).2.2.1⟩
  have hQ4 : ∀ p ∈ S.image Prod.fst, ‖p‖ ≤ 4 := fun p hp => hC.failS.P_norm p hp
  have harcmin : ∀ p ∈ S.image Prod.fst, ∀ e ∈ bushOf S p,
      arcAvg (palScale r n j) S p₀ ≤ r ^ (-ε) * (arcNormals (palScale r n j) S p e).card := by
    intro p _ e he
    have hpe : (p, e) ∈ S := by rw [← mem_bushOf]; exact he
    exact (hC.arc_avg_bounds hj hp₀ (p, e) hpe).2
  have hcls4 : ∀ q ∈ S, ‖(cls q).1‖ ≤ 4 := fun q hq => (hC.label_facts hq).2.2.2.2.1
  have hgeo : ∀ q ∈ S, |inner ℝ (q.1 - (cls q).1) (cls q).2| < 9 * r ∧
      (dist q.2 (cls q).2 < r ∨ dist q.2 (-(cls q).2) < r) := fun q hq =>
    (hC.label_facts hq).2.2.2.2.2.2
  have htb4 : ∀ q ∈ S, ‖(tb j (cls q)).1‖ ≤ 4 ∧ ‖(tb j (cls q)).2‖ = 1 := fun q hq =>
    hJ₁n _ (htbJ₁ _ (hC.label_facts hq).2.2.2.1)
  have htb : ∀ q ∈ S, |inner ℝ ((cls q).1 - (tb j (cls q)).1) (tb j (cls q)).2| <
      9 * palScale r n j ∧ (dist (cls q).2 (tb j (cls q)).2 < palScale r n j ∨
        dist (cls q).2 (-(tb j (cls q)).2) < palScale r n j) := fun q hq =>
    htbgeo _ (hC.label_facts hq).2.2.2.1
  have hsep : ∀ x ∈ S.image (fun a => tb j (cls a)), ∀ y ∈ S.image (fun a => tb j (cls a)),
      x ≠ y → StripSep (palScale r n j) x y := by
    intro x hx y hy hxy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hy
    exact hJ₁sep _ (htbJ₁ _ (hC.label_facts hq).2.2.2.1) _ (htbJ₁ _ (hC.label_facts hq').2.2.2.1) hxy
  have hlow : ∀ q ∈ S, arcAvg (palScale r n j) S p₀ / ((r ^ (-ε)) ^ 2 * arcTubeConst) ≤
      ((S.filter (fun a => a.1 = q.1 ∧ tb j (cls a) = tb j (cls q))).card : ℝ) :=
    fun q hq => pin_tube_labels_ge hr hrρ hρ2 hK hS hQ4 harcmin hcls4 hgeo htb4 htb hsep
      (hC.bal_pin_tube j hj) hq
  have hcls1D : ∀ q ∈ D, ‖(cls q).2‖ = 1 := fun q hq =>
    (hC.fail.D_mem _ (hC.lines_sub (hC.cls_mem q hq))).2
  have hfar : ∀ q ∈ S, 2 * ((((S.filter (fun q' => cls q' = cls q)).filter
      (fun q' => dist q'.1 q.1 < c)).card : ℝ)) ≤ (S.filter (fun q' => cls q' = cls q)).card := by
    intro q hq
    have h1 := hC.line_frostman q hq c hrc
    have h0 : (0 : ℝ) ≤ (S.filter (fun q' => cls q' = cls q)).card := Nat.cast_nonneg _
    nlinarith
  have hquad : ∀ q₀ ∈ S,
      ((S.filter (fun q => q.1 = q₀.1 ∧ tb j (cls q) = tb j (cls q₀))).card : ℝ) ^ 2 ≤
        quadConst r s ε (r ^ (-ε)) c *
          ((S.filter (fun q => tb j (cls q) = tb j (cls q₀))).image cls).card := by
    intro q₀ hq₀
    have := tube_quadratic_of_fail (tb := tb j) hC.fail hs0 hs1 hc hK hcls1D hC.cls_geo hC.sub
      (hC.bal_pin_tube j hj) hC.bal_cls hfar hq₀
    unfold quadConst
    exact this
  have hm0 : 0 ≤ arcAvg (palScale r n j) S p₀ / ((r ^ (-ε)) ^ 2 * arcTubeConst) := by
    unfold arcAvg
    have : 0 < arcTubeConst := by rw [arcTubeConst]; norm_num
    positivity
  exact coarse_lines_count hm0 (quadConst_nonneg hr hK.le hc) hlow hquad

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.winConst, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:105-108, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The window constant: everything but the arc-average ratio. -/
noncomputable def windowConstant (r s ε K c Cp L : ℝ) : ℝ :=
  nearTubeConst ^ 3 * K ^ 4 * quadConst r s ε K c * Cp *
    (K ^ 2 * arcTubeConst) ^ 2 * (2 * (49 * K)) ^ 2 * L / (r ^ (ε - s)) ^ 2

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush

-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_high.High.HighConfig.window_square_le, obligation o214, Submission/Obl/wz_furstenberg_katz_tao_high/High/WindowLineFrostman.lean:110-241, lib da2150fe199f.
namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush
variable {θ : ℝ}
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
variable {r s ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2} {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)} {tb : ℕ → E2 × E2 → E2 × E2}
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- **Chart squares of a window tube at a third palette index `i`.** -/
theorem Config.window_square_le_of_moment (hC : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {a h i : ℕ} (ha : a ≤ n) (hh : h ≤ n) (hi : i ≤ n)
    (hδw : palScale r n a ≤ palScale r n i) (hw67 : 67 * palScale r n i ≤ 1 / 2)
    (hrw : 2 * r ≤ palScale r n i)
    (hδρ : 2 * palScale r n a ≤ palScale r n h) (hrρ : 10 * r ≤ palScale r n h)
    (hρ142 : 142 * palScale r n h ≤ 1 / 2)
    (hbal2 : Balanced S (fun q => tb h (tb a (cls q))) (r ^ (-ε)))
    {T : E2 × E2} (hT : T ∈ S.image (fun q => tb h (tb a (cls q))))
    {p₀ : E2} (hp₀ : p₀ ∈ S.image Prod.fst) {c : ℝ} (hrc : r ≤ c)
    (hcfar : r ^ (-κ) * c ^ (θ - s) ≤ 1 / 2) (Cp : ℝ) (hCp0 : 0 ≤ Cp)
    (hsecond : (∑ t ∈ S.image (fun q => tb i (cls q)),
      (((S.filter (fun q => tb i (cls q) = t)).image Prod.fst).card : ℝ) ^ 2) ≤
        Cp * ((S.image Prod.fst).card : ℝ) ^ 2)
    {v : Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Plane} (hv : ‖v‖ = 1) {cT aT lam ρ' : ℝ} (hlam : 0 < lam) (hρ' : 0 < ρ')
    (hWw : 5 * lam * ρ' ≤ palScale r n i)
    (hJt : ∀ j ∈ windowLines S cls tb a h T,
      ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)|) (x y : ℝ) :
    (((windowLines S cls tb a h T).filter (fun j => |(tubeLine v cT aT lam j).1 - x| ≤ ρ' ∧
        |(tubeLine v cT aT lam j).2 - y| ≤ ρ')).card : ℝ) ≤
      windowConstant r s ε (r ^ (-ε)) c Cp (S.image cls).card *
        (arcAvg (palScale r n i) S p₀ / arcAvg (palScale r n h) S p₀) ^ 2 *
          (windowLines S cls tb a h T).card := by
  classical
  have hr := hC.fail.r_pos
  set K := r ^ (-ε) with hKdef
  have hK : 0 < K := Real.rpow_pos_of_pos hr _
  have hpal : ∀ j : ℕ, 0 < palScale r n j := fun j =>
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr _) _
  set δ := palScale r n a with hδdef
  set ρ := palScale r n h with hρdef
  set w := palScale r n i with hwdef
  have hδ : 0 < δ := hpal a
  obtain ⟨htbJ₁a, htbJ₀a, hJ₀4, hJ₁na, hJ₁sepa, htbgeoa⟩ := hC.tube_facts ha
  obtain ⟨htbJ₁h, htbJ₀h, -, hJ₁nh, hJ₁seph, htbgeoh⟩ := hC.tube_facts hh
  obtain ⟨htbJ₁i, htbJ₀i, -, hJ₁ni, hJ₁sepi, htbgeoi⟩ := hC.tube_facts hi
  have hcls : ∀ q ∈ S, cls q ∈ J₀ := fun q hq => (hC.label_facts hq).2.2.2.1
  obtain ⟨qT, hqTS, hqTT⟩ := Finset.mem_image.mp hT
  -- label counts of the `δ`-tubes
  set La : ℝ := ((S.filter (fun q' => tb a (cls q') = tb a (cls qT))).card : ℝ) with hLa
  have hLapos : 0 < La := by
    have hmem : qT ∈ S.filter (fun q' => tb a (cls q') = tb a (cls qT)) :=
      Finset.mem_filter.mpr ⟨hqTS, rfl⟩
    rw [hLa]; exact_mod_cast Finset.card_pos.mpr ⟨qT, hmem⟩
  have hbalA := hC.bal_tube a ha
  have hfibA : ∀ q ∈ S, leafFiber S (fun q => tb a (cls q)) q =
      S.filter (fun q' => tb a (cls q') = tb a (cls q)) := by
    intro q _; ext x; simp [leafFiber]
  have hLminA' : ∀ q ∈ S, La / K ≤ ((S.filter (fun q' => tb a (cls q') = tb a (cls q))).card : ℝ) := by
    intro q hq
    have := hbalA qT hqTS q hq
    rw [hfibA qT hqTS, hfibA q hq] at this
    rw [div_le_iff₀ hK]; linarith
  have hLmaxA' : ∀ q ∈ S, ((S.filter (fun q' => tb a (cls q') = tb a (cls q))).card : ℝ) ≤ K * La := by
    intro q hq
    have := hbalA q hq qT hqTS
    rw [hfibA qT hqTS, hfibA q hq] at this
    exact this
  -- label counts of the `w`-tubes
  set nS : ℝ := (S.card : ℝ) with hnS
  set tI : ℝ := ((S.image (fun q => tb i (cls q))).card : ℝ) with htI
  have htIpos : 0 < tI := by
    rw [htI]; exact_mod_cast Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hqTS⟩
  have hLmaxI' : ∀ k' ∈ J₁ i, ((S.filter (fun q => tb i (cls q) = k')).card : ℝ) ≤ K * nS / tI := by
    intro k' _
    by_cases hk : ∃ q ∈ S, tb i (cls q) = k'
    · obtain ⟨q, hq, rfl⟩ := hk
      have hf := fiber_le_of_balanced (hC.bal_tube i hi) hq
      rw [le_div_iff₀ htIpos]
      exact hf
    · push Not at hk
      have : S.filter (fun q => tb i (cls q) = k') = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact hk q
      rw [this, Finset.card_empty, Nat.cast_zero]
      positivity
  -- the square count (`coarse_square_count` with the composed outer map)
  have hJt' : ∀ j ∈ (S.filter (fun q => tb h (tb a (cls q)) = T)).image (fun q => tb a (cls q)),
      ‖j.2‖ = 1 ∧ ‖j.1‖ ≤ 4 ∧ 1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp v)| := hJt
  have hsq := coarse_square_count (S := S) (J₀ := J₀) (J₁ := J₁ i) (cls := cls) (tbA := tb a)
    (tbI := tb i) (tbH := fun ℓ => tb h (tb a ℓ)) (T := T) (c := x) (a := y) (cT := cT) (aT := aT)
    hv hlam hρ' hδ hδw hw67 hWw (by positivity) (by positivity)
    hcls hJ₀4 htbJ₀a htbgeoa htbJ₁i htbgeoi hJ₁ni hJ₁sepi hLminA' hLmaxA' hLmaxI' hJt'
  -- `L_T`: the labels of `T`, against all labels (composed balance)
  set LT : ℝ := ((S.filter (fun q => tb h (tb a (cls q)) = T)).card : ℝ) with hLT
  have hLTpos : 0 < LT := by
    rw [hLT]; exact_mod_cast Finset.card_pos.mpr ⟨qT, Finset.mem_filter.mpr ⟨hqTS, hqTT⟩⟩
  set tC : ℝ := ((S.image (fun q => tb h (tb a (cls q)))).card : ℝ) with htC
  have h2 : nS ≤ K * tC * LT := by
    have := fiber_ge_of_balanced hbal2 hqTS
    rw [hqTT] at this
    exact this
  set tH : ℝ := ((S.image (fun q => tb h (cls q))).card : ℝ) with htH
  have h3 : tC ≤ nearTubeConst * tH :=
    composed_tubes_le hδ hδρ (by linarith) hcls hJ₀4 htbJ₀a htbgeoa htbJ₁h htbgeoh hJ₁nh hJ₁seph
  have h4 := hC.tubes_upper hs0 hs1 hh hrρ hρ142 hp₀ hrc hcfar
  have h5 := hC.tubes_lower_of_moment hi hrw (by linarith) hp₀ Cp hsecond
  -- arc averages are positive
  have havg : ∀ j : ℕ, 0 < arcAvg (palScale r n j) S p₀ := by
    intro j
    obtain ⟨q₀, hq₀S, hq₀p⟩ := Finset.mem_image.mp hp₀
    have hne : (bushOf S p₀).Nonempty := ⟨q₀.2, by rw [mem_bushOf, ← hq₀p]; exact hq₀S⟩
    unfold arcAvg
    have h1 : (0 : ℝ) < (bushOf S p₀).card := by exact_mod_cast Finset.card_pos.mpr hne
    have h2 : (0 : ℝ) < ((bushOf S p₀).image (arcOf (palScale r n j))).card := by
      exact_mod_cast Finset.card_pos.mpr (hne.image _)
    positivity
  have hR : 0 < r ^ (ε - s) := Real.rpow_pos_of_pos hr _
  have haTC : 0 < arcTubeConst := by rw [arcTubeConst]; norm_num
  have hCp : 0 ≤ Cp := hCp0
  have hfinal := window_algebra (A := (((windowLines S cls tb a h T).filter (fun j =>
      |(tubeLine v cT aT lam j).1 - x| ≤ ρ' ∧ |(tubeLine v cT aT lam j).2 - y| ≤ ρ')).card : ℝ))
    (LT := LT) (La := La) (nS := nS) (tI := tI) (tH := tH) (tC := tC)
    (Jc := ((windowLines S cls tb a h T).card : ℝ))
    (avgI := arcAvg w S p₀) (avgH := arcAvg ρ S p₀) (L := ((S.image cls).card : ℝ)) (K := K)
    (Cn := nearTubeConst) (Cq := quadConst r s ε K c)
    (Cp := Cp) (aTC := arcTubeConst)
    (R := r ^ (ε - s)) hLapos hLTpos htIpos (havg h) (havg i) hK nearTubeConst_pos.le hR haTC hCp
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsq h2 h3 h4 h5
  unfold windowConstant
  exact hfinal

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
