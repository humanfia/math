import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSheetEquation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskLevelSign
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.NeatDiskAtlas
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SheetTransversality
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.NeatPolyhedralPair

open Set Function Filter Metric Topology Geometry LeanEval.KnotTheory
open scoped ContDiff Topology NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- The local neat charts of a topologically parametrized closed disk and
the ambient boundary level suffice for simultaneous regular defining equations. -/
theorem defining_pair_of_neat_disk {d : ↥(closedBall (0:ℂ) 1) → R3}
    (cd : Continuous d) (inj : Injective d) {ρ : R3 → ℝ} (sρ : ContDiff ℝ ∞ ρ)
    (reg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) (rim : ∀ z, ρ (d z) = 0 ↔ ‖z.val‖ = 1)
    (charts : NeatDiskCharts d ρ) :
    ∃ p : R3 → ℂ, NeatDefiningPair (range d) (d '' {z | ‖z.val‖ = 1}) p := by
  obtain ⟨a,sign,side⟩ := signed_disk_level (ρ ∘ d) (sρ.continuous.comp cd) rim
  have an : a ≠ 0 := sign.elim (fun h => h ▸ one_ne_zero) (fun h => h ▸ neg_ne_zero.mpr one_ne_zero)
  let R (y : R3) := a * ρ y
  have sR : ContDiff ℝ ∞ R := contDiff_const.mul sρ
  have zR (y) : R y = 0 ↔ ρ y = 0 := by simp [R,an]
  have rR {x : R3} (zx : R x = 0) : fderiv ℝ R x ≠ 0 := by
    have eq : fderiv ℝ R x = a • fderiv ℝ ρ x := (((sρ.differentiable (by simp)) x).hasFDerivAt.const_smul a).fderiv
    rw [eq]
    exact smul_ne_zero an (reg x ((zR x).mp zx))
  let B := d '' {z | ‖z.val‖ = 1}
  have isRim (y : R3) : y ∈ B ↔ y ∈ range d ∧ R y = 0 := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨mem_range_self z,(zR _).mpr ((rim z).mpr hz)⟩
    · rintro ⟨⟨z,rfl⟩,hz⟩
      exact ⟨z,(rim z).mp ((zR _).mp hz),rfl⟩
  obtain ⟨g,sg,g0,gr⟩ := regular_equation_of_disk_charts cd inj (by
    rintro x ⟨z,rfl⟩
    obtain ⟨D,hx,_⟩ := charts.sheet z
    exact ⟨D,hx⟩)
  let p (y : R3) : ℂ := ⟨g y,R y⟩
  have atRim (x : R3) (xb : x ∈ B) : Surjective (fderiv ℝ p x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ range d ↔ g y = 0 ∧ R y ≤ 0 := by
    obtain ⟨z,hz,rfl⟩ := xb
    have xs := mem_range_self (f := d) z
    obtain ⟨D,hx,_,hr⟩ := charts.sheet z
    obtain ⟨half,level⟩ := hr hz
    have zx := (zR _).mpr ((rim z).mpr hz)
    apply D.rim_submersion hx xs half sg g0 (gr _ xs) sR (rR zx) zx
    · rintro _ ⟨u,rfl⟩
      exact side u
    · exact fun y hy => (zR y).trans (level y hy)
  refine ⟨p,Complex.equivRealProdCLM.symm.contDiff.comp (sg.prodMk sR),fun x hx => ?_,
    fun x xb => (atRim x xb).1,fun x hx => ?_,fun x hx => (atRim x hx).2,fun x hx => ?_⟩
  · change Surjective (fderiv ℝ g x)
    apply surjective_of_ne_zero_of_finrank_eq_one (K := ℝ) (by simp)
    exact fun h => gr x hx (ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)
  · obtain ⟨⟨z,rfl⟩,off⟩ := hx
    have lt : ‖z.val‖ < 1 := (mem_closedBall_zero_iff.mp z.2).lt_of_ne (fun hz => off ⟨z,hz,rfl⟩)
    obtain ⟨D,hd,full,_⟩ := charts.sheet z
    have xs := mem_range_self (f := d) z
    filter_upwards [D.equation_germ hd xs sg g0 (gr _ xs)] with y hy
    simpa only [full lt,mem_univ,and_true] using hy
  · filter_upwards [(atRim x hx).2] with y hy
    change y ∈ B ↔ p y = 0
    rw [isRim,hy]
    exact ⟨fun h => Complex.ext h.1.1 h.2,fun h =>
      ⟨⟨congrArg Complex.re h,(congrArg Complex.im h).le⟩,congrArg Complex.im h⟩⟩

/-- Simultaneous extrinsic triangulation of a smooth neat disk and its rim
from a continuous disk embedding and local ambient smooth charts alone. -/
theorem triangulate_locally_smooth_disk {d : ↥(closedBall (0:ℂ) 1) → R3}
    (cd : Continuous d) (inj : Injective d) {ρ : R3 → ℝ} (sρ : ContDiff ℝ ∞ ρ)
    (reg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) (rim : ∀ z, ρ (d z) = 0 ↔ ‖z.val‖ = 1)
    (charts : NeatDiskCharts d ρ) {W : Set R3} (oW : IsOpen W) (sw : range d ⊆ W)
    {ε : ℝ≥0} (he : 0 < ε) :
    ∃ (H : R3 ≃ₜ R3) (C : Set R3) (T R : SimplicialComplex ℝ R3),
      IsCompact C ∧ C ⊆ W ∧ EqOn H id Cᶜ ∧ (∀ x, dist (H x) x ≤ ε) ∧
      LipschitzWith ε (fun x => H x-x) ∧ T.faces.Finite ∧ R.faces.Finite ∧ R.faces ⊆ T.faces ∧
      T.space = H ⁻¹' range d ∧ R.space = H ⁻¹' (d '' {z | ‖z.val‖ = 1}) := by
  obtain ⟨p,neat⟩ := defining_pair_of_neat_disk cd inj sρ reg rim charts
  apply triangulate_neat_pair neat (isCompact_range cd)
    ((isClosed_eq continuous_subtype_val.norm continuous_const).isCompact.image cd)
    _ (image_subset_range ..) oW sw he
  exact ⟨d ⟨1,by simp⟩,⟨1,by simp⟩,by simp,rfl⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
